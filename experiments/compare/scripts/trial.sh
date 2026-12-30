#!/usr/bin/env bash
#
# Controlled paired-attempt trial harness for the frozen comparison package.
#
# Runs the replay pipeline, validates the committed trial protocol and raw
# attempt rows, exercises negative controls and positive fixtures on temporary
# copies, and audits an attempt worktree change set against the allowed-file
# policy. Normal modes print one JSON object on stdout and write temporary
# files only under a temporary directory.
#
# Modes: --run (default), --validate-only, --negative,
#        --audit-attempt DIR --item ID, --help.
# Exit status: 0 when the verdict is pass, 1 when validation or a control
# fails, 2 on usage or setup error.

set -euo pipefail
export LC_ALL=C

PROG=trial.sh
SCRIPT_DIR=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P) || exit 2
PKG_ROOT=$(cd -- "$SCRIPT_DIR/.." && pwd -P) || exit 2
REPO_ROOT=$(cd -- "$PKG_ROOT/../.." && pwd -P) || exit 2

usage() {
  cat <<'EOF'
usage: bash experiments/compare/scripts/trial.sh [--run | --validate-only | --negative | --audit-attempt DIR --item ID | --help]

  --run                       run replay.sh then validate committed trial records (default)
  --validate-only             validate committed protocol, policy, attempt rows and
                              summary without invoking Lean, lake or gcc
  --negative                  run negative controls and positive fixtures on temporary copies
  --audit-attempt DIR --item ID
                              audit DIR's change set against attempt-file-policy.tsv
  --help                      print this message

The script prints one JSON object on stdout in normal modes, writes temporary
files only under a temporary directory, and exits 0 for a passing verdict,
1 for a failed check, and 2 for usage or setup errors.
EOF
}

mode=""
audit_dir=""
item=""
if [[ $# -eq 0 ]]; then
  mode=run
fi
while [[ $# -gt 0 ]]; do
  case "$1" in
    --run)
      if [[ -n "$mode" ]]; then usage >&2; exit 2; fi
      mode=run
      ;;
    --validate-only)
      if [[ -n "$mode" ]]; then usage >&2; exit 2; fi
      mode=validate-only
      ;;
    --negative)
      if [[ -n "$mode" ]]; then usage >&2; exit 2; fi
      mode=negative
      ;;
    --audit-attempt)
      if [[ -n "$mode" && "$mode" != "audit-attempt" ]]; then usage >&2; exit 2; fi
      if [[ $# -lt 2 ]]; then usage >&2; exit 2; fi
      mode=audit-attempt
      audit_dir="$2"
      shift
      ;;
    --item)
      if [[ $# -lt 2 ]]; then usage >&2; exit 2; fi
      item="$2"
      shift
      ;;
    --help)
      usage
      exit 0
      ;;
    *)
      usage >&2
      exit 2
      ;;
  esac
  shift
done
if [[ -z "$mode" ]]; then
  mode=run
fi
if [[ "$mode" == "audit-attempt" ]]; then
  if [[ -z "$audit_dir" || -z "$item" ]]; then usage >&2; exit 2; fi
else
  if [[ -n "$audit_dir" || -n "$item" ]]; then usage >&2; exit 2; fi
fi

command -v python3 >/dev/null 2>&1 || {
  printf '%s: missing required command: python3\n' "$PROG" >&2
  exit 2
}

python3 - "$PROG" "$mode" "$PKG_ROOT" "$REPO_ROOT" "$audit_dir" "$item" "$SCRIPT_DIR" <<'PY'
import copy
import datetime
import fnmatch
import json
import os
import platform
import shutil
import subprocess
import sys
import tempfile
import traceback

PROG, MODE, PKG_ROOT, REPO_ROOT, AUDIT_DIR, ITEM, SCRIPT_DIR = sys.argv[1:8]
PKG_ROOT = os.path.realpath(PKG_ROOT)
REPO_ROOT = os.path.realpath(REPO_ROOT)
SCRIPT_DIR = os.path.realpath(SCRIPT_DIR)
ENV_DIR = os.path.join(PKG_ROOT, "results", "environment")
RAW_DIR = os.path.join(PKG_ROOT, "results", "raw")
ENV_REL = "experiments/compare/results/environment"
RAW_REL = "experiments/compare/results/raw"
PROTOCOL_NAME = "trial-protocol.json"
POLICY_NAME = "attempt-file-policy.tsv"
SUMMARY_NAME = "pilot-summary.json"
TOL = 1e-9
ANCHOR_RE = None


class SetupError(Exception):
    pass


def setup_fail(message):
    raise SetupError(message)


def is_num(value):
    return isinstance(value, (int, float)) and not isinstance(value, bool)


def parse_ts(text):
    if not isinstance(text, str):
        return None
    for fmt in ("%Y-%m-%dT%H:%M:%SZ",):
        try:
            return datetime.datetime.strptime(text, fmt)
        except ValueError:
            pass
    try:
        if text.endswith("Z"):
            text = text[:-1] + "+00:00"
        return datetime.datetime.fromisoformat(text)
    except ValueError:
        return None


def read_json(path):
    if not os.path.isfile(path):
        setup_fail("missing required file: " + path)
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f)
    except (OSError, json.JSONDecodeError) as exc:
        setup_fail("cannot read JSON file %s: %s" % (path, exc))


def load_policy(env_dir, protocol):
    path = os.path.join(env_dir, POLICY_NAME)
    if not os.path.isfile(path):
        setup_fail("missing required file: " + path)
    valid_classes = set(protocol.get("allowed_file_classes", [])) | set(
        protocol.get("disallowed_file_classes", [])
    )
    rules = []
    with open(path, "r", encoding="utf-8") as f:
        for lineno, raw in enumerate(f, 1):
            line = raw.rstrip("\n")
            if not line or line.startswith("#"):
                continue
            parts = line.split("\t")
            if len(parts) != 3 or not parts[0]:
                setup_fail("%s:%d malformed policy row" % (POLICY_NAME, lineno))
            pattern, cls, decision = parts
            if decision not in ("allow", "deny"):
                setup_fail("%s:%d invalid decision %r" % (POLICY_NAME, lineno, decision))
            if valid_classes and cls not in valid_classes:
                setup_fail("%s:%d unknown file class %r" % (POLICY_NAME, lineno, cls))
            rules.append((pattern, cls, decision))
    return rules


def policy_match(path, rules):
    for pattern, cls, decision in rules:
        if fnmatch.fnmatchcase(path, pattern):
            return cls, decision
    return "unknown", "deny"


def scalar_key(entry):
    if not isinstance(entry, dict):
        return None
    return (
        entry.get("status"),
        json.dumps(entry.get("value"), sort_keys=True, ensure_ascii=False),
        entry.get("reason"),
    )


class State:
    def __init__(self):
        self.violations = []
        self.details = []

    def add(self, code, detail):
        if code not in self.violations:
            self.violations.append(code)
        self.details.append("%s: %s" % (code, detail))


def validate_scalar(entry, label, state, protocol):
    if entry is None:
        state.add("missing_field", label + " absent")
        return False
    if not isinstance(entry, dict):
        state.add("invalid_value", label + " is not an object")
        return False
    ok = True
    for key in ("status", "value", "reason"):
        if key not in entry:
            state.add("missing_field", "%s.%s missing" % (label, key))
            ok = False
    if not ok:
        return False
    status = entry.get("status")
    value = entry.get("value")
    reason = entry.get("reason")
    if status not in protocol.get("status_vocabulary", []):
        state.add("invalid_status", "%s.status=%r" % (label, status))
        return False
    if status == "unavailable":
        if value is not None:
            state.add("invalid_value", "%s unavailable with non-null value" % label)
        if not isinstance(reason, str) or reason not in protocol.get("reason_vocabulary", []):
            state.add("invalid_reason", "%s.reason=%r" % (label, reason))
    else:
        if value is None:
            state.add("invalid_value", "%s %s with null value" % (label, status))
        if reason is not None:
            state.add("invalid_reason", "%s %s with non-null reason" % (label, status))
    return True


def check_anchor(text):
    if not isinstance(text, str) or not text.strip():
        return False
    token = text.strip()
    if ":" in token:
        path, _, line = token.rpartition(":")
        if not path or "/" not in path or not line.isdigit() or int(line) < 1:
            return False
        return all(ch not in path for ch in " \t\n")
    return "/" in token and all(ch not in token for ch in " \t\n")


def num_bounds(entry, label, state, minimum=None, integer=False):
    if not isinstance(entry, dict) or entry.get("status") == "unavailable":
        return
    value = entry.get("value")
    if not is_num(value):
        state.add("invalid_value", "%s value is not numeric" % label)
        return
    if integer and not isinstance(value, int):
        state.add("invalid_value", "%s value is not an integer" % label)
    if minimum is not None and value < minimum:
        state.add("invalid_value", "%s value below %s" % (label, minimum))


def validate_costs(row, state, aid, protocol):
    costs = row.get("costs")
    if not isinstance(costs, dict):
        return
    total = costs.get("total_cost_usd")
    setup = costs.get("setup_cost_usd")
    marginal = costs.get("marginal_cost_usd")
    checked = costs.get("checked_successes")
    unit = costs.get("marginal_cost_per_checked_success_usd")
    total_unit = costs.get("total_cost_per_checked_success_usd")
    outcome_obj = row.get("outcome")
    outcome_checked = outcome_obj.get("checked_successes") if isinstance(outcome_obj, dict) else None
    if (
        isinstance(checked, dict)
        and isinstance(outcome_checked, dict)
        and checked.get("status") == "measured"
        and outcome_checked.get("status") == "measured"
        and checked.get("value") != outcome_checked.get("value")
    ):
        state.add("cost_arithmetic_mismatch", aid + " costs.checked_successes differs from outcome.checked_successes")
    entries = (total, setup, marginal, checked, unit, total_unit)
    if not all(isinstance(e, dict) for e in entries):
        return
    checked_val = checked.get("value") if checked.get("status") == "measured" else None
    if checked_val is not None and (not is_num(checked_val) or checked_val < 0 or int(checked_val) != checked_val):
        state.add("invalid_value", aid + " checked_successes is not a non-negative integer")
    total_val = total.get("value") if total.get("status") == "measured" else None
    setup_val = setup.get("value") if setup.get("status") == "measured" else None
    if total_val is not None and is_num(checked_val):
        if checked_val > 0:
            if (
                total_unit.get("status") not in ("measured", "derived")
                or not is_num(total_unit.get("value"))
                or abs(total_unit["value"] - total_val / checked_val) > TOL
            ):
                state.add("cost_arithmetic_mismatch", aid + " total_cost_per_checked_success_usd != total/checked_successes")
        else:
            if (
                total_unit.get("status") != "unavailable"
                or total_unit.get("value") is not None
                or total_unit.get("reason") != "no_checked_successes"
            ):
                state.add("cost_arithmetic_mismatch", aid + " zero checked_successes requires unavailable total unit cost reason no_checked_successes")
    zero_successes = is_num(checked_val) and checked_val == 0
    if zero_successes and isinstance(unit, dict) and (
        unit.get("status") != "unavailable" or unit.get("value") is not None
    ):
        state.add("unit_cost_without_checked_success", aid + " numeric or non-null marginal unit cost with zero checked_successes")
    if total_val is not None:
        if setup_val is not None:
            expected_marginal = total_val - setup_val
            if (
                marginal.get("status") != "measured"
                or not is_num(marginal.get("value"))
                or abs(marginal["value"] - expected_marginal) > TOL
            ):
                state.add("cost_arithmetic_mismatch", aid + " marginal_cost_usd != total_cost_usd - setup_cost_usd")
            if is_num(checked_val) and checked_val > 0 and marginal.get("status") == "measured" and is_num(marginal.get("value")):
                expected_unit = marginal["value"] / checked_val
                if (
                    unit.get("status") != "measured"
                    or not is_num(unit.get("value"))
                    or abs(unit["value"] - expected_unit) > TOL
                ):
                    state.add("marginal_unit_cost_mismatch", aid + " marginal unit cost != marginal/checked_successes")
            elif is_num(checked_val) and checked_val > 0:
                state.add("cost_arithmetic_mismatch", aid + " marginal cost unavailable or non-numeric while total and setup are measured")
        else:
            if marginal.get("status") != "unavailable" or marginal.get("value") is not None:
                state.add("cost_arithmetic_mismatch", aid + " marginal_cost_usd must be unavailable when setup_cost_usd is unavailable")
            if is_num(checked_val) and checked_val > 0:
                if unit.get("status") != "unavailable" or unit.get("value") is not None:
                    if is_num(unit.get("value")):
                        state.add("marginal_unit_cost_mismatch", aid + " marginal unit cost must be unavailable when setup is unavailable")
                    else:
                        state.add("cost_arithmetic_mismatch", aid + " marginal unit cost must be unavailable when setup is unavailable")
    else:
        if marginal.get("status") != "unavailable" or marginal.get("value") is not None:
            state.add("cost_arithmetic_mismatch", aid + " marginal_cost_usd must be unavailable when total_cost_usd is unavailable")
        if total_unit.get("status") != "unavailable":
            state.add("cost_arithmetic_mismatch", aid + " total unit cost must be unavailable when total_cost_usd is unavailable")
        if unit.get("status") != "unavailable" or unit.get("value") is not None:
            if zero_successes:
                state.add("unit_cost_without_checked_success", aid + " marginal unit cost present with zero checked_successes")
            else:
                state.add("cost_arithmetic_mismatch", aid + " marginal unit cost must be unavailable when total_cost_usd is unavailable")


def validate_tokens(row, state, aid):
    tokens = row.get("tokens")
    if not isinstance(tokens, dict):
        return
    names = ("input", "output", "cache_read", "cache_write", "total")
    entries = [tokens.get(n) for n in names]
    if not all(isinstance(e, dict) for e in entries):
        return
    statuses = [e.get("status") for e in entries]
    if all(s == "measured" for s in statuses):
        vals = [e.get("value") for e in entries]
        if not all(is_num(v) for v in vals):
            state.add("invalid_value", aid + " token value is not numeric")
            return
        if any(v < 0 for v in vals):
            state.add("invalid_value", aid + " token value is negative")
        if abs(vals[4] - sum(vals[:4])) > TOL:
            state.add("token_arithmetic_mismatch", aid + " token total != input+output+cache_read+cache_write")
    elif any(s == "unavailable" for s in statuses):
        if any(s != "unavailable" for s in statuses):
            state.add("invalid_value", aid + " token entries mix measured and unavailable statuses")
        else:
            reasons = {e.get("reason") for e in entries}
            if len(reasons) != 1:
                state.add("invalid_reason", aid + " unavailable token entries must share one reason")


def validate_row(row, protocol, rules, state):
    req = protocol.get("required_row_fields", {})
    aid = row.get("attempt_id") if isinstance(row, dict) else None
    label = aid if isinstance(aid, str) and aid else "<row>"
    if not isinstance(row, dict):
        state.add("missing_field", "row is not an object")
        return None
    for key in req.get("top", []):
        if key not in row:
            state.add("missing_field", "%s.%s missing" % (label, key))
    if "schema" in row and row.get("schema") != 1:
        state.add("invalid_value", label + " schema is not 1")
    if not isinstance(row.get("attempt_id"), str) or not row.get("attempt_id"):
        state.add("invalid_value", label + " attempt_id is empty")
    if not isinstance(row.get("pair_id"), str) or not row.get("pair_id"):
        state.add("invalid_value", label + " pair_id is empty")
    arms = protocol.get("pair_rules", {}).get("arms", ["ctt", "iris"])
    if row.get("arm") not in arms:
        state.add("invalid_value", label + " arm=%r" % row.get("arm"))
    if row.get("order_index") not in (1, 2):
        state.add("invalid_order", label + " order_index=%r" % row.get("order_index"))
    started = parse_ts(row.get("started_at"))
    ended = parse_ts(row.get("ended_at"))
    if started is None:
        state.add("invalid_value", label + " started_at invalid")
    if ended is None:
        state.add("invalid_value", label + " ended_at invalid")
    if started is not None and ended is not None and ended < started:
        state.add("invalid_value", label + " ended_at precedes started_at")

    control = row.get("control")
    controls_ok = isinstance(control, dict)
    if "control" not in row:
        control = None
    elif not controls_ok:
        state.add("invalid_value", label + " control is not an object")
    else:
        for field in protocol.get("control_fields", []):
            if field not in control:
                state.add("missing_field", "%s.control.%s missing" % (label, field))
            else:
                validate_scalar(control.get(field), "%s.control.%s" % (label, field), state, protocol)

    outcome = row.get("outcome")
    outcome_status = None
    checked_val = None
    failures = []
    if "outcome" not in row:
        outcome = None
    elif not isinstance(outcome, dict):
        state.add("invalid_value", label + " outcome is not an object")
    else:
        for key in req.get("outcome", []):
            if key not in outcome:
                state.add("missing_field", "%s.outcome.%s missing" % (label, key))
        outcome_status = outcome.get("status")
        if outcome_status not in protocol.get("outcome_status_vocabulary", []):
            state.add("invalid_value", label + " outcome.status=%r" % outcome_status)
        if "checked_successes" in outcome:
            if validate_scalar(outcome.get("checked_successes"), label + ".outcome.checked_successes", state, protocol):
                num_bounds(outcome.get("checked_successes"), label + ".outcome.checked_successes", state, minimum=0, integer=True)
                if outcome["checked_successes"].get("status") == "measured":
                    checked_val = outcome["checked_successes"].get("value")
        src = outcome.get("checked_successes_source")
        if not isinstance(src, str) or not src.strip():
            state.add("invalid_value", label + " outcome.checked_successes_source empty")
        if "failures" in outcome:
            if not isinstance(outcome.get("failures"), list):
                state.add("invalid_failure_entry", label + " outcome.failures is not a list")
            else:
                for idx, entry in enumerate(outcome.get("failures")):
                    bad = False
                    if not isinstance(entry, dict):
                        bad = True
                    else:
                        for fkey in req.get("failure_entry", []):
                            if fkey not in entry:
                                bad = True
                        if not bad:
                            if entry.get("stage") not in protocol.get("stage_vocabulary", []):
                                bad = True
                            if entry.get("kind") not in protocol.get("failure_kind_vocabulary", []):
                                bad = True
                            if not isinstance(entry.get("summary"), str) or not entry.get("summary").strip():
                                bad = True
                            if not check_anchor(entry.get("source")):
                                bad = True
                            if not isinstance(entry.get("recovered"), bool):
                                bad = True
                    if bad:
                        state.add("invalid_failure_entry", "%s.outcome.failures[%d]" % (label, idx))
                    else:
                        failures.append(entry)

    costs = row.get("costs")
    if "costs" not in row:
        costs = None
    elif not isinstance(costs, dict):
        state.add("invalid_value", label + " costs is not an object")
    else:
        for key in req.get("costs", []):
            if key not in costs:
                state.add("missing_field", "%s.costs.%s missing" % (label, key))
            else:
                if validate_scalar(costs.get(key), "%s.costs.%s" % (label, key), state, protocol):
                    if key in (
                        "total_cost_usd",
                        "setup_cost_usd",
                        "marginal_cost_usd",
                        "marginal_cost_per_checked_success_usd",
                        "total_cost_per_checked_success_usd",
                    ):
                        num_bounds(costs.get(key), "%s.costs.%s" % (label, key), state)
                    elif key == "checked_successes":
                        num_bounds(costs.get(key), "%s.costs.checked_successes" % label, state, minimum=0, integer=True)
        validate_costs(row, state, label, protocol)

    tokens = row.get("tokens")
    if "tokens" not in row:
        tokens = None
    elif not isinstance(tokens, dict):
        state.add("invalid_value", label + " tokens is not an object")
    else:
        for key in req.get("tokens", []):
            if key not in tokens:
                state.add("missing_field", "%s.tokens.%s missing" % (label, key))
            else:
                if validate_scalar(tokens.get(key), "%s.tokens.%s" % (label, key), state, protocol):
                    num_bounds(tokens.get(key), "%s.tokens.%s" % (label, key), state, minimum=0, integer=True)
        validate_tokens(row, state, label)

    build = row.get("build")
    if "build" not in row:
        build = None
    elif not isinstance(build, dict):
        state.add("invalid_value", label + " build is not an object")
    else:
        for key in req.get("build", []):
            if key not in build:
                state.add("missing_field", "%s.build.%s missing" % (label, key))
            else:
                if validate_scalar(build.get(key), "%s.build.%s" % (label, key), state, protocol):
                    if key == "jobs":
                        num_bounds(build.get(key), label + ".build.jobs", state, minimum=0, integer=True)
                    else:
                        num_bounds(build.get(key), label + ".build.seconds", state, minimum=0)

    edits = row.get("edits")
    files = []
    disallowed = []
    if "edits" not in row:
        edits = None
    elif not isinstance(edits, dict):
        state.add("invalid_value", label + " edits is not an object")
    else:
        for key in req.get("edits", []):
            if key not in edits:
                state.add("missing_field", "%s.edits.%s missing" % (label, key))
        if "files" in edits:
            if not isinstance(edits.get("files"), list) or not all(
                isinstance(p, str) and p for p in edits.get("files")
            ):
                state.add("invalid_value", label + " edits.files invalid")
            else:
                files = list(edits["files"])
        for key in ("insertions", "deletions"):
            if key in edits and validate_scalar(edits.get(key), "%s.edits.%s" % (label, key), state, protocol):
                num_bounds(edits.get(key), "%s.edits.%s" % (label, key), state, minimum=0, integer=True)
    allowed_classes = set(protocol.get("allowed_file_classes", []))
    policy_rows = []
    for path in files:
        cls, decision = policy_match(path, rules)
        policy_rows.append((path, cls, decision))
        if decision != "allow" or cls not in allowed_classes:
            disallowed.append(path)

    interventions = row.get("interventions")
    intervention_count = None
    intervention_entries = []
    if "interventions" not in row:
        interventions = None
    elif not isinstance(interventions, dict):
        state.add("invalid_value", label + " interventions is not an object")
    else:
        for key in req.get("interventions", []):
            if key not in interventions:
                state.add("missing_field", "%s.interventions.%s missing" % (label, key))
        if "count" in interventions:
            if not isinstance(interventions.get("count"), int) or isinstance(interventions.get("count"), bool) or interventions.get("count") < 0:
                state.add("invalid_value", label + " interventions.count invalid")
            else:
                intervention_count = interventions.get("count")
        if "entries" in interventions:
            entries = interventions.get("entries")
            if not isinstance(entries, list):
                state.add("invalid_intervention_entry", label + " interventions.entries is not a list")
            else:
                for idx, entry in enumerate(entries):
                    bad = False
                    if not isinstance(entry, dict):
                        bad = True
                    else:
                        for ikey in req.get("intervention_entry", []):
                            if ikey not in entry:
                                bad = True
                        if not bad:
                            if entry.get("kind") not in protocol.get("intervention_kind_vocabulary", []):
                                bad = True
                            if not isinstance(entry.get("summary"), str) or not entry.get("summary").strip():
                                bad = True
                            if not check_anchor(entry.get("source")):
                                bad = True
                    if bad:
                        state.add("invalid_intervention_entry", "%s.interventions.entries[%d]" % (label, idx))
                    else:
                        intervention_entries.append(entry)
                if intervention_count is not None and intervention_count != len(entries):
                    state.add("invalid_intervention_count", "%s interventions.count != len(entries)" % label)

    conformant_flag = row.get("protocol_conformant")
    if not isinstance(conformant_flag, bool):
        state.add("invalid_value", label + " protocol_conformant is not boolean")
        conformant_flag = False
    deviations = row.get("protocol_deviations")
    if not isinstance(deviations, list) or not all(isinstance(d, str) for d in deviations):
        state.add("invalid_protocol_deviations", label + " protocol_deviations is not a list of strings")
        deviations = []
    else:
        for dev in deviations:
            if dev in protocol.get("deviation_vocabulary", []):
                continue
            if dev.startswith("disallowed_file:") and dev[len("disallowed_file:"):] in files:
                continue
            state.add("invalid_protocol_deviations", "%s unknown deviation %r" % (label, dev))
    if conformant_flag and deviations:
        state.add("invalid_protocol_deviations", label + " conformant row has deviations")
    if not conformant_flag and not deviations:
        state.add("invalid_protocol_deviations", label + " non-conformant row has no deviations")
    for path in disallowed:
        if conformant_flag:
            state.add("disallowed_file:" + path, "%s conformant row edits disallowed path" % label)
        elif ("disallowed_file:" + path) not in deviations:
            state.add("invalid_protocol_deviations", "%s missing deviation disallowed_file:%s" % (label, path))

    source = row.get("source")
    if "source" not in row:
        source = None
    elif not isinstance(source, dict):
        state.add("invalid_value", label + " source is not an object")
    else:
        for key in req.get("source_entry", []):
            if key not in source:
                state.add("missing_field", "%s.source.%s missing" % (label, key))
            else:
                val = source.get(key)
                if key in ("journal_usage_line", "journal_started_line", "journal_ended_line"):
                    if not isinstance(val, int) or isinstance(val, bool) or val < 1:
                        state.add("invalid_value", "%s.source.%s invalid" % (label, key))
                elif not isinstance(val, str) or not val.strip():
                    state.add("invalid_value", "%s.source.%s empty" % (label, key))

    row_conformant = conformant_flag and not deviations and not disallowed
    controls = control if isinstance(control, dict) else {}
    outcome_checked = (outcome or {}).get("checked_successes") if isinstance(outcome, dict) else None
    total_cost = (costs or {}).get("total_cost_usd") if isinstance(costs, dict) else None
    total_unit = (
        (costs or {}).get("total_cost_per_checked_success_usd") if isinstance(costs, dict) else None
    )
    return {
        "attempt_id": row.get("attempt_id"),
        "pair_id": row.get("pair_id"),
        "arm": row.get("arm"),
        "order_index": row.get("order_index"),
        "started": started,
        "ended": ended,
        "controls": controls,
        "deviations": deviations,
        "disallowed": disallowed,
        "conformant_flag": conformant_flag,
        "conformant_row": row_conformant,
        "checked_successes": outcome_checked.get("value") if isinstance(outcome_checked, dict) and outcome_checked.get("status") == "measured" else None,
        "total_cost_usd": total_cost.get("value") if isinstance(total_cost, dict) and total_cost.get("status") == "measured" else None,
        "total_cost_per_checked_success_usd": total_unit.get("value") if isinstance(total_unit, dict) and total_unit.get("status") in ("measured", "derived") else None,
        "usage_unavailable_reason": total_cost.get("reason") if isinstance(total_cost, dict) and total_cost.get("status") == "unavailable" else None,
        "failures_count": len(failures),
        "interventions_count": len(intervention_entries),
        "interventions_declared_count": intervention_count,
        "source_usage_measured": isinstance(total_cost, dict) and total_cost.get("status") == "measured",
    }


def load_dataset(env_dir, raw_dir):
    protocol = read_json(os.path.join(env_dir, PROTOCOL_NAME))
    if not isinstance(protocol, dict):
        setup_fail(PROTOCOL_NAME + " is not a JSON object")
    rules = load_policy(env_dir, protocol)
    attempts_dir = os.path.join(raw_dir, "attempts")
    if not os.path.isdir(attempts_dir):
        setup_fail("missing attempts directory: " + attempts_dir)
    row_paths = sorted(
        os.path.join(attempts_dir, name)
        for name in os.listdir(attempts_dir)
        if name.endswith(".json")
    )
    if not row_paths:
        setup_fail("no attempt rows found under: " + attempts_dir)
    rows = []
    row_files = {}
    for path in row_paths:
        row = read_json(path)
        if not isinstance(row, dict):
            setup_fail("attempt row is not a JSON object: " + path)
        rows.append(row)
        row_files[row.get("attempt_id")] = os.path.basename(path)
    summary = read_json(os.path.join(raw_dir, SUMMARY_NAME))
    if not isinstance(summary, dict):
        setup_fail(SUMMARY_NAME + " is not a JSON object")
    return protocol, rules, rows, row_files, summary


def validate_dataset(env_dir, raw_dir):
    protocol, rules, rows, row_files, summary = load_dataset(env_dir, raw_dir)
    state = State()
    req = protocol.get("required_row_fields", {})
    for required_key in (
        "schema",
        "protocol_version",
        "required_row_fields",
        "control_fields",
        "pair_rules",
        "cost_rules",
        "status_vocabulary",
        "reason_vocabulary",
        "failure_kind_vocabulary",
        "stage_vocabulary",
        "intervention_kind_vocabulary",
        "deviation_vocabulary",
        "allowed_file_classes",
        "disallowed_file_classes",
        "claim_rules",
        "violation_vocabulary",
        "data_sources",
    ):
        if required_key not in protocol:
            state.add("invalid_protocol", "protocol missing key " + required_key)
    if protocol.get("min_protocol_conformant_pairs", protocol.get("pair_rules", {}).get("min_protocol_conformant_pairs")) != 3:
        state.add("invalid_protocol", "min_protocol_conformant_pairs is not 3")

    metas = []
    seen_ids = set()
    for row in rows:
        meta = validate_row(row, protocol, rules, state)
        if meta is None:
            continue
        aid = meta.get("attempt_id")
        if isinstance(aid, str):
            if aid in seen_ids:
                state.add("invalid_row_file", "duplicate attempt_id " + aid)
            seen_ids.add(aid)
            expected_file = aid + ".json"
            if row_files.get(aid) != expected_file:
                state.add("invalid_row_file", "row file %s does not match attempt_id %s" % (row_files.get(aid), aid))
        metas.append(meta)

    arms = protocol.get("pair_rules", {}).get("arms", ["ctt", "iris"])
    pair_members = {}
    for meta in metas:
        pair_id = meta.get("pair_id")
        if not isinstance(pair_id, str):
            continue
        pair_members.setdefault(pair_id, []).append(meta)

    pair_info = {}
    for pair_id, members in pair_members.items():
        if len(members) != 2:
            state.add("invalid_order", "pair %s has %d rows" % (pair_id, len(members)))
            pair_info[pair_id] = {"pair_id": pair_id, "protocol_conformant": False, "members": members}
            continue
        order_valid = True
        by_index = {}
        for m in members:
            idx = m.get("order_index")
            if idx in (1, 2) and idx not in by_index:
                by_index[idx] = m
            else:
                order_valid = False
        if set(by_index.keys()) != {1, 2}:
            order_valid = False
        if not order_valid:
            state.add("invalid_order", "pair %s does not have one row at order 1 and one at order 2" % pair_id)
            row1 = by_index.get(1, members[0])
            row2 = by_index.get(2, members[-1])
        else:
            row1, row2 = by_index[1], by_index[2]
            if row1.get("arm") == row2.get("arm") or not {row1.get("arm"), row2.get("arm")} == set(arms):
                state.add("invalid_order", "pair %s rows do not carry opposite arms" % pair_id)
                order_valid = False
        started1, started2 = row1.get("started"), row2.get("started")
        ended1 = row1.get("ended")
        if started1 is not None and started2 is not None and started1 > started2:
            state.add("invalid_order", "pair %s order_index 1 starts after order_index 2" % pair_id)
            order_valid = False
        controls_equal = True
        for field in protocol.get("control_fields", []):
            e1 = row1.get("controls", {}).get(field)
            e2 = row2.get("controls", {}).get(field)
            if e1 is None or e2 is None:
                continue
            if scalar_key(e1) != scalar_key(e2):
                controls_equal = False
                state.add("control_mismatch:" + field, "pair %s control %s differs" % (pair_id, field))
        concurrent = False
        if started2 is not None and ended1 is not None and ended1 > started2:
            concurrent = True
        if concurrent:
            for m in (row1, row2):
                if m.get("conformant_flag") or "concurrent_pair" not in m.get("deviations", []):
                    state.add("invalid_protocol_deviations", "pair %s concurrent rows require concurrent_pair deviation" % pair_id)
        pair_conformant = (
            order_valid
            and controls_equal
            and not concurrent
            and row1.get("conformant_row") is True
            and row2.get("conformant_row") is True
        )
        deviations = []
        for m in (row1, row2):
            for dev in m.get("deviations", []):
                if dev not in deviations:
                    deviations.append(dev)
        arms_map = {}
        for m in (row1, row2):
            arm = m.get("arm")
            if isinstance(arm, str):
                arms_map[arm] = m
        pair_info[pair_id] = {
            "pair_id": pair_id,
            "members": [row1, row2],
            "attempt_ids": [row1.get("attempt_id"), row2.get("attempt_id")],
            "arms": arms_map,
            "first_arm": row1.get("arm"),
            "order_indices": {
                str(m.get("arm")): m.get("order_index") for m in (row1, row2)
            },
            "concurrent": concurrent,
            "controls_equal": controls_equal,
            "order_valid": order_valid,
            "protocol_conformant": pair_conformant,
            "protocol_deviations": deviations,
        }

    pair_order = []
    summary_ok = isinstance(summary, dict)
    if not summary_ok:
        state.add("missing_field", "summary is not an object")
    else:
        for key in ("schema", "pairs", "protocol_conformant_pairs", "min_protocol_conformant_pairs", "claim"):
            if key not in summary:
                state.add("missing_field", "summary.%s missing" % key)
        if summary.get("schema") != 1:
            state.add("invalid_value", "summary schema is not 1")
        pairs_list = summary.get("pairs")
        if not isinstance(pairs_list, list):
            state.add("missing_field", "summary.pairs is not a list")
        else:
            for idx, entry in enumerate(pairs_list):
                if not isinstance(entry, dict) or not isinstance(entry.get("pair_id"), str):
                    state.add("invalid_order", "summary.pairs[%d] malformed" % idx)
                    continue
                pid = entry["pair_id"]
                if pid in pair_order:
                    state.add("invalid_order", "duplicate pair_id in summary: " + pid)
                pair_order.append(pid)
                if pid not in pair_members:
                    state.add("missing_attempt_row", "summary pair has no rows: " + pid)
                elif isinstance(entry.get("attempt_ids"), list):
                    actual = sorted(str(m.get("attempt_id")) for m in pair_members[pid])
                    declared = sorted(str(x) for x in entry["attempt_ids"])
                    if actual != declared:
                        state.add("invalid_order", "summary pair %s attempt_ids mismatch" % pid)
        for pid in sorted(pair_members):
            if pid not in pair_order:
                state.add("invalid_order", "pair %s missing from summary.pairs" % pid)
                pair_order.append(pid)

    conformant_ids = []
    for pid in pair_order:
        info = pair_info.get(pid)
        if info and info.get("protocol_conformant") is True:
            conformant_ids.append(pid)
    for pos, pid in enumerate(conformant_ids, 1):
        info = pair_info[pid]
        expected_first = "ctt" if pos % 2 == 1 else "iris"
        if info.get("first_arm") != expected_first:
            state.add("order_not_alternating", "conformant pair %s position %d first_arm=%r expected %r" % (pid, pos, info.get("first_arm"), expected_first))

    protocol_min = protocol.get("min_protocol_conformant_pairs", protocol.get("pair_rules", {}).get("min_protocol_conformant_pairs"))
    if summary_ok:
        if summary.get("protocol_conformant_pairs") != len(conformant_ids):
            state.add("summary_count_mismatch", "summary protocol_conformant_pairs=%r computed=%d" % (summary.get("protocol_conformant_pairs"), len(conformant_ids)))
        if summary.get("min_protocol_conformant_pairs") != protocol_min:
            state.add("min_pairs_mismatch", "summary min_protocol_conformant_pairs=%r protocol=%r" % (summary.get("min_protocol_conformant_pairs"), protocol_min))
        claim = summary.get("claim")
        if not isinstance(claim, dict):
            state.add("missing_field", "summary.claim is not an object")
        else:
            for key in ("winner", "metric", "basis_pairs", "conclusion", "reason"):
                if key not in claim:
                    state.add("missing_field", "summary.claim.%s missing" % key)
            winner = claim.get("winner")
            metric = claim.get("metric")
            basis = claim.get("basis_pairs")
            conclusion = claim.get("conclusion")
            reason = claim.get("reason")
            if reason is None:
                state.add("missing_field", "summary.claim.reason missing")
            elif not isinstance(reason, str) or not reason.strip():
                state.add("invalid_value", "summary.claim.reason empty")
            winner_vocab = protocol.get("claim_rules", {}).get("winner_vocabulary", ["ctt", "iris"])
            metric_vocab = protocol.get("claim_rules", {}).get("metric_vocabulary", [])
            conclusion_vocab = protocol.get("claim_rules", {}).get("conclusion_vocabulary", ["pilot-no-winner"])
            if winner is None:
                if metric is not None:
                    state.add("claim_basis_mismatch", "no-winner claim must have metric null")
                if not isinstance(basis, list) or basis:
                    state.add("claim_basis_mismatch", "no-winner claim must have empty basis_pairs")
                if conclusion not in conclusion_vocab or conclusion != "pilot-no-winner":
                    state.add("claim_basis_mismatch", "no-winner claim conclusion must be pilot-no-winner")
            else:
                if winner not in winner_vocab:
                    state.add("claim_basis_mismatch", "unknown claim winner %r" % winner)
                if len(conformant_ids) < (protocol_min if isinstance(protocol_min, int) else 3):
                    state.add("winner_below_pair_threshold", "winner claim with %d conformant pairs below minimum" % len(conformant_ids))
                if metric not in metric_vocab:
                    state.add("claim_basis_mismatch", "claim metric %r not in closed vocabulary" % metric)
                if not isinstance(basis, list) or sorted(str(x) for x in basis) != sorted(conformant_ids):
                    state.add("claim_basis_mismatch", "claim basis_pairs do not equal conformant pairs")
                expected_conclusion = "%s-winner" % winner
                if conclusion != expected_conclusion or conclusion not in conclusion_vocab:
                    state.add("claim_basis_mismatch", "claim conclusion %r does not match winner %r" % (conclusion, winner))

    pair_summaries = []
    for pid in pair_order:
        info = pair_info.get(pid)
        if not info:
            continue
        arms_map = info.get("arms", {})
        members = info.get("members", [])
        checked = {}
        total = {}
        total_unit = {}
        unavailable = {}
        for arm in arms:
            m = arms_map.get(arm)
            checked[arm] = m.get("checked_successes") if m else None
            total[arm] = m.get("total_cost_usd") if m else None
            total_unit[arm] = m.get("total_cost_per_checked_success_usd") if m else None
            unavailable[arm] = m.get("usage_unavailable_reason") if m else None
        pair_summaries.append(
            {
                "pair_id": pid,
                "attempt_ids": info.get("attempt_ids"),
                "arms": {
                    arm: (arms_map.get(arm) or {}).get("attempt_id") for arm in arms
                },
                "order_indices": info.get("order_indices"),
                "first_arm": info.get("first_arm"),
                "concurrent": info.get("concurrent"),
                "controls_equal": info.get("controls_equal"),
                "protocol_conformant": info.get("protocol_conformant"),
                "protocol_deviations": info.get("protocol_deviations", []),
                "checked_successes": checked,
                "total_cost_usd": total,
                "total_cost_per_checked_success_usd": total_unit,
                "usage_unavailable_reasons": unavailable,
            }
        )

    failures_total = sum(m.get("failures_count", 0) for m in metas)
    interventions_total = sum(m.get("interventions_count", 0) for m in metas)
    measured_rows = sum(1 for m in metas if m.get("source_usage_measured"))
    trial = {
        "status": "passed" if not state.violations else "failed",
        "protocol": ENV_REL + "/" + PROTOCOL_NAME,
        "rows": len(rows),
        "attempt_ids": sorted(str(m.get("attempt_id")) for m in metas if m.get("attempt_id")),
        "pairs": pair_summaries,
        "protocol_conformant_pairs": len(conformant_ids),
        "protocol_conformant_pair_ids": sorted(conformant_ids),
        "min_protocol_conformant_pairs": protocol_min,
        "summary": {
            "path": RAW_REL + "/" + SUMMARY_NAME,
            "protocol_conformant_pairs": summary.get("protocol_conformant_pairs") if summary_ok else None,
            "min_protocol_conformant_pairs": summary.get("min_protocol_conformant_pairs") if summary_ok else None,
            "claim": summary.get("claim") if summary_ok else None,
            "matches_computed": (
                summary_ok
                and summary.get("protocol_conformant_pairs") == len(conformant_ids)
                and summary.get("min_protocol_conformant_pairs") == protocol_min
            ),
        },
        "counts": {
            "attempts": len(rows),
            "pairs": len(pair_members),
            "failures": failures_total,
            "interventions": interventions_total,
            "measured_usage_rows": measured_rows,
            "unavailable_usage_rows": len(metas) - measured_rows,
        },
        "violations": state.violations,
        "violation_details": state.details,
    }
    return trial


def minimal_versions(protocol_version=None):
    versions = {"python": platform.python_version(), "trial_protocol_version": protocol_version}
    return versions


def emit(record):
    sys.stdout.write(
        json.dumps(record, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n"
    )


def validate_committed():
    protocol = read_json(os.path.join(ENV_DIR, PROTOCOL_NAME))
    trial = validate_dataset(ENV_DIR, RAW_DIR)
    return trial, protocol


def run_default():
    replay_script = os.path.join(SCRIPT_DIR, "replay.sh")
    if not os.path.isfile(replay_script):
        setup_fail("missing replay script: " + replay_script)
    proc = subprocess.run(
        ["bash", replay_script],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    if proc.returncode not in (0, 1):
        if proc.stderr:
            sys.stderr.write(proc.stderr)
        setup_fail("replay.sh setup error with exit code %d" % proc.returncode)
    try:
        replay = json.loads(proc.stdout)
    except json.JSONDecodeError as exc:
        setup_fail("replay.sh output is not valid JSON: %s" % exc)
    if not isinstance(replay, dict) or replay.get("script") != "replay":
        setup_fail("replay.sh output did not carry a replay record")
    trial, protocol = validate_committed()
    verdict = "pass" if replay.get("verdict") == "pass" and trial.get("status") == "passed" else "fail"
    versions = replay.get("versions")
    if not isinstance(versions, dict):
        versions = minimal_versions(protocol.get("protocol_version"))
    record = {
        "schema": 1,
        "script": "trial",
        "mode": "run",
        "verdict": verdict,
        "versions": versions,
        "replay": replay,
        "trial": trial,
    }
    emit(record)
    return 0 if verdict == "pass" else 1


def run_validate_only():
    trial, protocol = validate_committed()
    verdict = "pass" if trial.get("status") == "passed" else "fail"
    record = {
        "schema": 1,
        "script": "trial",
        "mode": "validate-only",
        "verdict": verdict,
        "versions": minimal_versions(protocol.get("protocol_version")),
        "trial": trial,
    }
    emit(record)
    return 0 if verdict == "pass" else 1


def fixture_row(pair_id, arm, order_index, started, ended):
    attempt_id = "%s-%s" % (pair_id, arm)
    return {
        "schema": 1,
        "attempt_id": attempt_id,
        "pair_id": pair_id,
        "arm": arm,
        "order_index": order_index,
        "started_at": started,
        "ended_at": ended,
        "control": {
            "model": {"status": "measured", "value": "fixture-model", "reason": None},
            "harness": {"status": "measured", "value": "omp/fixture; pack-revision:fixture", "reason": None},
            "budget": {"status": "measured", "value": "fixture-budget", "reason": None},
            "warm_cache": {"status": "measured", "value": "fixture-warm-cache", "reason": None},
            "statement_guidance": {"status": "measured", "value": "frozen-shared-statements@fixture", "reason": None},
        },
        "outcome": {
            "status": "completed",
            "checked_successes": {"status": "measured", "value": 10, "reason": None},
            "checked_successes_source": "journals/FIXTURE.md:1",
            "failures": [],
        },
        "costs": {
            "total_cost_usd": {"status": "measured", "value": 3.0, "reason": None},
            "setup_cost_usd": {"status": "measured", "value": 0.5, "reason": None},
            "marginal_cost_usd": {"status": "measured", "value": 2.5, "reason": None},
            "checked_successes": {"status": "measured", "value": 10, "reason": None},
            "marginal_cost_per_checked_success_usd": {"status": "measured", "value": 0.25, "reason": None},
            "total_cost_per_checked_success_usd": {"status": "derived", "value": 0.3, "reason": None},
        },
        "tokens": {
            "input": {"status": "measured", "value": 10, "reason": None},
            "output": {"status": "measured", "value": 20, "reason": None},
            "cache_read": {"status": "measured", "value": 30, "reason": None},
            "cache_write": {"status": "measured", "value": 0, "reason": None},
            "total": {"status": "measured", "value": 60, "reason": None},
        },
        "build": {
            "seconds": {"status": "measured", "value": 12.5, "reason": None},
            "jobs": {"status": "measured", "value": 100, "reason": None},
        },
        "edits": {
            "files": [
                "experiments/compare/Compare/CTT/Fifo/Ring.lean",
                "experiments/compare/Compare/CTT/Fifo/Replace.lean",
                "experiments/compare/Compare/CTT/Checks.lean",
            ],
            "insertions": {"status": "measured", "value": 10, "reason": None},
            "deletions": {"status": "measured", "value": 0, "reason": None},
        },
        "interventions": {"count": 0, "entries": []},
        "protocol_conformant": True,
        "protocol_deviations": [],
        "source": {
            "journal": "journals/FIXTURE.md",
            "journal_usage_line": 2,
            "journal_started_line": 1,
            "journal_ended_line": 3,
            "evidence_dir": "evidence/fixture",
            "commit": "0000000000000000000000000000000000000000",
            "commit_subject": "fixture change",
            "base_commit": "1111111111111111111111111111111111111111",
            "edit_stats_command": "git diff --numstat fixture",
        },
    }


def base_dataset():
    rows = [
        fixture_row("p1", "ctt", 1, "2026-01-01T01:00:00Z", "2026-01-01T01:10:00Z"),
        fixture_row("p1", "iris", 2, "2026-01-01T01:20:00Z", "2026-01-01T01:30:00Z"),
        fixture_row("p2", "iris", 1, "2026-01-01T02:00:00Z", "2026-01-01T02:10:00Z"),
        fixture_row("p2", "ctt", 2, "2026-01-01T02:20:00Z", "2026-01-01T02:30:00Z"),
        fixture_row("p3", "ctt", 1, "2026-01-01T03:00:00Z", "2026-01-01T03:10:00Z"),
        fixture_row("p3", "iris", 2, "2026-01-01T03:20:00Z", "2026-01-01T03:30:00Z"),
    ]
    summary = {
        "schema": 1,
        "protocol": ENV_REL + "/" + PROTOCOL_NAME,
        "rows": len(rows),
        "source_rows_directory": RAW_REL + "/attempts",
        "pairs": [
            {"pair_id": "p1", "attempt_ids": ["p1-ctt", "p1-iris"]},
            {"pair_id": "p2", "attempt_ids": ["p2-ctt", "p2-iris"]},
            {"pair_id": "p3", "attempt_ids": ["p3-ctt", "p3-iris"]},
        ],
        "protocol_conformant_pairs": 3,
        "min_protocol_conformant_pairs": 3,
        "claim": {
            "winner": None,
            "metric": None,
            "basis_pairs": [],
            "conclusion": "pilot-no-winner",
            "reason": "fixture no-winner reason",
        },
    }
    return {"rows": rows, "summary": summary}


def dataset_row(dataset, attempt_id):
    for row in dataset["rows"]:
        if row["attempt_id"] == attempt_id:
            return row
    raise KeyError(attempt_id)


def write_dataset(root, dataset, env_src, protocol_name, policy_name):
    env_dir = os.path.join(root, "results", "environment")
    raw_dir = os.path.join(root, "results", "raw")
    attempts_dir = os.path.join(raw_dir, "attempts")
    os.makedirs(env_dir, exist_ok=True)
    os.makedirs(attempts_dir, exist_ok=True)
    shutil.copyfile(os.path.join(env_src, protocol_name), os.path.join(env_dir, protocol_name))
    shutil.copyfile(os.path.join(env_src, policy_name), os.path.join(env_dir, policy_name))
    for row in dataset["rows"]:
        path = os.path.join(attempts_dir, str(row.get("attempt_id", "row")) + ".json")
        with open(path, "w", encoding="utf-8", newline="\n") as f:
            json.dump(row, f, ensure_ascii=False, sort_keys=True, indent=2)
            f.write("\n")
    with open(os.path.join(raw_dir, SUMMARY_NAME), "w", encoding="utf-8", newline="\n") as f:
        json.dump(dataset["summary"], f, ensure_ascii=False, sort_keys=True, indent=2)
        f.write("\n")
    return env_dir, raw_dir


def validate_fixture(dataset, workroot, env_src):
    root = tempfile.mkdtemp(prefix="fixture-", dir=workroot)
    env_dir, raw_dir = write_dataset(root, dataset, env_src, PROTOCOL_NAME, POLICY_NAME)
    return validate_dataset(env_dir, raw_dir)


def run_negative():
    env_src = ENV_DIR
    if not os.path.isfile(os.path.join(env_src, PROTOCOL_NAME)) or not os.path.isfile(
        os.path.join(env_src, POLICY_NAME)
    ):
        setup_fail("missing committed protocol or file policy")
    negative_specs = []

    def add_negative(name, expected, mutate):
        negative_specs.append((name, expected, mutate))

    def mutate_row(pid, fn, conformant_pairs=None):
        def apply(dataset):
            fn(dataset_row(dataset, pid))
            if conformant_pairs is not None:
                dataset["summary"]["protocol_conformant_pairs"] = conformant_pairs
            return dataset
        return apply

    def missing_field(row):
        row.pop("build", None)

    add_negative("missing_required_field_build", "missing_field", mutate_row("p3-ctt", missing_field))

    for field in ("model", "harness", "budget", "warm_cache", "statement_guidance"):
        def make_control(field_name):
            def apply(row):
                row["control"][field_name]["value"] = "mismatch-value"
            return apply
        add_negative(
            "control_mismatch_" + field,
            "control_mismatch:" + field,
            mutate_row("p3-iris", make_control(field), conformant_pairs=2),
        )

    def same_index(row):
        row["order_index"] = 1

    add_negative(
        "invalid_order_same_index",
        "invalid_order",
        mutate_row("p3-iris", same_index, conformant_pairs=2),
    )

    def same_arm(row):
        row["arm"] = "ctt"

    add_negative(
        "invalid_order_same_arm",
        "invalid_order",
        mutate_row("p3-iris", same_arm, conformant_pairs=2),
    )

    def start_order_violation(row):
        row["started_at"] = "2026-01-01T03:25:00Z"
        row["ended_at"] = "2026-01-01T03:30:00Z"

    add_negative(
        "invalid_order_start_time",
        "invalid_order",
        mutate_row("p3-ctt", start_order_violation, conformant_pairs=2),
    )

    def bad_status(row):
        row["build"]["jobs"]["status"] = "guessed"

    add_negative("invalid_status_scalar", "invalid_status", mutate_row("p3-ctt", bad_status))

    def bad_reason(row):
        row["build"]["jobs"] = {
            "status": "unavailable",
            "value": None,
            "reason": "unknown-reason",
        }

    add_negative("invalid_reason_scalar", "invalid_reason", mutate_row("p3-ctt", bad_reason))

    def non_alternating(dataset):
        iris = dataset_row(dataset, "p2-iris")
        ctt = dataset_row(dataset, "p2-ctt")
        iris["order_index"] = 2
        iris["started_at"] = "2026-01-01T02:20:00Z"
        iris["ended_at"] = "2026-01-01T02:30:00Z"
        ctt["order_index"] = 1
        ctt["started_at"] = "2026-01-01T02:00:00Z"
        ctt["ended_at"] = "2026-01-01T02:10:00Z"
        return dataset

    add_negative("order_not_alternating", "order_not_alternating", non_alternating)

    def bad_failure(row):
        row["outcome"]["failures"].append(
            {
                "stage": "implementation",
                "kind": "reversal",
                "summary": "failure without a source anchor",
                "source": "",
                "recovered": True,
            }
        )

    add_negative("invalid_failure_entry", "invalid_failure_entry", mutate_row("p3-ctt", bad_failure))

    def bad_marginal(row):
        row["costs"]["marginal_cost_usd"]["value"] = 2.6
        row["costs"]["marginal_cost_per_checked_success_usd"]["value"] = 0.26

    add_negative("cost_arithmetic_mismatch", "cost_arithmetic_mismatch", mutate_row("p3-ctt", bad_marginal))

    def bad_marginal_unit(row):
        row["costs"]["marginal_cost_per_checked_success_usd"]["value"] = 0.99

    add_negative("marginal_unit_cost_mismatch", "marginal_unit_cost_mismatch", mutate_row("p3-ctt", bad_marginal_unit))

    def zero_successes(row):
        row["outcome"]["checked_successes"]["value"] = 0
        row["costs"]["checked_successes"]["value"] = 0
        row["costs"]["total_cost_per_checked_success_usd"] = {
            "status": "unavailable",
            "value": None,
            "reason": "no_checked_successes",
        }

    add_negative(
        "unit_cost_without_checked_success",
        "unit_cost_without_checked_success",
        mutate_row("p3-ctt", zero_successes),
    )

    def denied_path(row):
        row["edits"]["files"].append("docs/planning/views/fixture.md")

    add_negative(
        "disallowed_file",
        "disallowed_file",
        mutate_row("p3-iris", denied_path, conformant_pairs=2),
    )

    def frozen_baseline_path(row):
        row["edits"]["files"].append("experiments/compare/Compare/CTT/Fifo/Shift.lean")

    add_negative(
        "disallowed_file_frozen_baseline",
        "disallowed_file",
        mutate_row("p3-iris", frozen_baseline_path, conformant_pairs=2),
    )

    def unmatched_path(row):
        row["edits"]["files"].append("experiments/compare/Compare/Unknown/Unlisted.lean")

    add_negative(
        "disallowed_file_unmatched",
        "disallowed_file:experiments/compare/Compare/Unknown/Unlisted.lean",
        mutate_row("p3-iris", unmatched_path, conformant_pairs=2),
    )

    def below_threshold():
        dataset = base_dataset()
        dataset["rows"] = [r for r in dataset["rows"] if r["pair_id"] != "p3"]
        dataset["summary"]["pairs"] = [p for p in dataset["summary"]["pairs"] if p["pair_id"] != "p3"]
        dataset["summary"]["rows"] = len(dataset["rows"])
        dataset["summary"]["protocol_conformant_pairs"] = 2
        dataset["summary"]["claim"] = {
            "winner": "ctt",
            "metric": "total_cost_per_checked_success_usd",
            "basis_pairs": ["p1", "p2"],
            "conclusion": "ctt-winner",
            "reason": "fixture winner with two conformant pairs",
        }
        return dataset

    add_negative("winner_below_pair_threshold", "winner_below_pair_threshold", lambda dataset: below_threshold())

    def basis_mismatch():
        dataset = base_dataset()
        dataset["summary"]["claim"] = {
            "winner": "ctt",
            "metric": "total_cost_per_checked_success_usd",
            "basis_pairs": ["p1"],
            "conclusion": "ctt-winner",
            "reason": "fixture winner with incomplete basis",
        }
        return dataset

    add_negative("claim_basis_mismatch", "claim_basis_mismatch", lambda dataset: basis_mismatch())

    def winner_fixture():
        dataset = base_dataset()
        dataset["summary"]["claim"] = {
            "winner": "ctt",
            "metric": "total_cost_per_checked_success_usd",
            "basis_pairs": ["p1", "p2", "p3"],
            "conclusion": "ctt-winner",
            "reason": "fixture winner at three conformant alternating pairs",
        }
        return dataset

    positive_specs = [
        ("valid_three_pair_alternating", lambda: base_dataset()),
        ("valid_winner_at_three_pairs", winner_fixture),
    ]

    negative_results = []
    positive_results = []
    with tempfile.TemporaryDirectory(prefix="sealean-trial-") as workroot:
        for name, expected, mutate in negative_specs:
            dataset = mutate(base_dataset())
            trial = validate_fixture(dataset, workroot, env_src)
            observed = trial["violations"]
            matched = any(
                code == expected or code.startswith(expected + ":")
                for code in observed
            )
            negative_results.append(
                {
                    "name": name,
                    "expected": expected,
                    "observed": observed,
                    "status": "passed" if matched else "failed",
                }
            )
        for name, build in positive_specs:
            dataset = build()
            trial = validate_fixture(dataset, workroot, env_src)
            claim = (trial.get("summary") or {}).get("claim") or {}
            ok = trial.get("status") == "passed" and not trial.get("violations") and trial.get("protocol_conformant_pairs") == 3
            if name == "valid_winner_at_three_pairs":
                basis = claim.get("basis_pairs") if isinstance(claim.get("basis_pairs"), list) else []
                ok = (
                    ok
                    and claim.get("winner") == "ctt"
                    and claim.get("metric") == "total_cost_per_checked_success_usd"
                    and claim.get("conclusion") == "ctt-winner"
                    and sorted(basis) == sorted(trial.get("protocol_conformant_pair_ids", []))
                )
            positive_results.append(
                {
                    "name": name,
                    "expected": "accepted",
                    "observed": {
                        "status": trial.get("status"),
                        "violations": trial.get("violations"),
                        "protocol_conformant_pairs": trial.get("protocol_conformant_pairs"),
                        "protocol_conformant_pair_ids": trial.get("protocol_conformant_pair_ids"),
                        "claim": claim,
                    },
                    "status": "passed" if ok else "failed",
                }
            )
    committed_trial, protocol = validate_committed()
    controls_ok = all(e["status"] == "passed" for e in negative_results + positive_results)
    controls_status = "passed" if controls_ok else "failed"
    verdict = "pass" if controls_ok and committed_trial.get("status") == "passed" else "fail"
    record = {
        "schema": 1,
        "script": "trial",
        "mode": "negative",
        "verdict": verdict,
        "versions": minimal_versions(protocol.get("protocol_version")),
        "trial": committed_trial,
        "controls": {
            "status": controls_status,
            "negative": negative_results,
            "positive": positive_results,
        },
    }
    emit(record)
    return 0 if verdict == "pass" else 1


def audit_change_set(directory):
    if not os.path.isdir(directory):
        setup_fail("audit directory does not exist or is not a directory: " + directory)
    paths = set()
    git_ok = False
    try:
        proc = subprocess.run(
            ["git", "-C", directory, "rev-parse", "--is-inside-work-tree"],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        git_ok = proc.returncode == 0 and proc.stdout.strip() == "true"
    except OSError:
        git_ok = False
    if git_ok:
        status_proc = subprocess.run(
            ["git", "-C", directory, "status", "--porcelain", "--untracked-files=all"],
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
        if status_proc.returncode == 0:
            for line in status_proc.stdout.splitlines():
                if len(line) < 4:
                    continue
                entry = line[3:].strip()
                if " -> " in entry:
                    entry = entry.split(" -> ", 1)[1]
                entry = entry.strip('"')
                if entry:
                    paths.add(entry)
        for extra in (["diff", "--name-only", "HEAD"], ["diff", "--cached", "--name-only", "HEAD"]):
            proc = subprocess.run(
                ["git", "-C", directory] + extra,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
            )
            if proc.returncode == 0:
                for line in proc.stdout.splitlines():
                    line = line.strip()
                    if line:
                        paths.add(line)
    else:
        manifest = os.path.join(directory, "manifest.txt")
        if os.path.isfile(manifest):
            with open(manifest, "r", encoding="utf-8") as f:
                for line in f:
                    line = line.strip()
                    if line and not line.startswith("#"):
                        paths.add(line)
        else:
            for base, dirs, files in os.walk(directory):
                dirs[:] = [d for d in dirs if d != ".git"]
                for name in files:
                    full = os.path.join(base, name)
                    rel = os.path.relpath(full, directory).replace(os.sep, "/")
                    if rel == "manifest.txt":
                        continue
                    paths.add(rel)
    change_set = sorted(paths)
    protocol = read_json(os.path.join(ENV_DIR, PROTOCOL_NAME))
    rules = load_policy(ENV_DIR, protocol)
    allowed_classes = set(protocol.get("allowed_file_classes", []))
    allowed = []
    disallowed = []
    violations = []
    details = []
    for path in change_set:
        cls, decision = policy_match(path, rules)
        if decision == "allow" and cls in allowed_classes:
            allowed.append(path)
        else:
            disallowed.append(path)
            code = "disallowed_file:" + path
            violations.append(code)
            details.append("%s matched class %s decision %s" % (path, cls, decision))
    verdict = "pass" if not disallowed else "fail"
    record = {
        "schema": 1,
        "script": "trial",
        "mode": "audit-attempt",
        "verdict": verdict,
        "versions": minimal_versions(protocol.get("protocol_version")),
        "item": ITEM,
        "directory": directory,
        "change_set": change_set,
        "allowed": allowed,
        "disallowed": disallowed,
        "violations": violations,
        "violation_details": details,
        "policy": ENV_REL + "/" + POLICY_NAME,
    }
    emit(record)
    return 0 if verdict == "pass" else 1


def main():
    try:
        if MODE == "run":
            return run_default()
        if MODE == "validate-only":
            return run_validate_only()
        if MODE == "negative":
            return run_negative()
        if MODE == "audit-attempt":
            return audit_change_set(os.path.abspath(AUDIT_DIR))
        setup_fail("unknown mode: " + MODE)
    except SetupError as exc:
        sys.stderr.write("%s: %s\n" % (PROG, exc))
        return 2
    except Exception as exc:
        sys.stderr.write("%s: internal error: %s\n" % (PROG, exc))
        traceback.print_exc(file=sys.stderr)
        return 2


sys.exit(main())
PY
