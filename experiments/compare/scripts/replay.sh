#!/usr/bin/env bash
#
# Replay harness for the frozen comparison package.
#
# Runs the version probe, checks the freeze manifest and the recorded Shift
# baseline, re-elaborates the shared C source bindings, audits imports and
# theorem types, runs the positive and negative controls and the axiom audit,
# and prints one JSON verdict.
#
# Modes: --run (default), --negative, --record-baseline DIR, --help.
# Exit status: 0 when the verdict is pass, 1 when any check fails, 2 on usage
# or setup error.

set -euo pipefail
export LC_ALL=C

PROG=replay.sh
SCRIPT_DIR=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P) || exit 2
PKG_ROOT=$(cd -- "$SCRIPT_DIR/.." && pwd -P) || exit 2
REPO_ROOT=$(cd -- "$PKG_ROOT/../.." && pwd -P) || exit 2

usage() {
  cat <<'EOF'
usage: bash experiments/compare/scripts/replay.sh [--run | --negative | --record-baseline DIR | --help]

  --run                 run the full replay verdict (default)
  --negative            run the full replay verdict in negative-control mode
  --record-baseline DIR write the freeze manifest and expected theorem types
                        observed from the current tree into DIR
  --help                print this message

The script prints one JSON object on stdout in normal modes, writes temporary
files only under a temporary directory, and exits 0 for a passing verdict,
1 for a failed check, and 2 for usage or setup errors.
EOF
}

mode=run
baseline_dir=""
if [[ $# -eq 0 ]]; then
  :
elif [[ $# -eq 1 ]]; then
  case "$1" in
    --run) ;;
    --negative) mode=negative ;;
    --help) usage; exit 0 ;;
    *) usage >&2; exit 2 ;;
  esac
elif [[ $# -eq 2 && "$1" == "--record-baseline" ]]; then
  [[ -n "$2" ]] || { usage >&2; exit 2; }
  mode=record-baseline
  baseline_dir="$2"
else
  usage >&2
  exit 2
fi

command -v python3 >/dev/null 2>&1 || {
  printf '%s: missing required command: python3\n' "$PROG" >&2
  exit 2
}

python3 - "$PROG" "$mode" "$PKG_ROOT" "$REPO_ROOT" "$baseline_dir" <<'PY'
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import traceback

PROG, MODE, PKG_ROOT, REPO_ROOT, BASELINE_DIR = sys.argv[1:6]
PKG_ROOT = os.path.realpath(PKG_ROOT)
REPO_ROOT = os.path.realpath(REPO_ROOT)
LAKE = os.environ.get("LAKE", "lake")
SCRIPT_DIR = os.path.join(PKG_ROOT, "scripts")
ENV_DIR = os.path.join(PKG_ROOT, "results", "environment")
ENV_DIR_REL = "experiments/compare/results/environment"

FREEZE_MANIFEST_PATH = os.path.join(ENV_DIR, "freeze-manifest.tsv")
SHIFT_BASELINE_PATH = os.path.join(ENV_DIR, "shift-baseline.json")
THEOREM_TYPES_PATH = os.path.join(ENV_DIR, "theorem-types.tsv")

EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.35.0"
EXPECTED_PACKAGE_PINS = {
    "iris": "9a4ae0df7ea421267d6cbed9496a3845dd14e1e1",
    "Qq": "dce0ad79c486cb1fb504af04f953c3466b0c6db8",
    "batteries": "66e469188fe07963e5cf666c7d4433f45b8131c5",
}
EXPECTED_IMPORT_ROOTS = sorted(
    [
        "Iris.ProgramLogic.Language",
        "Iris.ProgramLogic.WeakestPre",
        "Iris.ProgramLogic.TotalWeakestPre",
        "Iris.ProgramLogic.Adequacy",
        "Iris.ProgramLogic.TotalAdequacy",
        "Iris.ProgramLogic.Atomic",
    ]
)

G3_IRIS_ENTRY_PATHS = [
    "experiments/compare/Compare/Shared/Statements.lean",
    "experiments/compare/Compare/Shared/LowLevel.lean",
    "experiments/compare/Compare/Shared/Workloads.lean",
    "experiments/compare/Compare/Shared/SourceBinding.lean",
    "experiments/compare/Compare/Shared.lean",
    "experiments/compare/c/w2/shift_impl.c",
    "experiments/compare/c/w2/ring_impl.c",
    "experiments/compare/c/w2/client.c",
    "experiments/compare/c/w2/w2_shift.c",
    "experiments/compare/c/w2/w2_ring.c",
    "experiments/compare/c/README.md",
    "experiments/compare/Compare/CTT/PER.lean",
    "experiments/compare/Compare/CTT/Proc.lean",
    "experiments/compare/Compare/CTT/Rules.lean",
    "experiments/compare/Compare/CTT/Loop.lean",
    "experiments/compare/Compare/CTT/Examples/W0.lean",
    "experiments/compare/Compare/CTT/Examples/W1.lean",
    "experiments/compare/Compare/CTT/Fifo/Abstract.lean",
    "experiments/compare/Compare/CTT/Fifo/Shift.lean",
    "experiments/compare/Compare/CTT/Fifo/Client.lean",
    "experiments/compare/Compare/Iris/Language.lean",
    "experiments/compare/Compare/Iris/Adequacy.lean",
    "experiments/compare/Compare/Iris/StateInterp.lean",
    "experiments/compare/Compare/Iris/TWP.lean",
    "experiments/compare/Compare/Iris/Loop.lean",
    "experiments/compare/Compare/Iris/Examples/W0.lean",
    "experiments/compare/Compare/Iris/Examples/W1.lean",
    "experiments/compare/Compare/Iris/SpecMachine.lean",
    "experiments/compare/Compare/Iris/Rel.lean",
    "experiments/compare/Compare/Iris/Fifo/Abstract.lean",
    "experiments/compare/Compare/Iris/Fifo/Shift.lean",
    "experiments/compare/lakefile.toml",
    "experiments/compare/lake-manifest.json",
    "experiments/compare/lean-toolchain",
    "lean-toolchain",
    "lakefile.toml",
    "lake-manifest.json",
    "experiments/compare/scripts/differential.sh",
    "experiments/compare/scripts/import_audit.sh",
    "experiments/compare/scripts/probe.sh",
]
G3_CTT_PATHS = G3_IRIS_ENTRY_PATHS[:19] + G3_IRIS_ENTRY_PATHS[31:40]
CTT_SELF_PATH = "experiments/compare/Compare/CTT/Fifo/Client.lean"
IRIS_SELF_PATH = "experiments/compare/Compare/Iris/Fifo/Client.lean"
X1_PATHS = [
    "experiments/compare/Compare/Results/Correspondence.lean",
    "experiments/compare/Compare/Results/Counterexamples.lean",
    "experiments/compare/Compare/Checks.lean",
]
OPTIONAL_PATH = "experiments/compare/Compare/CTT/IrisBridge.lean"
FREEZE_MANIFEST_ROWS = (
    [("required", p) for p in G3_IRIS_ENTRY_PATHS + [IRIS_SELF_PATH] + X1_PATHS]
    + [("optional", OPTIONAL_PATH)]
)

FIXTURE_PATHS = [
    "experiments/compare/c/w0/w0.c",
    "experiments/compare/c/w1/w1.c",
    "experiments/compare/c/w2/shift_impl.c",
    "experiments/compare/c/w2/ring_impl.c",
    "experiments/compare/c/w2/client.c",
    "experiments/compare/c/w2/w2_shift.c",
    "experiments/compare/c/w2/w2_ring.c",
]

BUILD_MODULES = [
    "Compare.Shared.SourceBinding",
    "Compare.Shared.Workloads",
    "Compare.Shared.Coverage",
    "Compare.Shared.Differential",
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

_SHARED_NAMES = [
    "Compare.ContractFrame",
    "Compare.Verified",
    "Compare.Run",
    "Compare.RelatedInputs",
    "Compare.RelatedOutputs",
    "Compare.RelatedRuns",
    "Compare.Verified.satisfies",
    "Compare.Verified.toSingleThreadTheorem",
    "Compare.verified_iff_conjunction",
    "Compare.Run.iff_allMaximal",
    "Compare.SingleThreadTheorem.iff_run",
    "Compare.twoStmtRun_any",
    "Compare.twoStmtRun",
    "Compare.twoStmtVerified",
    "Compare.relatedInputs_empty",
    "Compare.relatedOutputs_empty",
    "Compare.relatedRuns_twoStmt",
]
_RESULTS_NAMES = [
    "Compare.Results.UnaryPublic",
    "Compare.Results.CommonObservation",
    "Compare.Results.verified_unary",
    "Compare.Results.ctt_membership_unary",
    "Compare.Results.ctt_member_unary_at",
    "Compare.Results.iris_total_verification_unary",
    "Compare.Results.common_observation_ctt_pair",
    "Compare.Results.ctt_binary_common_observation",
    "Compare.Results.iris_binary_common_observation",
    "Compare.Results.iris_unary_lifting_common",
    "Compare.Results.unary_equality_sufficient",
    "Compare.Results.iris_refines_both_common_observation",
    "Compare.Results.ctt_frame_dependent_sequence",
    "Compare.Results.ctt_frame_iteration",
    "Compare.Results.iris_frame_dependent_sequence",
    "Compare.Results.iris_frame_third_resource",
    "Compare.Results.iris_frame_iteration",
    "Compare.Results.iris_loop_access",
    "Compare.Results.common_observation_twoStmt",
    "Compare.Results.constTwoFunc",
    "Compare.Results.constTwoProg",
    "Compare.Results.overlapPlacement",
    "Compare.Results.readWordExpr",
    "Compare.Results.wordStoreMem",
    "Compare.Results.wordStoreState",
    "Compare.Results.wordStoreNextState",
    "Compare.Results.spinTotalContract",
    "Compare.Results.constTwo_halts",
    "Compare.Results.constTwo_run_any",
    "Compare.Results.twoStmt_unary",
    "Compare.Results.constTwo_unary",
    "Compare.Results.unary_converse_refuted",
    "Compare.Results.overlap_rejected",
    "Compare.Results.hidden_read_rejected",
    "Compare.Results.stepAccess_writes_covers_change",
    "Compare.Results.wordStore_step",
    "Compare.Results.restoration_write_rejected",
    "Compare.Results.forged_token_rejected",
    "Compare.Results.spin_total_correctness_refuted",
]
_CHECKS_NAMES = [
    "Compare.Checks.twoStmtFrozenContract",
    "Compare.Checks.frozenDecodeUndef",
    "Compare.Checks.w1FrozenConclusion",
    "Compare.Checks.check_ctt_twoStmt_verified",
    "Compare.Checks.check_iris_twoStmt_verified",
    "Compare.Checks.check_ctt_w0_verified",
    "Compare.Checks.check_iris_w0_verified",
    "Compare.Checks.check_ctt_w1_one_verified",
    "Compare.Checks.check_iris_w1_one_verified",
    "Compare.Checks.check_ctt_w1_two_verified",
    "Compare.Checks.check_iris_w1_two_verified",
    "Compare.Checks.check_ctt_w1_replacement",
    "Compare.Checks.check_iris_w1_replacement",
    "Compare.Checks.check_ctt_ring_wrong_tail_mutation",
    "Compare.Checks.check_iris_ring_wrong_tail_mutation",
    "Compare.Checks.check_ctt_ring_full_push_control",
    "Compare.Checks.check_iris_ring_full_push_control",
    "Compare.Checks.check_ctt_ring_empty_pop_control",
    "Compare.Checks.check_iris_ring_empty_pop_control",
    "Compare.Checks.check_ctt_bind_dependent",
    "Compare.Checks.check_ctt_countdown_loop",
    "Compare.Checks.check_ctt_frame_dependent_sequence",
    "Compare.Checks.check_ctt_frame_iteration",
    "Compare.Checks.check_iris_frame_dependent_sequence",
    "Compare.Checks.check_iris_frame_third_resource",
    "Compare.Checks.check_iris_frame_iteration",
    "Compare.Checks.check_iris_loop_access",
    "Compare.Checks.check_verified_unary",
    "Compare.Checks.check_ctt_membership_unary",
    "Compare.Checks.check_ctt_member_unary_at",
    "Compare.Checks.check_iris_total_verification_unary",
    "Compare.Checks.check_ctt_binary_common_observation",
    "Compare.Checks.check_iris_binary_common_observation",
    "Compare.Checks.check_unary_equality_sufficient",
    "Compare.Checks.check_iris_unary_lifting_common",
    "Compare.Checks.check_iris_refines_both_common_observation",
    "Compare.Checks.check_common_observation_twoStmt",
    "Compare.Checks.check_semantic_unary_converse",
    "Compare.Checks.check_semantic_overlap_rejected",
    "Compare.Checks.check_semantic_hidden_read_rejected",
    "Compare.Checks.check_semantic_restoration_write_rejected",
    "Compare.Checks.check_semantic_forged_token_rejected",
    "Compare.Checks.check_semantic_spin_total_correctness_refuted",
    "Compare.Checks.check_syntactic_rejection",
    "Compare.Checks.check_divergence_separation",
]
_ARM_SUFFIXES = [
    "w2_fifo_replacement_all",
    "w2_shift_shift_replacement",
    "w2_shift_ring_replacement",
    "w2_ring_shift_replacement",
    "w2_ring_ring_replacement",
    "w2_public_replace_refl",
    "w2_public_replace_symm",
    "w2_public_replace_trans",
    "ring_wrong_tail_mutation_rejected",
    "ring_full_push_control",
    "ring_empty_pop_control",
    "w0_verified",
    "w1_one_verified",
    "w1_two_verified",
    "w2_shift_shift_linked",
    "check_w2_fifo_replacement_all",
    "check_replacement_third_resource",
]
THEOREM_NAMES = sorted(
    set(
        _SHARED_NAMES
        + _RESULTS_NAMES
        + _CHECKS_NAMES
        + [
            f"Compare.{arm}.{suffix}"
            for arm in ("CTT", "Iris")
            for suffix in _ARM_SUFFIXES
        ]
    )
)
REQUIRED_THEOREM_NAMES = list(THEOREM_NAMES)
FROZEN_ASCRIPTION_PAIRS = [
    (
        "Compare.Checks.check_ctt_twoStmt_verified",
        "Compare.Checks.check_iris_twoStmt_verified",
    ),
    (
        "Compare.Checks.check_ctt_w0_verified",
        "Compare.Checks.check_iris_w0_verified",
    ),
    (
        "Compare.Checks.check_ctt_w1_one_verified",
        "Compare.Checks.check_iris_w1_one_verified",
    ),
    (
        "Compare.Checks.check_ctt_w1_two_verified",
        "Compare.Checks.check_iris_w1_two_verified",
    ),
    (
        "Compare.Checks.check_ctt_w1_replacement",
        "Compare.Checks.check_iris_w1_replacement",
    ),
]
ARM_CONTROL_PAIRS = [
    (
        "Compare.Checks.check_ctt_ring_wrong_tail_mutation",
        "Compare.Checks.check_iris_ring_wrong_tail_mutation",
    ),
    (
        "Compare.Checks.check_ctt_ring_full_push_control",
        "Compare.Checks.check_iris_ring_full_push_control",
    ),
    (
        "Compare.Checks.check_ctt_ring_empty_pop_control",
        "Compare.Checks.check_iris_ring_empty_pop_control",
    ),
]


def setup_fail(message):
    sys.stderr.write(f"{PROG}: {message}\n")
    sys.exit(2)


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def read_bytes(path):
    with open(path, "rb") as f:
        return f.read()


def run_cmd(argv, cwd=PKG_ROOT):
    try:
        proc = subprocess.run(
            argv, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE
        )
    except FileNotFoundError as exc:
        return 127, "", str(exc)
    out = proc.stdout.decode("utf-8", "replace")
    err = proc.stderr.decode("utf-8", "replace")
    return proc.returncode, out, err


def combine_output(out, err):
    if out and err:
        return out + "\n" + err
    return out or err


def strip_lean_comments_strings(text):
    out = []
    i = 0
    n = len(text)
    state = "code"
    depth = 0
    while i < n:
        c = text[i]
        if state == "code":
            if text.startswith("--", i):
                state = "line_comment"
                i += 2
                out.append("  ")
                continue
            if text.startswith("/-", i):
                state = "block_comment"
                depth = 1
                i += 2
                out.append("  ")
                continue
            if c == '"':
                state = "string"
                i += 1
                out.append(" ")
                continue
            out.append(c)
            i += 1
        elif state == "line_comment":
            if c == "\n":
                state = "code"
                out.append("\n")
            else:
                out.append(" ")
            i += 1
        elif state == "block_comment":
            if text.startswith("/-", i):
                depth += 1
                i += 2
                out.append("  ")
                continue
            if text.startswith("-/", i):
                depth -= 1
                i += 2
                out.append("  ")
                if depth == 0:
                    state = "code"
                continue
            out.append("\n" if c == "\n" else " ")
            i += 1
        else:
            if c == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
                continue
            if c == '"':
                state = "code"
                out.append(" ")
                i += 1
                continue
            out.append("\n" if c == "\n" else " ")
            i += 1
    return "".join(out)


def normalize_block(block):
    joined = " ".join(line.strip() for line in block)
    return re.sub(r"\s+", " ", joined).strip()


def parse_diagnostic_blocks(output):
    loc_prefix = re.compile(r"^.*?:\d+:\d+: (?:info|warning|error): (.*)$")
    build_prefix = re.compile(r"^(?:info|warning|error): .*?:\d+:\d+: (.*)$")
    severity_prefix = re.compile(r"^(?:info|warning|error): (.*)$")
    blocks = []
    current = None
    for raw in output.splitlines():
        if raw == "":
            if current is not None:
                blocks.append(current)
                current = None
            continue
        m = loc_prefix.match(raw) or build_prefix.match(raw)
        if m is not None:
            if current is not None:
                blocks.append(current)
            current = [m.group(1)]
            continue
        m = severity_prefix.match(raw)
        if m is not None:
            if current is not None:
                blocks.append(current)
            current = [m.group(1)]
            continue
        if raw[0] in " \t":
            if current is None:
                current = [raw]
            else:
                current.append(raw)
            continue
        if current is not None:
            blocks.append(current)
        current = [raw]
    if current is not None:
        blocks.append(current)
    return [normalize_block(block) for block in blocks]


def parse_axiom_reports(blocks):
    report_re = re.compile(
        r"^'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)$"
    )
    reports = []
    for block in blocks:
        m = report_re.match(block)
        if not m:
            continue
        name = m.group(1)
        inner = m.group(2)
        if inner is None:
            axioms = []
        else:
            axioms = [part.strip() for part in inner.split(",") if part.strip()]
        reports.append({"name": name, "axioms": axioms})
    return reports


def extract_type_checks(blocks, names):
    observed = {}
    type_re = re.compile(r"^@?([A-Za-z0-9_.']+) : (.*)$")
    for block in blocks:
        m = type_re.match(block)
        if not m:
            continue
        name = m.group(1)
        if name in names and name not in observed:
            observed[name] = m.group(2)
    return observed


def load_freeze_manifest(path):
    rows = []
    with open(path, encoding="utf-8") as f:
        for lineno, raw in enumerate(f, 1):
            line = raw.rstrip("\n")
            if line == "":
                setup_fail(f"malformed freeze manifest {ENV_DIR_REL}/freeze-manifest.tsv:{lineno}: empty line")
            parts = line.split("\t")
            if len(parts) != 3:
                setup_fail(
                    f"malformed freeze manifest {ENV_DIR_REL}/freeze-manifest.tsv:{lineno}: expected 3 tab-separated fields"
                )
            requirement, rel_path, expected = parts
            if requirement not in ("required", "optional"):
                setup_fail(
                    f"malformed freeze manifest {ENV_DIR_REL}/freeze-manifest.tsv:{lineno}: requirement {requirement!r}"
                )
            if rel_path.startswith("/") or ".." in rel_path.split("/"):
                setup_fail(
                    f"malformed freeze manifest {ENV_DIR_REL}/freeze-manifest.tsv:{lineno}: path {rel_path!r} is not repository-relative"
                )
            rows.append(
                {
                    "requirement": requirement,
                    "path": rel_path,
                    "expected_sha256": expected,
                }
            )
    return rows


def evaluate_freeze_rows(root, rows):
    counts = {"required": 0, "optional": 0, "passed": 0, "failed": 0, "skipped": 0}
    entries = []
    for row in rows:
        requirement = row["requirement"]
        rel_path = row["path"]
        expected = row["expected_sha256"]
        counts[requirement] += 1
        full = os.path.join(root, rel_path)
        actual = None
        if requirement == "required":
            if not os.path.isfile(full):
                status, reason = "failed", "missing_required"
            else:
                actual = sha256_file(full)
                if expected != "-" and actual == expected:
                    status, reason = "passed", "digest_matches"
                else:
                    status, reason = "failed", "digest_mismatch"
        else:
            if not os.path.isfile(full):
                status, reason = "skipped", "absent_optional"
            else:
                actual = sha256_file(full)
                if expected == "-":
                    status, reason = "failed", "unexpected_optional_present"
                elif actual == expected:
                    status, reason = "passed", "digest_matches_optional"
                else:
                    status, reason = "failed", "digest_mismatch"
        counts[status] += 1
        entries.append(
            {
                "requirement": requirement,
                "path": rel_path,
                "expected_sha256": expected,
                "actual_sha256": actual,
                "status": status,
                "reason": reason,
            }
        )
    return entries, counts


def compute_g3_manifest(manifest_map, paths, self_path, baseline_entry):
    missing = [p for p in paths + [self_path] if p not in manifest_map]
    result = {
        "entry_row_count": len(paths),
        "combined_row_count": len(paths) + 1,
        "self_path": self_path,
        "missing_paths": missing,
        "manifest_digest": None,
        "combined_hash": None,
        "self_sha256": None,
        "expected_self_sha256": manifest_map.get(self_path),
        "recorded": {},
        "match": {},
        "status": "failed",
    }
    recorded = {}
    if isinstance(baseline_entry, dict):
        recorded = {
            "self_path": baseline_entry.get("self_path"),
            "self_sha256": baseline_entry.get("self_sha256"),
            "manifest_digest": baseline_entry.get("manifest_digest"),
            "combined_hash": baseline_entry.get("combined_hash"),
        }
    result["recorded"] = recorded
    if missing:
        return result
    entry_rows = [(p, manifest_map[p]) for p in paths]
    self_row = (self_path, manifest_map[self_path])
    manifest_digest = sha256_bytes(
        "".join(f"{p} {s}\n" for p, s in entry_rows).encode("utf-8")
    )
    combined_hash = sha256_bytes(
        "".join(f"{p} {s}\n" for p, s in entry_rows + [self_row]).encode("utf-8")
    )
    full_self = os.path.join(REPO_ROOT, self_path)
    self_actual = sha256_file(full_self) if os.path.isfile(full_self) else None
    match = {
        "manifest_digest": manifest_digest == recorded.get("manifest_digest"),
        "combined_hash": combined_hash == recorded.get("combined_hash"),
        "self_sha256": self_actual is not None
        and self_actual == recorded.get("self_sha256")
        and self_actual == manifest_map.get(self_path),
        "self_path": recorded.get("self_path") == self_path,
    }
    result.update(
        {
            "manifest_digest": manifest_digest,
            "combined_hash": combined_hash,
            "self_sha256": self_actual,
            "match": match,
            "status": "passed" if all(match.values()) else "failed",
        }
    )
    return result


def check_commit_order(baseline):
    details = {"relations": [], "missing_commits": []}
    if not os.path.exists(os.path.join(REPO_ROOT, ".git")):
        return {
            "order_check": "skipped",
            "order_check_reason": "git metadata absent",
            "order_check_details": details,
        }
    git = shutil.which("git")
    if git is None:
        return {
            "order_check": "skipped",
            "order_check_reason": "git command unavailable",
            "order_check_details": details,
        }
    commit_order = baseline.get("commit_order", {}) if isinstance(baseline, dict) else {}
    commits = commit_order.get("commits", {}) if isinstance(commit_order, dict) else {}
    relations = commit_order.get("relations", []) if isinstance(commit_order, dict) else []
    if not isinstance(relations, list) or not relations:
        return {
            "order_check": "skipped",
            "order_check_reason": "no commit order relations recorded",
            "order_check_details": details,
        }
    missing = []
    for name in sorted(commits):
        info = commits[name]
        commit = info.get("commit") if isinstance(info, dict) else None
        if not commit:
            missing.append(name)
            continue
        rc, _, _ = run_cmd([git, "-C", REPO_ROOT, "cat-file", "-e", commit + "^{commit}"])
        if rc != 0:
            missing.append(name)
    details["missing_commits"] = missing
    if missing:
        return {
            "order_check": "skipped",
            "order_check_reason": "recorded commits not present in checkout",
            "order_check_details": details,
        }
    all_ok = True
    for relation in relations:
        before = relation.get("before_commit") if isinstance(relation, dict) else None
        after = relation.get("after_commit") if isinstance(relation, dict) else None
        if not before or not after:
            return {
                "order_check": "skipped",
                "order_check_reason": "incomplete commit order relation",
                "order_check_details": details,
            }
        rc, _, _ = run_cmd(
            [git, "-C", REPO_ROOT, "merge-base", "--is-ancestor", before, after]
        )
        if rc not in (0, 1):
            return {
                "order_check": "skipped",
                "order_check_reason": "git ancestry query failed",
                "order_check_details": details,
            }
        ancestor = rc == 0
        if not ancestor:
            all_ok = False
        details["relations"].append(
            {
                "id": relation.get("id"),
                "before": relation.get("before"),
                "after": relation.get("after"),
                "before_commit": before,
                "after_commit": after,
                "is_ancestor": ancestor,
            }
        )
    return {
        "order_check": "passed" if all_ok else "failed",
        "order_check_reason": None if all_ok else "commit order relation not satisfied",
        "order_check_details": details,
    }


def check_versions():
    probe = os.path.join(SCRIPT_DIR, "probe.sh")
    rc, out, err = run_cmd(["bash", probe])
    if rc != 0:
        msg = (err.strip() or out.strip())
        if "Compare.Shared.PackageProbe" in msg or "missing materialized checkout" in msg:
            setup_fail(
                "missing materialized packages; run once: cd experiments/compare && lake build Compare.Shared.PackageProbe"
                + (f" ({msg})" if msg else "")
            )
        return {
            "status": "failed",
            "probe_exit_code": rc,
            "error": msg[-4000:],
            "toolchain_declared": None,
            "root_toolchain_declared": None,
            "lean_version_line": None,
            "lake_version_line": None,
            "package_pins": {},
            "root_manifest_packages": None,
            "root_lakefile_requires": None,
        }
    try:
        probe_record = json.loads(out)
    except Exception as exc:
        return {
            "status": "failed",
            "probe_exit_code": rc,
            "error": f"probe output is not valid JSON: {exc}",
            "toolchain_declared": None,
            "root_toolchain_declared": None,
            "lean_version_line": None,
            "lake_version_line": None,
            "package_pins": {},
            "root_manifest_packages": None,
            "root_lakefile_requires": None,
        }
    pins = probe_record.get("pins", {})
    package_pins = {}
    pin_details = {}
    for name in ("iris", "Qq", "batteries"):
        entry = pins.get(name, {}) if isinstance(pins, dict) else {}
        pin_details[name] = entry
        package_pins[name] = entry.get("checkout_rev")
    failures = []
    toolchain_declared = probe_record.get("toolchain_declared")
    root_toolchain_declared = probe_record.get("root_toolchain_declared")
    lean_version_line = probe_record.get("lean_version")
    lake_version_line = probe_record.get("lake_version")
    root_manifest_packages = probe_record.get("root_manifest_packages")
    root_lakefile_requires = probe_record.get("root_lakefile_requires")
    if toolchain_declared != EXPECTED_TOOLCHAIN:
        failures.append(f"package toolchain is {toolchain_declared!r}")
    if root_toolchain_declared != EXPECTED_TOOLCHAIN:
        failures.append(f"root toolchain is {root_toolchain_declared!r}")
    if not isinstance(lean_version_line, str) or not re.match(
        r"^Lean \(version 4\.35\.0,", lean_version_line
    ):
        failures.append(f"Lean version line is {lean_version_line!r}")
    if not isinstance(lake_version_line, str) or lake_version_line.strip() == "":
        failures.append("Lake version line is empty")
    if package_pins != EXPECTED_PACKAGE_PINS:
        failures.append(f"package pins are {package_pins!r}")
    for name, expected_rev in EXPECTED_PACKAGE_PINS.items():
        entry = pin_details.get(name, {})
        if (
            entry.get("manifest_rev") != expected_rev
            or entry.get("checkout_rev") != expected_rev
            or entry.get("expected_rev") != expected_rev
        ):
            failures.append(f"package pin detail mismatch for {name}")
    if root_manifest_packages != 0:
        failures.append(f"root manifest packages is {root_manifest_packages!r}")
    if root_lakefile_requires != 0:
        failures.append(f"root lakefile requires is {root_lakefile_requires!r}")
    section = {
        "status": "passed" if not failures else "failed",
        "probe_exit_code": rc,
        "toolchain_declared": toolchain_declared,
        "root_toolchain_declared": root_toolchain_declared,
        "lean_version_line": lean_version_line,
        "lake_version_line": lake_version_line,
        "package_pins": package_pins,
        "package_pin_details": pin_details,
        "root_manifest_packages": root_manifest_packages,
        "root_lakefile_requires": root_lakefile_requires,
        "manifest_sha256": probe_record.get("manifest_sha256"),
        "root_manifest_sha256": probe_record.get("root_manifest_sha256"),
        "sealean": probe_record.get("sealean"),
        "failures": failures,
    }
    return section


def check_freeze():
    manifest_rows = load_freeze_manifest(FREEZE_MANIFEST_PATH)
    try:
        with open(SHIFT_BASELINE_PATH, encoding="utf-8") as f:
            baseline = json.load(f)
    except Exception as exc:
        setup_fail(f"invalid shift baseline record {ENV_DIR_REL}/shift-baseline.json: {exc}")
    if not isinstance(baseline, dict):
        setup_fail(f"invalid shift baseline record {ENV_DIR_REL}/shift-baseline.json: expected an object")
    entries, counts = evaluate_freeze_rows(REPO_ROOT, manifest_rows)
    required_rows = [r for r in manifest_rows if r["requirement"] == "required"]
    optional_rows = [r for r in manifest_rows if r["requirement"] == "optional"]
    manifest_shape_ok = len(required_rows) == 44 and len(optional_rows) == 1
    manifest_map = {}
    duplicate_paths = []
    for row in manifest_rows:
        if row["path"] in manifest_map:
            duplicate_paths.append(row["path"])
        manifest_map[row["path"]] = row["expected_sha256"]

    baseline_g3 = baseline.get("g3_manifests", {}) if isinstance(baseline.get("g3_manifests"), dict) else {}
    g3_ctt = compute_g3_manifest(
        manifest_map, G3_CTT_PATHS, CTT_SELF_PATH, baseline_g3.get("ctt")
    )
    g3_iris = compute_g3_manifest(
        manifest_map, G3_IRIS_ENTRY_PATHS, IRIS_SELF_PATH, baseline_g3.get("iris")
    )

    fixture_checks = []
    baseline_fixtures = baseline.get("fixtures", [])
    recorded_by_path = {}
    if isinstance(baseline_fixtures, list):
        for item in baseline_fixtures:
            if isinstance(item, dict) and isinstance(item.get("path"), str):
                recorded_by_path[item["path"]] = item
    fixtures_ok = isinstance(baseline_fixtures, list) and set(recorded_by_path) == set(FIXTURE_PATHS)
    for rel_path in FIXTURE_PATHS:
        full = os.path.join(REPO_ROOT, rel_path)
        actual_sha = sha256_file(full) if os.path.isfile(full) else None
        actual_bytes = os.path.getsize(full) if os.path.isfile(full) else None
        recorded = recorded_by_path.get(rel_path, {})
        match = (
            recorded.get("sha256") == actual_sha
            and recorded.get("bytes") == actual_bytes
        )
        if not match:
            fixtures_ok = False
        fixture_checks.append(
            {
                "path": rel_path,
                "actual_sha256": actual_sha,
                "actual_bytes": actual_bytes,
                "recorded_sha256": recorded.get("sha256"),
                "recorded_bytes": recorded.get("bytes"),
                "sha256_matches": recorded.get("sha256") == actual_sha,
                "bytes_match": recorded.get("bytes") == actual_bytes,
            }
        )

    assembly_checks = {}
    assembly_ok = True
    baseline_assembly = baseline.get("assembly", {}) if isinstance(baseline.get("assembly"), dict) else {}
    for key, default_inputs, default_output in (
        (
            "w2_shift",
            [
                "experiments/compare/c/w2/shift_impl.c",
                "experiments/compare/c/w2/client.c",
            ],
            "experiments/compare/c/w2/w2_shift.c",
        ),
        (
            "w2_ring",
            [
                "experiments/compare/c/w2/ring_impl.c",
                "experiments/compare/c/w2/client.c",
            ],
            "experiments/compare/c/w2/w2_ring.c",
        ),
    ):
        recorded_entry = baseline_assembly.get(key, {})
        if not isinstance(recorded_entry, dict):
            recorded_entry = {}
        inputs = recorded_entry.get("inputs", default_inputs)
        output = recorded_entry.get("output", default_output)
        actual = False
        if (
            isinstance(inputs, list)
            and len(inputs) == 2
            and all(isinstance(p, str) for p in inputs)
            and isinstance(output, str)
        ):
            in_paths = [os.path.join(REPO_ROOT, p) for p in inputs]
            out_path = os.path.join(REPO_ROOT, output)
            if all(os.path.isfile(p) for p in in_paths) and os.path.isfile(out_path):
                actual = read_bytes(in_paths[0]) + read_bytes(in_paths[1]) == read_bytes(out_path)
        recorded_flag = recorded_entry.get("concatenation_matches") is True
        ok = actual and recorded_flag
        if not ok:
            assembly_ok = False
        assembly_checks[key] = {
            "inputs": inputs,
            "output": output,
            "concatenation_matches": actual,
            "recorded_concatenation_matches": recorded_flag,
        }

    g3_ok = g3_ctt["status"] == "passed" and g3_iris["status"] == "passed"
    recorded_ok = g3_ok and fixtures_ok and assembly_ok
    order = check_commit_order(baseline)
    freeze_ok = (
        counts["failed"] == 0
        and manifest_shape_ok
        and not duplicate_paths
        and required_rows
        and all(
            e["status"] == "passed" for e in entries if e["requirement"] == "required"
        )
        and all(
            e["status"] in ("passed", "skipped")
            for e in entries
            if e["requirement"] == "optional"
        )
        and g3_ok
        and recorded_ok
        and order["order_check"] != "failed"
    )
    section = {
        "status": "passed" if freeze_ok else "failed",
        "manifest": f"{ENV_DIR_REL}/freeze-manifest.tsv",
        "counts": counts,
        "manifest_shape_ok": manifest_shape_ok,
        "duplicate_paths": duplicate_paths,
        "entries": entries,
        "g3_manifests": {"ctt": g3_ctt, "iris": g3_iris},
        "shift_baseline": {
            "recorded_status": "passed" if recorded_ok else "failed",
            "recorded_path": f"{ENV_DIR_REL}/shift-baseline.json",
            "order_check": order["order_check"],
            "order_check_reason": order["order_check_reason"],
            "reason": order["order_check_reason"],
            "order_check_details": order["order_check_details"],
            "g3_matches": {
                "ctt": g3_ctt["match"],
                "iris": g3_iris["match"],
            },
            "fixture_matches": fixture_checks,
            "assembly_matches": assembly_checks,
        },
    }
    return section, manifest_map, recorded_by_path


def check_c_bindings(manifest_map, baseline_fixture_map):
    build_root = os.path.join(PKG_ROOT, ".lake", "build")
    short_names = [name.split(".")[-1] for name in BUILD_MODULES]
    artifact_suffixes = (".olean", ".ilean", ".trace", ".olean.hash", ".ilean.hash")
    artifact_filenames = {
        f"{short}{suffix}" for short in short_names for suffix in artifact_suffixes
    }
    removed = []
    removal_errors = []
    if os.path.isdir(build_root):
        for dirpath, dirnames, filenames in os.walk(build_root):
            rel_dir = os.path.relpath(dirpath, build_root)
            dir_parts = [] if rel_dir == "." else rel_dir.split(os.sep)
            has_compare_shared = any(
                dir_parts[i] == "Compare" and dir_parts[i + 1] == "Shared"
                for i in range(len(dir_parts) - 1)
            )
            if not has_compare_shared:
                continue
            is_ir = bool(dir_parts) and dir_parts[0] == "ir"
            for filename in sorted(filenames):
                qualifies = filename in artifact_filenames or (
                    is_ir
                    and any(filename.startswith(short + ".") for short in short_names)
                )
                if not qualifies:
                    continue
                full = os.path.join(dirpath, filename)
                rel = os.path.relpath(full, REPO_ROOT)
                try:
                    os.remove(full)
                    removed.append(rel)
                except OSError as exc:
                    removal_errors.append(f"{rel}: {exc}")
    removed = sorted(set(removed))
    build_rc, build_out, build_err = run_cmd([LAKE, "build"] + BUILD_MODULES)
    build_combined = combine_output(build_out, build_err)
    rebuild_jobs = len(re.findall(r"\[\d+/\d+\]", build_combined))
    built_from_output = []
    for match in re.finditer(
        r"(?:Built|Replayed)\s+(Compare\.Shared\.(?:SourceBinding|Workloads|Coverage|Differential))\b",
        build_combined,
    ):
        mod = match.group(1)
        if mod not in built_from_output:
            built_from_output.append(mod)
    olean_ok = all(
        os.path.isfile(
            os.path.join(
                PKG_ROOT,
                ".lake",
                "build",
                "lib",
                "lean",
                "Compare",
                "Shared",
                mod.split(".")[-1] + ".olean",
            )
        )
        for mod in BUILD_MODULES
    )
    if build_rc == 0 and olean_ok and not built_from_output:
        built_from_output = list(BUILD_MODULES)
    built_set = set(built_from_output)
    built_modules_ok = build_rc == 0 and olean_ok and built_set == set(BUILD_MODULES)
    built_modules = [mod for mod in BUILD_MODULES if mod in built_set] if built_modules_ok else built_from_output

    assembly = {}
    for key, impl, output in (
        (
            "w2_shift",
            "experiments/compare/c/w2/shift_impl.c",
            "experiments/compare/c/w2/w2_shift.c",
        ),
        (
            "w2_ring",
            "experiments/compare/c/w2/ring_impl.c",
            "experiments/compare/c/w2/w2_ring.c",
        ),
    ):
        impl_path = os.path.join(REPO_ROOT, impl)
        client_path = os.path.join(REPO_ROOT, "experiments/compare/c/w2/client.c")
        out_path = os.path.join(REPO_ROOT, output)
        matches = False
        if all(os.path.isfile(p) for p in (impl_path, client_path, out_path)):
            matches = read_bytes(impl_path) + read_bytes(client_path) == read_bytes(out_path)
        assembly[key] = {
            "inputs": [impl, "experiments/compare/c/w2/client.c"],
            "output": output,
            "concatenation_matches": matches,
        }
    assembly_checked = {
        "w2_shift": assembly["w2_shift"]["concatenation_matches"],
        "w2_ring": assembly["w2_ring"]["concatenation_matches"],
    }
    assembly_ok = all(assembly_checked.values())

    fixture_digests = []
    fixtures_ok = True
    for rel_path in FIXTURE_PATHS:
        full = os.path.join(REPO_ROOT, rel_path)
        actual = sha256_file(full) if os.path.isfile(full) else None
        manifest_expected = manifest_map.get(rel_path)
        baseline_entry = baseline_fixture_map.get(rel_path, {})
        baseline_expected = (
            baseline_entry.get("sha256")
            if isinstance(baseline_entry, dict)
            else None
        )
        expected = (
            manifest_expected
            if manifest_expected is not None
            else baseline_expected
        )
        matches = (
            actual is not None
            and expected is not None
            and actual == expected
            and (baseline_expected is None or actual == baseline_expected)
            and (manifest_expected is None or actual == manifest_expected)
        )
        if not matches:
            fixtures_ok = False
        fixture_digests.append(
            {
                "path": rel_path,
                "actual_sha256": actual,
                "expected_sha256": expected,
                "manifest_sha256": manifest_expected,
                "baseline_sha256": baseline_expected,
                "matches": matches,
            }
        )
    cb_ok = (
        build_rc == 0
        and len(removed) > 0
        and not removal_errors
        and built_modules_ok
        and rebuild_jobs > 0
        and assembly_ok
        and fixtures_ok
    )
    section = {
        "status": "passed" if cb_ok else "failed",
        "modules": list(BUILD_MODULES),
        "artifacts_removed": removed,
        "removal_errors": removal_errors,
        "built_modules": built_modules,
        "built_modules_from_output": built_from_output,
        "rebuild_jobs": rebuild_jobs,
        "build_exit_code": build_rc,
        "build_output": build_combined[-4000:] if build_rc != 0 else "",
        "assembly_checked": assembly_checked,
        "assembly": assembly,
        "fixture_digests": fixture_digests,
        "fixtures_match": fixtures_ok,
    }
    return section


def scan_arm_independence():
    compare_root = os.path.join(PKG_ROOT, "Compare")
    files = []
    for dirpath, dirnames, filenames in os.walk(compare_root):
        dirnames[:] = sorted(d for d in dirnames if d not in (".lake", ".git"))
        for filename in sorted(filenames):
            if filename.endswith(".lean"):
                files.append(os.path.join(dirpath, filename))
    files.sort()
    import_re = re.compile(
        r"(?m)^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.']+)"
    )
    flags = {
        "ctt_imports_iris": False,
        "iris_imports_ctt": False,
        "ctt_imports_results": False,
        "ctt_imports_checks": False,
        "iris_imports_results": False,
        "iris_imports_checks": False,
        "shared_imports_arm": False,
    }
    forbidden = []
    for full in files:
        rel = os.path.relpath(full, compare_root)
        parts = rel.split(os.sep)
        if parts[0] == "CTT":
            category = "ctt"
        elif parts[0] == "Iris":
            category = "iris"
        elif parts[0] == "Shared" or rel == "Shared.lean":
            category = "shared"
        else:
            category = None
        if category is None:
            continue
        source = open(full, encoding="utf-8").read()
        stripped = strip_lean_comments_strings(source)
        repo_rel = "experiments/compare/Compare/" + rel.replace(os.sep, "/")
        for module in import_re.findall(stripped):
            def pref(p):
                return module == p or module.startswith(p + ".")

            rules = []
            if category == "ctt":
                if pref("Compare.Iris") or pref("Iris"):
                    flags["ctt_imports_iris"] = True
                    rules.append("ctt_no_iris")
                if pref("Compare.Results"):
                    flags["ctt_imports_results"] = True
                    rules.append("ctt_no_results")
                if pref("Compare.Checks"):
                    flags["ctt_imports_checks"] = True
                    rules.append("ctt_no_checks")
            elif category == "iris":
                if pref("Compare.CTT"):
                    flags["iris_imports_ctt"] = True
                    rules.append("iris_no_ctt")
                if pref("Compare.Results"):
                    flags["iris_imports_results"] = True
                    rules.append("iris_no_results")
                if pref("Compare.Checks"):
                    flags["iris_imports_checks"] = True
                    rules.append("iris_no_checks")
            else:
                if pref("Compare.CTT") or pref("Compare.Iris"):
                    flags["shared_imports_arm"] = True
                    rules.append("shared_no_arm")
            for rule in rules:
                forbidden.append(
                    {"file": repo_rel, "module": module, "rule": rule}
                )
    forbidden.sort(key=lambda item: (item["file"], item["module"], item["rule"]))
    return forbidden, flags, len(files)


def check_import_audit():
    audit_script = os.path.join(SCRIPT_DIR, "import_audit.sh")
    rc, out, err = run_cmd(["bash", audit_script])
    forbidden, flags, scanned = scan_arm_independence()
    if rc != 0:
        msg = err.strip() or out.strip()
        if "Compare.Shared.PackageProbe" in msg or "missing materialized" in msg:
            setup_fail(
                "missing materialized packages; run once: cd experiments/compare && lake build Compare.Shared.PackageProbe"
                + (f" ({msg})" if msg else "")
            )
        return {
            "status": "failed",
            "script": "experiments/compare/scripts/import_audit.sh",
            "exit_code": rc,
            "error": msg[-4000:],
            "roots": [],
            "expected_roots": EXPECTED_IMPORT_ROOTS,
            "unresolved": None,
            "closure_by_package": {},
            "forbidden_imports": forbidden,
            "arm_independence": flags,
            "scanned_files": scanned,
        }
    try:
        audit = json.loads(out)
    except Exception as exc:
        return {
            "status": "failed",
            "script": "experiments/compare/scripts/import_audit.sh",
            "exit_code": rc,
            "error": f"import_audit output is not valid JSON: {exc}",
            "roots": [],
            "expected_roots": EXPECTED_IMPORT_ROOTS,
            "unresolved": None,
            "closure_by_package": {},
            "forbidden_imports": forbidden,
            "arm_independence": flags,
            "scanned_files": scanned,
        }
    roots = audit.get("roots", [])
    unresolved = audit.get("unresolved", [])
    closure_by_package = audit.get("closure_by_package", {})
    counts_ok = isinstance(closure_by_package, dict) and all(
        isinstance(closure_by_package.get(name), int)
        and closure_by_package.get(name) > 0
        for name in ("iris", "batteries", "Qq", "lean4")
    )
    roots_ok = roots == EXPECTED_IMPORT_ROOTS
    unresolved_ok = unresolved == []
    independence_ok = not forbidden and not any(flags.values())
    status_ok = rc == 0 and roots_ok and unresolved_ok and counts_ok and independence_ok
    section = {
        "status": "passed" if status_ok else "failed",
        "script": "experiments/compare/scripts/import_audit.sh",
        "exit_code": rc,
        "roots": roots,
        "expected_roots": EXPECTED_IMPORT_ROOTS,
        "roots_match": roots_ok,
        "unresolved": unresolved,
        "closure_by_package": closure_by_package,
        "closure_size": len(audit.get("closure", [])),
        "pins": audit.get("pins", {}),
        "forbidden_imports": forbidden,
        "arm_independence": flags,
        "scanned_files": scanned,
    }
    return section


def ensure_public_modules_built():
    rc, out, err = run_cmd([LAKE, "build", "Compare.Checks", "Compare.Shared.Differential"])
    combined = combine_output(out, err)
    jobs = len(re.findall(r"\[\d+/\d+\]", combined))
    return rc, combined, jobs


def elaborate_check_file(workdir, names, label):
    check_path = os.path.join(workdir, label + ".lean")
    lines = [
        "import Compare.Checks",
        "import Compare.Shared.Differential",
        "",
    ]
    for name in names:
        lines.append(f"#check @{name}")
    with open(check_path, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(lines) + "\n")
    rc, out, err = run_cmd([LAKE, "env", "lean", check_path])
    combined = combine_output(out, err)
    blocks = parse_diagnostic_blocks(combined)
    observed = extract_type_checks(blocks, set(names))
    return rc, combined, observed


def load_theorem_rows(path):
    rows = []
    seen = set()
    with open(path, encoding="utf-8") as f:
        for lineno, raw in enumerate(f, 1):
            line = raw.rstrip("\n")
            if line == "":
                setup_fail(f"malformed theorem type table {ENV_DIR_REL}/theorem-types.tsv:{lineno}: empty line")
            parts = line.split("\t")
            if len(parts) != 2 or not parts[0] or not parts[1]:
                setup_fail(
                    f"malformed theorem type table {ENV_DIR_REL}/theorem-types.tsv:{lineno}: expected name<TAB>expected_type"
                )
            if parts[0] in seen:
                setup_fail(
                    f"malformed theorem type table {ENV_DIR_REL}/theorem-types.tsv:{lineno}: duplicate name {parts[0]!r}"
                )
            seen.add(parts[0])
            rows.append((parts[0], parts[1]))
    return rows


def evaluate_theorem_rows(rows, observed):
    entries = []
    for name, expected in rows:
        got = observed.get(name)
        if got is None:
            status, reason = "failed", "missing_observation"
        elif got == expected:
            status, reason = "passed", "type_matches"
        else:
            status, reason = "failed", "type_mismatch"
        entries.append(
            {
                "name": name,
                "expected_type": expected,
                "observed_type": got,
                "status": status,
                "reason": reason,
            }
        )
    return entries


def check_theorem_types(workdir, build_rc, build_error, build_jobs, manifest_ok):
    rows = load_theorem_rows(THEOREM_TYPES_PATH)
    row_names = [name for name, _ in rows]
    required_set = set(REQUIRED_THEOREM_NAMES)
    missing_required = sorted(required_set - set(row_names))
    check_names = sorted(set(row_names) | required_set)
    rc, combined, observed = elaborate_check_file(workdir, check_names, "theorem_check")
    entries = evaluate_theorem_rows(rows, observed)

    expected_map = {name: expected for name, expected in rows}
    entry_by_name = {entry["name"]: entry for entry in entries}
    paired = []
    paired_ok = True
    for ctt_name, iris_name in FROZEN_ASCRIPTION_PAIRS:
        expected_ctt = expected_map.get(ctt_name)
        expected_iris = expected_map.get(iris_name)
        observed_ctt = observed.get(ctt_name)
        observed_iris = observed.get(iris_name)
        identical_expected = (
            expected_ctt is not None
            and expected_iris is not None
            and expected_ctt == expected_iris
        )
        identical_observed = (
            observed_ctt is not None
            and observed_iris is not None
            and observed_ctt == observed_iris
        )
        entries_ok_pair = (
            entry_by_name.get(ctt_name, {}).get("status") == "passed"
            and entry_by_name.get(iris_name, {}).get("status") == "passed"
        )
        pair_ok = (
            identical_expected and identical_observed and entries_ok_pair
        )
        if not pair_ok:
            paired_ok = False
        paired.append(
            {
                "ctt": ctt_name,
                "iris": iris_name,
                "same_frozen_statement": True,
                "paired_identity": identical_expected,
                "identical_expected": identical_expected,
                "identical_observed": identical_observed,
                "status": "passed" if pair_ok else "failed",
            }
        )
    arm_pairs_ok = True
    for ctt_name, iris_name in ARM_CONTROL_PAIRS:
        expected_ctt = expected_map.get(ctt_name)
        expected_iris = expected_map.get(iris_name)
        observed_ctt = observed.get(ctt_name)
        observed_iris = observed.get(iris_name)
        identical_expected = (
            expected_ctt is not None
            and expected_iris is not None
            and expected_ctt == expected_iris
        )
        identical_observed = (
            observed_ctt is not None
            and observed_iris is not None
            and observed_ctt == observed_iris
        )
        entries_ok_pair = (
            entry_by_name.get(ctt_name, {}).get("status") == "passed"
            and entry_by_name.get(iris_name, {}).get("status") == "passed"
        )
        if not entries_ok_pair:
            arm_pairs_ok = False
        paired.append(
            {
                "ctt": ctt_name,
                "iris": iris_name,
                "same_frozen_statement": False,
                "paired_identity": False,
                "identical_expected": identical_expected,
                "identical_observed": identical_observed,
                "arm_specific_expected": bool(
                    expected_ctt is not None
                    and expected_iris is not None
                    and expected_ctt != expected_iris
                ),
                "status": "passed" if entries_ok_pair else "failed",
            }
        )
    entries_ok = all(entry["status"] == "passed" for entry in entries)
    status_ok = (
        build_rc == 0
        and rc == 0
        and entries_ok
        and not missing_required
        and paired_ok
        and arm_pairs_ok
    )
    section = {
        "status": "passed" if status_ok else "failed",
        "table": f"{ENV_DIR_REL}/theorem-types.tsv",
        "row_count": len(rows),
        "entries": entries,
        "required_names_present": not missing_required,
        "missing_required_names": missing_required,
        "paired_ascriptions": paired,
        "paired_ascriptions_identical": paired_ok,
        "module_build_exit_code": build_rc,
        "module_build_jobs": build_jobs,
        "module_build_error": build_error[-4000:] if build_rc != 0 else "",
        "check_exit_code": rc,
        "check_error": combined[-4000:] if rc != 0 else "",
    }
    return section, observed


def scan_forbidden_constructs():
    compare_root = os.path.join(PKG_ROOT, "Compare")
    files = []
    for dirpath, dirnames, filenames in os.walk(compare_root):
        dirnames[:] = sorted(d for d in dirnames if d not in (".lake", ".git"))
        for filename in sorted(filenames):
            if filename.endswith(".lean"):
                files.append(os.path.join(dirpath, filename))
    files.sort()
    word_patterns = [
        ("sorry", re.compile(r"\bsorry\b")),
        ("admit", re.compile(r"\badmit\b")),
        ("native_decide", re.compile(r"\bnative_decide\b")),
    ]
    axiom_pattern = re.compile(
        r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)*(?:(?:private|protected|unsafe|noncomputable|scoped|local|meta)[ \t]+)*axiom\b"
    )
    counts = {"sorry": 0, "admit": 0, "native_decide": 0, "axiom": 0}
    matches = []
    for full in files:
        rel = os.path.relpath(full, REPO_ROOT)
        source = open(full, encoding="utf-8").read()
        stripped = strip_lean_comments_strings(source)
        for construct, pattern in word_patterns:
            for match in pattern.finditer(stripped):
                counts[construct] += 1
                matches.append(
                    {
                        "file": rel,
                        "construct": construct,
                        "line": stripped.count("\n", 0, match.start()) + 1,
                    }
                )
        for match in axiom_pattern.finditer(stripped):
            counts["axiom"] += 1
            matches.append(
                {
                    "file": rel,
                    "construct": "axiom",
                    "line": stripped.count("\n", 0, match.start()) + 1,
                }
            )
    return counts, matches, len(files)


def check_axiom_audit():
    checks_path = os.path.join(PKG_ROOT, "Compare", "Checks.lean")
    source = open(checks_path, encoding="utf-8").read()
    stripped_source = strip_lean_comments_strings(source)
    directive_names = re.findall(
        r"(?m)^\s*#print\s+axioms\s+([A-Za-z0-9_.']+)\s*$", stripped_source
    )
    rc, out, err = run_cmd([LAKE, "env", "lean", "Compare/Checks.lean"])
    combined = combine_output(out, err)
    blocks = parse_diagnostic_blocks(combined)
    raw_reports = parse_axiom_reports(blocks)
    reports = []
    by_combination = {}
    by_axiom = {}
    all_allowed = True
    sorry_ax_present = False
    for report in raw_reports:
        axioms = report["axioms"]
        forbidden = [axiom for axiom in axioms if axiom not in ALLOWED_AXIOMS]
        allowed = not forbidden and "sorryAx" not in axioms
        if not allowed:
            all_allowed = False
        if "sorryAx" in axioms:
            sorry_ax_present = True
        key = "none" if not axioms else ", ".join(axioms)
        by_combination[key] = by_combination.get(key, 0) + 1
        for axiom in axioms:
            by_axiom[axiom] = by_axiom.get(axiom, 0) + 1
        reports.append(
            {
                "name": report["name"],
                "axioms": axioms,
                "allowed": allowed,
                "forbidden_axioms": forbidden,
                "status": "passed" if allowed else "failed",
            }
        )
    report_names = [report["name"] for report in raw_reports]
    count_ok = (
        len(directive_names) == 98
        and len(raw_reports) == len(directive_names)
        and sorted(report_names) == sorted(directive_names)
    )
    counts, matches, scanned = scan_forbidden_constructs()
    constructs_ok = all(value == 0 for value in counts.values())
    status_ok = rc == 0 and count_ok and all_allowed and not sorry_ax_present and constructs_ok
    section = {
        "status": "passed" if status_ok else "failed",
        "source": "experiments/compare/Compare/Checks.lean",
        "elaboration_exit_code": rc,
        "expected_report_count": 98,
        "directive_count": len(directive_names),
        "report_count": len(raw_reports),
        "reports": reports,
        "all_allowed": all_allowed,
        "sorry_ax_present": sorry_ax_present,
        "allowed_axioms": sorted(ALLOWED_AXIOMS),
        "breakdown": {
            "by_combination": by_combination,
            "by_axiom": by_axiom,
        },
        "forbidden_constructs": counts,
        "forbidden_construct_matches": matches,
        "scanned_files": scanned,
        "elaboration_error": combined[-4000:] if rc != 0 else "",
    }
    return section


def control_entry(name, expected, observed, ok, **details):
    entry = {
        "name": name,
        "expected": expected,
        "observed": observed,
        "status": "passed" if ok else "failed",
    }
    entry.update(details)
    return entry


def run_freeze_controls(workdir):
    results = {}
    required_rel = "experiments/compare/Compare/Shared/Statements.lean"
    original_bytes = read_bytes(os.path.join(REPO_ROOT, required_rel))
    original_digest = sha256_bytes(original_bytes)

    def make_root(subdir, files):
        root = os.path.join(workdir, subdir)
        os.makedirs(root, exist_ok=True)
        for rel, data in files.items():
            full = os.path.join(root, rel)
            os.makedirs(os.path.dirname(full), exist_ok=True)
            with open(full, "wb") as f:
                f.write(data)
        return root

    root_unchanged = make_root("freeze_unchanged", {required_rel: original_bytes})
    entries_unchanged, _ = evaluate_freeze_rows(
        root_unchanged,
        [
            {
                "requirement": "required",
                "path": required_rel,
                "expected_sha256": original_digest,
            }
        ],
    )
    e = entries_unchanged[0]
    results["freeze_unchanged_required"] = control_entry(
        "freeze_unchanged_required",
        "digest_matches",
        e["status"],
        e["status"] == "passed" and e["reason"] == "digest_matches",
        row_status=e["status"],
        reason=e["reason"],
    )

    root_changed = make_root(
        "freeze_changed", {required_rel: original_bytes + b"\n-- changed\n"}
    )
    entries_changed, _ = evaluate_freeze_rows(
        root_changed,
        [
            {
                "requirement": "required",
                "path": required_rel,
                "expected_sha256": original_digest,
            }
        ],
    )
    e = entries_changed[0]
    results["freeze_changed_file"] = control_entry(
        "freeze_changed_file",
        "digest_mismatch",
        e["reason"],
        e["status"] == "failed" and e["reason"] == "digest_mismatch",
        row_status=e["status"],
        reason=e["reason"],
    )

    optional_rel = OPTIONAL_PATH
    root_absent = make_root("freeze_optional_absent", {})
    entries_absent, _ = evaluate_freeze_rows(
        root_absent,
        [
            {
                "requirement": "optional",
                "path": optional_rel,
                "expected_sha256": "-",
            }
        ],
    )
    e = entries_absent[0]
    results["freeze_optional_skip"] = control_entry(
        "freeze_optional_skip",
        "skipped",
        e["status"],
        e["status"] == "skipped" and e["reason"] == "absent_optional",
        row_status=e["status"],
        reason=e["reason"],
        distinct_from_passed=e["status"] != "passed",
    )

    optional_bytes = b"opaque IrisBridge : Prop\n"
    optional_digest = sha256_bytes(optional_bytes)
    root_present = make_root("freeze_optional_present", {optional_rel: optional_bytes})
    entries_present_match, _ = evaluate_freeze_rows(
        root_present,
        [
            {
                "requirement": "optional",
                "path": optional_rel,
                "expected_sha256": optional_digest,
            }
        ],
    )
    e = entries_present_match[0]
    results["freeze_optional_present_matching"] = control_entry(
        "freeze_optional_present_matching",
        "passed",
        e["status"],
        e["status"] == "passed" and e["reason"] == "digest_matches_optional",
        row_status=e["status"],
        reason=e["reason"],
    )
    entries_present_mismatch, _ = evaluate_freeze_rows(
        root_present,
        [
            {
                "requirement": "optional",
                "path": optional_rel,
                "expected_sha256": "0" * 64,
            }
        ],
    )
    e = entries_present_mismatch[0]
    results["freeze_optional_present_mismatch"] = control_entry(
        "freeze_optional_present_mismatch",
        "failed",
        e["status"],
        e["status"] == "failed" and e["reason"] == "digest_mismatch",
        row_status=e["status"],
        reason=e["reason"],
    )
    entries_unexpected, _ = evaluate_freeze_rows(
        root_present,
        [
            {
                "requirement": "optional",
                "path": optional_rel,
                "expected_sha256": "-",
            }
        ],
    )
    e = entries_unexpected[0]
    results["freeze_optional_unexpected_present"] = control_entry(
        "freeze_optional_unexpected_present",
        "failed",
        e["status"],
        e["status"] == "failed" and e["reason"] == "unexpected_optional_present",
        row_status=e["status"],
        reason=e["reason"],
    )
    return results


def run_theorem_type_control(observed):
    if not observed:
        return control_entry(
            "theorem_type_mismatch",
            "type_mismatch",
            None,
            False,
            reason="no observed types available",
        )
    name = (
        "Compare.verified_iff_conjunction"
        if "Compare.verified_iff_conjunction" in observed
        else sorted(observed)[0]
    )
    rows = load_theorem_rows(THEOREM_TYPES_PATH)
    mutated_rows = []
    for row_name, expected in rows:
        if row_name == name:
            mutated_rows.append((row_name, expected + " ∧ True"))
        else:
            mutated_rows.append((row_name, expected))
    mutated_entries = evaluate_theorem_rows(mutated_rows, observed)
    target = next(entry for entry in mutated_entries if entry["name"] == name)
    ok = target["status"] == "failed" and target["reason"] == "type_mismatch"
    return control_entry(
        "theorem_type_mismatch",
        "type_mismatch",
        target["reason"],
        ok,
        row_status=target["status"],
        reason=target["reason"],
        mutated_name=name,
    )


def run_axiom_negative_controls(workdir):
    results = {}
    unpermitted_path = os.path.join(workdir, "negative_axiom.lean")
    with open(unpermitted_path, "w", encoding="utf-8", newline="\n") as f:
        f.write(
            "axiom negativeControlAxiom : True\n"
            "theorem negativeControlUsesAxiom : True := negativeControlAxiom\n"
            "#print axioms negativeControlUsesAxiom\n"
        )
    rc, out, err = run_cmd([LAKE, "env", "lean", unpermitted_path])
    combined = combine_output(out, err)
    reports = parse_axiom_reports(parse_diagnostic_blocks(combined))
    observed_unpermitted = None
    forbidden_axioms = []
    for report in reports:
        if report["name"] == "negativeControlUsesAxiom":
            forbidden_axioms = [
                axiom for axiom in report["axioms"] if axiom not in ALLOWED_AXIOMS
            ]
            if forbidden_axioms:
                observed_unpermitted = forbidden_axioms[0]
    ok = rc == 0 and observed_unpermitted == "negativeControlAxiom"
    results["axiom_unpermitted"] = control_entry(
        "axiom_unpermitted",
        "unpermitted axiom rejected",
        observed_unpermitted,
        ok,
        forbidden_axioms=forbidden_axioms,
        exit_code=rc,
    )

    sorry_path = os.path.join(workdir, "negative_sorry.lean")
    with open(sorry_path, "w", encoding="utf-8", newline="\n") as f:
        f.write(
            "theorem negativeControlUsesSorry : True := by sorry\n"
            "#print axioms negativeControlUsesSorry\n"
        )
    rc, out, err = run_cmd([LAKE, "env", "lean", sorry_path])
    combined = combine_output(out, err)
    reports = parse_axiom_reports(parse_diagnostic_blocks(combined))
    observed_sorry = None
    for report in reports:
        if report["name"] == "negativeControlUsesSorry" and "sorryAx" in report["axioms"]:
            observed_sorry = "sorryAx"
    ok = rc == 0 and observed_sorry == "sorryAx"
    results["axiom_sorry"] = control_entry(
        "axiom_sorry",
        "sorryAx",
        observed_sorry,
        ok,
        exit_code=rc,
    )
    return results


def run_differential_controls():
    script = os.path.join(SCRIPT_DIR, "differential.sh")
    pos_rc, pos_out, pos_err = run_cmd(["bash", script])
    if pos_rc == 2:
        setup_fail(
            "differential.sh setup error: " + (pos_err.strip() or pos_out.strip())
        )
    pos_lines = [line.strip() for line in pos_out.splitlines()]
    pos_summary = None
    for line in pos_lines:
        m = re.match(r"^(\d+) passed, (\d+) failed$", line)
        if m:
            pos_summary = (int(m.group(1)), int(m.group(2)), line)
    pos_pass_count = sum(1 for line in pos_lines if line.startswith("PASS "))
    pos_fail_lines = [line for line in pos_lines if line.startswith("FAIL ")]
    pos_ok = (
        pos_rc == 0
        and pos_summary is not None
        and pos_summary[0] == 31
        and pos_summary[1] == 0
        and not pos_fail_lines
        and pos_pass_count == 31
    )
    positive = {
        "differential": {
            "status": "passed" if pos_ok else "failed",
            "expected": "31 passed, 0 failed",
            "observed": pos_summary[2] if pos_summary else "",
            "passed": pos_summary[0] if pos_summary else None,
            "failed": pos_summary[1] if pos_summary else None,
            "exit_code": pos_rc,
            "error": (pos_err.strip() or "")[-2000:] if not pos_ok else "",
        }
    }

    neg_rc, neg_out, neg_err = run_cmd(["bash", script, "--negative"])
    if neg_rc == 2:
        setup_fail(
            "differential.sh --negative setup error: "
            + (neg_err.strip() or neg_out.strip())
        )
    neg_lines = [line.strip() for line in neg_out.splitlines() if line.strip() != ""]
    final_line = neg_lines[-1] if neg_lines else ""
    summary_line = "30 passed, 1 failed" if "30 passed, 1 failed" in neg_lines else ""
    row_matches = list(
        re.finditer(
            r"(?m)^ROW ret-add .*VERDICT_GCC=([a-z-]+) VERDICT_CLANG=([a-z-]+)\s*$",
            neg_out,
        )
    )
    row_match = row_matches[-1] if row_matches else None
    fail_match = re.search(
        r"(?m)^FAIL ret-add: .*gcc=return-value-mismatch.*clang=return-value-mismatch.*$",
        neg_out,
    )
    gcc_verdict = row_match.group(1) if row_match else None
    clang_verdict = row_match.group(2) if row_match else None
    neg_ok = (
        neg_rc == 0
        and row_match is not None
        and fail_match is not None
        and gcc_verdict == "return-value-mismatch"
        and clang_verdict == "return-value-mismatch"
        and summary_line == "30 passed, 1 failed"
        and final_line == "negative control: ret-add failed as expected"
    )
    observed_neg = {
        "row": "ret-add",
        "gcc": gcc_verdict,
        "clang": clang_verdict,
        "gcc_verdict": gcc_verdict,
        "clang_verdict": clang_verdict,
        "summary": summary_line,
        "final_line": final_line,
    }
    differential_mutation = control_entry(
        "differential_mutation",
        {
            "row": "ret-add",
            "gcc": "return-value-mismatch",
            "clang": "return-value-mismatch",
            "summary": "30 passed, 1 failed",
            "final_line": "negative control: ret-add failed as expected",
        },
        observed_neg,
        neg_ok,
        gcc_verdict=gcc_verdict,
        clang_verdict=clang_verdict,
        summary=summary_line,
        final_line=final_line,
        exit_code=neg_rc,
        error=(neg_err.strip() or "")[-2000:] if not neg_ok else "",
    )
    return positive, differential_mutation


def run_controls(workdir, observed):
    negative = run_freeze_controls(workdir)
    negative["theorem_type_mismatch"] = run_theorem_type_control(observed)
    negative.update(run_axiom_negative_controls(workdir))
    positive, differential_mutation = run_differential_controls()
    negative["differential_mutation"] = differential_mutation
    positive_ok = positive["differential"]["status"] == "passed"
    negatives_ok = all(entry["status"] == "passed" for entry in negative.values())
    section = {
        "status": "passed" if positive_ok and negatives_ok else "failed",
        "positive": positive,
        "negative": negative,
    }
    return section


def check_environment_setup():
    for cmd in ("lake", "gcc", "clang"):
        target = LAKE if cmd == "lake" else cmd
        if shutil.which(target) is None:
            setup_fail(f"missing required command: {cmd}")
    packages_dir = os.path.join(PKG_ROOT, ".lake", "packages")
    for name in ("iris", "batteries", "Qq"):
        if not os.path.isdir(os.path.join(packages_dir, name)):
            setup_fail(
                "missing materialized package checkout under experiments/compare/.lake/packages; "
                "run once: cd experiments/compare && lake build Compare.Shared.PackageProbe"
            )
    if not os.path.isdir(os.path.join(packages_dir, "iris", "Iris")):
        setup_fail(
            "missing materialized Iris sources under experiments/compare/.lake/packages/iris/Iris; "
            "run once: cd experiments/compare && lake build Compare.Shared.PackageProbe"
        )
    for rel in (
        f"{ENV_DIR_REL}/freeze-manifest.tsv",
        f"{ENV_DIR_REL}/shift-baseline.json",
        f"{ENV_DIR_REL}/theorem-types.tsv",
        "experiments/compare/scripts/probe.sh",
        "experiments/compare/scripts/import_audit.sh",
        "experiments/compare/scripts/differential.sh",
        "experiments/compare/Compare/Checks.lean",
    ):
        full = os.path.join(REPO_ROOT, rel)
        if not os.path.isfile(full):
            setup_fail(f"missing required file: {rel}")


def record_baseline(workdir):
    if not BASELINE_DIR:
        setup_fail("--record-baseline requires a directory path")
    if os.path.exists(BASELINE_DIR) and not os.path.isdir(BASELINE_DIR):
        setup_fail(f"--record-baseline target is not a directory: {BASELINE_DIR}")
    try:
        os.makedirs(BASELINE_DIR, exist_ok=True)
    except OSError as exc:
        setup_fail(f"cannot create baseline directory {BASELINE_DIR}: {exc}")
    for cmd in ("lake",):
        if shutil.which(LAKE if cmd == "lake" else cmd) is None:
            setup_fail(f"missing required command: {cmd}")
    packages_dir = os.path.join(PKG_ROOT, ".lake", "packages")
    for name in ("iris", "batteries", "Qq"):
        if not os.path.isdir(os.path.join(packages_dir, name)):
            setup_fail(
                "missing materialized package checkout under experiments/compare/.lake/packages; "
                "run once: cd experiments/compare && lake build Compare.Shared.PackageProbe"
            )
    if not os.path.isdir(os.path.join(packages_dir, "iris", "Iris")):
        setup_fail(
            "missing materialized Iris sources under experiments/compare/.lake/packages/iris/Iris; "
            "run once: cd experiments/compare && lake build Compare.Shared.PackageProbe"
        )
    build_rc, build_out, build_err = run_cmd(
        [LAKE, "build", "Compare.Checks", "Compare.Shared.Differential"]
    )
    if build_rc != 0:
        setup_fail(
            "lake build Compare.Checks Compare.Shared.Differential failed: "
            + combine_output(build_out, build_err)[-4000:]
        )
    manifest_lines = []
    for requirement, rel_path in FREEZE_MANIFEST_ROWS:
        if requirement == "required":
            full = os.path.join(REPO_ROOT, rel_path)
            if not os.path.isfile(full):
                setup_fail(f"missing required freeze input: {rel_path}")
            digest = sha256_file(full)
        else:
            digest = "-"
        manifest_lines.append(f"{requirement}\t{rel_path}\t{digest}\n")
    rc, combined, observed = elaborate_check_file(workdir, THEOREM_NAMES, "baseline_check")
    missing = [name for name in THEOREM_NAMES if name not in observed]
    if rc != 0 or missing:
        detail = f"missing observations for: {', '.join(missing)}" if missing else ""
        setup_fail(
            "could not record expected theorem types"
            + (f"; {detail}" if detail else "")
            + f"; lean exit code {rc}: {combined[-4000:]}"
        )
    manifest_path = os.path.join(BASELINE_DIR, "freeze-manifest.tsv")
    table_path = os.path.join(BASELINE_DIR, "theorem-types.tsv")
    try:
        with open(manifest_path, "w", encoding="utf-8", newline="\n") as f:
            f.write("".join(manifest_lines))
        with open(table_path, "w", encoding="utf-8", newline="\n") as f:
            for name in THEOREM_NAMES:
                observed_type = observed[name]
                if "\t" in observed_type or "\n" in observed_type or "\r" in observed_type:
                    setup_fail(f"observed type for {name} is not single-line")
                f.write(f"{name}\t{observed_type}\n")
    except OSError as exc:
        setup_fail(f"cannot write baseline files: {exc}")
    def matches_committed(path, candidate):
        return os.path.isfile(path) and read_bytes(path) == candidate
    manifest_bytes = "".join(manifest_lines).encode("utf-8")
    table_bytes = "".join(
        f"{name}\t{observed[name]}\n" for name in THEOREM_NAMES
    ).encode("utf-8")
    record = {
        "schema": 1,
        "script": "replay",
        "mode": "record-baseline",
        "verdict": "pass",
        "generated": ["freeze-manifest.tsv", "theorem-types.tsv"],
        "freeze_manifest_matches_committed": matches_committed(
            FREEZE_MANIFEST_PATH, manifest_bytes
        ),
        "theorem_types_matches_committed": matches_committed(
            THEOREM_TYPES_PATH, table_bytes
        ),
        "checks": {},
    }
    sys.stdout.write(
        json.dumps(record, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n"
    )


def run_replay(workdir):
    check_environment_setup()
    versions = check_versions()
    freeze, manifest_map, baseline_fixtures = check_freeze()
    c_bindings = check_c_bindings(manifest_map, baseline_fixtures)
    import_audit = check_import_audit()
    build_rc, build_error, build_jobs = ensure_public_modules_built()
    theorem_types, observed = check_theorem_types(
        workdir, build_rc, build_error, build_jobs, bool(manifest_map)
    )
    axiom_audit = check_axiom_audit()
    controls = run_controls(workdir, observed)
    checks = {
        "versions": versions["status"],
        "freeze": freeze["status"],
        "c_bindings": c_bindings["status"],
        "import_audit": import_audit["status"],
        "theorem_types": theorem_types["status"],
        "controls": controls["status"],
        "axiom_audit": axiom_audit["status"],
    }
    verdict = "pass" if all(value == "passed" for value in checks.values()) else "fail"
    record = {
        "schema": 1,
        "script": "replay",
        "mode": MODE,
        "verdict": verdict,
        "checks": checks,
        "versions": versions,
        "freeze": freeze,
        "c_bindings": c_bindings,
        "import_audit": import_audit,
        "theorem_types": theorem_types,
        "controls": controls,
        "axiom_audit": axiom_audit,
    }
    sys.stdout.write(
        json.dumps(record, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n"
    )
    return 0 if verdict == "pass" else 1


def main():
    try:
        with tempfile.TemporaryDirectory(prefix="sealean-replay-") as workdir:
            if MODE == "record-baseline":
                return record_baseline(workdir)
            return run_replay(workdir)
    except SystemExit:
        raise
    except Exception as exc:
        sys.stderr.write(f"{PROG}: internal error: {exc}\n")
        traceback.print_exc(file=sys.stderr)
        return 2


sys.exit(main())
PY
