#!/usr/bin/env bash
#
# Cross-reference the declaration inventory in docs/planning/views/account.md
# against the Compare sources and the compiled Compare environment.
#
# Modes: --check (default, compiled worker mode), --source-only, --account PATH,
# --help.
# Output: one JSON object on stdout in normal modes; errors to stderr.
# Exit status: 0 pass, 1 mismatch/omitted/stale/forbidden axiom, 2 usage/setup/
# malformed input.

set -euo pipefail
export LC_ALL=C

PROG=account_check.sh

usage() {
  cat <<'EOF'
usage: bash experiments/compare/scripts/account_check.sh [--check | --source-only] [--account PATH] [--help]

  --check         cross-reference the account inventory against the compiled Compare
                  environment (default; requires prebuilt Compare modules, worker-only).
  --source-only   scan comment/string-stripped Compare sources locally and validate the
                  inventory without Lean or compiled modules.
  --account PATH  read the inventory from PATH instead of
                  docs/planning/views/account.md.
  --help          print this message.

The script prints one JSON object on stdout in normal modes and errors to stderr.
Exit status: 0 when the verdict is pass, 1 on mismatch/omitted/stale entries or
forbidden axioms, 2 on usage, setup or malformed input errors. It writes only
under a temporary mktemp directory and never invokes `lake build`.
EOF
}

mode=check
mode_seen=0
account=""
while [[ $# -gt 0 ]]; do
  case "$1" in
    --help)
      usage
      exit 0
      ;;
    --check)
      if [[ $mode_seen -eq 1 && "$mode" != "check" ]]; then
        usage >&2
        exit 2
      fi
      mode=check
      mode_seen=1
      shift
      ;;
    --source-only)
      if [[ $mode_seen -eq 1 && "$mode" != "source-only" ]]; then
        usage >&2
        exit 2
      fi
      mode=source-only
      mode_seen=1
      shift
      ;;
    --account)
      if [[ $# -lt 2 || -z "$2" ]]; then
        usage >&2
        exit 2
      fi
      account="$2"
      shift 2
      ;;
    --account=*)
      account="${1#--account=}"
      if [[ -z "$account" ]]; then
        usage >&2
        exit 2
      fi
      shift
      ;;
    *)
      usage >&2
      exit 2
      ;;
  esac
done

command -v python3 >/dev/null 2>&1 || {
  printf '%s: missing required command: python3\n' "$PROG" >&2
  exit 2
}

SCRIPT_DIR=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd -P) || exit 2
PKG_ROOT=$(cd -- "$SCRIPT_DIR/.." && pwd -P) || exit 2
REPO_ROOT=$(cd -- "$PKG_ROOT/../.." && pwd -P) || exit 2

TMPWORK=$(mktemp -d "${TMPDIR:-/tmp}/account_check.XXXXXX") || {
  printf '%s: failed to create temporary directory\n' "$PROG" >&2
  exit 2
}
cleanup() {
  rm -rf -- "$TMPWORK"
}
trap cleanup EXIT INT TERM

python3 - "$PROG" "$mode" "$PKG_ROOT" "$REPO_ROOT" "$account" "$TMPWORK" <<'PY'
#!/usr/bin/env python3
"""Core logic for experiments/compare/scripts/account_check.sh."""

import collections
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ALLOWED_VISIBILITY = {"public", "private", "protected"}
ALLOWED_ORIGINS = {"declaration", "command", "deriving"}
ALLOWED_KINDS = {
    "theorem", "lemma", "def", "abbrev", "structure",
    "inductive", "class", "instance", "opaque", "axiom",
}
THEOREM_KINDS = {"theorem", "lemma"}
DEF_FAMILY_KINDS = {
    "def", "abbrev", "structure", "inductive", "class", "instance", "opaque",
}
EXPECTED_MODULE_COUNT = 38
BEGIN_MARKER = "<!-- account-inventory:begin schema=1 format=tsv -->"
END_MARKER = "<!-- account-inventory:end -->"
TSV_COLUMNS = [
    "module", "name", "visibility", "origin", "kind", "line",
    "statement", "axiom_report",
]
AXIOM_TOKEN_RE = re.compile(r"^[^\s,]+$")


class SetupError(Exception):
    """Usage, setup or malformed input error: exit 2."""


# ---------------------------------------------------------------------------
# Source scanning
# ---------------------------------------------------------------------------

def strip_lean_comments_strings(text):
    """Mirror of the comment/string stripper in replay.sh, preserving newlines."""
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


DECL_RE = re.compile(
    r"^(\s*)((?:@\[[^\]]*\]\s*)*)"
    r"((?:(?:private|protected|unsafe|noncomputable|partial|scoped|local|meta|public)\s+)*)"
    r"(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom|example)\b(.*)"
)
NAMESPACE_RE = re.compile(r"^\s*namespace\s+([^\s]+)")
END_RE = re.compile(r"^\s*end(?:\s+([^\s]+))?\s*$")
SECTION_RE = re.compile(r"^\s*(section|mutual)\b")
COMMAND_RE = re.compile(
    r"^\s*(candidateProgramWithExtern|candidateProgram)\s+([^\s:({]+)"
)
DERIVING_RE = re.compile(r"^\s*deriving\s+([A-Za-z0-9_,\s]+?)\s*$")
SORRY_RE = re.compile(r"\bsorry\b")
ADMIT_RE = re.compile(r"\badmit\b")
NATIVE_DECIDE_RE = re.compile(r"\bnative_decide\b")
AXIOM_DECL_RE = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]]*\][ \t]*)*"
    r"(?:(?:private|protected|unsafe|noncomputable|scoped|local|meta)[ \t]+)*axiom\b"
)


def module_to_relpath(module, repo_root):
    if not module.startswith("Compare"):
        raise SetupError(f"module {module!r} is not under Compare")
    rest = module[len("Compare"):].replace(".", os.sep)
    return os.path.join(repo_root, "experiments", "compare", "Compare" + rest + ".lean")


def relpath_to_module(rel_path):
    if not rel_path.endswith(".lean"):
        raise SetupError(f"unexpected non-Lean file {rel_path!r}")
    return rel_path[:-5].replace(os.sep, ".")


def scan_sources(repo_root):
    compare_root = os.path.join(repo_root, "experiments", "compare", "Compare")
    if not os.path.isdir(compare_root):
        raise SetupError(
            f"Compare source tree not found at {compare_root} "
            f"(run from a repository checkout with experiments/compare/Compare)"
        )
    rel_files = []
    for dirpath, dirnames, filenames in os.walk(compare_root):
        dirnames[:] = sorted(d for d in dirnames if d not in (".lake", ".git"))
        for fn in sorted(filenames):
            if fn.endswith(".lean"):
                full = os.path.join(dirpath, fn)
                rel_files.append(os.path.relpath(full, os.path.join(repo_root, "experiments", "compare")))
    rel_files.sort()
    modules = []
    module_paths = {}
    expected = []
    examples = []
    forbidden = []
    for rel in rel_files:
        module = relpath_to_module(rel)
        full = os.path.join(repo_root, "experiments", "compare", rel)
        modules.append(module)
        module_paths[module] = full
        try:
            with open(full, encoding="utf-8") as f:
                raw = f.read()
        except (OSError, UnicodeDecodeError) as exc:
            raise SetupError(f"cannot read Compare source {full!r}: {exc}")
        stripped = strip_lean_comments_strings(raw)
        for match, construct in (
            (SORRY_RE, "sorry"),
            (ADMIT_RE, "admit"),
            (NATIVE_DECIDE_RE, "native_decide"),
            (AXIOM_DECL_RE, "axiom_declaration"),
        ):
            for m in match.finditer(stripped):
                line = stripped.count("\n", 0, m.start()) + 1
                forbidden.append({"construct": construct, "module": module, "line": line})
        lines = stripped.split("\n")
        frames = []  # (kind, name)
        ns_stack = []  # namespace strings in order
        last_type = None
        for lineno, line in enumerate(lines, 1):
            m = NAMESPACE_RE.match(line)
            if m:
                name = m.group(1)
                frames.append(("namespace", name))
                ns_stack.append(name)
                continue
            m = END_RE.match(line)
            if m:
                name = m.group(1)
                if frames:
                    if name is None:
                        kind, _ = frames.pop()
                        if kind == "namespace":
                            ns_stack.pop()
                    else:
                        idx = None
                        for i in range(len(frames) - 1, -1, -1):
                            kind, fname = frames[i]
                            if fname == name or fname.endswith("." + name) or name.endswith("." + fname):
                                idx = i
                                break
                        if idx is not None:
                            while len(frames) > idx:
                                kind, _ = frames.pop()
                                if kind == "namespace":
                                    ns_stack.pop()
                continue
            m = SECTION_RE.match(line)
            if m:
                frames.append((m.group(1), ""))
                continue
            m = DECL_RE.match(line)
            if m:
                modifier_text = m.group(2) + m.group(3)
                mods = modifier_text.split()
                if "private" in mods:
                    visibility = "private"
                elif "protected" in mods:
                    visibility = "protected"
                else:
                    visibility = "public"
                kind = m.group(4)
                rest = m.group(5).strip()
                if kind == "example":
                    examples.append({"module": module, "line": lineno})
                    continue
                name = None
                anonymous_instance = False
                if kind == "instance":
                    if re.match(r"^(?:\(priority\s*:=|{|:|\[|⦃)", rest):
                        anonymous_instance = True
                    else:
                        nm = re.match(r"^([^\s:{(\[]+)", rest)
                        if nm:
                            name = nm.group(1)
                    if name is None:
                        anonymous_instance = True
                else:
                    nm = re.match(r"^([^\s:{(\[]+)", rest)
                    if not nm:
                        raise SetupError(
                            f"could not parse declaration name: {rel}:{lineno}: {line.strip()[:120]}"
                        )
                    name = nm.group(1)
                if name is not None and ".{" in name:
                    name = name.split(".{", 1)[0]
                resolved = None
                if name is not None:
                    resolved = ".".join(ns_stack + [name]) if ns_stack else name
                expected.append({
                    "module": module,
                    "name": resolved,
                    "anonymous_instance": (anonymous_instance or name is None) and kind == "instance",
                    "visibility": visibility,
                    "origin": "declaration",
                    "kind": kind,
                    "line": lineno,
                })
                if kind in ("structure", "inductive", "class") and resolved is not None:
                    last_type = resolved
                continue
            m = COMMAND_RE.match(line)
            if m:
                raw_name = m.group(2)
                prog = ".".join(ns_stack + [raw_name]) if ns_stack else raw_name
                for suffix, kind in (("", "def"), ("_check", "theorem"), ("_typed", "theorem")):
                    expected.append({
                        "module": module,
                        "name": prog + suffix,
                        "anonymous_instance": False,
                        "visibility": "public",
                        "origin": "command",
                        "kind": kind,
                        "line": lineno,
                    })
                continue
            m = DERIVING_RE.match(line)
            if m:
                handlers = [h.strip() for h in m.group(1).split(",") if h.strip()]
                if last_type is None:
                    raise SetupError(
                        f"deriving line without preceding structure/inductive/class: {rel}:{lineno}"
                    )
                parts = last_type.split(".")
                short = parts[-1]
                prefix = ".".join(parts[:-1])
                for handler in handlers:
                    inst = f"inst{handler}{short}"
                    if prefix:
                        inst = prefix + "." + inst
                    expected.append({
                        "module": module,
                        "name": inst,
                        "anonymous_instance": False,
                        "visibility": "public",
                        "origin": "deriving",
                        "kind": "instance",
                        "line": lineno,
                    })
                continue
    return {
        "modules": modules,
        "module_paths": module_paths,
        "expected": expected,
        "examples": examples,
        "forbidden": forbidden,
    }


# ---------------------------------------------------------------------------
# Inventory parsing and schema validation
# ---------------------------------------------------------------------------

def parse_account_file(path):
    try:
        with open(path, encoding="utf-8") as f:
            text = f.read()
    except (OSError, UnicodeDecodeError) as exc:
        raise SetupError(f"cannot read account file {path!r}: {exc}")
    lines = text.splitlines()
    begin_positions = [i for i, l in enumerate(lines) if l.strip() == BEGIN_MARKER]
    end_positions = [i for i, l in enumerate(lines) if l.strip() == END_MARKER]
    if len(begin_positions) != 1 or len(end_positions) != 1:
        raise SetupError(
            "malformed inventory block: expected exactly one begin marker "
            f"{BEGIN_MARKER!r} and one end marker {END_MARKER!r} "
            f"(found {len(begin_positions)} begin, {len(end_positions)} end)"
        )
    b = begin_positions[0]
    e = end_positions[0]
    if e <= b:
        raise SetupError("malformed inventory block: end marker precedes begin marker")
    block = lines[b + 1:e]
    if not block:
        raise SetupError("malformed inventory block: empty block")
    header = block[0].split("\t")
    if header != TSV_COLUMNS:
        raise SetupError(
            "malformed inventory header: expected columns "
            + "\t".join(TSV_COLUMNS)
        )
    rows = []
    for offset, line in enumerate(block[1:], 1):
        account_line = b + 2 + offset
        if line == "":
            raise SetupError(f"malformed inventory row at account line {account_line}: empty line")
        parts = line.split("\t")
        if len(parts) != len(TSV_COLUMNS):
            raise SetupError(
                f"malformed inventory row at account line {account_line}: "
                f"expected {len(TSV_COLUMNS)} tab-separated fields, got {len(parts)}"
            )
        module, name, visibility, origin, kind, line_s, statement, axiom_report = parts
        if module == "" or name == "" or statement == "":
            raise SetupError(
                f"malformed inventory row at account line {account_line}: "
                "module, name and statement must be non-empty"
            )
        if visibility not in ALLOWED_VISIBILITY:
            raise SetupError(
                f"malformed inventory row at account line {account_line}: "
                f"invalid visibility {visibility!r}"
            )
        if origin not in ALLOWED_ORIGINS:
            raise SetupError(
                f"malformed inventory row at account line {account_line}: "
                f"invalid origin {origin!r}"
            )
        if kind not in ALLOWED_KINDS:
            raise SetupError(
                f"malformed inventory row at account line {account_line}: "
                f"invalid kind {kind!r}"
            )
        if not re.match(r"^[1-9][0-9]*$", line_s):
            raise SetupError(
                f"malformed inventory row at account line {account_line}: "
                f"invalid line {line_s!r}"
            )
        if "\x00" in statement or "\r" in statement:
            raise SetupError(
                f"malformed inventory row at account line {account_line}: "
                "statement contains control characters"
            )
        if statement != re.sub(r"\s+", " ", statement).strip():
            raise SetupError(
                f"malformed inventory row at account line {account_line}: "
                "statement is not canonical single-line whitespace-collapsed text"
            )
        if any(ch.isspace() for ch in name):
            raise SetupError(
                f"malformed inventory row at account line {account_line}: "
                "name contains whitespace"
            )
        if axiom_report == "none":
            pass
        elif axiom_report == "n/a":
            pass
        else:
            tokens = axiom_report.split(",")
            if not tokens or any(AXIOM_TOKEN_RE.match(t) is None for t in tokens):
                raise SetupError(
                    f"malformed inventory row at account line {account_line}: "
                    f"invalid axiom_report {axiom_report!r}"
                )
        rows.append({
            "module": module,
            "name": name,
            "visibility": visibility,
            "origin": origin,
            "kind": kind,
            "line": int(line_s),
            "statement": statement,
            "axiom_report": axiom_report,
            "account_line": account_line,
        })
    return rows, text


def expected_identity_key(row):
    return (row["module"], row["line"], row["visibility"], row["origin"], row["kind"])


def match_rows_to_expected(rows, expected):
    """Match inventory rows to source-derived expected rows.

    Returns (pairs, omitted_expected, stale_rows, duplicate_expected_matches).
    """
    rows_by_key = collections.defaultdict(list)
    for i, row in enumerate(rows):
        rows_by_key[expected_identity_key(row)].append(i)
    used_rows = set()
    pairs = []
    omitted = []
    duplicate_matches = []
    for exp in expected:
        key = expected_identity_key(exp)
        candidates = [i for i in rows_by_key.get(key, []) if i not in used_rows]
        chosen = None
        if exp["name"] is not None:
            for i in candidates:
                if rows[i]["name"] == exp["name"]:
                    chosen = i
                    break
        elif exp.get("anonymous_instance"):
            if candidates:
                chosen = candidates[0]
        if chosen is None:
            omitted.append(exp)
            continue
        used_rows.add(chosen)
        pairs.append((chosen, exp))
    stale = []
    for i, row in enumerate(rows):
        if i not in used_rows:
            entry = dict(row)
            entry["reason"] = "no_matching_source_declaration"
            stale.append(entry)
    return pairs, omitted, stale, duplicate_matches


def validate_axiom_report_semantics(rows):
    issues = []
    violations = []
    for row in rows:
        is_thm = row["kind"] in THEOREM_KINDS
        val = row["axiom_report"]
        if is_thm:
            if val == "n/a":
                issues.append({
                    "module": row["module"], "name": row["name"],
                    "kind": row["kind"], "line": row["line"],
                    "field": "axiom_report",
                    "reason": "axiom_report_n/a_for_theorem",
                })
                continue
            if val == "none":
                tokens = []
            else:
                tokens = val.split(",")
            if len(tokens) != len(set(tokens)):
                issues.append({
                    "module": row["module"], "name": row["name"],
                    "kind": row["kind"], "line": row["line"],
                    "field": "axiom_report",
                    "reason": "duplicate_axiom_tokens",
                })
            for tok in tokens:
                if tok not in ALLOWED_AXIOMS:
                    violations.append({
                        "module": row["module"], "name": row["name"],
                        "kind": row["kind"], "line": row["line"],
                        "axiom": tok,
                        "source": "inventory_axiom_report",
                    })
        else:
            if val != "n/a":
                issues.append({
                    "module": row["module"], "name": row["name"],
                    "kind": row["kind"], "line": row["line"],
                    "field": "axiom_report",
                    "reason": "axiom_report_must_be_n/a_for_non_theorem",
                })
    return issues, violations


# ---------------------------------------------------------------------------
# Counts
# ---------------------------------------------------------------------------

def layer_of(module):
    if module.startswith("Compare.CTT"):
        return "ctt"
    if module.startswith("Compare.Iris"):
        return "iris"
    if module.startswith("Compare.Shared"):
        return "shared"
    if module.startswith("Compare.Results"):
        return "results"
    if module == "Compare.Checks":
        return "checks"
    return "other"


def empty_bucket():
    return {
        "rows": 0,
        "keyword_declarations": 0,
        "command_declarations": 0,
        "deriving_declarations": 0,
        "public": 0,
        "private": 0,
        "protected": 0,
        "theorem": 0,
        "def": 0,
        "origins": {"declaration": 0, "command": 0, "deriving": 0},
        "kinds": {},
    }


def add_row_to_bucket(bucket, row):
    bucket["rows"] += 1
    origin = row["origin"]
    if origin == "declaration":
        bucket["keyword_declarations"] += 1
    elif origin == "command":
        bucket["command_declarations"] += 1
    elif origin == "deriving":
        bucket["deriving_declarations"] += 1
    bucket["origins"][origin] += 1
    bucket[row["visibility"]] += 1
    if row["kind"] in THEOREM_KINDS:
        bucket["theorem"] += 1
    if row["kind"] in DEF_FAMILY_KINDS:
        bucket["def"] += 1
    bucket["kinds"][row["kind"]] = bucket["kinds"].get(row["kind"], 0) + 1


def build_counts(rows, source, compiled_extra=None):
    by_module = collections.OrderedDict()
    by_layer = {k: empty_bucket() for k in ("shared", "ctt", "iris", "results", "checks")}
    if source is not None:
        for mod in source["modules"]:
            by_module[mod] = empty_bucket()
    for row in rows:
        mod = row["module"]
        if mod not in by_module:
            by_module[mod] = empty_bucket()
        add_row_to_bucket(by_module[mod], row)
        layer = layer_of(mod)
        if layer not in by_layer:
            by_layer[layer] = empty_bucket()
        add_row_to_bucket(by_layer[layer], row)
    total = empty_bucket()
    for row in rows:
        add_row_to_bucket(total, row)
    examples_by_module = collections.OrderedDict()
    if source is not None:
        for ex in source["examples"]:
            examples_by_module[ex["module"]] = examples_by_module.get(ex["module"], 0) + 1
    counts = {
        "modules": len(source["modules"]) if source is not None else len(by_module),
        "rows": len(rows),
        "keyword_declarations": total["keyword_declarations"],
        "command_declarations": total["command_declarations"],
        "deriving_declarations": total["deriving_declarations"],
        "origins": total["origins"],
        "public": total["public"],
        "private": total["private"],
        "protected": total["protected"],
        "theorem": total["theorem"],
        "def": total["def"],
        "kinds": total["kinds"],
        "examples": len(source["examples"]) if source is not None else None,
        "examples_per_module": examples_by_module,
        "per_module": by_module,
        "per_layer": by_layer,
    }
    if compiled_extra:
        counts.update(compiled_extra)
    return counts


# ---------------------------------------------------------------------------
# Compiled census driver
# ---------------------------------------------------------------------------

def lean_esc(s):
    out = []
    for c in s:
        if c == "\\":
            out.append("\\\\")
        elif c == "\n":
            out.append("\\n")
        elif c == "\t":
            out.append("\\t")
        elif c == "\r":
            out.append("\\r")
        elif c == '"':
            out.append('\\"')
        else:
            out.append(c)
    return "".join(out)


LEAN_DRIVER_COMMON = r'''
import Lean
{imports}
open Lean
open Lean.Elab.Command

def acctEsc (s : String) : String :=
  s.foldl (fun acc c =>
    match c with
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\t' => acc ++ "\\t"
    | '\r' => acc ++ "\\r"
    | '"' => acc ++ "\\\""
    | _ => acc.push c) ""

def acctKindTag (ci : ConstantInfo) : String :=
  match ci with
  | .axiomInfo _ => "axiom"
  | .defnInfo v => (match v.hints with
      | .abbrev => "defn:abbrev"
      | .opaque => "defn:opaque"
      | .regular _ => "defn:regular")
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo v =>
      let ctorNames := String.intercalate "," (v.ctors.map fun (n : Name) => n.toString)
      s!"induct:params={v.numParams}:indices={v.numIndices}:ctors={ctorNames}"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

def acctModuleConstants (env : Environment) (mods : List Name) : CommandElabM (Array ConstantInfo) := do
  let mut consts : Array ConstantInfo := #[]
  for m in mods do
    let some midx := env.getModuleIdx? m | throwError "missing compiled module {m}"
    if h : midx.toNat < env.header.moduleData.size then
      let md := env.header.moduleData[midx.toNat]
      for ci in md.constants do
        consts := consts.push ci
    else
      throwError "missing module data for {m}"
  pure consts
'''

LEAN_META_COMMAND = r'''
elab "#acct_meta" : command => do
  let env ← getEnv
  let mods : List Name := [{mods_list}]
  let outPath ← match (← IO.getEnv "ACCOUNT_CENSUS_OUT") with
    | some p => pure p
    | none => throwError "ACCOUNT_CENSUS_OUT not set"
  let mut out : Array String := #[]
  let mut idx : Nat := 0
  for m in mods do
    let some midx := env.getModuleIdx? m | throwError "missing compiled module {m}"
    if h : midx.toNat < env.header.moduleData.size then
      let md := env.header.moduleData[midx.toNat]
      for ci in md.constants do
        let name := ci.name
        let kind := acctKindTag ci
        let (rangeLine, selLine) := match (← Lean.findDeclarationRanges? name) with
          | some r => (toString r.range.pos.line, toString r.selectionRange.pos.line)
          | none => ("0", "0")
        out := out.push s!"{idx}\t{m}\t{name}\t{kind}\t{rangeLine}\t{selLine}"
        idx := idx + 1
    else
      throwError "missing module data for {m}"
  IO.FS.writeFile outPath (String.intercalate "\n" out.toList ++ "\n")
#acct_meta
'''

LEAN_DATA_COMMAND = r'''
elab "#acct_data" : command => do
  let env ← getEnv
  let mods : List Name := [{mods_list}]
  let consts ← acctModuleConstants env mods
  let targetsPath ← match (← IO.getEnv "ACCOUNT_CENSUS_TARGETS") with
    | some p => pure p
    | none => throwError "ACCOUNT_CENSUS_TARGETS not set"
  let outPath ← match (← IO.getEnv "ACCOUNT_CENSUS_OUT") with
    | some p => pure p
    | none => throwError "ACCOUNT_CENSUS_OUT not set"
  let content ← IO.FS.readFile targetsPath
  let targetLines := (content.splitOn "\n").filter (fun s => s != "")
  let mut out : Array String := #[]
  for line in targetLines do
    let idx ← match line.toNat? with
      | some n => pure n
      | none => throwError "bad target index {line}"
    if h : idx < consts.size then
      let ci := consts[idx]
      let name := ci.name
      let kind := acctKindTag ci
      let ty ← liftTermElabM <| Meta.ppExpr ci.type
      let mut ctorItems : Array String := #[]
      if let .inductInfo v := ci then
        for cn in v.ctors do
          let item ← match env.find? cn with
            | some (.ctorInfo cv) =>
                let cty ← liftTermElabM <| Meta.ppExpr cv.type
                let cname := acctEsc cn.toString
                let ctyS := acctEsc cty.pretty
                pure ("[\"" ++ cname ++ "\",\"" ++ ctyS ++ "\"]")
            | _ =>
                let cname := acctEsc cn.toString
                pure ("[\"" ++ cname ++ "\",\"__MISSING__\"]")
          ctorItems := ctorItems.push item
      let axs ← Lean.collectAxioms name
      let axItems := axs.toList.map fun (n : Name) => "\"" ++ acctEsc n.toString ++ "\""
      let recStr := "{" ++
        "\"idx\":" ++ toString idx ++ "," ++
        "\"name\":\"" ++ acctEsc name.toString ++ "\"," ++
        "\"kind\":\"" ++ acctEsc kind ++ "\"," ++
        "\"type\":\"" ++ acctEsc ty.pretty ++ "\"," ++
        "\"ctors\":[" ++ String.intercalate "," ctorItems.toList ++ "]," ++
        "\"axioms\":[" ++ String.intercalate "," axItems ++ "]" ++ "}"
      out := out.push recStr
    else
      throwError "target index out of range: {idx}"
  IO.FS.writeFile outPath (String.intercalate "\n" out.toList ++ "\n")
#acct_data
'''


def build_driver_source(source, mode):
    imports = "\n".join(f"import {m}" for m in source["modules"])
    mods_list = ", ".join("`" + m for m in source["modules"])
    template = LEAN_META_COMMAND if mode == "meta" else LEAN_DATA_COMMAND
    return (
        LEAN_DRIVER_COMMON.replace("{imports}", imports)
        + template.replace("{mods_list}", mods_list)
    )


def run_lean_driver(source, pkg_root, workdir, mode, env_extra, lake_cmd="lake"):
    driver_path = os.path.join(workdir, f"driver_{mode}.lean")
    with open(driver_path, "w", encoding="utf-8", newline="\n") as f:
        f.write(build_driver_source(source, mode))
    env = os.environ.copy()
    env.update(env_extra)
    try:
        proc = subprocess.run(
            [lake_cmd, "env", "lean", driver_path],
            cwd=pkg_root,
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
        )
    except FileNotFoundError as exc:
        raise SetupError(f"failed to run {lake_cmd} env lean: {exc}")
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout or "").strip()
        if len(detail) > 4000:
            detail = detail[-4000:]
        raise SetupError(
            "compiled environment driver failed (exit "
            f"{proc.returncode}); prebuild Compare modules with: "
            f"cd experiments/compare && {lake_cmd} build Compare\n{detail}"
        )
    return proc


def check_compiled_setup(repo_root, source):
    pkg_root = os.path.join(repo_root, "experiments", "compare")
    lake_cmd = shutil.which("lake")
    lean_cmd = shutil.which("lean")
    if lake_cmd is None or lean_cmd is None:
        raise SetupError(
            "compiled mode requires lake and lean on PATH (use the pinned worker PATH); "
            "prebuild Compare modules with: cd experiments/compare && lake build Compare"
        )
    missing = []
    stale = []
    for mod in source["modules"]:
        src_path = source["module_paths"][mod]
        rel = os.path.relpath(src_path, pkg_root)
        olean = os.path.join(pkg_root, ".lake", "build", "lib", "lean", rel[:-5] + ".olean")
        if not os.path.isfile(olean):
            missing.append(mod)
        elif os.path.getsize(olean) == 0:
            missing.append(mod)
        elif os.path.getmtime(olean) < os.path.getmtime(src_path):
            stale.append(mod)
    if missing or stale:
        parts = []
        if missing:
            parts.append(f"missing or empty olean for {len(missing)} module(s): {', '.join(missing[:5])}")
        if stale:
            parts.append(f"olean older than source for {len(stale)} module(s): {', '.join(stale[:5])}")
        raise SetupError(
            "compiled Compare modules are not ready (" + "; ".join(parts) + "); prebuild with: "
            "cd experiments/compare && lake build Compare"
        )
    return pkg_root, lake_cmd


def parse_compiled_name(module, name):
    if name.startswith("_private."):
        prefix = "_private." + module + "."
        if not name.startswith(prefix):
            return None, True
        rest = name[len(prefix):]
        if "." not in rest:
            return None, True
        idx, uname = rest.split(".", 1)
        if not idx.isdigit() or uname == "":
            return None, True
        return uname, True
    return name, False


def parse_metadata_file(path):
    entries = []
    with open(path, encoding="utf-8") as f:
        for raw in f:
            line = raw.rstrip("\n")
            if line == "":
                continue
            parts = line.split("\t")
            if len(parts) != 6:
                raise SetupError("malformed census metadata output")
            idx_s, module, name, kind, range_s, sel_s = parts
            if not idx_s.isdigit() or not range_s.isdigit() or not sel_s.isdigit():
                raise SetupError("malformed census metadata numeric field")
            uname, is_private = parse_compiled_name(module, name)
            if uname is None:
                raise SetupError(f"unexpected private constant name {name!r} in module {module!r}")
            entries.append({
                "idx": int(idx_s),
                "module": module,
                "name": name,
                "user_name": uname,
                "private": is_private,
                "kind": kind,
                "range_line": int(range_s),
                "sel_line": int(sel_s),
            })
    if not entries:
        raise SetupError("census metadata output is empty")
    for i, e in enumerate(entries):
        if e["idx"] != i:
            raise SetupError("census metadata indices are not sequential")
    return entries


def parse_data_file(path):
    data = {}
    with open(path, encoding="utf-8") as f:
        for raw in f:
            line = raw.rstrip("\n")
            if line == "":
                continue
            try:
                rec = json.loads(line)
            except json.JSONDecodeError as exc:
                raise SetupError(f"malformed compiled data record: {exc}")
            for key in ("idx", "name", "kind", "type", "ctors", "axioms"):
                if key not in rec:
                    raise SetupError(f"compiled data record missing key {key!r}")
            data[rec["idx"]] = rec
    return data


def normalize_statement(s):
    return re.sub(r"\s+", " ", s).strip()


def format_axioms(axioms):
    if not axioms:
        return "none"
    return ",".join(axioms)


def compiled_statement(data):
    if data["kind"].startswith("induct:"):
        norm_type = normalize_statement(data["type"])
        ctor_parts = []
        for cname, ctype in data["ctors"]:
            if ctype == "__MISSING__":
                raise SetupError(f"missing compiled constructor type for {cname}")
            ctor_parts.append(f"{cname}: {normalize_statement(ctype)}")
        return f"type: {norm_type} | constructors: " + " | ".join(ctor_parts)
    return normalize_statement(data["type"])


def kind_compatible(row_kind, origin, compiled_kind):
    if row_kind in THEOREM_KINDS:
        return compiled_kind == "theorem"
    if row_kind == "def":
        if origin == "command":
            return compiled_kind in ("defn:abbrev", "defn:regular")
        return compiled_kind == "defn:regular"
    if row_kind == "abbrev":
        return compiled_kind == "defn:abbrev"
    if row_kind == "instance":
        return compiled_kind in ("defn:regular", "defn:abbrev", "theorem")
    if row_kind in ("structure", "inductive", "class"):
        return compiled_kind.startswith("induct:")
    if row_kind == "opaque":
        return compiled_kind in ("opaque", "defn:opaque")
    if row_kind == "axiom":
        return compiled_kind == "axiom"
    return False


def map_expected_to_compiled(expected, meta_entries):
    by_module = collections.defaultdict(list)
    for e in meta_entries:
        by_module[e["module"]].append(e)
    mapped = {}
    mapping_errors = []
    used_idx = {}
    privacy_ok = lambda vis, entry: entry["private"] == (vis == "private")
    for pos, exp in enumerate(expected):
        mod_entries = by_module.get(exp["module"], [])
        if exp["origin"] == "command":
            cands = [
                e for e in mod_entries
                if e["user_name"] == exp["name"]
                and e["sel_line"] == 0
                and privacy_ok(exp["visibility"], e)
                and kind_compatible(exp["kind"], exp["origin"], e["kind"])
            ]
        elif exp["origin"] == "deriving":
            cands = [
                e for e in mod_entries
                if e["user_name"] == exp["name"]
                and e["sel_line"] == exp["line"]
                and privacy_ok(exp["visibility"], e)
                and kind_compatible(exp["kind"], exp["origin"], e["kind"])
            ]
        elif exp.get("anonymous_instance"):
            cands = [
                e for e in mod_entries
                if e["sel_line"] == exp["line"]
                and privacy_ok(exp["visibility"], e)
                and kind_compatible(exp["kind"], exp["origin"], e["kind"])
            ]
        else:
            cands = [
                e for e in mod_entries
                if e["sel_line"] == exp["line"]
                and e["user_name"] == exp["name"]
                and privacy_ok(exp["visibility"], e)
                and kind_compatible(exp["kind"], exp["origin"], e["kind"])
            ]
        if len(cands) != 1:
            mapping_errors.append({
                "module": exp["module"],
                "name": exp["name"] if exp["name"] is not None else "<anonymous-instance>",
                "visibility": exp["visibility"],
                "origin": exp["origin"],
                "kind": exp["kind"],
                "line": exp["line"],
                "field": "compiled_mapping",
                "reason": "missing_compiled_constant" if not cands else "ambiguous_compiled_constant",
            })
            continue
        cand = cands[0]
        if cand["idx"] in used_idx:
            mapping_errors.append({
                "module": exp["module"],
                "name": exp["name"] if exp["name"] is not None else cand["user_name"],
                "visibility": exp["visibility"],
                "origin": exp["origin"],
                "kind": exp["kind"],
                "line": exp["line"],
                "field": "compiled_mapping",
                "reason": "duplicate_compiled_constant_mapping",
            })
            continue
        used_idx[cand["idx"]] = pos
        mapped[pos] = cand
    return mapped, mapping_errors


def compiled_probe(source, pkg_root, lake_cmd, workdir):
    meta_out = os.path.join(workdir, "meta.tsv")
    run_lean_driver(source, pkg_root, workdir, "meta", {"ACCOUNT_CENSUS_OUT": meta_out}, lake_cmd)
    meta = parse_metadata_file(meta_out)
    mapped_expected, mapping_errors = map_expected_to_compiled(source["expected"], meta)
    targets = sorted({e["idx"] for e in mapped_expected.values()})
    targets_path = os.path.join(workdir, "targets.txt")
    with open(targets_path, "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(str(t) for t in targets) + ("\n" if targets else ""))
    data_out = os.path.join(workdir, "data.jsonl")
    run_lean_driver(
        source, pkg_root, workdir, "data",
        {"ACCOUNT_CENSUS_OUT": data_out, "ACCOUNT_CENSUS_TARGETS": targets_path},
        lake_cmd,
    )
    data = parse_data_file(data_out)
    return meta, mapped_expected, mapping_errors, data


def classify_auxiliaries(meta, mapped_expected):
    mapped_names = {e["name"] for e in mapped_expected.values()}
    mapped_unames = {e["user_name"] for e in mapped_expected.values()}
    aux = []
    unaccounted = []
    for e in meta:
        if e["name"] in mapped_names:
            continue
        uname = e["user_name"]
        parts = uname.split(".")
        prefix_ok = any(".".join(parts[:i]) in mapped_unames for i in range(1, len(parts)))
        if e["sel_line"] == 0 or prefix_ok:
            aux.append(e)
        else:
            unaccounted.append(e)
    return aux, unaccounted


# ---------------------------------------------------------------------------
# Modes
# ---------------------------------------------------------------------------

def run_source_only(rows, source):
    pairs, omitted, stale, _ = match_rows_to_expected(rows, source["expected"])
    issues, violations = validate_axiom_report_semantics(rows)
    mismatches = list(issues)
    source_omitted_descs = []
    for exp in omitted:
        source_omitted_descs.append({
            "module": exp["module"],
            "name": exp["name"] if exp["name"] is not None else "<anonymous-instance>",
            "visibility": exp["visibility"],
            "origin": exp["origin"],
            "kind": exp["kind"],
            "line": exp["line"],
        })
    checks = {
        "account_parse": True,
        "inventory_schema": True,
        "source_modules_complete": len(source["modules"]) == EXPECTED_MODULE_COUNT,
        "inventory_rows_match_source": (len(omitted) == 0 and len(stale) == 0),
        "forbidden_constructs_absent": len(source["forbidden"]) == 0,
        "allowed_axioms_only": len(violations) == 0,
        "temp_only_writes": True,
    }
    if source["forbidden"]:
        for item in source["forbidden"]:
            mismatches.append({
                "module": item["module"], "line": item["line"],
                "field": "forbidden_construct",
                "reason": item["construct"],
            })
    verdict = (
        not source_omitted_descs
        and not stale
        and not mismatches
        and not violations
        and all(checks.values())
    )
    result = {
        "schema": 1,
        "script": "account_check",
        "mode": "source-only",
        "verdict": "pass" if verdict else "fail",
        "compiled_verified": False,
        "counts": build_counts(rows, source),
        "omitted": source_omitted_descs,
        "stale": stale,
        "axiom_violations": violations,
        "mismatches": mismatches,
        "checks": checks,
    }
    return result, (0 if verdict else 1)


def run_compiled(rows, source, repo_root, workdir):
    pairs, omitted, source_stale, _ = match_rows_to_expected(rows, source["expected"])
    rows_by_idx = {}
    for row_idx, exp in pairs:
        rows_by_idx[id(exp)] = rows[row_idx]
    issues, violations = validate_axiom_report_semantics(rows)
    mismatches = list(issues)
    stale = list(source_stale)
    omitted_descs = []
    for exp in omitted:
        omitted_descs.append({
            "module": exp["module"],
            "name": exp["name"] if exp["name"] is not None else "<anonymous-instance>",
            "visibility": exp["visibility"],
            "origin": exp["origin"],
            "kind": exp["kind"],
            "line": exp["line"],
        })
    pkg_root, lake_cmd = check_compiled_setup(repo_root, source)
    meta, mapped_expected, mapping_errors, data = compiled_probe(
        source, pkg_root, lake_cmd, workdir
    )
    mismatches.extend(mapping_errors)
    aux, unaccounted = classify_auxiliaries(meta, mapped_expected)
    for e in unaccounted:
        omitted_descs.append({
            "module": e["module"],
            "name": e["user_name"],
            "visibility": "private" if e["private"] else "public",
            "origin": "compiled",
            "kind": e["kind"],
            "line": e["sel_line"],
            "reason": "unaccounted_compiled_declaration",
        })
    # Constructor existence / signature metadata checks
    meta_by_name = {(e["module"], e["name"]): e for e in meta}
    ctor_count = 0
    ctor_errors = []
    # Statement/axiom report checks for matched rows and expected enumeration.
    for pos, exp in enumerate(source["expected"]):
        entry = mapped_expected.get(pos)
        if entry is None:
            continue
        rec = data.get(entry["idx"])
        if rec is None:
            mismatches.append({
                "module": exp["module"],
                "name": entry["user_name"],
                "kind": exp["kind"],
                "line": exp["line"],
                "field": "compiled_data",
                "reason": "missing_compiled_data_record",
            })
            continue
        if rec["name"] != entry["name"] or rec["kind"] != entry["kind"]:
            mismatches.append({
                "module": exp["module"],
                "name": entry["user_name"],
                "kind": exp["kind"],
                "line": exp["line"],
                "field": "compiled_metadata",
                "reason": "metadata_data_mismatch",
            })
        if exp["kind"] in ("structure", "inductive", "class"):
            ctor_names = [c[0] for c in rec["ctors"]]
            kind_ctors = entry["kind"].split("ctors=", 1)[1].split(",") if "ctors=" in entry["kind"] else []
            if entry["kind"].startswith("induct:") and kind_ctors != [""] and kind_ctors != ctor_names:
                ctor_errors.append({
                    "module": exp["module"], "name": entry["user_name"],
                    "kind": exp["kind"], "line": exp["line"],
                    "field": "constructors",
                    "reason": "constructor_list_mismatch",
                })
            for cname, ctype in rec["ctors"]:
                if ctype == "__MISSING__":
                    ctor_errors.append({
                        "module": exp["module"], "name": entry["user_name"],
                        "kind": exp["kind"], "line": exp["line"],
                        "field": "constructors",
                        "reason": f"missing_constructor_type:{cname}",
                    })
                    continue
                ce = meta_by_name.get((exp["module"], cname))
                if ce is None or ce["kind"] != "ctor":
                    ctor_errors.append({
                        "module": exp["module"], "name": entry["user_name"],
                        "kind": exp["kind"], "line": exp["line"],
                        "field": "constructors",
                        "reason": f"missing_compiled_constructor:{cname}",
                    })
                else:
                    ctor_count += 1
        for axi in rec["axioms"]:
            if axi not in ALLOWED_AXIOMS:
                violations.append({
                    "module": exp["module"],
                    "name": entry["user_name"],
                    "kind": exp["kind"],
                    "line": exp["line"],
                    "axiom": axi,
                    "source": "compiled_axiom",
                })
        row = rows_by_idx.get(id(exp))
        if row is not None:
            # Name agreement (catches a mutated anonymous-instance row name)
            if row["name"] != entry["user_name"]:
                mismatches.append({
                    "module": row["module"], "name": row["name"],
                    "kind": row["kind"], "line": row["line"],
                    "field": "name",
                    "compiled": entry["user_name"],
                })
            # Compiled line agreement (command rows have no Lean declaration range: line 0)
            if exp["origin"] == "command":
                if entry["sel_line"] != 0:
                    mismatches.append({
                        "module": row["module"], "name": row["name"],
                        "kind": row["kind"], "line": row["line"],
                        "field": "compiled_line",
                        "compiled": entry["sel_line"],
                    })
            else:
                if entry["sel_line"] != row["line"]:
                    mismatches.append({
                        "module": row["module"], "name": row["name"],
                        "kind": row["kind"], "line": row["line"],
                        "field": "compiled_line",
                        "compiled": entry["sel_line"],
                    })
            if not kind_compatible(row["kind"], row["origin"], entry["kind"]):
                mismatches.append({
                    "module": row["module"], "name": row["name"],
                    "kind": row["kind"], "line": row["line"],
                    "field": "compiled_kind",
                    "compiled": entry["kind"],
                })
            try:
                stmt = compiled_statement(rec)
            except SetupError:
                stmt = None
                mismatches.append({
                    "module": row["module"], "name": row["name"],
                    "kind": row["kind"], "line": row["line"],
                    "field": "statement",
                    "reason": "missing_constructor_type",
                })
            if stmt is not None and row["statement"] != stmt:
                mismatches.append({
                    "module": row["module"], "name": row["name"],
                    "kind": row["kind"], "line": row["line"],
                    "field": "statement",
                    "inventory": row["statement"],
                    "compiled": stmt,
                })
            if row["kind"] in THEOREM_KINDS:
                expected_report = format_axioms(rec["axioms"])
                if row["axiom_report"] != expected_report:
                    mismatches.append({
                        "module": row["module"], "name": row["name"],
                        "kind": row["kind"], "line": row["line"],
                        "field": "axiom_report",
                        "inventory": row["axiom_report"],
                        "compiled": expected_report,
                    })
            elif row["axiom_report"] != "n/a":
                mismatches.append({
                    "module": row["module"], "name": row["name"],
                    "kind": row["kind"], "line": row["line"],
                    "field": "axiom_report",
                    "reason": "expected_n/a_for_non_theorem",
                    "inventory": row["axiom_report"],
                })
    mismatches.extend(ctor_errors)
    # Axiom combination breakdown over expected theorem rows (compiled facts).
    all_combos = collections.Counter()
    keyword_combos = collections.Counter()
    generated_combos = collections.Counter()
    for pos, exp in enumerate(source["expected"]):
        if exp["kind"] not in THEOREM_KINDS:
            continue
        entry = mapped_expected.get(pos)
        if entry is None:
            continue
        rec = data.get(entry["idx"])
        if rec is None:
            continue
        key = "none" if not rec["axioms"] else ",".join(rec["axioms"])
        all_combos[key] += 1
        if exp["origin"] == "declaration":
            keyword_combos[key] += 1
        else:
            generated_combos[key] += 1
    checks = {
        "account_parse": True,
        "inventory_schema": True,
        "source_modules_complete": len(source["modules"]) == EXPECTED_MODULE_COUNT,
        "inventory_rows_match_source": (len(omitted) == 0 and len(source_stale) == 0),
        "compiled_modules_present": True,
        "compiled_modules_fresh": True,
        "compiled_environment_loaded": True,
        "compiled_declarations_match_source": len(mapping_errors) == 0,
        "inventory_matches_compiled": len(stale) == len(source_stale),
        "compiled_statements_match": not any(m.get("field") == "statement" for m in mismatches),
        "compiled_axiom_reports_match": not any(m.get("field") == "axiom_report" for m in mismatches),
        "compiled_names_and_lines_match": not any(
            m.get("field") in ("name", "compiled_line", "compiled_kind", "compiled_metadata")
            for m in mismatches
        ),
        "compiled_constructors_verified": len(ctor_errors) == 0,
        "compiled_auxiliaries_classified": len(unaccounted) == 0,
        "forbidden_constructs_absent": len(source["forbidden"]) == 0,
        "allowed_axioms_only": len(violations) == 0,
        "temp_only_writes": True,
    }
    if source["forbidden"]:
        for item in source["forbidden"]:
            mismatches.append({
                "module": item["module"], "line": item["line"],
                "field": "forbidden_construct",
                "reason": item["construct"],
            })
    compiled_extra = {
        "compiled_constants": len(meta),
        "compiled_named_declarations": len(mapped_expected),
        "compiled_auxiliaries": len(aux),
        "compiled_constructors": ctor_count,
        "theorem_axiom_combinations": dict(sorted(all_combos.items())),
        "keyword_theorem_axiom_combinations": dict(sorted(keyword_combos.items())),
        "generated_theorem_axiom_combinations": dict(sorted(generated_combos.items())),
    }
    verdict = (
        not omitted_descs
        and not stale
        and not mismatches
        and not violations
        and all(checks.values())
    )
    result = {
        "schema": 1,
        "script": "account_check",
        "mode": "check",
        "verdict": "pass" if verdict else "fail",
        "compiled_verified": True,
        "counts": build_counts(rows, source, compiled_extra),
        "omitted": omitted_descs,
        "stale": stale,
        "axiom_violations": violations,
        "mismatches": mismatches,
        "checks": checks,
    }
    return result, (0 if verdict else 1)



def main(argv):
    if len(argv) < 7:
        raise SetupError("internal invocation error")
    prog, mode, pkg_root, repo_root, account_arg, workdir = argv[1:7]
    pkg_root = os.path.realpath(pkg_root)
    repo_root = os.path.realpath(repo_root)
    if account_arg == "":
        account_path = os.path.join(repo_root, "docs", "planning", "views", "account.md")
    else:
        account_path = os.path.abspath(account_arg)
    rows, account_text = parse_account_file(account_path)
    source = scan_sources(repo_root)
    if mode == "source-only":
        result, rc = run_source_only(rows, source)
    elif mode == "check":
        result, rc = run_compiled(rows, source, repo_root, workdir)
    else:
        raise SetupError(f"unknown mode {mode!r}")
    sys.stdout.write(json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False) + "\n")
    return rc
def script_main(argv):
    try:
        return main(argv)
    except SetupError as exc:
        sys.stderr.write("account_check.sh: error: " + str(exc) + "\n")
        return 2


if __name__ == "__main__":
    sys.exit(script_main(sys.argv))
PY
