#!/usr/bin/env bash
# Build Sealean.External, scan the external library and fixture Lean sources,
# stage Fixture.lean, run the declaration-contract check, the E1/E2 behavior
# rows, the axiom census, the E5 source-run fixture elaboration, the E6/E7
# contract fixture rows, the E8 partial/non-returning fixture elaboration and
# rows, and the token/import/lakefile scans with same-detector controls. The
# --docs mode
# checks README.md and
# docs/contract-interface.md tokens, exact clauses, links and deletion
# controls, with token-preserving near-miss controls.
#
# usage: check.sh [--docs | --help]
#
# Exit 0 when every check passed; 1 on a row or check failure; 2 on a usage or
# setup error. It writes only a temporary stage directory and `.lake`.
set -uo pipefail

root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root" || exit 2

usage() {
  cat <<'EOF'
usage: check.sh [--docs | --help]
  (no args)  build Sealean.External, run same-detector scan controls, scan for
             sorry and forbidden tokens and imports, stage Fixture.lean,
             ContractFixture.lean, SourceRunFixture.lean and
             PartialFixture.lean, run DeclarationCheck.lean contracts,
             ExternalRun.lean, ContractRun.lean, RetentionRun.lean and
             PartialRun.lean rows, the axiom census, and the E5 source-run
             fixture elaboration
  --docs     require README.md and docs/contract-interface.md to state the
             recorded tokens, clauses and links with deletion controls and
             token-preserving near-miss controls
  --help     show this message
EOF
}

mode=default
case "${1:-}" in
  --help|-h)
    [ $# -eq 1 ] || { usage >&2; exit 2; }
    usage
    exit 0
    ;;
  --docs)
    [ $# -eq 1 ] || { usage >&2; exit 2; }
    mode=docs
    ;;
  "")
    ;;
  *)
    usage >&2
    exit 2
    ;;
esac

export LEAN_NUM_THREADS=1

if [ "$mode" = docs ]; then
  normalize_ws() {
    local s
    s=$(printf '%s' "$1" | tr '[:space:]' ' ' | tr -s ' ')
    s=${s# }
    s=${s% }
    printf '%s' "$s"
  }

  missing_tokens() {
    local text=$1
    shift
    local tok
    local miss=()
    for tok in "$@"; do
      if [[ "$text" != *"$tok"* ]]; then
        miss+=("$tok")
      fi
    done
    local IFS=' '
    printf '%s' "${miss[*]}"
  }

  missing_literals() {
    local norm_text=$1
    shift
    local literal norm_literal
    local miss=()
    for literal in "$@"; do
      norm_literal=$(normalize_ws "$literal")
      if [[ "$norm_text" != *"$norm_literal"* ]]; then
        miss+=("$literal")
      fi
    done
    local IFS=$'\n'
    printf '%s' "${miss[*]}"
  }

  docs_tokens=(
    Sealean.External
    ExternalInputs
    SliceInputs
    LayoutRegistry
    shippedRegistry
    LayoutRegistry.extend
    pinnedSliceProgram
    readPinnedSlice
    importCandidate
    OpaquePrimitive
    declareOpaque
    addOpaque
    ExternContract.Realized
    AssumptionId
    TrustLabel
    TrustBoundary
    trustBoundary
    NamedAssumption
    SingleThreadTheorem
    AllMaximalSourceRunsReturn
    CReturns
    ComposedResult
    composeExternal
    checkProgramWith
    checkProgramWithExtern
    ProgramTypingWithExtern
    inferProgramWithExtern
    translateUnitWithExtern
    pinnedSliceProgramWithExtern
    readPinnedSliceWithExtern
    candidateProgramWithExtern
    importCandidateWithExtern
    readExternalPinnedSlice
    importExternalCandidate
    CallStepAdmissible
    SStepAssumed
    SRunWith
    SHaltsToWith
    SDivergesWith
    CReturnsWith
    AllMaximalSourceRunsReturnWith
    SingleThreadTheoremWith
    ComposedResultWith
    composeExternalWith
    composedWith_single_thread
    composedWith_assumption_visible
    composedWith_assumption_post
    composedWith_modeled_no_assumption
    composedWith_opaque_no_transition
    composedWith_boundary_assumptions
    registry_eq
    boundary_eq
    assumption_registered
    README.md
    docs/contract-interface.md
    tests/external/check.sh
    propext
    Classical.choice
    Quot.sound
    concurrency
    thread
    weak
    memory
    runtime
    assumption
    compiler
    Sealean.C.Source.SourceRun
    sResumeFun
    sResumeRetFun
    SResume_iff_sResumeFun
    SResumeRet_iff_sResumeRetFun
    sStepFun
    SStep_iff_sStepFun
    sStepFun_none_iff
    SStep_deterministic
    sRunFun
    SRunN_iff_sRunFun
    SRunN_deterministic
    sRunFun_none_succ
    sRunFun_terminal_succ
    sRunFun_terminal_no_later
    SHaltsTo_deterministic
    SDiverges_not_halts
    spinFunc
    spinProg
    spin_diverges
    spin_not_halts
    CFaults
    CFaultsWith
    SequentialContract
    SequentialContract.Satisfies
    SequentialContract.SatisfiesWith
    SequentialContract.toSingleThreadTheorem
    SequentialContract.toSingleThreadTheoremWith
    NonReturningPrimitive
    PartialPrimitive
    declareNonReturning
    declarePartial
    addNonReturning
    addPartial
    PartialNamedAssumption
    PartialSequentialContract
    PartialSequentialContract.Satisfies
    PartialSequentialContract.SatisfiesWith
    PartialSingleThreadTheoremWith
    PartialComposedResultWith
    composeExternalPartialWith
    NonReturningCall
    SReachesNonReturningWith
    AbortsWith
    PartialRealized
    NonReturning
    modeledPartial
    externExecWith_modeledPartial_post
    no_ssStepAssumed_of_nonReturningCall
    trustBoundary_modeledPartial_mem
    PartialFixture.lean
    PartialRun.lean
    e8-panic-declaration
    e8-guard-unreachable
    e8-partial-outcome
    e8-modeled-partial
    e8-opaque-partial
    e8-trust-boundary
    Footprint
    agreesOutside
    composed_contract?
    composed_contract_post?
    composed_contract_footprint?
    composedWith_contract?
    composedWith_contract_post?
    composedWith_contract_footprint?
    SourceRunFixture.lean
    ContractFixture.lean
    ContractRun.lean
    RetentionRun.lean
    e5-source-run-lemmas
    e6-contract-clauses
    e6-f1-legacy-normalization
    e6-f2-registry-normalization
    e7-legacy-retention
    e7-registry-retention
    e7-default-compatibility
  )
  readme_tokens=(
    Sealean.External
    docs/contract-interface.md
    tests/external/check.sh
    ExternalInputs
    OpaquePrimitive
    SingleThreadTheorem
    NamedAssumption
    TrustBoundary
    concurrency
    thread
    weak
    memory
    runtime
    assumption
    compiler
  )
  docs_clauses=(
    '`Sealean.External` is the stable downstream contract interface for external proof layers.'
    '`ExternalInputs.toSliceInputs` converts them unchanged to `Sealean.C.Source.SliceInputs` for `readPinnedSlice` and the `pinnedSliceProgram` command.'
    '`declareOpaque` lowers it to an ordinary opaque `ExternEntry` through the existing `mkOpaque` constructor.'
    '`composed_single_thread` returns the supplied theorem;'
    'The evidence requires each named assumption to name an opaque registry entry whose contract, id and trust label agree with the assumption.'
    '`SingleThreadTheorem` has no concurrency premise and no concurrency conclusion, and this interface adds no thread, weak-memory, atomic, `volatile` or runtime semantics or dependency.'
    'Opaque primitive contracts remain assumptions: `ExternContract.Realized` is an explicit caller hypothesis, the primitive is neither proved nor executed by SeaLean, and the trust-boundary metadata records the assumption without discharging it.'
    'No compiler, lowering, LLVM, ABI, machine-code or C-source correspondence is claimed; the admitted-C frontend remains trusted and unchanged.'
    'Source-pinned and candidate C helpers calling declared opaque primitive names translate through the registry-aware C-text route (`translateUnitWithExtern`, `pinnedSliceProgramWithExtern`/`readPinnedSliceWithExtern`, `candidateProgramWithExtern`/`importCandidateWithExtern`, exposed downstream as `readExternalPinnedSlice` and `importExternalCandidate`) with no manually constructed `.externCall` AST.'
    '`SStepAssumed R s o` is `SStepWith R s o ∧ CallStepAdmissible R s o`.'
    '`CReturnsWith` and `AllMaximalSourceRunsReturnWith` carry the same existence, terminal-uniqueness, fault-freedom and non-divergence conjuncts as `CReturns` and `AllMaximalSourceRunsReturn`, over `SHaltsToWith`/`SRunWith`/`SDivergesWith`; the relation itself claims no determinism.'
    'The `registry_eq`, `boundary_eq`, `assumption_registered` and `assumption_visible` fields are type-level invariants of the public structure: every public `ComposedResultWith R` construction binds `registry = R`, `boundary = trustBoundary R`, and every carried assumption to a matching opaque entry in `R`, so a structure literal cannot pair a theorem over `R` with a different registry or boundary or with an assumption absent from `R`.'
    'The evidence requires each named assumption to name an opaque entry in `R` whose contract, id and trust label agree with the assumption.'
    'Legacy `translateUnitWith`/`translateUnit` still resolve calls through `libSig` alone.'
    "No automatic proof of an imported body's \`SingleThreadTheorem\` is claimed"
    'The JSON-free source-run and determinism vocabulary in `Sealean.C.Source.SourceRun` is reachable through `Sealean.External` without importing the internal Compose module, with unchanged names and statements for `sResumeFun`, `sResumeRetFun`, `SResume_iff_sResumeFun`, `SResumeRet_iff_sResumeRetFun`, `sStepFun`, `SStep_iff_sStepFun`, `sStepFun_none_iff`, `SStep_deterministic`, `sRunFun`, `SRunN_iff_sRunFun`, `SRunN_deterministic`, `sRunFun_none_succ`, `sRunFun_terminal_succ`, `sRunFun_terminal_no_later`, `SHaltsTo_deterministic`, `SDiverges_not_halts`, `spinFunc`, `spinProg`, `spin_diverges` and `spin_not_halts`, and new source-fault predicates `CFaults` and `CFaultsWith`.'
    '`SequentialContract` carries `pre : List Val → Mem → Prop`, `post : List Val → Mem → Val → Mem → Prop`, `footprint : Sealean.Contracts.Footprint`, `faults : List Fault` and `assumptions : List (String × AssumptionId)`: `faults` lists the permitted fault outcomes with an empty list meaning fault-free, and every assumption pair is required visible in `(trustBoundary R).assumptions`.'
    '`SequentialContract.Satisfies` requires, for every precondition-satisfying call, a returning run with `CReturns`, the contract postcondition, heap agreement outside the footprint via `agreesOutside`, every `CFaults` outcome among `c.faults`, and every contract assumption visible in `(trustBoundary R).assumptions`; `SequentialContract.SatisfiesWith` is the registry-aware analogue over `AllMaximalSourceRunsReturnWith` and `CFaultsWith` with the same postcondition, footprint, fault and assumption clauses.'
    '`SequentialContract.toSingleThreadTheorem` has signature `(hs : c.Satisfies R p entry) (hf : c.faults = []) : SingleThreadTheorem p entry c.pre` and derives the legacy theorem using `SHaltsTo_deterministic` and `SDiverges_not_halts` with the empty fault list discharging fault freedom.'
    '`SequentialContract.toSingleThreadTheoremWith` has signature `(hs : c.SatisfiesWith R p entry) : SingleThreadTheoremWith R p entry c.pre`; the registry-aware relation remains relational without a determinism claim, and its total return/fault-uniqueness clause is carried by `AllMaximalSourceRunsReturnWith`.'
    '`ComposedResult` and `ComposedResultWith` carry an optional `contract : Option SequentialContract := none` field, `composeExternal` and `composeExternalWith` accept an optional trailing `(contract : Option SequentialContract := none)` argument, and the accessors `composed_contract?`, `composed_contract_post?`, `composed_contract_footprint?`, `composedWith_contract?`, `composedWith_contract_post?` and `composedWith_contract_footprint?` expose the supplied contract and its `post` and `footprint` metadata; omitting the argument yields `none`, a supplied contract retains its postcondition and footprint, and existing positional calls and existing accessors remain unchanged.'
    'The external checks include `tests/external/SourceRunFixture.lean` (`e5-source-run-lemmas`), `ContractFixture.lean`/`ContractRun.lean` (`e6-contract-clauses`, `e6-f1-legacy-normalization`, `e6-f2-registry-normalization`, `3 passed, 0 failed`), `RetentionRun.lean` (`e7-legacy-retention`, `e7-registry-retention`, `e7-default-compatibility`, `3 passed, 0 failed`), the declaration and axiom census over the contract theorems, and the unchanged E1-E4 `13 passed, 0 failed`, E5, E3 `3 passed, 0 failed`/`e3-check` and `--docs` rows.'
    'The sequential contract records permitted faults and required assumptions as metadata only: it does not prove or discharge a fault clause beyond the stated `Satisfies`/`SatisfiesWith` predicates, and it makes no registry-aware determinism claim beyond the relational `AllMaximalSourceRunsReturnWith` clause.'
    '`ExternContract` carries a defaulted non-returning predicate `aborts : List Val → Mem → Prop := fun _ _ => False`; the default declares no aborting input, so every existing contract literal and the unchanged `ExternContract.Realized` statement keep their meaning.'
    '`ExternEntry.modeledPartial` carries a contract with trust label `.modeled`, a transition `exec : List Val → Mem → Except Fault ExternRun`, and a `sound` proof partitioning every precondition-satisfying call into `exec args m = .ok .aborts` with `c.aborts args m` and no returning post witness, or a returning post witness with `¬ c.aborts args m`.'
    '`modeledPartial_shape` states that a modeled-partial entry has `exec? = none`, `assumptionId? = none` and `toKernel = none`, and `modeledPartial_partialRealized` derives the contract'"'"'s `PartialRealized` predicate from its soundness premise'
    '`NonReturningCall R s` records such a state for an opaque or modeled-partial entry, `no_ssStepAssumed_of_nonReturningCall` proves `¬ SStepAssumed R s o` for every outcome, `SReachesNonReturningWith R` inductively records an admissible run ending at a `NonReturningCall`, and `AbortsWith R p entry args m` states that some run of the named entry reaches it.'
    '`PartialSequentialContract.Satisfies` requires, for every precondition-satisfying call, either a returning run with `CReturns`, the contract postcondition, heap agreement outside the footprint via `agreesOutside`, every `CFaults` outcome among `c.faults`, and every contract assumption visible in `(trustBoundary R).assumptions`, or `AbortsWith R p entry args m` with every `CFaultsWith` outcome among `c.faults` and the same assumption visibility.'
    '`PartialComposedResultWith R p entry Admits post` has fields `single_thread : PartialSingleThreadTheoremWith R p entry Admits post`, `inputs : ExternalInputs`, `registry : ExternRegistry` with `registry_eq : registry = R`, `boundary : TrustBoundary` with `boundary_eq : boundary = trustBoundary R`, `assumptions : List PartialNamedAssumption`, `assumption_registered`, and `assumption_visible`, plus an optional `contract : Option PartialSequentialContract := none`.'
    'A `PartialNamedAssumption` carries `name : String`, `id : AssumptionId`, `contract : ExternContract`, `partialRealized : contract.PartialRealized` and `trust : contract.trust = .assumed id`'
    'No runtime, OS, signal, exception, longjmp or abort semantics is added.'
    'runs `PartialRun.lean` for the six E8 rows (`e8-panic-declaration`, `e8-guard-unreachable`, `e8-partial-outcome`, `e8-modeled-partial`, `e8-opaque-partial`, `e8-trust-boundary`) requiring `6 passed, 0 failed`'
  )
  readme_clauses=(
    '`Sealean.External` is the stable downstream contract interface for external proof layers.'
    'through `ExternalInputs` (converted unchanged to `SliceInputs`), declares an opaque primitive with `OpaquePrimitive`, imports a small admitted body through the existing pinned-slice or candidate entry points, and consumes and composes the body'\''s sequential `SingleThreadTheorem` with `NamedAssumption` values and `TrustBoundary` metadata through `composeExternal`.'
    'Opaque primitives are Lean-level contracts carrying an explicit assumption id and an explicit `ExternContract.Realized` hypothesis; the interface records assumptions and never discharges them.'
    'It adds no new dependency and no concurrency, thread, weak-memory, atomic or runtime semantics, and no compiler, lowering, ABI or C-source correspondence is claimed; its partial and non-returning contract vocabulary extends only the sequential model with declared-abort and partial outcomes.'
    'Source-pinned or candidate C helpers calling declared opaque primitives translate through the registry-aware C-text route (`pinnedSliceProgramWithExtern`, `candidateProgramWithExtern`, `readExternalPinnedSlice`, `importExternalCandidate`) with no manual `.externCall` AST construction, and the registry-aware external surface (`SingleThreadTheoremWith`, `ComposedResultWith`, `composeExternalWith`) consumes that semantics while keeping named assumptions visible in the trust boundary.'
  )
  readme_links=(
    '[docs/contract-interface.md](docs/contract-interface.md)'
    '[tests/external/check.sh](tests/external/check.sh)'
  )

  check_docs_page() {
    local page=$1
    shift
    local tokens=("$@")
    local clauses=()
    local links=()
    case "$page" in
      docs/contract-interface.md)
        clauses=("${docs_clauses[@]}")
        ;;
      README.md)
        clauses=("${readme_clauses[@]}")
        links=("${readme_links[@]}")
        ;;
    esac
    if [ ! -f "$page" ]; then
      echo "FAIL docs-coverage: cannot read $page" >&2
      exit 1
    fi
    local text
    text=$(cat "$page") || {
      echo "FAIL docs-coverage: cannot read $page" >&2
      exit 1
    }
    local missing
    missing=$(missing_tokens "$text" "${tokens[@]}")
    if [ -n "$missing" ]; then
      echo "FAIL docs-coverage: $page is missing ${missing}" >&2
      exit 1
    fi
    local first=${tokens[0]}
    local cut=${text//"$first"/}
    local cut_missing
    cut_missing=$(missing_tokens "$cut" "${tokens[@]}")
    if [ "$cut_missing" != "$first" ]; then
      echo "FAIL docs-coverage: $page deletion control reported [${cut_missing}], expected [$first]" >&2
      exit 1
    fi
    local norm_text
    norm_text=$(normalize_ws "$text")
    local missing_clauses
    missing_clauses=$(missing_literals "$norm_text" "${clauses[@]}")
    if [ -n "$missing_clauses" ]; then
      echo "FAIL docs-coverage: $page is missing required clauses:" >&2
      printf '%s\n' "$missing_clauses" >&2
      exit 1
    fi
    if [ "${#links[@]}" -gt 0 ]; then
      local missing_links
      missing_links=$(missing_literals "$norm_text" "${links[@]}")
      if [ -n "$missing_links" ]; then
        echo "FAIL docs-coverage: $page is missing required markdown links:" >&2
        printf '%s\n' "$missing_links" >&2
        exit 1
      fi
    fi
  }

  docs_controls_ok=1
  for page in docs/contract-interface.md README.md; do
    if [ "$page" = docs/contract-interface.md ]; then
      page_tokens=("${docs_tokens[@]}")
      page_clauses=("${docs_clauses[@]}")
      needle='Source-pinned and candidate C helpers calling declared opaque primitive names translate through the registry-aware C-text route (`translateUnitWithExtern`, `pinnedSliceProgramWithExtern`/`readPinnedSliceWithExtern`, `candidateProgramWithExtern`/`importCandidateWithExtern`, exposed downstream as `readExternalPinnedSlice` and `importExternalCandidate`) with no manually constructed `.externCall` AST.'
      replacement='Source-pinned and candidate C helpers calling declared opaque primitive names require manually constructed `.externCall` AST instead of the registry-aware C-text route (`translateUnitWithExtern`, `pinnedSliceProgramWithExtern`/`readPinnedSliceWithExtern`, `candidateProgramWithExtern`/`importCandidateWithExtern`, exposed downstream as `readExternalPinnedSlice` and `importExternalCandidate`).'
    else
      page_tokens=("${readme_tokens[@]}")
      page_clauses=("${readme_clauses[@]}")
      needle='Source-pinned or candidate C helpers calling declared opaque primitives translate through the registry-aware C-text route (`pinnedSliceProgramWithExtern`, `candidateProgramWithExtern`, `readExternalPinnedSlice`, `importExternalCandidate`) with no manual `.externCall` AST construction, and the registry-aware external surface (`SingleThreadTheoremWith`, `ComposedResultWith`, `composeExternalWith`) consumes that semantics while keeping named assumptions visible in the trust boundary.'
      replacement='Source-pinned or candidate C helpers calling declared opaque primitives do not translate through the registry-aware C-text route (`pinnedSliceProgramWithExtern`, `candidateProgramWithExtern`, `readExternalPinnedSlice`, `importExternalCandidate`) and require manual `.externCall` AST construction, and the registry-aware external surface (`SingleThreadTheoremWith`, `ComposedResultWith`, `composeExternalWith`) does not consume that semantics and drops named assumptions from the trust boundary.'
    fi
    if [ ! -f "$page" ]; then
      echo "FAIL docs-controls: cannot read $page" >&2
      docs_controls_ok=0
      continue
    fi
    page_text=$(cat "$page") || {
      echo "FAIL docs-controls: cannot read $page" >&2
      docs_controls_ok=0
      continue
    }
    norm_page=$(normalize_ws "$page_text")
    norm_needle=$(normalize_ws "$needle")
    near_miss=$(PAGE_TEXT="$norm_page" NEEDLE="$norm_needle" REPLACEMENT="$replacement" awk '
      BEGIN {
        p = ENVIRON["PAGE_TEXT"]
        n = ENVIRON["NEEDLE"]
        r = ENVIRON["REPLACEMENT"]
        i = index(p, n)
        if (i == 0) { print "__NEEDLE_NOT_FOUND__"; exit 0 }
        printf "%s", substr(p, 1, i - 1) r substr(p, i + length(n))
      }')
    if [ "$near_miss" = "__NEEDLE_NOT_FOUND__" ]; then
      echo "FAIL docs-controls: near-miss anchor not found in $page" >&2
      docs_controls_ok=0
      continue
    fi
    near_miss_missing=$(missing_tokens "$near_miss" "${page_tokens[@]}")
    if [ -n "$near_miss_missing" ]; then
      echo "FAIL docs-controls: near-miss for $page dropped required tokens: $near_miss_missing" >&2
      docs_controls_ok=0
    fi
    near_miss_clauses_missing=$(missing_literals "$(normalize_ws "$near_miss")" "${page_clauses[@]}")
    if [ -z "$near_miss_clauses_missing" ]; then
      echo "FAIL docs-controls: near-miss for $page passed the clause check" >&2
      docs_controls_ok=0
    fi
  done
  page='docs/contract-interface.md'
  needle='`SequentialContract.Satisfies` requires, for every precondition-satisfying call, a returning run with `CReturns`, the contract postcondition, heap agreement outside the footprint via `agreesOutside`, every `CFaults` outcome among `c.faults`, and every contract assumption visible in `(trustBoundary R).assumptions`; `SequentialContract.SatisfiesWith` is the registry-aware analogue over `AllMaximalSourceRunsReturnWith` and `CFaultsWith` with the same postcondition, footprint, fault and assumption clauses.'
  replacement='`SequentialContract.Satisfies` does not require a returning run with `CReturns`, the contract postcondition, heap agreement outside the footprint via `agreesOutside`, or every `CFaults` outcome among `c.faults`, and ignores every contract assumption outside `(trustBoundary R).assumptions`; `SequentialContract.SatisfiesWith` is not the registry-aware analogue over `AllMaximalSourceRunsReturnWith` and `CFaultsWith` with the same postcondition, footprint, fault and assumption clauses.'
  if [ ! -f "$page" ]; then
    echo "FAIL docs-controls: cannot read $page" >&2
    docs_controls_ok=0
  else
    page_text=$(cat "$page") || {
      echo "FAIL docs-controls: cannot read $page" >&2
      docs_controls_ok=0
      page_text=
    }
    if [ -n "$page_text" ]; then
      norm_page=$(normalize_ws "$page_text")
      norm_needle=$(normalize_ws "$needle")
      near_miss=$(PAGE_TEXT="$norm_page" NEEDLE="$norm_needle" REPLACEMENT="$replacement" awk '
        BEGIN {
          p = ENVIRON["PAGE_TEXT"]
          n = ENVIRON["NEEDLE"]
          r = ENVIRON["REPLACEMENT"]
          i = index(p, n)
          if (i == 0) { print "__NEEDLE_NOT_FOUND__"; exit 0 }
          printf "%s", substr(p, 1, i - 1) r substr(p, i + length(n))
        }')
      if [ "$near_miss" = "__NEEDLE_NOT_FOUND__" ]; then
        echo "FAIL docs-controls: near-miss anchor not found in $page" >&2
        docs_controls_ok=0
      else
        near_miss_missing=$(missing_tokens "$near_miss" "${docs_tokens[@]}")
        if [ -n "$near_miss_missing" ]; then
          echo "FAIL docs-controls: sequential-contract near-miss for $page dropped required tokens: $near_miss_missing" >&2
          docs_controls_ok=0
        fi
        near_miss_clauses_missing=$(missing_literals "$(normalize_ws "$near_miss")" "${docs_clauses[@]}")
        if [ -z "$near_miss_clauses_missing" ]; then
          echo "FAIL docs-controls: sequential-contract near-miss for $page passed the clause check" >&2
          docs_controls_ok=0
        fi
      fi
    fi
  fi
  if [ "$docs_controls_ok" -eq 1 ]; then
    echo "PASS docs-controls"
  else
    exit 1
  fi

  check_docs_page docs/contract-interface.md "${docs_tokens[@]}"
  check_docs_page README.md "${readme_tokens[@]}"
  echo "PASS docs-coverage"
  exit 0
fi

if [ -z "${LAKE:-}" ] && [ -x "${HOME}/.elan/bin/lake" ]; then
  LAKE="${HOME}/.elan/bin/lake"
else
  LAKE=${LAKE:-lake}
fi
export LAKE

stage=$(mktemp -d) || exit 2
trap 'rm -rf "$stage"' EXIT

mkdir -p "$stage/leanlib" "$stage/controls"

if ! "$LAKE" build Sealean.External; then
  exit 2
fi

library_lean=(
  Sealean/External.lean
  Sealean/External/Inputs.lean
  Sealean/External/Contract.lean
  Sealean/External/Compose.lean
)
owned_lean=(
  "${library_lean[@]}"
  tests/external/Fixture.lean
  tests/external/OpaqueFixture.lean
  tests/external/SourceRunFixture.lean
  tests/external/ContractFixture.lean
  tests/external/ContractRun.lean
  tests/external/RetentionRun.lean
  tests/external/PartialFixture.lean
  tests/external/PartialRun.lean
  tests/external/DeclarationCheck.lean
  tests/external/Run.lean
  tests/external/AxiomCheck.lean
)
for f in "${owned_lean[@]}" tests/external/fixtures/body.c.i \
    tests/external/fixtures/panic_helper.c.i \
    tests/external/external.contract.md tests/external/partial.contract.md \
    tests/external/check.sh; do
  if [ ! -f "$f" ]; then
    echo "setup: missing $f" >&2
    exit 2
  fi
done

status=0

# The source with `--` line comments and nested `/- -/` block comments removed,
# so a prose mention of a scan token cannot be read as a declaration.
code_only() {
  awk '
    BEGIN { depth = 0 }
    {
      line = $0; out = ""; i = 1
      while (i <= length(line)) {
        two = substr(line, i, 2)
        if (depth > 0) {
          if (two == "/-") { depth++; i += 2; continue }
          if (two == "-/") { depth--; i += 2; continue }
          i++; continue
        }
        if (two == "--") { break }
        if (two == "/-") { depth++; i += 2; continue }
        out = out substr(line, i, 1); i++
      }
      print out
    }' "$1"
}

sorry_scan_file() {
  code_only "$1" | grep -nE '(^|[^A-Za-z0-9_])sorry([^A-Za-z0-9_]|$)' || true
}

forbidden_scan_file() {
  code_only "$1" | grep -nE \
    '(^|[^A-Za-z0-9_])(IO|ST|Task|Thread|unsafe|native_decide|thread|atomic|volatile|concurrency|concurrent|runtime|mutex|race|Mutex|Atomic|Volatile|Concurrency|Concurrent|Runtime|Race)([^A-Za-z0-9_]|$)' || true
}

manual_ast_scan_file() {
  code_only "$1" | grep -nE \
    '(^|[^A-Za-z0-9_])(externCall|funcs[[:space:]]*:=|Program[[:space:]]*\.[[:space:]]*mk)([^A-Za-z0-9_]|$)' \
    || true
}

library_import_hits() {
  awk '/^[[:space:]]*import[[:space:]]/ {
      if ($0 !~ /^[[:space:]]*import[[:space:]]+(Sealean\.|Lean($|\.))/) print NR ":" $0
    }' "$1"
}

fixture_imports_of() {
  grep -E '^[[:space:]]*import[[:space:]]' "$1" | sed 's/^[[:space:]]*//; s/[[:space:]]*$//' || true
}

lakefile_scan() {
  local f=$1
  if grep -nEi '(^|[^A-Za-z0-9_])(require|git|url|rev|dependency|dependencies)([^A-Za-z0-9_]|$)' "$f" >/dev/null 2>&1; then
    return 1
  fi
  if ! grep -Fq 'globs = ["Sealean", "Sealean.*"]' "$f" >/dev/null 2>&1; then
    return 1
  fi
  return 0
}

census=(
  Sealean.External.declareOpaque_shape
  Sealean.External.addOpaque_assumptions
  Sealean.External.addOpaque_lookup
  Sealean.External.trustBoundary_assumptions
  Sealean.External.trustBoundary_opaque_mem
  Sealean.External.modeled_entry_no_assumption
  Sealean.External.opaque_entry_no_transition
  Sealean.External.trustBoundary_modeled_mem
  Sealean.External.NamedAssumption.trust_label
  Sealean.External.NamedAssumption.assumption_id?
  Sealean.External.NamedAssumption.post
  Sealean.External.composed_single_thread
  Sealean.External.composed_assumption_visible
  Sealean.External.composed_assumption_post
  Sealean.External.composed_modeled_no_assumption
  Sealean.External.composed_opaque_no_transition
  ExternalBody_check
  ExternalBody_typed
  ExternalBody_mutant_check
  ExternalBody_mutant_typed
  ExternalBody_mutation
  ExternalBody_single_thread
  externalOpaqueAdd_trust
  externalOpaqueAdd_realized
  externalOpaqueAddEntry_shape
  externalRegistry_assumptions_eq
  externalComposed_single_thread_eq
  externalComposed_inputs_eq
  externalComposed_registry_eq
  externalComposed_boundary_eq
  externalComposed_assumptions_eq
  externalComposedBoundaryAssumptions
  externalNamedAssumptionFacts
  externalNamedAssumptionPost
  externalComposedPostWitness
  externalAccessorFacts
  Sealean.C.Source.ssStepAssumed_of_step
  Sealean.C.Source.ssStepAssumed_admissible
  Sealean.C.Source.ssStepAssumed_iff_sStepWith_of_not_externCall
  Sealean.C.Source.callStepAdmissible_opaque_iff
  Sealean.C.Source.callStepAdmissible_opaque_witness
  Sealean.C.Source.no_fault_ssStepAssumed_of_opaque_witness
  Sealean.C.Source.ssStepAssumed_of_externOpaque
  Sealean.External.composedWith_single_thread
  Sealean.External.composedWith_assumption_visible
  Sealean.External.composedWith_assumption_post
  Sealean.External.composedWith_modeled_no_assumption
  Sealean.External.composedWith_opaque_no_transition
  Sealean.External.composedWith_boundary_assumptions
  ExternalOpaqueBody_check
  ExternalOpaqueBody_typed
  ExternalOpaqueBody_mutant_check
  ExternalOpaqueBody_mutant_typed
  ExternalOpaqueBody_mutation
  opaqueAdd_trust
  opaqueAdd_realized
  opaqueRegistry_assumptions_eq
  ExternalOpaqueBody_returns_undef_heap
  ExternalOpaqueBody_single_thread
  opaqueComposed_boundary_eq
  opaqueComposed_assumptions_eq
  opaqueComposed_registry_eq
  opaqueComposed_single_thread_eq
  opaqueComposed_single_thread_claim
  opaqueComposed_assumption_visible
  opaqueComposed_named_assumption_in_boundary
  opaqueComposed_boundary_assumptions
  opaqueComposed_assumption_post
  opaqueComposed_modeled_no_assumption
  opaqueComposed_opaque_no_transition
  Sealean.External.SequentialContract.toSingleThreadTheorem
  Sealean.External.SequentialContract.toSingleThreadTheoremWith
  contractOpaqueAdd_trust
  contractOpaqueRegistry_assumptions_eq
  ContractBody_returns_undef_heap
  ContractBody_no_faults
  ContractBody_frame
  contractBodyFaults_empty
  contractBodyAssumptions_visible
  contractBodyAssumptions_pair
  contractBodyAssumptions_nonempty
  contractBodySatisfies
  contractBodySingleThread
  ContractOpaqueHelper_returns_undef_heap
  ContractOpaqueHelper_no_faults
  ContractOpaqueHelper_frame
  contractHelperFaults_empty
  contractHelperAssumptions_visible
  contractHelperAssumptions_pair
  contractHelperAssumptions_nonempty
  contractHelperSatisfiesWith
  contractHelperSingleThreadWith
  ContractBody_check
  ContractBody_typed
  ContractBody_mutant_check
  ContractBody_mutant_typed
  ContractBody_mutation
  ContractOpaqueHelper_check
  ContractOpaqueHelper_typed
  ContractOpaqueHelper_mutant_check
  ContractOpaqueHelper_mutant_typed
  ContractOpaqueHelper_mutation
  contractOpaqueAdd_realized
  contractLegacySupplied_retention
  contractRegistrySupplied_retention
  contractLegacyDefault_compatibility
  contractRegistryDefault_compatibility
  Sealean.C.Source.not_realized_of_post_false
  Sealean.C.Source.nonReturning_not_realized
  Sealean.C.Source.partialRealized_of_nonReturning
  Sealean.C.Source.modeledPartial_shape
  Sealean.C.Source.modeledPartial_partialRealized
  Sealean.C.Source.mkNonReturningOpaque_nonReturning
  Sealean.C.Source.mkNonReturningOpaque_not_realized
  Sealean.C.Source.mkPartialOpaque_partialRealized
  Sealean.C.Source.mkPartialModeled_partialRealized
  Sealean.C.Source.mkNonReturningModeled_partialRealized
  Sealean.C.Source.mkNonReturningModeled_not_realized
  Sealean.External.trustBoundary_modeledPartial_mem
  Sealean.C.Source.externExecWith_modeledPartial_post
  Sealean.C.Source.ssStepAssumed_of_externModeledPartial
  Sealean.C.Source.no_ssStepAssumed_of_nonReturningCall
  Sealean.External.declareNonReturning_shape
  Sealean.External.declareNonReturning_nonReturning
  Sealean.External.declareNonReturning_not_realized
  Sealean.External.declareNonReturning_trustBoundary_mem
  Sealean.External.addNonReturning_assumptions
  Sealean.External.declarePartial_shape
  Sealean.External.declarePartial_partialRealized
  Sealean.External.declarePartial_trustBoundary_mem
  Sealean.External.addPartial_assumptions
  Sealean.External.PartialNamedAssumption.trust_label
  Sealean.External.PartialNamedAssumption.assumption_id?
  Sealean.External.PartialNamedAssumption.outcome
  Sealean.External.PartialSequentialContract.toPartialSingleThreadTheorem
  Sealean.External.PartialSequentialContract.toPartialSingleThreadTheoremWith
  Sealean.External.composedPartialWith_single_thread
  Sealean.External.composedPartialWith_assumption_visible
  Sealean.External.composedPartialWith_assumption_outcome
  Sealean.External.composedPartialWith_boundary_assumptions
  partialPanic_nonReturning
  partialPanic_not_realized
  partialRegistry_assumptions_eq
  PartialPanicHelper_check
  PartialPanicHelper_typed
  PartialPanicHelper_mutant_check
  PartialPanicHelper_mutant_typed
  PartialPanicHelper_mutation
  PartialPanicHelper_guard_unreachable
  PartialPanicHelper_guarded_returns
  PartialPanicHelper_partial_satisfies
  PartialPanicHelper_partial_outcome
  PartialModeledEntry_partialRealized
  PartialModeledEntry_not_realized
  PartialModeledEntry_returns_ok
  partialOpaqueEntry_partialRealized
  partialOpaqueEntry_not_realized
  partialOpaqueEntry_shape
  partialOpaqueRegistry_assumptions_eq
  partialOpaqueEntry_assumption_visible
  partialOpaqueAssumption_returning_input
  partialOpaqueAssumption_abort_input
  partialComposed_boundary_assumptions
  partialComposed_assumption_visible
  partialComposed_assumption_outcome
)

# Check one axiom census report against the expected declaration names.
axiom_census_check() {
  local report=$1
  shift
  local expected=("$@")
  local ok=1
  local name count line names_part part ax
  for name in "${expected[@]}"; do
    count=$(grep -cF "'${name}'" <<<"$report" || true)
    if [ "$count" -ne 1 ]; then
      echo "FAIL axioms-${name}: expected exactly one report, found $count" >&2
      ok=0
    fi
  done
  while IFS= read -r line; do
    names_part=${line#*\[}
    names_part=${names_part%\]}
    IFS=',' read -ra parts <<<"$names_part"
    for part in "${parts[@]}"; do
      ax=$(printf '%s' "$part" | tr -d '[:space:]')
      case "$ax" in
        ""|propext|Classical.choice|Quot.sound) ;;
        *)
          echo "FAIL axioms: unexpected axiom '${ax}' in: ${line}" >&2
          ok=0
          ;;
      esac
    done
  done < <(grep "depends on axioms:" <<<"$report" || true)
  if grep -q "sorryAx" <<<"$report"; then
    echo "FAIL axioms: sorryAx present" >&2
    ok=0
  fi
  [ "$ok" -eq 1 ]
}

# Same-detector controls run before the absence scans are trusted.
mkdir -p "$stage/controls"
printf 'theorem bad : True := by sorry\n' > "$stage/controls/sorry_hit.lean"
printf '%s\n' '-- sorry' '/- sorry -/' > "$stage/controls/sorry_comment.lean"
if [ -n "$(sorry_scan_file "$stage/controls/sorry_hit.lean")" ] \
    && [ -z "$(sorry_scan_file "$stage/controls/sorry_comment.lean")" ]; then
  echo "PASS control-sorry-scan"
else
  echo "FAIL control-sorry-scan: synthetic sorry hit or comment-only control behaved unexpectedly" >&2
  status=1
fi

printf 'unsafe def bad : IO Unit := pure ()\n' > "$stage/controls/forbidden_hit.lean"
printf 'theorem good : True := trivial\n' > "$stage/controls/forbidden_clean.lean"
if [ -n "$(forbidden_scan_file "$stage/controls/forbidden_hit.lean")" ] \
    && [ -z "$(forbidden_scan_file "$stage/controls/forbidden_clean.lean")" ]; then
  echo "PASS control-forbidden-scan"
else
  echo "FAIL control-forbidden-scan: synthetic forbidden token or clean declaration behaved unexpectedly" >&2
  status=1
fi

printf '%s\n' 'def bad : Program := { funcs := [{ name := "helper", ret := .void, params := [], body := SStmt.externCall "external_opaque_add" [] none }] }' \
  > "$stage/controls/e4_manual_hit.lean"
printf '%s\n' 'def clean : Nat := 1' > "$stage/controls/e4_manual_clean.lean"
printf '%s\n' '-- externCall' '/- externCall -/' > "$stage/controls/e4_manual_comment.lean"
if [ -n "$(manual_ast_scan_file "$stage/controls/e4_manual_hit.lean")" ] \
    && [ -z "$(manual_ast_scan_file "$stage/controls/e4_manual_clean.lean")" ] \
    && [ -z "$(manual_ast_scan_file "$stage/controls/e4_manual_comment.lean")" ]; then
  echo "PASS control-e4-manual-ast-scan"
else
  echo "FAIL control-e4-manual-ast-scan: synthetic manual-AST hit or clean/comment controls behaved unexpectedly" >&2
  status=1
fi

printf 'import Foo\n' > "$stage/controls/import_bad.lean"
printf '%s\n' 'import Sealean.External' 'import Lean' > "$stage/controls/import_ok.lean"
printf '%s\n' 'import Sealean.External' 'import Foo' > "$stage/controls/fixture_bad.lean"
printf 'import Sealean.External\n' > "$stage/controls/fixture_ok.lean"
if [ -n "$(library_import_hits "$stage/controls/import_bad.lean")" ] \
    && [ -z "$(library_import_hits "$stage/controls/import_ok.lean")" ] \
    && [ "$(fixture_imports_of "$stage/controls/fixture_bad.lean")" != "import Sealean.External" ] \
    && [ "$(fixture_imports_of "$stage/controls/fixture_ok.lean")" = "import Sealean.External" ]; then
  echo "PASS control-import-scan"
else
  echo "FAIL control-import-scan: synthetic import controls behaved unexpectedly" >&2
  status=1
fi

printf '%s\n' '[[require]]' 'name = "dep"' 'globs = ["Sealean", "Sealean.*"]' > "$stage/controls/lakefile_require.toml"
printf '%s\n' 'globs = ["Sealean", "Sealean.*", "Other"]' > "$stage/controls/lakefile_globs.toml"
if ! lakefile_scan "$stage/controls/lakefile_require.toml" \
    && ! lakefile_scan "$stage/controls/lakefile_globs.toml" \
    && lakefile_scan lakefile.toml; then
  echo "PASS control-lakefile-dependency-scan"
else
  echo "FAIL control-lakefile-dependency-scan: synthetic lakefile or real lakefile.toml behaved unexpectedly" >&2
  status=1
fi

clean_axioms=$(printf '%s\n' \
  "'Decl.a' depends on axioms: [propext, Classical.choice, Quot.sound]" \
  "'Decl.b' depends on axioms: [propext]")
unexpected_axioms=$(printf '%s\n' \
  "'Decl.a' depends on axioms: [propext]" \
  "'Decl.b' depends on axioms: [propext, mysteryAx]")
sorry_axioms=$(printf '%s\n' \
  "'Decl.a' depends on axioms: [sorryAx]" \
  "'Decl.b' depends on axioms: [propext]")
missing_axioms=$(printf '%s\n' "'Decl.a' depends on axioms: [propext]")
duplicate_axioms=$(printf '%s\n' \
  "'Decl.a' depends on axioms: [propext]" \
  "'Decl.a' depends on axioms: [propext]" \
  "'Decl.b' depends on axioms: [propext]")
if axiom_census_check "$clean_axioms" Decl.a Decl.b >/dev/null 2>&1 \
    && ! axiom_census_check "$unexpected_axioms" Decl.a Decl.b >/dev/null 2>&1 \
    && ! axiom_census_check "$sorry_axioms" Decl.a Decl.b >/dev/null 2>&1 \
    && ! axiom_census_check "$missing_axioms" Decl.a Decl.b >/dev/null 2>&1 \
    && ! axiom_census_check "$duplicate_axioms" Decl.a Decl.b >/dev/null 2>&1; then
  echo "PASS control-axiom-census"
else
  echo "FAIL control-axiom-census: a synthetic census report was classified unexpectedly" >&2
  status=1
fi

sorry_hits=0
for f in "${owned_lean[@]}"; do
  hits=$(sorry_scan_file "$f")
  if [ -n "$hits" ]; then
    echo "FAIL sorry-scan: sorry in $f" >&2
    printf '%s\n' "$hits" | sed "s|^|$f:|" >&2
    sorry_hits=1
  fi
done
if [ "$sorry_hits" -eq 0 ]; then
  echo "PASS sorry-scan"
else
  status=1
fi

scan_lean=("${library_lean[@]}" tests/external/Fixture.lean tests/external/OpaqueFixture.lean \
  tests/external/SourceRunFixture.lean tests/external/ContractFixture.lean \
  tests/external/PartialFixture.lean)
forbidden_hits=0
for f in "${scan_lean[@]}"; do
  hits=$(forbidden_scan_file "$f")
  if [ -n "$hits" ]; then
    echo "FAIL forbidden-scan: forbidden token in $f" >&2
    printf '%s\n' "$hits" | sed "s|^|$f:|" >&2
    forbidden_hits=1
  fi
done

import_hits=0
for f in "${library_lean[@]}"; do
  bad=$(library_import_hits "$f")
  if [ -n "$bad" ]; then
    echo "FAIL import-scan: import outside Sealean/Lean in $f" >&2
    printf '%s\n' "$bad" | sed "s|^|$f:|" >&2
    import_hits=1
  fi
done
fixture_imports=$(fixture_imports_of tests/external/Fixture.lean)
if [ "$fixture_imports" != "import Sealean.External" ]; then
  echo "FAIL import-scan: Fixture.lean must import only Sealean.External (got: ${fixture_imports:-none})" >&2
  import_hits=1
fi
opaque_fixture_imports=$(fixture_imports_of tests/external/OpaqueFixture.lean)
if [ "$opaque_fixture_imports" != "import Sealean.External" ]; then
  echo "FAIL import-scan: OpaqueFixture.lean must import only Sealean.External (got: ${opaque_fixture_imports:-none})" >&2
  import_hits=1
fi
source_run_fixture_imports=$(fixture_imports_of tests/external/SourceRunFixture.lean)
if [ "$source_run_fixture_imports" != "import Sealean.External" ]; then
  echo "FAIL import-scan: SourceRunFixture.lean must import only Sealean.External (got: ${source_run_fixture_imports:-none})" >&2
  import_hits=1
fi
contract_fixture_imports=$(fixture_imports_of tests/external/ContractFixture.lean)
if [ "$contract_fixture_imports" != "import Sealean.External" ]; then
  echo "FAIL import-scan: ContractFixture.lean must import only Sealean.External (got: ${contract_fixture_imports:-none})" >&2
  import_hits=1
fi
partial_fixture_imports=$(fixture_imports_of tests/external/PartialFixture.lean)
if [ "$partial_fixture_imports" != "import Sealean.External" ]; then
  echo "FAIL import-scan: PartialFixture.lean must import only Sealean.External (got: ${partial_fixture_imports:-none})" >&2
  import_hits=1
fi
if [ "$forbidden_hits" -eq 0 ] && [ "$import_hits" -eq 0 ]; then
  echo "PASS forbidden-scan"
else
  status=1
fi

e4_ast_hits=$(manual_ast_scan_file tests/external/OpaqueFixture.lean)
if [ -z "$e4_ast_hits" ]; then
  echo "PASS e4-no-manual-externcall-ast"
else
  echo "FAIL e4-no-manual-externcall-ast: manual AST construction in tests/external/OpaqueFixture.lean" >&2
  printf '%s\n' "$e4_ast_hits" | sed "s|^|tests/external/OpaqueFixture.lean:|" >&2
  status=1
fi

e8_ast_hits=$(manual_ast_scan_file tests/external/PartialFixture.lean)
if [ -z "$e8_ast_hits" ]; then
  echo "PASS e8-no-manual-externcall-ast"
else
  echo "FAIL e8-no-manual-externcall-ast: manual AST construction in tests/external/PartialFixture.lean" >&2
  printf '%s\n' "$e8_ast_hits" | sed "s|^|tests/external/PartialFixture.lean:|" >&2
  status=1
fi

if lakefile_scan lakefile.toml; then
  echo "PASS lakefile-dependency-scan"
else
  echo "FAIL lakefile-dependency-scan: lakefile.toml adds a dependency or changes the module globs" >&2
  status=1
fi

fixture_ok=1
if ! "$LAKE" env lean -R tests/external \
    -o "$stage/leanlib/Fixture.olean" \
    -i "$stage/leanlib/Fixture.ilean" \
    tests/external/Fixture.lean; then
  echo "FAIL fixture: Fixture.lean failed to elaborate" >&2
  fixture_ok=0
  status=1
else
  echo "PASS fixture"
fi

e4_fixture_ok=1
if ! "$LAKE" env lean -R tests/external \
    -o "$stage/leanlib/OpaqueFixture.olean" \
    -i "$stage/leanlib/OpaqueFixture.ilean" \
    tests/external/OpaqueFixture.lean; then
  echo "FAIL e4-fixture: OpaqueFixture.lean failed to elaborate" >&2
  e4_fixture_ok=0
  status=1
else
  echo "PASS e4-fixture"
fi

if ! "$LAKE" env lean -R tests/external \
    -o "$stage/leanlib/SourceRunFixture.olean" \
    -i "$stage/leanlib/SourceRunFixture.ilean" \
    tests/external/SourceRunFixture.lean; then
  echo "FAIL e5-source-run-lemmas: SourceRunFixture.lean failed to elaborate" >&2
  status=1
else
  echo "PASS e5-source-run-lemmas"
fi

e6_fixture_ok=1
if ! "$LAKE" env lean -R tests/external \
    -o "$stage/leanlib/ContractFixture.olean" \
    -i "$stage/leanlib/ContractFixture.ilean" \
    tests/external/ContractFixture.lean; then
  echo "FAIL e6-fixture: ContractFixture.lean failed to elaborate" >&2
  e6_fixture_ok=0
  status=1
else
  echo "PASS e6-fixture"
fi

e8_fixture_ok=1
if ! "$LAKE" env lean -R tests/external \
    -o "$stage/leanlib/PartialFixture.olean" \
    -i "$stage/leanlib/PartialFixture.ilean" \
    tests/external/PartialFixture.lean; then
  echo "FAIL e8-fixture: PartialFixture.lean failed to elaborate" >&2
  e8_fixture_ok=0
  status=1
else
  echo "PASS e8-fixture"
fi

fixtures_ok=1
if [ "$fixture_ok" -eq 0 ] || [ "$e4_fixture_ok" -eq 0 ]; then
  fixtures_ok=0
fi
all_fixtures_ok=1
if [ "$fixtures_ok" -eq 0 ] || [ "$e6_fixture_ok" -eq 0 ] \
    || [ "$e8_fixture_ok" -eq 0 ]; then
  all_fixtures_ok=0
fi

lean_path="$stage/leanlib:$("$LAKE" env printenv LEAN_PATH)"

if [ "$all_fixtures_ok" -eq 1 ]; then
  if ! decl_out=$(LEAN_PATH="$lean_path" "$LAKE" env lean \
      tests/external/DeclarationCheck.lean 2>&1); then
    printf '%s\n' "$decl_out"
    echo "FAIL declaration-contract: DeclarationCheck.lean failed to elaborate" >&2
    status=1
  else
    printf '%s\n' "$decl_out"
    if ! printf '%s' "$decl_out" | grep -Fq -- "PASS declaration-contract"; then
      echo "FAIL declaration-contract: expected output containing PASS declaration-contract" >&2
      status=1
    fi
  fi
fi

if [ "$fixtures_ok" -eq 1 ]; then
  rows_out=$(LEAN_PATH="$lean_path" "$LAKE" env lean --run tests/external/Run.lean 2>&1)
  rows_rc=$?
  printf '%s\n' "$rows_out"
  if [ "$rows_rc" -eq 2 ]; then
    exit 2
  elif [ "$rows_rc" -ne 0 ]; then
    status=1
  fi
  if ! printf '%s' "$rows_out" | grep -q '^PASS e1-'; then
    echo "FAIL rows-coverage: expected at least one PASS e1- row" >&2
    status=1
  fi
  if ! printf '%s' "$rows_out" | grep -q '^PASS e2-'; then
    echo "FAIL rows-coverage: expected at least one PASS e2- row" >&2
    status=1
  fi
  e4_rows_ok=1
  for row in e4-opaque-body-route e4-single-thread-theorem \
      e4-trust-boundary-visibility e4-composed-accessors; do
    if ! printf '%s' "$rows_out" | grep -qx "PASS ${row}"; then
      e4_rows_ok=0
    fi
  done
  if [ "$e4_rows_ok" -eq 0 ] \
      || ! printf '%s' "$rows_out" | grep -qx "13 passed, 0 failed"; then
    echo "FAIL rows-coverage: expected PASS e4-opaque-body-route, PASS e4-single-thread-theorem, PASS e4-trust-boundary-visibility, PASS e4-composed-accessors and 13 passed, 0 failed" >&2
    status=1
  fi
fi

if [ "$e6_fixture_ok" -eq 1 ]; then
  e6_rows_out=$(LEAN_PATH="$lean_path" "$LAKE" env lean --run \
    tests/external/ContractRun.lean 2>&1)
  e6_rows_rc=$?
  printf '%s\n' "$e6_rows_out"
  if [ "$e6_rows_rc" -eq 2 ]; then
    exit 2
  elif [ "$e6_rows_rc" -ne 0 ]; then
    status=1
  fi
  e6_rows_ok=1
  for row in e6-contract-clauses e6-f1-legacy-normalization \
      e6-f2-registry-normalization; do
    if ! printf '%s' "$e6_rows_out" | grep -qx "PASS ${row}"; then
      e6_rows_ok=0
    fi
  done
  if [ "$e6_rows_ok" -eq 0 ] \
      || ! printf '%s' "$e6_rows_out" | grep -qx "3 passed, 0 failed"; then
    echo "FAIL e6-rows-coverage: expected PASS e6-contract-clauses, PASS e6-f1-legacy-normalization, PASS e6-f2-registry-normalization and 3 passed, 0 failed" >&2
    status=1
  fi
fi

if [ "$e6_fixture_ok" -eq 1 ]; then
  e7_rows_out=$(LEAN_PATH="$lean_path" "$LAKE" env lean --run \
    tests/external/RetentionRun.lean 2>&1)
  e7_rows_rc=$?
  printf '%s\n' "$e7_rows_out"
  if [ "$e7_rows_rc" -eq 2 ]; then
    exit 2
  elif [ "$e7_rows_rc" -ne 0 ]; then
    status=1
  fi
  e7_rows_ok=1
  for row in e7-legacy-retention e7-registry-retention \
      e7-default-compatibility; do
    if ! printf '%s' "$e7_rows_out" | grep -qx "PASS ${row}"; then
      e7_rows_ok=0
    fi
  done
  if [ "$e7_rows_ok" -eq 0 ] \
      || ! printf '%s' "$e7_rows_out" | grep -qx "3 passed, 0 failed"; then
    echo "FAIL e7-rows-coverage: expected PASS e7-legacy-retention, PASS e7-registry-retention, PASS e7-default-compatibility and 3 passed, 0 failed" >&2
    status=1
  fi
fi

if [ "$e8_fixture_ok" -eq 1 ]; then
  e8_rows_out=$(LEAN_PATH="$lean_path" "$LAKE" env lean --run \
    tests/external/PartialRun.lean 2>&1)
  e8_rows_rc=$?
  printf '%s\n' "$e8_rows_out"
  if [ "$e8_rows_rc" -eq 2 ]; then
    exit 2
  elif [ "$e8_rows_rc" -ne 0 ]; then
    status=1
  fi
  e8_rows_ok=1
  for row in e8-panic-declaration e8-guard-unreachable e8-partial-outcome \
      e8-modeled-partial e8-opaque-partial e8-trust-boundary; do
    if ! printf '%s' "$e8_rows_out" | grep -qx "PASS ${row}"; then
      e8_rows_ok=0
    fi
  done
  if [ "$e8_rows_ok" -eq 0 ] \
      || ! printf '%s' "$e8_rows_out" | grep -qx "6 passed, 0 failed"; then
    echo "FAIL e8-rows-coverage: expected PASS e8-panic-declaration, PASS e8-guard-unreachable, PASS e8-partial-outcome, PASS e8-modeled-partial, PASS e8-opaque-partial, PASS e8-trust-boundary and 6 passed, 0 failed" >&2
    status=1
  fi
fi

if [ "$all_fixtures_ok" -eq 1 ]; then
  if ! ax_out=$(LEAN_PATH="$lean_path" "$LAKE" env lean \
      tests/external/AxiomCheck.lean 2>&1); then
    printf '%s\n' "$ax_out"
    echo "FAIL axioms: AxiomCheck.lean failed to elaborate" >&2
    status=1
  else
    printf '%s\n' "$ax_out"
    if axiom_census_check "$ax_out" "${census[@]}"; then
      echo "PASS axioms"
    else
      status=1
    fi
  fi
fi

e3_out=$(bash tests/external/check-e3.sh 2>&1)
e3_rc=$?
printf '%s\n' "$e3_out"
if [ "$e3_rc" -eq 2 ]; then
  exit 2
elif [ "$e3_rc" -ne 0 ]; then
  echo "FAIL e3-check: check-e3.sh exited $e3_rc" >&2
  status=1
else
  echo "PASS e3-check"
fi

exit "$status"
