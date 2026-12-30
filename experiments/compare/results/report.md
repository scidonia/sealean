# Measured comparison report: CTT and Iris/sequential-ReLoC views

This report records the measured comparison axes, proof and cost records,
known limits and feasibility observations for the two views over the shared
SeaLean C comparison package `experiments/compare/`. The shared objects are
the five frozen statements, the source bindings of the frozen C fixtures, the
31-row differential corpus, the coverage map and the committed environment and
pilot records. The CTT view is in `Compare/CTT`; the Iris/sequential-ReLoC view
is in `Compare/Iris`; correspondence and falsification are in
`Compare/Results` and `Compare/Checks`.

All numbers below are derived from this tree and its committed records, not
copied from the differing per-page declaration censuses. In particular, some
arm pages count public declarations using page-local conventions that include
or omit generated admission theorems; the axes here use the stated source and
compiled scope and state where a different scope is counted separately.

## 1. Measured axes: definitions and derivation sources

| Axis | Definition used here | Derivation source |
| --- | --- | --- |
| Module count | `.lean` modules under `experiments/compare/Compare/` (root `Sealean` and package-only files excluded) | source tree file list; 38 modules |
| Line count | `wc -l` over those 38 module files, comments and blank lines included | source tree; 52,857 lines total |
| Named declarations | All named top-level declarations in the 38 modules, both public and private: source keyword declarations plus command-generated and deriving-generated named constants; anonymous `example` commands and standard Lean infrastructure auxiliaries are counted separately | comment/string-stripped source scan cross-checked against the compiled Compare environment; 3,166 inventory rows = 3,010 keyword + 117 command + 39 deriving; 6,232 compiled constants = 3,166 named rows + 3,066 auxiliaries; 117 constructors; 9 anonymous examples |
| Theorem/lemma count | Named theorem rows = source `theorem`/`lemma` keyword declarations + `candidateProgram`-generated `_check`/`_typed` theorems | source scan and compiled check; 2,230 theorem rows = 2,152 keyword (987 public, 1,165 private) + 78 command-generated (39 `_check` + 39 `_typed`, all public). All theorem rows: 1,065 public, 1,165 private. Distinct from `#print axioms` directive counts and from the 135 theorem-type rows |
| Axiom counts | Axiom declarations in Compare sources; allowed set of compiled theorem dependencies; exact compiled axiom combinations over all 2,230 theorem rows | source scan and compiled check; 0 `axiom` declarations; allowed set `{propext, Classical.choice, Quot.sound}`; no `sorryAx`; combinations in section 2.2; `#print axioms` directives: `Compare/Checks` 98, `Compare/CTT/Checks` 124, `Compare/Iris/Checks` 123; `theorem-types.tsv` has 135 rows |
| Corpus counts | Differential manifest rows and C files; frozen fixture digests; freeze manifest rows; bound complete units and admission witnesses | `c/differential/rows.tsv` 31 rows; 32 differential C files (31 cases + `driver.c`); 39 `.c` files under `experiments/compare/c/`; 7 frozen fixture files with SHA-256 digests in `shift-baseline.json` and `c/README.md`; `freeze-manifest.tsv` 45 rows = 44 required + 1 optional absent; 4 complete bound units (`w0Prog`, `w1Prog`, `w2ShiftProg`, `w2RingProg`), 5 admission witnesses (`w0_admission`, `w1_admission`, `w1_two_admission`, `w2Shift_admission`, `w2Ring_admission`), and 2 exact W2 concatenation assemblies (`w2_shift.c = shift_impl.c + client.c`, `w2_ring.c = ring_impl.c + client.c`) |
| Example counts | Worked example modules under `Examples/`; anonymous `example` commands; documented workload shapes | 4 worked example modules: `Compare/CTT/Examples/W0.lean`, `Compare/CTT/Examples/W1.lean`, `Compare/Iris/Examples/W0.lean`, `Compare/Iris/Examples/W1.lean` (2 per arm; W1 covers `transfer_one` and `transfer_two`; no W2 `Examples` modules; W2 proofs live under `Fifo/`); 9 anonymous `example` commands, all in `Compare/Shared/Differential.lean`; documented W0 (owned word plus sentinel), W1 (one- and two-unit transfer), W2 (Shift and Ring FIFO with shared client) |

The compiled cross-check of the declaration inventory reports 38 modules and
3,166 rows matching compiled constants with zero omitted, stale, mismatched or
axiom-violating entries. The source scan and the compiled check agree on every
count. Across all 38 modules, 39 `candidateProgram` commands (35 in Shared, 3
in CTT, 1 in Iris) each emit a named reducible program definition plus a
kernel-checked `_check` theorem and `_typed` theorem, giving 117 command rows;
39 `deriving` clauses emit 39 instance rows (Shared 29, CTT 4, Iris 6).
Standard Lean auxiliaries (3,066 constants: constructors, recursors,
projections, equation/match lemmas and anonymous proof helpers) are excluded
from the 3,166 named rows but counted by the compiled check; the 117
constructors are verified as compiled structure auxiliaries.

## 2. Measured comparison axes

### 2.1 Modules, lines and declaration rows by layer

| Layer | Modules | Lines | Rows | Theorem rows | Def-family rows | Public rows | Private rows |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Shared (`Compare.Shared*`) | 8 | 2,353 | 364 | 185 | 179 | 334 | 30 |
| CTT (`Compare.CTT*`) | 12 | 21,220 | 1,243 | 899 | 344 | 612 | 631 |
| Iris (`Compare.Iris*`) | 15 | 28,255 | 1,475 | 1,077 | 398 | 705 | 770 |
| Results (`Compare.Results*`) | 2 | 508 | 39 | 28 | 11 | 39 | 0 |
| Checks (`Compare.Checks`) | 1 | 521 | 45 | 41 | 4 | 45 | 0 |
| **Total** | **38** | **52,857** | **3,166** | **2,230** | **936** | **1,735** | **1,431** |

All counts are public/private/0 protected. By origin, the 3,166 rows are 3,010
`declaration` rows + 117 `command` rows + 39 `deriving` rows:

| Layer | Keyword declaration | Command | Deriving | Theorem rows (public/private) |
| --- | ---: | ---: | ---: | --- |
| Shared | 230 | 105 | 29 | 170 / 15 |
| CTT | 1,230 | 9 | 4 | 377 / 522 |
| Iris | 1,466 | 3 | 6 | 449 / 628 |
| Results | 39 | 0 | 0 | 28 / 0 |
| Checks | 45 | 0 | 0 | 41 / 0 |
| **Total** | **3,010** | **117** | **39** | **1,065 / 1,165** |

The 3,010 keyword declarations split into 2,152 theorem/lemma rows (987 public,
1,165 private) and 858 keyword def-family rows (592 public, 266 private; `def` 782 = 516 public
+ 266 private, `abbrev` 5, `structure` 42, `inductive` 15, `instance` 14). The 936 total
def-family rows include 39 command program definitions and 39 deriving
instances, all public: 670 public and 266 private. All 3,166 rows by kind:
`theorem` 2,230, `def` 821, `instance` 53, `structure` 42, `inductive` 15,
`abbrev` 5; 0 `axiom`, 0 `class`, 0 `opaque`. Visibility over all rows: 1,735
public = 1,579 public keyword (987 theorem + 592 def-family) + 117 command + 39
deriving; 1,431 private = 1,165 theorem + 266 def-family; 0 protected.

### 2.2 Axiom counts and combinations

The 38 Compare sources contain 0 `axiom` declarations and no `sorry`, `admit`
or `native_decide`. Every theorem's compiled dependency lies in the allowed
set `{propext, Classical.choice, Quot.sound}` with no `sorryAx`. The exact
compiled axiom combinations across all 2,230 theorem rows are:

| Compiled axiom combination | All theorem rows | Keyword theorems | Generated theorems | Shared | CTT | Iris | Results | Checks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| none | 244 | 244 | 0 | 51 | 112 | 81 | 0 | 0 |
| `propext` | 513 | 474 | 39 | 71 | 203 | 239 | 0 | 0 |
| `propext,Quot.sound` | 220 | 181 | 39 | 48 | 88 | 82 | 1 | 1 |
| `propext,Classical.choice,Quot.sound` | 1,253 | 1,253 | 0 | 15 | 496 | 675 | 27 | 40 |

The 78 generated theorem rows split into 39 with `propext` and 39 with
`propext,Quot.sound`. `#print axioms` directives are counted separately:
98 in `Compare/Checks.lean` (84 public declarations in Results+Checks plus 14
arm targets), 124 in `Compare/CTT/Checks.lean` (119 public theorems plus 5
proof-bearing interface definitions), and 123 in
`Compare/Iris/Checks.lean` (118 public theorems plus 5 proof-bearing interface
definitions). The theorem-type table
[`theorem-types.tsv`](environment/theorem-types.tsv) has 135 rows.

### 2.3 Corpus and example footprint

The C surface under `experiments/compare/c/` has 39 `.c` files: 32 differential
files (31 case files plus `driver.c`) and 7 fixture/workload files (`w0.c`,
`w1.c`, `w2/shift_impl.c`, `w2/ring_impl.c`, `w2/client.c`, `w2/w2_shift.c`,
`w2/w2_ring.c`). The seven frozen fixture files have byte counts and SHA-256
digests in [`c/README.md`](../c/README.md) and
[`shift-baseline.json`](environment/shift-baseline.json); the two W2 complete
units are exact byte concatenations of the implementation file and the shared
`client.c` (1,940 bytes and 1,966 bytes). The W2 workload therefore has five C
fixture files (two implementations, shared client, two assembled complete
units) and two assembly rules. The differential manifest
[`rows.tsv`](../c/differential/rows.tsv) has 31 data rows. The freeze manifest
[`freeze-manifest.tsv`](environment/freeze-manifest.tsv) has 45 rows: 44
required files with SHA-256 digests and one optional
`Compare/CTT/IrisBridge.lean` row with digest `-` (absent from the tree). Four
worked example modules and nine anonymous `example` commands are counted as in
section 1; the W0, W1 and W2 workloads are documented in [Statements and
source bindings](../../../docs/planning/views/statements.md) and the
[C fixtures](../c/README.md).

## 3. Shared C semantics, coverage and differential results

The five frozen shared statements are defined in
`Compare/Shared/Statements.lean` (`Verified` at line 23, `Run` at line 30,
`RelatedInputs` at line 37, `RelatedOutputs` at line 45, `RelatedRuns` at line
59) and documented in [Statements and source
bindings](../../../docs/planning/views/statements.md) (lines 73-270):

- `Verified p entry c`: empty `c.faults` and `c.assumptions`, satisfaction of
  the sequential contract under the empty registry, and the full memory/fault
  frame `ContractFrame` (returning runs stay within the contract footprint;
  permitted faults are in `c.faults`); the single-thread theorem is derived
  (`Verified.toSingleThreadTheorem`).
- `Run p entry args m r`: the returning run `CReturns` plus
  `AllMaximalSourceRunsReturn`, with the documented redundant `CReturns`
  conjunct tied by `Run.iff_allMaximal`.
- `RelatedInputs D₁ D₂ R a m₁ b m₂`: both placements valid in their own heap
  and the public input relation `R`; private block identity, offset and layout
  may differ.
- `RelatedOutputs D₁ D₂ S decode a m₁ r b m₂ t`: equal decoded results
  `decode r.v = decode t.v`, the public output relation `S`, and each side's
  end memory confined to its own placement write footprint.
- `RelatedRuns p q left right R S decode`: universal quantification over both
  placement descriptors, a frame `F` disjoint from both write footprints and
  all related inputs, producing both `Run` witnesses, `RelatedOutputs`, and
  confinement to each write footprint union `F`.

The source-binding trust boundaries are explicit in
[Statements](../../../docs/planning/views/statements.md) (lines 46-72): (1) the
frontend (`Sealean/C/Frontend/Translate.lean`, `Sealean/C/Source/Candidate.lean`,
`Sealean/C/Source/PinnedSlice.lean`) is trusted to parse, translate and check
the admitted C bytes, with `candidateProgram` elaborating `importCandidate`
over the exact `include_str` bytes and emitting kernel-checked `_check` and
`_typed` theorems; (2) the emitted `Program` terms (`w0Prog`, `w1Prog`,
`w2ShiftProg`, `w2RingProg`) are kernel-checked and pinned by admission,
signature, lookup, shape and census theorems; (3) execution by an external C
compiler is a separate boundary and no compiler, lowering or LLVM
correspondence is claimed. The admitted C fixture fragment is the one recorded
in [C fixtures](../c/README.md): each complete unit declares a leading
`typedef unsigned int uint32_t;` (no prelude types are supplied), and the
fixtures use no `#include`, macros, structs, storage classes (including
`static`), `declCell`, `declArray`, `externCall` or `*p` pointer indirection;
every pointer read and write uses indexing.

The differential harness is documented in [Differential harness and
coverage](../../../docs/planning/views/differential.md) and implemented in
`Compare/Shared/Coverage.lean`, `Compare/Shared/Differential.lean`,
`scripts/differential.sh`, `c/differential/rows.tsv`, `c/differential/driver.c`
and `c/differential/runner.lean`. It compares the Lean source evaluator and
pinned gcc 16.2.0 and clang 21.1.8 on normal return values, declared manifest
block bytes and trapped fault classes. The closed divergence vocabulary is
seven tokens (`agree`, `return-value-mismatch`, `memory-mismatch`,
`fault-class-mismatch`, `lean-fault-compiler-return`,
`lean-return-compiler-trap`, `compiler-observation-unclassified`), defined in
`Compare/Shared/Differential.lean:96` and documented at [Differential
§4](../../../docs/planning/views/differential.md) (lines 453-564). The positive
control on the 31-row corpus reports `31 passed, 0 failed`; the negative
control mutates `ret_add.c` (`return a[0] + n;` to `return a[0] + n + 1;`) and
reports `ret-add` as `return-value-mismatch` on both gcc and clang with
`30 passed, 1 failed` ([Differential §2
controls](../../../docs/planning/views/differential.md)). Of the 31 rows, 20
normal rows agree exactly across Lean, gcc and clang and 11 fault rows cover
all 10 `Fault` constructors reachable from admitted C source (three trapped
rows agree; eight fault-return rows report `lean-fault-compiler-return`, and
compiler returns on undefined, unspecified or implementation-defined rows are
recorded observations only, not compared when the Lean side faults).

Coverage is kernel-checked in `Compare/Shared/Coverage.lean` and documented at
[Differential §5](../../../docs/planning/views/differential.md) (lines
644-891). All 16 `Fault` constructors are listed (`allFaults_complete`,
`Coverage.lean:78`): 10 are reachable and linked to corpus rows, and 6 are
unreachable from admitted C source with equivalent-exposure checks and
extension obligations (`Fault.invalidCast`, `unboundVariable`,
`breakOutsideLoop`, `continueOutsideLoop`, `addressOfLocal`, `badChunk`). The
eight syntax maps cover 65 constructors in `STy`, `SUnOp`, `SArithOp`,
`SShiftOp`, `SCmpOp`, `SExpr`, `SLValue` and `SStmt`; 7 syntax constructors
are uncovered (`SExpr.fieldLoad`, `addrOfField`, `decay`, `memcmp`,
`bswap32`, `offsetofField`, `SStmt.declCell`), and `STy.struct` is covered only
through the incomplete tag-parameter row `struct-tag-param`. `ExcludedForm` has
29 constructors (`excludedForms_complete`, `Coverage.lean:414`), each with a
frontend refusal constructor and extension obligation. `allCoverageEntries`
has 81 entries (65 syntax + 16 fault); `allCoverageEntries_valid`
(`Coverage.lean:500`) and `allCorpusRowIds_covered` check all entries and every
row id.

Differential limits ([Differential
§1 and §6](../../../docs/planning/views/differential.md), lines 51-89 and
892-935): the corpus is finite and has no `malloc`/`free`/`calloc`/`realloc`
rows (they need `ExternRegistry` and a computable runner is absent), no
`declCell`/`memcmp`/`bswap32` rows (the frontend never emits them), no C
headers or preprocessor expansion, only manifest-owned blocks observed, and
only three trapped signal classes (`segv-null`, `segv-other`, `sigfpe`). It
makes no compiler, ABI, linker, machine or C-source-fidelity claim and no
theorem over all C programs.

## 4. CTT arm summary

The CTT definitions and judgement layer are in `Compare/CTT/PER.lean`,
`Compare/CTT/Proc.lean` and `Compare/CTT/Rules.lean`. `Rules.lean` defines a
statement type `CType` (`pre`, `post`, `fp`) at line 14, membership
`CType.Member` at line 19 (precondition, actual halting source evaluation to a
returned value and memory satisfying `post`, and `WithinFootprint` to `fp`),
the contract encoding `ContractOutput` at line 24, and `ContractTyping` at line
29. `Proc.lean` defines `Procedure`, `Proc` as a partial equivalence relation on
`Config` with `Proc.member_iff` reducing membership to frame disjointness, a
`Compare.Run` witness, output relation and restoration; `PER.lean` supplies the
PER vocabulary. `membership_implies_verified` (`Rules.lean:399`) is the single
route from CTT contract typing to the frozen `Compare.Verified` target, with
`run_of_halts` and `not_verified_of_fault` connecting concrete runs and faults
([W0 CTT §2](../../../docs/planning/views/w0-ctt.md), lines 97-197).

The rule catalog in `Compare/CTT/Rules.lean` is documented at [W0 CTT
§3](../../../docs/planning/views/w0-ctt.md) (lines 198-441): return
(`rule_return`), load (`rule_load`), store (`rule_store`), let (`rule_let`),
bind (`rule_bind`, `bind_first_effect_once`, `bind_dependent_example`),
consequence (`rule_consequence`), frame (`rule_frame`, `rule_frame_verified`,
`frame_preserved`), call (`rule_call`), iteration (`rule_iteration`), and
typed-client congruence (`typed_client_congruence`). Every rule is a theorem
over the existing source semantics with explicit evaluation, conversion,
addressing, chunk, memory or continuation hypotheses, and every rule has a
concrete witness theorem; proof-only helpers are private.

The loop rule is in `Compare/CTT/Loop.lean`: `LoopGhost` (line 180) supplies a
ghost-indexed invariant, a natural rank and an owned footprint, and `rule_loop`
(line 185) derives `CType.Member` at the loop state with continuation
`.seq rest .stop` from an initial invariant state, owned-footprint confinement,
total guard evaluation, a false-guard exit obligation and a true-guard
body-run obligation with decreasing rank, early return or false-guard exit.
Guard faults are terminal: `rule_loop_guard_fault` (`Loop.lean:260`) derives
the faulting loop steps and `SHaltsTo` fault outcome, and
`rule_loop_guard_fault_rejects` (`Loop.lean:265`) proves no returning
`CType.Member` at that state because faults are terminal non-returning; the
concrete witness uses the unbound variable guard. `countdown_loop_member`
(`Loop.lean:315`) and the zero/one/several witnesses instantiate the rule, and
`spin_loop_not_member` shows that divergence on the admitted `spin` program
fails the rank/exit totality premise ([W1 CTT
§2](../../../docs/planning/views/w1-ctt.md), lines 112-287). The earlier unary
rank-indexed `rule_iteration` remains public and unchanged; `rule_loop` adds
ghost state and an explicit owned footprint and does not replace it.

W0 CTT (`Compare/CTT/Examples/W0.lean`) proves the frozen `w0Prog`/`w0Contract`
target `w0_verified` for every `W0Placement`, with `w0_halts` tracing the
seven-step sequence, indexed load, arithmetic, indexed store and return,
`w0_sentinel_preserved`, `w0_frame_preserved` and `w0_nonvacuity`; typed
wrong-store and invalid-access/fault mutants are rejected ([W0 CTT
§4-§5](../../../docs/planning/views/w0-ctt.md), lines 442-688). W1 CTT
(`Compare/CTT/Examples/W1.lean`) proves `w1_one_verified` and `w1_two_verified`
by applying `rule_loop` to the frozen `w1Prog` entries, together with concrete
witnesses for zero through three units and the boundary sum, the
placement-explicit `w1_replacement` theorem (over `RelatedInputs`,
`RelatedOutputs` and `Run`), direct relational vocabulary and theorems
(`w1_direct_relational_sync`, `w1_direct_relational_pair`,
`w1_incremental_double_eq_two_single`, `w1_direct_relational_odd`,
`w1_intermediate_write_observed`) and the missing-cleanup mutant rejection
([W1 CTT §3-§5 and §7](../../../docs/planning/views/w1-ctt.md), lines 288-874
and 934-1035). W1 proof records are derivation/profile counts and semantic
step/store counts, not timing or token benchmarks.

W2 CTT (`Compare/CTT/Fifo/Abstract.lean`, `Shift.lean`, `Client.lean`,
`Ring.lean`, `Replace.lean`, `Checks.lean`) proves the abstract FIFO status
codes 0/1/2/3 and size/push/pop/transfer laws, the frozen generic client
theorem `fifo_transfer_member` and `fifo_transfer_run`, the Shift and Ring
representations and operation effects, the kernel-checked client AST identity
(`w2_client_ast_identity_check`, with identical `fifo_transfer` body and call
sites `[("fifo_size", 1), ("fifo_pop", 4), ("fifo_push", 4)]`), linked
Shift/Shift and Ring/Ring transfer results, and the layout-indexed
`PublicReplacement` relation in `Compare/CTT/Fifo/Replace.lean`
(`PublicReplacement` at line 99, `w2_fifo_replacement_all` at line 126, and the
four named ordered pairings `w2_shift_shift_replacement`,
`w2_shift_ring_replacement`, `w2_ring_shift_replacement`,
`w2_ring_ring_replacement` at lines 140-150, with reflexivity/symmetry/
transitivity and third-resource framing) ([W2 Shift CTT
§2-§5](../../../docs/planning/views/w2-shift-ctt.md), lines 199-1058; [W2 Ring
CTT §2-§6](../../../docs/planning/views/w2-ring-ctt.md), lines 225-1055). The
Ring side also proves the distinguishing-head client counterexample
(`head_client_counterexample`, `head_reading_client_violates_premise`) and the
N=3 wrong-tail mutation, full-push and empty-pop controls.

The G3 freeze in `Compare/CTT/Fifo/Client.lean` pins 28 file entries with
manifest digest `856db0b6f5b86258a553724bca0aefcbc9587b571fb1f3a02b17bbde8cb39d64`
and a 29-row combined hash
`ed73d19a91bc1ac807dbcce6b0bbb2e4606fd92e2f48d7ccfd123cd369c5a849`, with
self-excluded `Client.lean` digest
`230215b48e9150d2136d6076dc7bfa5479abeab3199bb66c454455b227c65e1f`
([W2 Shift CTT §6](../../../docs/planning/views/w2-shift-ctt.md), lines
1059-1148).

CTT axiom commitments: 0 axiom declarations; all 899 CTT theorem rows within
`{propext, Classical.choice, Quot.sound}` (none 112, `propext` 203,
`propext,Quot.sound` 88, full set 496); `Compare/CTT/Checks.lean` has 124
`#print axioms` reports covering 119 public theorems and 5 proof-bearing
interface definitions, all within the allowed set with no `sorryAx`; the
modules contain no `sorry`, `admit`, `native_decide` or `axiom`, and no CTT
module imports `Iris` or `Compare.Iris` ([W2 Ring CTT
§8](../../../docs/planning/views/w2-ring-ctt.md), lines 1167-1273; [W2 Shift
CTT §8](../../../docs/planning/views/w2-shift-ctt.md), lines 1441-1536).

## 5. Iris and sequential ReLoC arm summary

The Iris language instance is in `Compare/Iris/Language.lean`: `Obs := Empty`
(line 11), `State := Mem`, `Val := SourceResult`, and `Expr` (line 15) with
constructors `running`, `done`, `faulted`; `Expr.toSState` (line 23)
reconstructs the source state from a running expression and physical memory,
`Expr.initExpr` (line 27) builds the initial running expression, and
`ToVal` maps only `.done r` to a value. `PrimStepRel` mirrors the three
`SStep` outcomes with empty observations and no forked threads; a faulted
expression is stuck and a done expression is irreducible. The sequential
no-fork adapter and adequacy bridge are in `Compare/Iris/Adequacy.lean`
([Iris language §1-§3](../../../docs/planning/views/iris-language.md), lines
27-427): `TWPFor` (line 46) is the total weakest-precondition premise with
existential state interpretation, non-fork postcondition and pinned
number-of-laters function `fun _ => 0`; `adequate_of_TWPFor` (line 74),
`adequate_running_of_TWPFor`, `stronglyNormalizing_of_TWPFor` (line 145),
`run_of_TWPFor` (line 238) and `verified_of_TWPFor` (line 273) connect it to
strong normalization, terminal extraction, the frozen `Compare.Run` and the
frozen `Compare.Verified` target. There is no second executable language,
state model or evaluation relation.

The physical state interpretation and heap resources are in
`Compare/Iris/StateInterp.lean`, documented at [W0 Iris
§1-§2](../../../docs/planning/views/w0-iris.md) (lines 40-356). `HeapGF` adds a
per-location heap-map functor at slot 4 to the invariant/credit functors; the
physical authority is always `Mem`, while ghost state tracks the known
contents of the private footprint. `CellMapF`, `HeapMap`, `CellContents`,
`CellDomain`, `CellInitialized`, `BlockShapeAgree`, `HeapShape`,
`HeapShape2`, `cellMapOf`, `heapAuth`, `heapOwn`, `physInterp`, `physStateI`
and `StateIso` express per-byte fragments (why per-byte: W0's word and sentinel
share block 1), heap shape and owned-fragment laws. The `NotStuck` TWP rules are
in `Compare/Iris/TWP.lean` ([W0 Iris
§3](../../../docs/planning/views/w0-iris.md), lines 357-573): `StepAccess`
carries read and write footprints, `ExprReads`/`AddrReads`/`CondReads`/
`ArgsReads` give structural read witnesses, and the `twp_step_continue`,
`twp_step_return`, `twp_store`, `twp_assignLocal`, `twp_decl_ok`, `twp_call`,
`twp_loop` and frame/third-resource rules operate on the actual source steps
under `StateIso`; faults are excluded, and W0's wrong-store and concrete
read-only fault controls are rejected rather than admitted as success.

The Iris loop rule is in `Compare/Iris/Loop.lean`: `rule_loop` (line 103)
derives the `WP ... @ NotStuck` at the loop-head state from `StateIso`,
initial shape/domain/contents facts, initial invariant, total guard evaluation,
a true-guard access certificate, a false-guard resumption obligation and a
true-guard body obligation with strictly decreasing rank; `rule_loop_TWPFor`
(line 185) packages it into `TWPFor` without a new state interpretation;
`rule_loop_normalizes` extracts strong normalization and a returning
`SHaltsTo`; `rule_loop_guard_fault` (line 297) and
`rule_loop_guard_fault_not_TWPFor` (line 305) reject faulting guards as
terminal non-returning; `countdown_loop_TWPFor` and the zero/one/several
witnesses instantiate the rule, and `spin_loop_not_TWPFor` shows that `spin`'s
divergence fails total normalization ([W1 Iris
§2](../../../docs/planning/views/w1-iris.md), lines 136-505).

The sequential ReLoC adaptation is in `Compare/Iris/SpecMachine.lean` and
`Compare/Iris/Rel.lean`, documented at [Sequential ReLoC
adaptation](../../../docs/planning/views/relo-adaptation.md) (lines 32-764).
`SpecMachine` (line 107) names a program and entry; `MemIdentity` keeps left
and right configurations distinct by `SideId` even when memories agree;
`RightReachFrom` (line 38) is a sealed inductive with reflexivity only at the
genuine initial state and constructors requiring an actual `SStep` or a
positive finite `SRunN` `.step` segment; `RightToken` (line 115) carries
`initial`, `init_ok`, `config`, `reach` and `owned_agrees`; `RightToken.authority`
(line 132) projects reachability, ownership agreement and entry-lookup
initialization; `RightAdvance` has identity, checked single-step and finite-run
constructors that grow the owned footprint; `RightTerminal` requires a
reachable halting state. The return-only negative control proves no token
reaches the forged configuration (`forged_right_token_rejected`,
`unreached_right_config_rejected`), established by constructor and field
constraints rather than by convention (`retOnlyMachine`, `retOnlyInit`,
`retOnlyForged`). `RelTrace` (line 63) has return, left-step and checked
right-advance constructors; `relTrace_adequacy` extracts left/right halting
results and the right terminal reachability; `RelTraceF` supports the
access-confined frame and third framed resource; `Refines` (line 266) is a
total, deterministic, sequential, bounded judgment quantifying over related
inputs with total `Compare.Run` witnesses on both sides, initialized right
token, distinct left/right memory identity and a `RelTrace`; `refines_adequate`
and `refines_right_terminal` expose the external comparison facts.
`unary_lifting_refines` lifts unary functional specifications into `Refines`,
with `unary_lifting_compare` as the external corollary. W0/W1 instantiate
abstract operation calls through verified runs.

W0 Iris (`Compare/Iris/Examples/W0.lean`) proves `w0_TWPFor`, `w0_verified`
and `w0_witness_run` by discharging the seven actual source steps under the
physical heap interpretation, with wrong-store, read-only fault and sentinel
preservation controls ([W0 Iris §4](../../../docs/planning/views/w0-iris.md),
lines 574-794). W1 Iris (`Compare/Iris/Examples/W1.lean`) proves
`w1_one_TWPFor`, `w1_two_TWPFor`, `w1_one_verified` and `w1_two_verified` by
applying `rule_loop` to the one- and two-unit transfers, with concrete
witnesses covering zero through three units and the boundary sum, replacement
and direct stuttering/odd-case results, intermediate-write observation and the
missing-cleanup mutant ([W1 Iris
§3-§4](../../../docs/planning/views/w1-iris.md), lines 518-1162). W1 cost rows
are profile/derivation counts, not timing benchmarks.

W2 Iris (`Compare/Iris/Fifo/Abstract.lean`, `Shift.lean`, `Client.lean`,
`Ring.lean`, `Replace.lean`, `Checks.lean`) proves the abstract FIFO laws and
`FifoPackage`/`FifoClientInterface` vocabulary, Shift operation body runs and
frozen `Compare.Verified` operation targets, the shared client AST identity,
linked Shift transfer `Refines` and client compatibility, the four
operation-level Shift/Shift `Refines` theorems, and the Ring/Replace
`PublicReplacement` relation with all four ordered pairings
(`PublicReplacement` at `Compare/Iris/Fifo/Replace.lean:94`,
`w2_fifo_replacement_all` at line 121, named replacements at lines 135-145),
reflexivity/symmetry/transitivity and the existing `Compare.Iris.FramedOn` /
`third_resource_preserved` framing ([W2 Shift Iris
§2-§5](../../../docs/planning/views/w2-shift-iris.md), lines 217-1351; [W2 Ring
Iris §2-§6](../../../docs/planning/views/w2-ring-iris.md), lines 258-1211). No
FIFO theorem is stated in `TWPFor`; the FIFO results land in
`Compare.Verified`, `Refines`, `ClientSpec` and `Compare.Run`, because no
checked lifting lemma from `BodyRun`/`SRunN` to `TWPFor` exists ([W2 Shift
Iris §3](../../../docs/planning/views/w2-shift-iris.md), lines 849-865). The
distinguishing-head client counterexample and N=3 wrong-tail mutation and
control theorems are present in each arm; `Checks.lean` ascribes them.

Departures from upstream ReLoC are explicit in [Sequential ReLoC adaptation
§4](../../../docs/planning/views/relo-adaptation.md) (lines 765-866):
sequential rather than concurrent (no fork, interleaving or thread pool);
SeaLean C source semantics rather than HeapLang; side-tagged memory identity
rather than heap equality; a linear `RightToken` with sealed checked
reachability and checked `RightAdvance` certificates rather than a freely
writable ghost token or unvalidated right state; its own adequacy proof rather
than assuming upstream ReLoC adequacy; different left/right step counts with
`RelIterSim` rank-based iteration; both-sided totality and directed `Refines`;
access-confined framing with a third resource; no function pointers or opaque
helper summaries; functional lifting into `Refines`; and no upstream Rocq
reference arm or unproved HeapLang/Rocq-to-SeaLean connection ([Theory
contract](../../../docs/planning/views/iris-reloc-contract.md), lines 32-49,
96-116, 866-868 and 929-930).

The G3 freeze in `Compare/Iris/Fifo/Client.lean` pins 40 entries with manifest
digest `09d5821a072c3c0b487a1240930e2db0d83ae214808c157dff657671aef27f38`
and a 41-row combined hash
`b0a9d1309074df0312fb612c0e9f7afb00851717779ff4d9a8bfa8086458e74c`, with
self-excluded `Client.lean` digest
`32cb5bb38064274f7feb41dddf15aea86e5e76dbdc4076e36c77414e0c2504c4`
([W2 Shift Iris §6](../../../docs/planning/views/w2-shift-iris.md), lines
1352-1472). Iris axiom commitments: 0 axiom declarations; all 1,077 Iris
theorem rows within `{propext, Classical.choice, Quot.sound}` (none 81,
`propext` 239, `propext,Quot.sound` 82, full set 675);
`Compare/Iris/Checks.lean` has 123 `#print axioms` reports covering 118 public
theorems and 5 proof-bearing interface definitions, all within the allowed set
with no `sorryAx`; the modules contain no `sorry`, `admit`, `native_decide` or
`axiom`, and no Iris module imports `Compare.CTT` ([W2 Ring Iris
§8](../../../docs/planning/views/w2-ring-iris.md), lines 1403-1484; [W2 Shift
Iris §8](../../../docs/planning/views/w2-shift-iris.md), lines 1816-1929).

## 6. Correspondence and falsification

The Results/Checks layer consists of `Compare/Results/Correspondence.lean`
(263 lines), `Compare/Results/Counterexamples.lean` (245 lines) and
`Compare/Checks.lean` (521 lines), documented at [Correspondence,
falsification and final checks](../../../docs/planning/views/correspondence.md).
The public unary statement `UnaryPublic` (`Correspondence.lean:35`) says every
precondition-satisfying call has a `Compare.Run` witness with postcondition and
footprint confinement; `CommonObservation` (`Correspondence.lean:41`) says every
`Rin`-related input pair has paired `Compare.Run` witnesses with equal decoded
values. `verified_unary` (`Correspondence.lean:50`) turns the frozen
`Compare.Verified` target into `UnaryPublic`; `ctt_membership_unary`
(`Correspondence.lean:75`) and `ctt_member_unary_at` bridge CTT membership;
`iris_total_verification_unary` (`Correspondence.lean:88`) bridges Iris total
verification (`TWPFor`) to `UnaryPublic`. Binary common-observation theorems
are `ctt_binary_common_observation` (from the CTT package relation) and
`iris_binary_common_observation` (from `Refines` plus an output-relation
decoding premise), with the non-vacuity witness `common_observation_twoStmt`.

The unrestricted unary converse is refuted by `unary_converse_refuted`
(`Counterexamples.lean:91`): `twoStmtProg` returns 1 and `constTwoProg`
returns 2, both satisfy the trivial unary statement with empty footprint, and
no common-observation theorem holds under the trivial relation and integer
decoding. Positive sufficient conditions are `unary_equality_sufficient`
(`Correspondence.lean:169`), `iris_unary_lifting_common` and
`iris_refines_both_common_observation`: the input relation must imply both
preconditions and the two postconditions (or `RefinesBoth`) must imply equal
decoded results. The framing checks (`ctt_frame_dependent_sequence`,
`ctt_frame_iteration`, `iris_frame_dependent_sequence`,
`iris_frame_third_resource`, `iris_frame_iteration`, `iris_loop_access`) are
ascribed in `Compare/Checks.lean` ([Correspondence
§4-§5](../../../docs/planning/views/correspondence.md), lines 398-609).

Safety and separation counterexamples are in `Counterexamples.lean` and
documented at [Correspondence
§6](../../../docs/planning/views/correspondence.md) (lines 610-810):
`overlap_rejected` (line 124: overlapping writable regions fail `WellFormed`
and have no valid memory), `hidden_read_rejected` (line 146: a memory read
outside the declared `ExprReads` footprint is rejected by access confinement),
`restoration_write_rejected` (line 200: a store changes a cell, so every
`StepAccess` for that step includes it in `writes`, via
`stepAccess_writes_covers_change`), `forged_token_rejected` (line 212: no
right token reaches the forged return-only configuration or carries a
`RightTerminal` witness), and `spin_total_correctness_refuted` (line 223:
`spinProg` passes `checkProgram`, is an admitted entry state, diverges by
`SDiverges`, and is refuted in `Compare.Verified`, CTT `ContractTyping` and
Iris `TWPFor`). The three categories are separated: semantic counterexamples
above, syntactic/admission rejection in `check_syntactic_rejection`
(`Checks.lean:400`: `callStuckProg` and `unresolvedProg` fail `checkProgram`,
and the head-reading client body differs from the frozen client body in both
arms), and unbounded divergence in `check_divergence_separation`
(`Checks.lean:410`: `spinProg` is accepted, diverges and has no halting
outcome), with no wall-clock timeout used as evidence.

`Compare/Checks.lean` ascribes each arm to one frozen statement for five
same-frozen-statement pairs: `twoStmt_verified`, `w0_verified`,
`w1_one_verified`, `w1_two_verified` and `w1_replacement` (for example
`check_ctt_twoStmt_verified`/`check_iris_twoStmt_verified`,
`Checks.lean:60-64`). The three arm-local W2 control pairs
(`ring_wrong_tail_mutation`, `ring_full_push_control`,
`ring_empty_pop_control`) have genuinely distinct raw types in the two arm
namespaces and are recorded as arm-specific in the 135-row
[`theorem-types.tsv`](environment/theorem-types.tsv) table, whose rows all
match observed normalized `#check @` output ([Evaluation
§2](../../../docs/planning/views/evaluation.md), lines 142-158). The 98
`#print axioms` reports in `Compare/Checks.lean` cover 84 public declarations
in the three Results/Checks modules (19 + 20 + 45) plus 14 arm targets; their
observed breakdown is 6 with no axioms, 4 with `propext`, 2 with
`propext,Quot.sound`, and 86 with the full set (by axiom: `propext` 92,
`Quot.sound` 88, `Classical.choice` 86), all within the allowed set and none
containing `sorryAx` ([Correspondence
§7](../../../docs/planning/views/correspondence.md), lines 908-963). The 84
declarations are 13 ordinary definitions, 2 Type-valued definitions and 69
theorems in the three modules; the full inventory and per-module counts are in
the declaration inventory axes of section 2.

## 7. Selection and frozen-baseline evidence

Package pins and baseline hashes are recorded in [Comparison package
pins](../../../docs/planning/views/package.md) (lines 31-201). Both
`lean-toolchain` files declare `leanprover/lean4:v4.35.0`;
`experiments/compare/lakefile.toml` requires the root `Sealean` package by path
`../..` and `iris` at tag `v4.35.0` (subdirectory `Iris`, commit
`9a4ae0df7ea421267d6cbed9496a3845dd14e1e1`), with transitive pinned `batteries`
`66e469188fe07963e5cf666c7d4433f45b8131c5` and `Qq`
`dce0ad79c486cb1fb504af04f953c3466b0c6db8`. The package manifest
`experiments/compare/lake-manifest.json` has SHA-256
`7b9152767949da1def576c5bab7cf5c438e0eead18e032402cf874fd4ca48135`; the root
`lake-manifest.json` has SHA-256
`ef8c11aea8bcc8d8ebaa2c21a37eff892d0846635d5e816efe5470c58d3c13c6`; both
toolchain files have SHA-256
`ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c`. The root
unchanged invariant holds: `lean-toolchain`, `lakefile.toml`,
`lake-manifest.json`, `Sealean/**`, `tests/checks/axioms.sh` and `AGENTS.md`
are byte-unchanged; the root `lakefile.toml` has zero `[[require]]` entries and
the root manifest has `packages == []`, rechecked by the package probe. The
import audit closure of the six Iris ProgramLogic roots has 264 modules (iris
188, batteries 19, Qq 14, lean4 43), empty unresolved/forbidden imports, and
all seven arm-independence checks false (no shared, CTT or Iris module imports
another arm, Results or Checks).

The freeze manifest [`freeze-manifest.tsv`](environment/freeze-manifest.tsv)
has 45 rows: 44 required files with digests and one optional
`Compare/CTT/IrisBridge.lean` row with digest `-`; the observed replay counts
are 44 passed, 0 failed and 1 skipped with reason `absent_optional`, never
passed. Rows 1-40 follow G3 order, row 41 is the Iris
`Compare/Iris/Fifo/Client.lean` self digest, rows 42-44 are the three
Results/Checks modules, and row 45 is the optional path ([Evaluation
§2-§3](../../../docs/planning/views/evaluation.md), lines 92-242). The G3
manifest hashes recorded in
[`shift-baseline.json`](environment/shift-baseline.json) are:

| Arm | Self file / digest | Manifest entries / digest | Combined rows / hash |
| --- | --- | --- | --- |
| CTT | `Compare/CTT/Fifo/Client.lean` `230215b48e9150d2136d6076dc7bfa5479abeab3199bb66c454455b227c65e1f` | 28 / `856db0b6f5b86258a553724bca0aefcbc9587b571fb1f3a02b17bbde8cb39d64` | 29 / `ed73d19a91bc1ac807dbcce6b0bbb2e4606fd92e2f48d7ccfd123cd369c5a849` |
| Iris | `Compare/Iris/Fifo/Client.lean` `32cb5bb38064274f7feb41dddf15aea86e5e76dbdc4076e36c77414e0c2504c4` | 40 / `09d5821a072c3c0b487a1240930e2db0d83ae214808c157dff657671aef27f38` | 41 / `b0a9d1309074df0312fb612c0e9f7afb00851717779ff4d9a8bfa8086458e74c` |

[`shift-baseline.json`](environment/shift-baseline.json) also records the
seven fixture digests and byte counts, the two W2 concatenation rules (both
`concatenation_matches: true`) and the two per-arm Shift-before-Ring commit
relations: CT4 `e0974e35cd80fbc0619618215bb8441d5d3f9a5b` before CT5
`583a3f9f207ceab44760734cd507442c20ec2314`, and IR6
`1cbcae175ab8585d53eee1f2332c1bc6bdb8f160` before IR7
`73564975bdeef4d8145042753e77afff26afcf49`. No cross-arm relation is recorded
or checked; IR6 is not an ancestor of CT5. The replay checks these relations
when git metadata is present and otherwise reports the order check skipped
with reason git metadata absent while the core checks remain unaffected.

The trial protocol [`trial-protocol.json`](environment/trial-protocol.json)
(version 1.0.0) sets the row schema, control equality rule, pair rules (two
rows per pair with opposite arms, start order, non-concurrence, first-match
allowed-file policy, alternating order among protocol-conformant pairs),
minimum 3 protocol-conformant pairs, closed status/reason/outcome/failure/
stage/intervention/deviation/violation vocabularies, cost formulas
(`marginal_cost_usd = total_cost_usd - setup_cost_usd`,
`marginal_cost_per_checked_success_usd = marginal_cost_usd / checked_successes`,
`total_cost_per_checked_success_usd = total_cost_usd / checked_successes`),
tolerance `1e-9`, the unavailable rule (no fabricated setup allocation; when
total cost is unavailable, marginal and unit fields carry the same reason),
the token-sum rule and the winner gate (a winner requires at least 3
protocol-conformant pairs, a metric in the metric vocabulary and
`basis_pairs` equal to the sorted conformant pair ids). The allowed-file policy
[`attempt-file-policy.tsv`](environment/attempt-file-policy.tsv) has 58 rows:
52 `deny` rows covering the 44 required freeze paths plus the optional path,
shared, arm-frozen, frozen, fixture, script, root, test and docs paths, and 6
`allow` rows for `Compare/CTT/Fifo/Ring.lean` (`new_implementation`),
`Compare/CTT/Fifo/Replace.lean` (`local_proof`), `Compare/CTT/Checks.lean`
(`mechanical_linking`), and the three corresponding Iris files; evaluation is
first-match with unknown paths denied. [`data-provenance.json`](environment/data-provenance.json)
records each field's derivation, source anchors, availability reasons and the
CT5 usage unavailability ([Evaluation
§3-§4](../../../docs/planning/views/evaluation.md), lines 198-384).

The pilot summary [`pilot-summary.json`](raw/pilot-summary.json) records 8
rows, 4 observational pairs (W0, W1, W2-Shift, W2-Ring), 0
protocol-conformant pairs against the minimum of 3, `winner: null`,
`metric: null`, `basis_pairs: []` and `conclusion: "pilot-no-winner"`. Its
claim reason states that no live model sessions or fresh worktrees were
available, the pairs are retrospective observational and all non-conformant,
model/budget/warm-cache controls are unmeasured, setup cost is unmeasured with
no fabricated allocation, and CT5 usage is unavailable with reason
`usage_unavailable: collector-refusal`; a winner is not claimed below 3
protocol-conformant pairs ([Evaluation
§5-§7](../../../docs/planning/views/evaluation.md), lines 385-533). The
committed rows contain 50 anchored failure entries and 45 anchored intervention
entries. The local validation route `trial.sh --validate-only` reports verdict
`pass` with attempts 8, pairs 4, failures 50, interventions 45, measured usage
rows 7, unavailable usage rows 1 and protocol-conformant pairs 0. The
replay/trial routes are recorded in [Evaluation
§6](../../../docs/planning/views/evaluation.md) (lines 452-501):
`scripts/replay.sh` supports `--run` (default), `--negative`,
`--record-baseline DIR` and `--help`; `scripts/trial.sh` supports `--run`
(default), `--validate-only`, `--negative`, `--audit-attempt DIR --item ID` and
`--help`; both emit one JSON object on stdout and exit 0 on pass, 1 on failed
check and 2 on usage/setup error. Replay's positive and negative controls
include ten named negative controls covering freeze mutation/optional skip,
theorem-type mismatch, unpermitted axiom, `sorryAx` and the differential
`ret_add.c` mutation, and the axiom audit matches all 98 `#print axioms`
reports in `Compare/Checks.lean` against their source directives with the
allowed-axiom breakdown in section 6.

## 8. W0/W1/W2 proof records and raw cost records

### 8.1 Proof records

The shared W0, W1 and W2 workloads are bound in
`Compare/Shared/SourceBinding.lean` and pinned in
`Compare/Shared/Workloads.lean` over the frozen fixtures in
`experiments/compare/c/`:

| Workload | Shared fixture / contract | CTT proofs | Iris proofs |
| --- | --- | --- | --- |
| W0 (owned word + sentinel) | `c/w0/w0.c` (169 bytes), `w0Prog` entry `"w0"`, `w0Contract D`; `w0Placement_witness`, `w0Contract` | `CTT/Examples/W0.lean`: `w0_halts`, `w0_verified`, `w0_sentinel_preserved`, `w0_frame_preserved`, `w0_nonvacuity`, wrong-store/fault mutants ([w0-ctt.md](../../../docs/planning/views/w0-ctt.md), lines 442-688) | `Iris/Examples/W0.lean`: `w0_TWPFor`, `w0_verified`, `w0_witness_run`, sentinel preservation, wrong-store/fault controls ([w0-iris.md](../../../docs/planning/views/w0-iris.md), lines 574-794) |
| W1 (one- and two-unit transfer) | `c/w1/w1.c` (447 bytes), `w1Prog` entries `"transfer_one"`/`"transfer_two"`, `w1Contract D`; `w1OneExpectedBody`/`w1TwoExpectedBody` | `CTT/Loop.lean`, `CTT/Examples/W1.lean`: `rule_loop`, `w1_one_verified`, `w1_two_verified`, `w1_replacement`, direct relational/incremental/intermediate-write results, missing-cleanup mutant ([w1-ctt.md](../../../docs/planning/views/w1-ctt.md), lines 112-287, 500-805, 934-1035) | `Iris/Loop.lean`, `Iris/Examples/W1.lean`: `rule_loop`, `rule_loop_TWPFor`, `w1_one_TWPFor`, `w1_two_TWPFor`, `w1_one_verified`, `w1_two_verified`, replacement/direct stuttering/mutant controls ([w1-iris.md](../../../docs/planning/views/w1-iris.md), lines 136-505, 770-1162) |
| W2 Shift and Ring FIFO | `c/w2/shift_impl.c` (1,376 bytes), `c/w2/ring_impl.c` (1,402 bytes), `c/w2/client.c` (564 bytes), assembled `w2_shift.c` (1,940 bytes) and `w2_ring.c` (1,966 bytes); `w2ShiftProg`/`w2RingProg` entries `"fifo_transfer"`; `Compare.FifoLayout`, `FifoStatus`, `FifoRep`, `FifoClientInterface` | `CTT/Fifo/{Abstract,Shift,Client,Ring,Replace}.lean`, `Compare/CTT/Checks.lean`: abstract FIFO laws, Shift/Ring operation effects, `fifo_transfer_member`/`fifo_transfer_run`, `w2_client_ast_identity_check`, linked transfer, `PublicReplacement` and four named pairings, G3 manifest ([w2-shift-ctt.md](../../../docs/planning/views/w2-shift-ctt.md), [w2-ring-ctt.md](../../../docs/planning/views/w2-ring-ctt.md)) | `Iris/Fifo/{Abstract,Shift,Client,Ring,Replace}.lean`, `Compare/Iris/Checks.lean`: FIFO laws/interfaces, Shift/Ring operation effects and verified targets, client AST identity, linked `Refines`, Shift/Shift and Ring/Ring `Refines`, `PublicReplacement` and four named pairings, G3 manifest ([w2-shift-iris.md](../../../docs/planning/views/w2-shift-iris.md), [w2-ring-iris.md](../../../docs/planning/views/w2-ring-iris.md)) |

All proof records use the shared `Compare.Run`/`Compare.Verified` targets and
the shared fixture bytes; no arm redefines the frozen statements or introduces
a second executable semantics. The W0/W1/W2 proof pages record the concrete
run witnesses, failure branches, mutation controls and axiom reports cited in
sections 4-5.

### 8.2 Raw cost table for all eight attempts

The raw rows are [`ct2.json`](raw/attempts/ct2.json),
[`ct3.json`](raw/attempts/ct3.json), [`ct4.json`](raw/attempts/ct4.json),
[`ct5.json`](raw/attempts/ct5.json), [`ir3.json`](raw/attempts/ir3.json),
[`ir4.json`](raw/attempts/ir4.json), [`ir6.json`](raw/attempts/ir6.json) and
[`ir7.json`](raw/attempts/ir7.json), summarized in
[`pilot-summary.json`](raw/pilot-summary.json) and [Evaluation
§5](../../../docs/planning/views/evaluation.md) (lines 385-451). The raw
values are:

| Attempt | Pair | Arm | Order | Checked successes | Total cost USD | Total cost per checked success USD | Token total | Build jobs | Insertions / deletions | Failures / interventions |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [`ct2`](raw/attempts/ct2.json) | W0 | ctt | 1 | 27 | 2.547229062 | 0.094341817111 | 182011023 | 72 | 2942 / 0 | 4 / 4 |
| [`ct3`](raw/attempts/ct3.json) | W1 | ctt | 1 | 19 | 2.389392576 | 0.125757504 | 139676186 | 72 | 4962 / 0 | 3 / 3 |
| [`ct4`](raw/attempts/ct4.json) | W2-Shift | ctt | 1 | 20 | 2.547258918 | 0.1273629459 | 281414022 | 74 | 9949 / 0 | 5 / 5 |
| [`ct5`](raw/attempts/ct5.json) | W2-Ring | ctt | 1 | 93 | unavailable (`usage_unavailable: collector-refusal`) | unavailable (`usage_unavailable: collector-refusal`) | unavailable (`usage_unavailable: collector-refusal`) | 77 | 7451 / 0 | 4 / 4 |
| [`ir3`](raw/attempts/ir3.json) | W0 | iris | 2 | 31 | 2.443755612 | 0.078830826194 | 217469335 | 264 | 4661 / 0 | 14 / 12 |
| [`ir4`](raw/attempts/ir4.json) | W1 | iris | 2 | 23 | 1.621900932 | 0.070517431826 | 183727019 | 312 | 7719 / 0 | 8 / 7 |
| [`ir6`](raw/attempts/ir6.json) | W2-Shift | iris | 2 | 133 | 1.693592304 | 0.012733776722 | 224403798 | 320 | 10589 / 0 | 4 / 3 |
| [`ir7`](raw/attempts/ir7.json) | W2-Ring | iris | 2 | 156 | 1.4668263 | 0.009402732692 | 126292376 | 326 | 7725 / 0 | 8 / 7 |

The eight rows contain 50 failure entries and 45 intervention entries in total.
Unavailability and control fields are:

- Setup cost is unavailable on every row with reason
  `shared-setup-has-no-usage-block`; no setup allocation is fabricated.
- Marginal cost and marginal cost per checked success are unavailable with
  reason `setup_cost_unavailable` on the seven measured-total rows (`ct2`,
  `ct3`, `ct4`, `ir3`, `ir4`, `ir6`, `ir7`). On `ct5`, `total_cost_usd`,
  `marginal_cost_usd`, `marginal_cost_per_checked_success_usd`,
  `total_cost_per_checked_success_usd` and all five token fields are
  unavailable with reason `usage_unavailable: collector-refusal`.
- Build seconds are unavailable on every row with reason
  `build-seconds-unmeasured`.
- The model, budget and warm-cache controls are unavailable on every row with
  reasons `model-unrecorded`, `budget-unmeasured` and
  `warm-cache-policy-unmeasured`; the harness control is measured and equal in
  both rows of each pair, and statement guidance is measured as the frozen
  shared statements digest
  `a6d7714efd807dca547d49379d461f9a5273e11a38351d0598b9267c3fd748f5` at freeze
  commit `4a0672dacf21d87c0ff314e76b888d80a730e2e4`.
- All four pairs are `protocol_conformant: false`. W0 is concurrent and
  records `concurrent_pair`; all four pairs ran CTT first and record
  `non_alternating_order`; all record `budget_unmeasured` and
  `warm_cache_unmeasured`; each records `disallowed_file:<path>` deviations for
  its historical docs and frozen-baseline edits (W0 also edits the frozen W0
  example and CTT rules). The five controls are equal within each pair
  (`controls_equal: true`), but the protocol requires conformance of every row
  and pair rule, so zero pairs are protocol-conformant against the minimum of
  3.

These raw costs and rows are historical observational records, not a controlled
comparison result. Raw costs are kept separate from the narrative limits in
section 9; no winner is claimed.

## 9. Known gaps, risks and optional control status

- **Faults are terminal non-returning outcomes; no exceptions.** SeaLean C has
  no `raise`/`try`/exception forms; `Fault` is a terminal non-returning outcome
  in `SHaltsTo` and a faulting run cannot satisfy a returning contract
  ([w0-ctt.md:737-739](../../../docs/planning/views/w0-ctt.md),
  [w1-ctt.md:903-908](../../../docs/planning/views/w1-ctt.md),
  [w2-ring-ctt.md:992-993](../../../docs/planning/views/w2-ring-ctt.md),
  [w2-shift-ctt.md:1285-1286](../../../docs/planning/views/w2-shift-ctt.md),
  [w2-shift-iris.md:184-186](../../../docs/planning/views/w2-shift-iris.md),
  [w2-ring-iris.md:1480](../../../docs/planning/views/w2-ring-iris.md),
  [iris-language.md:187-196](../../../docs/planning/views/iris-language.md)).
- **No runtime/OS/signal/exception/longjmp/abort semantics in the source
  semantics.** No runtime, OS, signal, exception, `longjmp` or abort semantics
  is added ([contract-interface.md:729-736](../../../docs/contract-interface.md),
  [c-semantics.md:1412](../../../docs/c-semantics.md)). The external C
  differential driver's `sigsetjmp`/`siglongjmp` signal trap is a separate
  compiled-execution boundary, not `setjmp`/`longjmp` support in the Lean
  source semantics
  ([differential.md:318-319](../../../docs/planning/views/differential.md)).
- **Optional control status.** Optional `Compare/CTT/IrisBridge.lean` is absent
  and [`freeze-manifest.tsv`](environment/freeze-manifest.tsv) row 45 carries
  expected digest `-`; replay reports it `skipped` with reason
  `absent_optional`, never `passed` ([Evaluation
  §2](../../../docs/planning/views/evaluation.md), lines 96-101). The optional
  thin CTT-over-Iris interface is deferred and is not a blocking item ([Theory
  contract](../../../docs/planning/views/iris-reloc-contract.md), lines 48-49
  and 929-930).
- **Admitted-fragment and semantic-model limits.** The source model is
  sequential, single-threaded and bounded; there is no concurrency, weak
  memory, fork, scheduling, dynamic allocation, addressable-local promotion,
  callback, volatile observation or `externCall` execution claim ([Theory
  contract](../../../docs/planning/views/iris-reloc-contract.md), lines 32-33
  and 851-868; [Sequential ReLoC
  adaptation](../../../docs/planning/views/relo-adaptation.md), lines 95-133
  and 915-952; [Iris language §5](../../../docs/planning/views/iris-language.md),
  lines 546-562).
- **Capacity, placement, ring and replacement limits.** W2 placements require
  `0 < cap < 2^31` for representations and client preconditions; capacity zero
  is covered only at operation level with status `badCapacity = 3`; overlapping
  placements, uninitialized memory and capacities `≥ 2^31` are not claimed.
  Ring representations constrain only occupied slots, so unoccupied stale slot
  values are allowed (`ringFifoRepAt`). `PublicReplacement` is a pair-level
  relation over the four ordered pairings of `w2ShiftProg` and `w2RingProg`,
  not a general program-equivalence or composite-source theorem, and a client
  reading raw `head` is outside the frozen client class ([W2 Shift CTT
  §8](../../../docs/planning/views/w2-shift-ctt.md), lines 1501-1536; [W2 Ring
  CTT §8](../../../docs/planning/views/w2-ring-ctt.md), lines 1230-1273; [W2
  Ring Iris §8](../../../docs/planning/views/w2-ring-iris.md), lines 1470-1484).
- **W0/W1/W2 proof-scope limits.** W0 has no loops or calls (`w0_census` pins
  empty call sites and no while), so W0 exercises sequence, declaration,
  indexed load/store and return rather than call or iteration rules
  ([w0-ctt.md:572-589](../../../docs/planning/views/w0-ctt.md)). W1 cost rows
  are source/profile counts and semantic step/store counts, not wall-clock
  timing or token benchmarks
  ([w1-ctt.md:1002-1034](../../../docs/planning/views/w1-ctt.md)). No FIFO
  theorem is stated in `TWPFor`, and `Refines` is sequential, total,
  deterministic and bounded rather than a general concurrent contextual
  refinement ([W2 Shift Iris
  §3](../../../docs/planning/views/w2-shift-iris.md), lines 849-865; [W2 Shift
  Iris §8](../../../docs/planning/views/w2-shift-iris.md), lines 1888-1929;
  [Sequential ReLoC adaptation
  §5](../../../docs/planning/views/relo-adaptation.md), lines 915-952).
- **Finite-corpus and differential limits.** The 31-row corpus covers 20 normal
  rows and 11 fault rows (10 reachable `Fault` constructors; 6 unreachable),
  with 7 uncovered syntax constructors and 29 excluded C forms; no
  `malloc`/`free`/`calloc`/`realloc` rows, no headers/preprocessor, only
  manifest blocks observed, and only three trapped signal classes; compiler
  returns on undefined/unspecified/implementation-defined rows are recorded as
  observations only ([Differential
  §1](../../../docs/planning/views/differential.md), lines 51-89; [Differential
  §5-§6](../../../docs/planning/views/differential.md), lines 644-935).
- **No compiler, lowering, ABI, runtime, performance or full C type-system
  claim.** No compiled-execution correspondence, lowering, LLVM, ABI, runtime
  or performance correspondence is asserted, and no full C type system or
  syntactic inference algorithm is defined
  ([W0 CTT §7](../../../docs/planning/views/w0-ctt.md), lines 830-854; [W2
  Shift CTT §8](../../../docs/planning/views/w2-shift-ctt.md), lines
  1501-1536; [Correspondence
  §8](../../../docs/planning/views/correspondence.md), lines 1048-1058). No
  upstream Rocq/ReLoC reference arm is included or assumed to prove SeaLean C,
  and no unproved HeapLang/Rocq connection is claimed ([Theory
  contract](../../../docs/planning/views/iris-reloc-contract.md), lines 32-33,
  96-116 and 866-868).
- **Pilot and cost limits.** The pilot has 0 protocol-conformant pairs against
  the minimum of 3, no live model sessions or fresh worktrees, unmeasured
  setup/model/budget/warm-cache/build-seconds controls, and CT5 usage
  unavailable with reason `usage_unavailable: collector-refusal`; no winner is
  claimed and historical rows are not a controlled comparison result
  ([Evaluation §5-§7](../../../docs/planning/views/evaluation.md), lines
  385-533).
- **Status wording across the G5 pages.** The G5 table in
  [iris-reloc-contract.md](../../../docs/planning/views/iris-reloc-contract.md)
  (lines 746-772) now records A1 as implemented, linking `account.md`,
  `results/report.md` and `scripts/account_check.sh`; no stale status wording
  remains. The A1 entry in
  [ROADMAP.md](../../../docs/planning/ROADMAP.md) (lines 714-725) is the planning
  record and carries no planned or pending status wording.

## 10. Feasibility comparison for downstream projects

### 10.1 Raw-cost observations (separate from limits)

The raw attempt table in section 8 is the complete cost record. The seven rows
with measured usage report totals and total cost per checked success that
differ across arms and workloads: for example, W0 reports 0.094341817111
(CTT) and 0.078830826194 (Iris) USD per checked success; W1 reports
0.125757504 and 0.070517431826; W2-Shift reports 0.1273629459 and
0.012733776722; W2-Ring reports CTT unavailable and Iris 0.009402732692. The
unit counts also differ by arm and attempt (27/31, 19/23, 20/133, 93/156), and
the checked-success denominators come from the accepted requirement sets of
each attempt rather than a common unit.

These differences are **observed findings**. Whether the two approaches cost
the same is an observed finding only, never a required outcome. Cost equality
is not a success condition, and a cost difference is a valid feasibility
observation ([Theory
contract](../../../docs/planning/views/iris-reloc-contract.md), lines
110-112; [Evaluation §1](../../../docs/planning/views/evaluation.md), lines
37-39). No winner is announced: the pilot has 0 protocol-conformant pairs
against the required minimum of 3 and claim fields `winner: null`,
`metric: null`, `basis_pairs: []`, `conclusion: "pilot-no-winner"`.

### 10.2 Limits on using the cost records

The cost records in section 8 are separated from the narrative limits: setup
cost is unavailable on every row (`shared-setup-has-no-usage-block`), so
marginal and marginal-unit costs are unavailable (`setup_cost_unavailable`) on
the seven measured rows and CT5's total, marginal, unit and token fields are
unavailable (`usage_unavailable: collector-refusal`); build seconds are
unavailable (`build-seconds-unmeasured`); model, budget and warm-cache controls
are unavailable (`model-unrecorded`, `budget-unmeasured`,
`warm-cache-policy-unmeasured`); W0 started concurrently and all pairs ran
CTT first with non-alternating order and historical disallowed-file edits. No
setup allocation is fabricated. These are retrospective observational rows,
not a controlled paired attempt, and no cost-based winner or controlled
comparison claim follows from them ([Evaluation
§5-§7](../../../docs/planning/views/evaluation.md), lines 385-533).

### 10.3 Applicability, conditions and bounded recommendation

**What is available for downstream reuse.** Over the frozen shared statements
and admitted C fixtures, both views prove the frozen unary `Compare.Verified`
targets for W0 and W1 and the W2 Shift/Ring FIFO targets and operation
results; CTT supplies the `CType` rules, loop rule and `PublicReplacement`
theorems, while Iris supplies the language/adequacy/TWP bridge, physical heap
interpretation, loop rule, sequential ReLoC `Refines` judgment with
anti-forgery token reachability, and FIFO replacement pairings. The Results
layer provides common-observation consequences under explicit sufficient
conditions and refutes the unrestricted unary converse. The differential
harness, coverage map, freeze manifest and replay/trial records give a
reproducible finite baseline, and the declaration inventory is compiled-checked
with 0 omitted/stale/axiom violations.

**Conditions and what remains unproven.** Reuse across arms is supported at the
shared frozen-statement boundary and for unary contracts; it is not a general
claim that arbitrary unary proofs imply a common observation (the unary
converse is refuted, and `unary_equality_sufficient` requires matching
preconditions and postconditions/decoder). General programs outside the
admitted fragment require extension for the 7 uncovered syntax constructors
and 29 excluded C forms, unreachable faults and any missing library/preprocessor
forms; concurrency, weak memory, dynamic allocation, addressable locals,
callbacks, volatile observations and `externCall` execution are not modeled;
capacity zero, overlapping placements, uninitialized memory and capacities
`≥ 2^31` are outside the W2 representation/client preconditions; Ring stale
slots are unconstrained; `PublicReplacement` is pair-level and does not cover
composite programs or raw-head-reading clients; no FIFO `TWPFor` is claimed;
the optional `IrisBridge.lean` is absent and the thin CTT-over-Iris interface
is deferred; no compiler, lowering, LLVM, ABI, runtime or performance
correspondence and no full C type system are claimed; no upstream Rocq arm is
included.

**Bounded recommendation.** Use the two views as complementary verified
artifacts over the frozen shared statements and workloads: reuse the shared
statements, source-binding boundary, unary contract targets and pair-level
FIFO replacement results, and use the Results common-observation theorems only
where their matching premises are discharged. Do not infer a universal
relational equivalence from unary contracts alone, do not extend the claims to
general C, concurrency, dynamic allocation or compiler correspondence, and do
not treat the retrospective raw cost table as a controlled cost comparison or
winner. Respecting the G5 stop condition: if only unary reuse works for a
downstream project, restrict the conclusion to unary reuse. Whether the two
approaches cost the same is an observed finding only, never a required outcome,
and no winner is announced.
