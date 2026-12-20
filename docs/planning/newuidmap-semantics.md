# newuidmap C-semantics bridge: reference semantics and the conversion pilot

This page records S0 of [ROADMAP.newuidmap-semantics.md](ROADMAP.newuidmap-semantics.md):
the C-side reference execution the bridges are stated over, the observable and
the bridge interface, the relation between the R4 admission executor and that
reference, and the measured result of the conversion pilot. The refinement
programme is [ROADMAP.newuidmap-refinement.md](ROADMAP.newuidmap-refinement.md);
the delivered refinement is [newuidmap.md](../newuidmap.md) §13–§19; the scope
decision is [ROADMAP.md](ROADMAP.md) §"newuidmap C-semantics bridge".

S0 fixes a bridge interface and proves a real instance of it, then measures the
conversion pilot's gap rather than inventing a source program for the helper.
The conversion bridge over the C source semantics is **not** claimed. The
measured obstructions are kernel-checked facts in
`Sealean/Newuidmap/Bridge/Conversion.lean` and are the scoped input to S1.

## 1. Scope and status

- **Delivered.** The reference-execution decision (§2), the core relation's role
  (§3), the admission executor's role (§4), the observable (§5), the bridge
  interface and its inhabitant (§6), the conversion pilot's measured gap (§7),
  the S1 input (§8), the trusted/excluded boundary (§9), and the checks and
  kernel receipt (§10).
- **Not claimed.** No conversion bridge theorem over the C source semantics, no
  whole-closure execution, and no change to the delivered transcription or its
  statements. §7 says exactly what is missing.
- **Owned paths.** `Sealean/Newuidmap/Bridge`,
  `tests/newuidmap/bridge/conversion`, and this page.

## 2. The reference execution is the C source relation

The bridges are stated over the relational execution of
`Sealean/C/Source/Exec.lean`: the small-step relation `SStep` (:814), its runs
`SRunN` (:1076), halting `SHaltsTo` (:1089), divergence `SDiverges` (:1099), and
the entry state `initState` (:1106), over the source terms
`SExpr`/`SStmt`/`SFunc`/`Program` of `Sealean/C/Source/Syntax.lean`.

The reasons are mechanical, not stylistic:

- The frontend emits this term language. `Sealean/C/Frontend/Translate.lean`'s
  `translateUnit` produces a `Program`, and `Sealean/C/Source/Program.lean`'s
  `sourceProgram` command (:1051) emits `shippedProgram` as such a term from the
  pinned bytes. A bridge over a different AST would need a second lowering.
- The execution is a relation, so an all-input bridge needs no fuel bound and no
  termination premise. `Exec.lean` states that design explicitly: it fixes the
  relation and its vocabulary and defines no computable step function.
- The facts a bridge needs already exist beside it: `SStep_deterministic`
  (`Sealean/C/Source/SourceRun.lean:854`), `SHaltsTo_deterministic` (:1053),
  `SRunN_iff_sRunFun` (:874), the composition idiom `BodyRun`
  (`Sealean/C/Source/Compose.lean:49`) / `SourceHelperRuns` (:716), and the
  public source-contract shape `AllMaximalSourceRunsReturn`
  (`Sealean/C/Source/SourceRun.lean:40`). The
  interface in §6 is modelled on those, not on a new vocabulary.

## 3. The core relation's role: values, memory and model boundaries

`Sealean.Semantics` (`Eval`, `Step`, `Run`) is the layer beneath
`Sealean.C.Source`: `evalExpr` and the lvalue store call `Val.*` and `Mem.*`
(`Exec.lean:210`, :746), and the model's own boundary relations are stated
there. No bridge in this programme is stated over core `Step`/`Run` directly:
the frontend emits source terms, so a core-level bridge would need a second
lowering and would duplicate `Exec.lean`'s evaluator. The core relation remains
the vocabulary for a model boundary — the flow bridge's `write_full` `Step` in
S6 — while the execution being bridged stays the source relation.

This choice is conditional on the frontend emitting source terms. If a later
item replaces that emission with core terms, the choice reopens with it.

## 4. The admission executor is proved a refinement, not unified

R4's admission executor is `runProgram` in
`Sealean/C/Source/Admission/Exec.lean:684`. It is a fuel-driven evaluator over
the admitted typed IR (`TExpr`/`TStmt`, `Sealean/C/Source/Admission/IR.lean`) with
a `WState`, a compiled instruction machine and an `ExternOracle`. S0 fixes its
role as follows.

- `runProgram` stays the **executable** over the admitted IR.
- The source relation stays the **reference**.
- S1 owes the refinement, at the observable:

  ```text
  runProgram ctx o entry fuel st args = .ok (st', v) →
    ∃ o', SHaltsTo (initState …) o' ∧ obs o' = obs (st', v)
  ```

  with fuel exhaustion an explicit non-result: an exhausted or failing run is
  never mapped to an equality, and a sufficient-fuel bound, if S1 needs one, is a
  named premise.

Unification is not chosen. The mechanisms that decide it are visible in the
tree: the admission IR has direct `generic` and `stmtExpr` nodes (`IR.lean:69`,
:105) and checker rules for both (`Admission/Check.lean:702-707`, :844), while
the source term language has neither constructor; and `runProgram` is a
fuel/instruction evaluator where `Exec.lean` is relation-only. The source
language can encode some of the missing constructs through existing vocabulary
(`SLValue.index`, `SStmt.declCell`), so the asymmetry is in the frontend and the
executor shape, not in raw expressiveness. Unification would mean re-deriving the
source frontend *and* retiring the fuel evaluator; that cost belongs to S1's
evaluation, not to S0's decision. If S1 adds the constructs and retires the fuel
evaluator, this decision reopens.

## 5. The observable

A bridge's observable is a map of the halting outcome,

```lean
def returned : SOutcome → Option (Val × Mem)
  | .ret v m => some (v, m)
  | _ => none
```

so a fault and a continuing step are not "the run returned this pair". A bridge
names `obs : SOutcome → Option O` and `transcribe : Arg → O`, and its obligation
is `obs (.ret r.v r.mem) = some (transcribe a)` on the entry's unique return.

The per-unit observables are the refinement's own boundaries:

| bridge | `O` | `transcribe` |
| --- | --- | --- |
| conversion (S0 pilot) | `ConvResult` (status, value) plus the macro's return and errno | `cA2i` (`Refinement.lean:78`), definitionally `parseRef` (`a2i_refines`, :272) |
| authorization (S2) | the `Covers`/`Verify` decision and the accepted rows | the policy decision |
| serialization (S3) | the request bytes | `encode` |
| write request (S4) | the `write_full` result and the written bytes | `writeRequest` |
| environment (S5) | `EnvObs`: the loaded rows, the owner resolution and the covering decision | `rowsOf`/`resolveName`/the covering predicate |
| flow (S6) | the flow decision, including rejection and allocation failure | `pilot_compose` |

The conversion observable has three components because the pinned chain has
three: the `a2i` return is `-!!status` (`a2iRef`), the value is written through
the output pointer (`parseRef.value`), and the status cell is the errno the
helper installs (`a2iErrno`). `Sealean/Newuidmap/Conversion.lean:150-155` fixes
the three from `parseRef`.

## 6. The bridge interface

`Sealean/Newuidmap/Bridge/Interface.lean` fixes the shape every per-unit bridge
instantiates:

```lean
structure ExecBridge (Arg : Type) (Obs : Type) where
  prog : Program
  entry : String
  encode : Arg → List Val
  mem0 : Mem
  externRows : List Sealean.Extern.SymbolSpec
  externRows_eq : externRows = Sealean.Extern.rows
  obs : SOutcome → Option Obs
  transcribe : Arg → Obs
  bridge : ∀ a : Arg, ∃ r : SourceResult,
    CReturns prog entry (encode a) mem0 r ∧
      AllMaximalSourceRunsReturn prog entry (encode a) mem0 r ∧
      ExternContractsHold prog externRows ∧
      obs (.ret r.v r.mem) = some (transcribe a)
```

`CReturns` is not weakened to an existential halting run: the second conjunct is
`AllMaximalSourceRunsReturn` (`Sealean/C/Source/SourceRun.lean:40`), which carries a
return, terminal uniqueness, fault freedom and no divergence. A fault or a
divergence is therefore an observable difference, not an alternative run. The
companion `ExecBridge.obs_unique` (`Interface.lean`) makes the observable
single-valued by `SHaltsTo_deterministic`.

`externRows` names the extern contract set the bridge's calls are trusted
against, and `externRows_eq` pins it to the frozen inventory,
`Sealean.Extern.rows` (`Sealean/Semantics/ExternInventory.lean:216`; 85 rows,
`rows_length` :316; row type `SymbolSpec`, whose `contract` is a `Contract` of pre
and post, `Sealean/Contracts/Contract.lean:33-35`). `bridge` refers to that table:
its third conjunct, `ExternContractsHold prog externRows`, requires every library
call the program names to be a row of it. The census is syntactic —
`SStmt.externCalls` collects `.externCall` names through `seq`, `block`, `ite` and
`loop` (`Sealean/C/Source/Syntax.lean:396-416`), and `SFunc.externCalls` and
`Program.externCalls` lift it to the program — so a program naming a symbol no
row covers is not an `ExecBridge`. `Sym.toString` (`:115`) is the membership key:
the conjunct quantifies over names, never over worlds, arguments or results. What
the source semantics does with a named call is a separate matter. `SStep`'s extern
rule is the hardcoded `externExec` transition (`Sealean/C/Source/Exec.lean:141`,
reached from `externOk` at :974), which handles `memcpy` alone — copying the
requested bytes and returning `.undef` — and faults every other name. The rows'
pre and post are interpreted by the contract-aware dispatch
`externCallExecC`/`externCallExecO` (`Sealean/C/Source/ExternStep.lean:93`, :113),
which is not the `SStep` dispatch. The agreement between the source transition and
the row contracts is therefore a measured gap, not a stated equivalence, carried
to S1: `memcpy`'s transition returns `void` while the row's post names the
destination pointer (`Sealean/Semantics/ExternString.lean:335-350`), and errno is
not projected from the row into the execution heap.

The interface is inhabited by a real source program, so it is not a vocabulary
only. `twoStmtBridge` runs the source layer's own `twoStmtProg` through `SStep`;
the declaration, the local assignment and the return reach
`.ret (.int 1) Mem.empty` (`source_step_inhabited`, `Exec.lean:1141`), and the
bridge carries `CReturns`, `AllMaximalSourceRunsReturn`, the census conjunct and
the observable. The census is vacuous there — the body names no library call — so
the module also carries the discriminating pair described under *Extern calls*.

### Extern calls

A call executes under the semantics' own extern rule: `SStep`'s `externOk` and
`externCallFault` (`Exec.lean:975-999`) are the only places a library call enters
a run, and they interpret it through `externCallExec` (:689), `externExec` (:141)
and the signature table. The contracts those calls are trusted against are the
interface's `externRows`, the 85 frozen rows above; the `strtoumax` row is built
from `strtoumaxCore` (`ExternInventory.lean:292`), the same core
`strtoumaxContract` renders (`ExternString.lean:420`). The contract-aware dispatch
`externCallExecC`/`O` (`ExternStep.lean:93`, :113) is not the `SStep` dispatch, so
it neither substitutes for nor widens that table here.

The census is exercised in both directions. `externContractsHold_memcpy` accepts
`memcpyCallProg`, a one-function program whose body is a single `memcpy` call,
against the frozen table, because `memcpy` is a row (`ExternInventory.lean:265`);
`not_externContractsHold_unregistered` refuses the same shape naming a symbol the
table does not spell. A predicate that accepted everything, or nothing, would fail
one of the two, so `twoStmt`'s vacuous discharge is not the only evidence about
it. The conversion program, were it emitted, would pass this conjunct on
`strtoumax`, a frozen row; its obstruction is the missing transition, the
base-10-only contract and the errno channel (§7 rows 5–7), not membership.

## 7. The conversion pilot: result

The pilot does **not** close. The transcription side is already complete:
`a2i_refines` (`Sealean/Newuidmap/Refinement.lean:272`) proves
`cA2i s lo hi = parseRef s lo hi` for every `s` and every `lo ≤ hi`, and
`a2iRef_refines` (:304) gives the macro's `-!!status` return. No transcription
statement is re-proved or changed here.

The C side stops earlier, at four independent places, each kernel-checked:

1. **No emitted conversion program.** `shippedProgram` has no `a2i`,
   `strtou_noneg`, `strtou_`, `strtoi_` or `strtoumax` entry, and no run enters
   `a2i`: `shippedProgram_no_conversion`
   (`Sealean/Newuidmap/Bridge/Conversion.lean`). The pinned helper is header-inline
   (`lib/atoi/strtoi/strtou.h`, `strtou_noneg.h`) and expanded in
   `lib/idmapping.c`; the source layer emits only `c/json_parser.c`
   (`Program.lean:1051`).
2. **No address for a local.** The `a2i` call sites take `&v` and `&status`, and
   `strtou_`/`strtoi_` execute `endp = &end` / `status = &st` when the pointer is
   NULL (`lib/atoi/strtoi/strtou.h:31-37`, `strtoi.h:31-37`). `evalAddr` on a
   register local faults `addressOfLocal` (`Exec.lean:702-704`), the source
   frontend admits address-of only over a subscript (`Translate.lean:762-770`),
   and it never emits `declCell`. `evalAddr_local_faults` pins the semantics
   side.
3. **No extern transition for `strtoumax`.** `libSig "strtoumax"` is registered
   (`Typing.lean:450`), but `externExec` has one entry, `memcpy`, and faults every
   other name (`Exec.lean:141-153`). A `strtoumax` call step can therefore only
   fault: `extern_layer_strtoumax` and `sStep_strtoumax_externCall` pin the table
   and the step consequence. The contract-aware `externCallExecC`/`O`
   (`ExternStep.lean:93`, :113) is not the `SStep` dispatch.
4. **The registered contract is base-10 only, and errno is not observable.** The
   pinned helper calls `strtoumax(s, endp, 0)` (`strtou.h:47`), while
   `strtoPre` and both `strtoumaxPost` branches require `.int 10`
   (`ExternString.lean:385-421`). `strtoumax_contract_base_zero` and
   `contractCall_strtoumax_base_zero` pin both the predicates and the dispatch.
   `strtou_` classifies `ERANGE` by reading `errno` after the call, but `SState`
   has no world (`Exec.lean:791-797`) and every contract result reaches the heap
   through `memOfWorld w = w.mem` (`ExternStep.lean:33`); the projection forgets
   errno (`memOfWorld_errno_blind`).

The source frontend's construct refusals are the same finding at translation
time. The helper is a GNU statement expression (`({ … })`), a `_Generic`
selection and a pointer/address-heavy body; `Translate.lean` refuses
`CabsEgcc_statement` (:131) and `CabsEgeneric` (:99) at its expression fallback
(:811), and admits address-of only over a subscript (:762-770). The admission IR
is closed on both constructs (`IR.lean:69`, :105; `Check.lean:702-707`, :844);
the live gap is the source frontend and the source relation.

## 8. The measured gap and the S1 input

The gap table names the construct or obstruction, the module that carries it,
the missing lemma/lowering/contract, and the path that closes it. Rows 1–4 are
frontend lowerings the source vocabulary can encode; rows 5–8 are missing
semantics, contracts or terms.

| # | construct / obstruction | anchor | missing | closes in |
| --- | --- | --- | --- | --- |
| 1 | address-of-local `&v`, `&status`, `endp = &end` | `Exec.lean:702-704` (fault); `Translate.lean:762-770` (address-of only subscript), no `CabsIndirection` arm (`:811`); no `declCell` emission in `Translate.lean`; `lib/atoi/strtoi/strtou.h:31-37`, `strtoi.h:31-37`; fact `evalAddr_local_faults` | lower `CabsAddress` of a local to `declCell` + the cell pointer, and `CabsIndirection` to `index`/`SLValue`; `Syntax.lean:363-366`, :402 and `Typing.lean:736-737` already carry the semantic forms | S1, `Translate.lean` |
| 2 | GNU statement expression at the three `a2i` sites | `c/newuidmap/admission/constructs.tsv` `stmt-expr` rows for `get_map_ranges` at `lib/idmapping.c:49,59,66,73`; `Translate.lean:131` and :811; IR closed at `IR.lean:105`, `Check.lean:844` | a hoisted statement sequence with the final expression as the value | S1, `Translate.lean` |
| 3 | call in a declaration initializer | `translateExpr` has no call arm; calls lower only as statements (`Translate.lean:876`, :891, :903); `SExpr` has no call constructor (`Syntax.lean:413`) | the `T x = f(…)` → `.call … (some (x,T))` lowering the assignment path already emits | S1, `Translate.lean` |
| 4 | `_Generic` selection | `constructs.tsv` `generic-selection` rows at `lib/idmapping.c:59,66,73`; `Translate.lean:99`; the Clang importer resolves it (`ClangImport.lean:1972-1983`); IR closed at `IR.lean:69`, `Check.lean:702-707` | none on the importer path; the selected arm is what reaches Cabs, so no source generic constructor is needed | S1, `Translate.lean` |
| 5 | no extern transition for `strtoumax` | `Exec.lean:141-153`; signature `Typing.lean:450`; facts `extern_layer_strtoumax`, `sStep_strtoumax_externCall` | a `strtoumax`/`strtoimax` transition, or a proof that the contract-aware executor refines `SHaltsTo` at the observable | S1, `Exec.lean` or `ExternStep.lean` |
| 6 | base-10-only `strtoumax` contract | `ExternString.lean:385-421`; fact `strtoumax_contract_base_zero`, `contractCall_strtoumax_base_zero` | a base-0 contract row, and the signed probe `strtoi_(s, endp, base, 0, 1, …)` at the three sites | S1, `ExternString.lean` |
| 7 | errno not observable through the extern projection | `SState` `Exec.lean:791-797`; `externCallExec` :689; `memOfWorld` `ExternStep.lean:33`; the helper reads errno at `strtou.h:49-56`; fact `memOfWorld_errno_blind` | an errno channel in the source state/outcome, or a proof the status does not need it (it does: `ERANGE`) | S1, `Sealean/C/Source` |
| 8 | no committed term for the admitted unit | the IR is built at check time from recorded Cabs dumps (`Admission/Check.lean`, `checkTranslationUnit`), not committed as a `TStmt`/`Program` value | a source `Program` (or an IR term plus the §4 refinement) for `idmapping` | S1, `Sealean/C/Source` and `Sealean/C/Frontend` |

The admission study's `c/newuidmap/admission/gaps.tsv` and `unsupported.tsv`
still list the statement expression and `_Generic` as blocking/deferred. Those
rows predate the checker's `CabsEgcc_statement` and `CabsEgeneric` rules; the
measurement here is the source frontend's, and the admission IR is closed on both.

**Ordered S1 input.** (0) Lower the pointer/address constructs of row 1 and emit
an address-taken local as `declCell`; (1) lower the statement expression and the
call-in-initializer of rows 2–3, and emit the `idmapping` unit as a source
`Program`; (2) give `strtoumax`/`strtoimax` a transition, or prove the
contract-aware executor refines `SHaltsTo` (row 5); (3) add the base-0 and signed
probe rows (row 6); (4) make errno observable (row 7); (5) materialise the
admitted unit term and prove the §4 refinement (row 8). On (0)–(5) the pilot
becomes `ExecBridge` with `Obs := ConvResult`-shaped data and
`transcribe := cA2i`, closed by `a2i_refines`; no transcription is re-proved.

## 9. Trusted and excluded

- **Trusted, unchanged.** The 85 frozen extern contracts
  (`Sealean/Semantics/ExternInventory.lean`, `ExternString.lean` and the family
  modules), the semantics' own value/memory model, and Clang as the parser that
  produced the recorded Cabs dumps.
- **Excluded, unchanged.** Compiler, binary, ABI, linker and machine-code
  correspondence; kernel application of a mapping; the NSS plugin; live and
  `commonio` store equality; and the numeric-login-name grant/refusal
  correspondence, which stays bounded by the proved two-sided counterexample.
- **S0's boundary note.** The extern contracts are trusted as the enumerated
  frozen table (roadmap *Trusted*), and their agreement with the source
  transition table is a measured gap, not a trusted equivalence: the source
  layer's extern rule is the hardcoded `externExec` transition, whose only
  runnable entry returns `void` where the `memcpy` post names the destination
  pointer, and whose projection drops errno (§6). `_Generic` is resolved by the
  Clang importer before Cabs on the R4 path; the source frontend's direct-Cabs
  refusal is recorded but is not the live obstruction.

## 10. Checks and kernel receipt

The bridge census is `bash tests/newuidmap/bridge/conversion/run.sh`. It builds
`Sealean.Newuidmap.Bridge.Interface` and `Sealean.Newuidmap.Bridge.Conversion`,
elaborates `tests/newuidmap/bridge/conversion/Check.lean` and `Fixtures.lean`,
requires exactly one `#print axioms` report per listed declaration within
`{propext, Classical.choice, Quot.sound}` with no `sorryAx`, and checks five
census rows: the bridge directory contains `Conversion.lean` and
`Interface.lean` (sibling bridge modules are additive); the single emitted source
translation unit; the construct census on both sides with controls; the
errno/projection census; and this page's counts. The evaluator fixtures are
`Fixtures.lean`; the emitted program's inventory is carried by the kernel
theorems `shippedProgram_functions` and `shippedProgram_no_conversion`, because
the evaluator overflows on the emitted term.

```text
census rows: 5
guard rows: 5
```

The axiom census reported by `Check.lean`:

| declaration | axioms |
| --- | --- |
| `returned_eq_some` | `propext` |
| `ExecBridge.obs_unique` | `propext`, `Classical.choice`, `Quot.sound` |
| `twoStmt_halts` | `propext`, `Classical.choice`, `Quot.sound` |
| `twoStmt_returns` | `propext`, `Classical.choice`, `Quot.sound` |
| `twoStmtBridge` | `propext`, `Classical.choice`, `Quot.sound` |
| `shippedProgram_no_conversion` | `propext`, `Classical.choice`, `Quot.sound` |
| `extern_layer_strtoumax` | `propext`, `Classical.choice`, `Quot.sound` |
| `sStep_strtoumax_externCall` | `propext`, `Classical.choice`, `Quot.sound` |
| `strtoumax_contract_base_zero` | `propext` |
| `contractCall_strtoumax_base_zero` | `propext`, `Classical.choice`, `Quot.sound` |
| `memOfWorld_errno_blind` | none |
| `evalAddr_local_faults` | `propext`, `Classical.choice`, `Quot.sound` |
| `externContractsHold_memcpy` | `propext`, `Classical.choice`, `Quot.sound` |
| `not_externContractsHold_unregistered` | `propext`, `Classical.choice`, `Quot.sound` |

The kernel receipt for the bridge module is
`run/sealean-newuidmap/evidence-s0/evidence-s0/proof-receipt.json` (run root
`.omp`). It binds `Sealean.Newuidmap.Bridge.Conversion` at source
`19db25bee9d14bb4afa6a5a2a9ec903ec372dbd27dcb86bd3d722093af94aee6` (the committed
`Conversion.lean` bytes), target `Sealean`, toolchain
`leanprover/lean4:v4.35.0`, a fresh whole-module build, the import closure and
the fourteen assumption rows. The trace is `module.olean.trace` with sha256
`2cf597e9c668a698bf7f0627f20305cab6053349cf23cc03a275155c63cdc4d3`; the bound
build log has sha256
`ddfe615f39154d85379a898f6d029fc2c472b28a953ab1b92a1a338c31a0508f`. The
`omp-proof axioms` replay exits 0 with every `excess` list empty. The companion
`Interface.lean` bytes are
`9f81818f1b3a27190cf4ca1ef7e6f679cb9ff14ee3c4494c2ea9f80a9d1fb35e` and are in the
receipt's import closure. The receipt's whole-module build is fresh
(`provenance.kind = "fresh"`, `"completed"`), its fourteen assumption rows are the
census below, and `omp-proof axioms` reports an empty `excess` list for every
row.

The repository gate is the standard one:

```sh
~/.elan/bin/lake build && bash tests/checks/axioms.sh && \
  bash tools/check_parser_source.sh --gate
```

On the delivered tree the gate exits 0: the whole build succeeds, the axiom
check passes, and the source gate reports `source gate OK (C revision
ca08baf444f2ae191521589d4be899881e9fdd440988ac7685944d6a9daa7b37)` with sixteen
reports within `{propext, Classical.choice, Quot.sound}` after re-elaborating
`Sealean/C/SourceSemantics.lean`, `Sealean/C/Source/Program.lean` and the
source-body modules. None of the checks edits a pinned contract, a scenario, or
a generated tree; the bridge modules and the census are additive under their
owned paths.
