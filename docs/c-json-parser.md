# C JSON parser proof report

This page is the final report for the shipped C JSON parser entry. It names the
theorems that are proved, the axioms the proofs may use, the data model and the
entry limits, the source and artifact identity, the evidence behind each
roadmap item, and the trust boundary. It is a status record: the theorems are
kernel-checked statements about Lean models of the shipped `json_parse` entry,
not about a compiled program.

The headline result is the generic source theorem
`Sealean.C.Source.publicContract_of_helper_runs (p : Program)
(hentry : EntryCompositionShape p) (hhelp : SourceHelperRuns p) :
PublicContract p` (`Sealean/C/Source/Public.lean`), proved over the independent
source semantics in `Sealean/C/Source/` — `Syntax`, `Typing`, `Exec` and
`Compose` — for any program `p` carrying the fixed entry and helper signature
shape `EntryCompositionShape p` and the eight universal helper body runs
`SourceHelperRuns p`. The generic theorem does not bind `p` to the pinned
source. Its shipped corollary is
`Sealean.C.Source.shipped_json_parse_c_correct : ShippedJsonParseCCorrect`
(`Sealean/C/Source/Public.lean`), where `ShippedJsonParseCCorrect :=
PublicContract shippedProgram`, obtained from `entryCompositionShape_shipped`
and `sourceHelperRuns_shipped`; its subject is the emitted `Program` term
`Sealean.C.Source.shippedProgram` that the reader in
`Sealean/C/Source/Program.lean` produces from the pinned `c/json_parser.c` and
`c/json_parser.h` bytes, whose digests are pinned in section 8. Its
model-side companion is the call-boundary
theorem `Sealean.Json.jsonParse_entry_correct_cReference`
(`Sealean/Json/CBoundary.lean`), and
`Sealean.Json.json_parse_c_total_correct` is the reified-model-body theorem.
All are kernel-checked statements about Lean models of the admitted subset;
none is a statement about a compiled program.

**Verdict.** The source-level result is complete for the shipped parser as a
corollary of the generic theorem. `Sealean.C.Source.publicContract_of_helper_runs`
proves `PublicContract p` for any program `p` that has the fixed entry and
helper signature shape `EntryCompositionShape p` and the eight universal helper
body runs `SourceHelperRuns p`; `ShippedJsonParseCCorrect` is
`PublicContract shippedProgram`, and `shipped_json_parse_c_correct` proves it
from `entryCompositionShape_shipped` and `sourceHelperRuns_shipped`.
`publicContract_of_helper_runs` itself is conditional on its shape and helper
hypotheses and makes no digest claim about `p`; the digest binding belongs to
the shipped instantiation at `shippedProgram`. For every
call admitted by `SourceAdmittedCall p`, the independent source program has a
returning run, every maximal run returns the same value and heap with no fault
and no divergence, any change is confined to the tape's `8*cap`-byte region and
every input byte is preserved, the returned word is the policy status, and the
model's public decoder reads the final heap as `cEntryObservation bs cap`. Its
subject for the shipped corollary is the `Program` term
`Sealean.C.Source.shippedProgram` that the reader emits from the pinned bytes,
not a compiled artifact; the source semantics and its trust boundary are the
ABI revision 2 section above and section 6.

The model-side companion is complete at the call boundary.
`Sealean.Json.jsonParse_entry_correct_cReference` is the unconditional
shipped-entry theorem: it starts from the entry's actual arguments and initial
heap, proves termination, terminal uniqueness and fault freedom, identifies the
returned status word with the reference status, identifies the decoded final
heap with the entry's observation, and states the reference's `ok`, `invalid`,
capacity and depth policy under the shipped `json_parse` name. It discharges
the five-field `CReferencePremise` at the constructed canonical `cReference`, so
it carries no reference premise of its own. `Sealean.Json.jsonParse_entry_correct`
remains the general-premise form; the five fields are Lean-LLVM equalities only
for a reference other than `cReference`.

`Sealean.Json.json_parse_c_total_correct` is the reified-model-body theorem: it
is stated over the reified shipped `json_parse` body and the source admission
`sourceAdmittedCall`, and it gives termination, terminal uniqueness, fault
freedom, the returned status word, the written-region frame with per-byte input
and unrelated-cell preservation, the public decode, the replaced `json_lex` and
`json_machine` summary steps, and the reference policy on its `ok` and refusal
branches. The reified-model-body declaration is stated in full in the ABI
revision 2 section below; the independent source program's theorem is the
headline above.

**No compiled binary, compiler, lowering or machine correspondence is
claimed**; the boundary is section 12.

## ABI revision 2 and the final source-level types

The entry fixes the count-bearing ABI and the final source-level contracts.

- `c/json_parser.c` stores `tape[0] = s;` and
  `tape[1] = s == 0 ? r / 16 : 0;`. Word 0 is the status octet; word 1 is the
  committed record count on success (the refusal offset, zero, otherwise).
- The capacity counts 64-bit words and has the tape's two-word minimum:
  `sourceAdmittedCall` (and `jsonFullPre`) require `2 ≤ cap`, and the tape is
  8-byte aligned (`to' % 8 = 0`). A call with `cap < 2` is not admitted.
- The whole tape `[tape, tape + 8*cap)`, both header words included, is
  disjoint from the input `[data, data + n)`:
  `db ≠ tb ∨ to' + 8*cap ≤ do' ∨ do' + n ≤ to'` (`fullDisjointInputTape`).
  Because `2 ≤ cap` implies `8*cap ≥ 16`, the clause covers both header words.
  The revision-1 clause allowed the input to end at `to' + 16`, inside both
  header words.
- `jsonParse_source_entry` is the model-level entry contract at revision 2. It
  starts from `sourceAdmittedCall`, returns the policy status, and concludes
  `decodePublicResult m' tb to' = some (cEntryObservation bs cap)`. The decoder
  reads word 0, word 1, and exactly `publicCount` record words from `tape + 2`
  through `heapRecordWordsOpt`, which refuses a missing word in the declared
  prefix. No ghost token count is passed to it.
- `decodePublicResult_public` reconstructs the entry observation from the two
  header words and the committed prefix; `decodePublicResult_congr` shows the
  decoder consult only that prefix; `decodePublicResult_none_of_missing_prefix`
  shows a missing word inside the count is a refusal.
- `oldDisjoint_admits_overlap` records the old-clause witness: same block,
  `do' = 8, to' = 0, n = 4, cap = 3` is admitted by the revision-1 clause and
  refused by revision 2; the second header word then starts at the input's first
  byte. The witness is admission-level: it shows the old clause admits the
  aliasing shape, and full disjointness is what keeps the entry's header stores
  off those input bytes. `oldStatusStore_regression` records the store
  regression: with the old
  zero second word the public decoder returns zero tokens on the accepting
  `null` input, while the entry observation has one.

The reified-model-body theorem is no longer an interface. The declaration
exists in `Sealean/Json/CBoundary.lean` and is proved; its subject is the
reified shipped `json_parse` body (`sourceJsonParse`) and its admission is
`sourceAdmittedCall`.
Copied from that file:

```lean
theorem json_parse_c_total_correct (cap : Nat) (bs : Bytes) (args : List Val) (m : Mem)
    (hcall : sourceAdmittedCall cap bs args m) :
    sourceJsonParse.name = "json_parse" ∧
      ∃ (db tb : Block) (do' to' : Offset) (n : Nat) (v : Val) (m' : Mem),
        args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
          n = bs.length ∧
          HaltsTo (initState sourceJsonParse args m) (.ret v m') ∧
          (∀ v' m'', HaltsTo (initState sourceJsonParse args m) (.ret v' m'') →
            v' = v ∧ m'' = m') ∧
          (∀ fl, ¬ HaltsTo (initState sourceJsonParse args m) (.fault fl)) ∧
          v = .int (Abi.statusCode (refStatus bs cap) : Int) ∧
          jsonFrame m m' tb to' (16 + 8 * refLexCount bs cap) ∧
          (∀ i, i < bs.length → m'.cell? db (do' + i) = m.cell? db (do' + i)) ∧
          (∀ (b : Block) (o : Offset), b ≠ tb → m'.cell? b o = m.cell? b o) ∧
          decodePublicResult m' tb to' = some (cEntryObservation bs cap) ∧
          sourceSummarySteps cap bs args m ∧
          (refStatus bs cap = .ok →
            (cEntryObservation bs cap).status = .ok ∧
              (cEntryObservation bs cap).tokens = refLex bs ∧
              ∃ w : JValue, walkValidDocument bs w ∧
                withinLimits ⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩ bs w) ∧
          (refStatus bs cap ≠ .ok →
            (cEntryObservation bs cap).status = refStatus bs cap ∧
              (cEntryObservation bs cap).refusal = some ⟨0, 0, 0, 0⟩)
```

The placeholder vocabulary of the earlier interface maps onto this flat
statement as follows. `CExec` is the `HaltsTo (initState sourceJsonParse args m)
(.ret v m')` conjunct. `AllMaximalExecutionsReturn` is the terminal-uniqueness
conjunct together with the fault-freedom conjunct: every other halting return
from the same initial state returns `v` and `m'`, and no run from it faults.
`InputAndCallerFramePreserved` is the `jsonFrame` conjunct plus the per-byte
input-preservation conjunct and the unrelated-cell conjunct.
`final.value` is `v` and `final.heap` is `m'`; `DecodePublicResult` is
`decodePublicResult`. No `CReturn`, `CExec`, `shippedTranslationUnit` or
`AllMaximalExecutionsReturn` declaration exists for the reified-body theorem.
The independent source contract described below declares its own vocabulary —
`SourceResult`, `CReturns`, `AllMaximalSourceRunsReturn`,
`InputAndCallerFramePreserved`, `DecodePublicResult`, `ReferenceResult` and
`ReturnedStatusAgrees` — as the clauses of `PublicContract p`, with
`ShippedJsonParseCCorrect := PublicContract shippedProgram`, which
`Sealean.C.Source.shipped_json_parse_c_correct`
(`Sealean/C/Source/Public.lean`) proves for every admitted call.

`sourceSummarySteps` is the model-level definition that records the entry's two
replaced summary steps: the `json_lex` call and, when the lexer's status is
`ok`, the `json_machine` call, each as a kernel execution together with the
matching source-level `HaltsTo` fact. It is a conjunct of the theorem above,
and `Json.sourceSummarySteps_holds` concludes it at every admitted call. The
independent source-level summary is `Sealean.C.Source.SourceSummarySteps p`
(`Sealean/C/Source/Compose.lean`), stated over an arbitrary `Program p`;
`sourceSummarySteps_holds p ...` derives it from `SourceHelperRuns p`, and
`sourceSummarySteps_CReturns p ...` executes the fixed entry body
`jsonParseBody` under `EntryCompositionShape p` and the summary to a returning
run with the policy status and the frame. At `p := shippedProgram` the entry
shape is `entryCompositionShape_shipped` and the helper runs are
`sourceHelperRuns_shipped`.
`sourceReachableSteps` is the composition of all eight reachable
kernel-to-source links: the two summary sites plus `scan_token`,
`scan_string`, `literal`, `rfc_number`, `scan_number`, and `grammar_step` on
its table domain `st < 10 ∧ tag < 11`. The inner links are the source-body
modules' theorems, `Sealean.C.Lex.scanTokenKernel_exec_source` and its
neighbours in `Sealean/C/Lex.lean`, and
`Sealean.C.GrammarTable.grammarStep_kernel_exec`; the two summary links are
stated in `Sealean/Json/CBoundary.lean`. The bundle is the conjunction of those
eight proved statements, so a weakened link fails to elaborate there. Nothing
in it claims a compiled correspondence.

### The independent source semantics

The source semantics is the language of `c/json_parser.c`, separate from the
model's front end and stated over the admitted subset. It shares only the
value, memory, type and fault layer with the model: `Sealean.Val` and
`Sealean.Mem` (`Sealean/Core/Val.lean`, `Sealean/Core/Mem.lean`),
`Sealean.Ty` (`Sealean/Core/Ty.lean`), and `Sealean.Fault`
(`Sealean/Core/Basic.lean`). It does not read the model's front end.

- `Sealean/C/Source/Syntax.lean` fixes the source type language: `void`,
  `uint8_t`, `uint32_t`, `uint64_t`, `int`, `long`, one pointer level, and the
  aggregate types `array` and `struct` (a struct as its recorded size and
  alignment), with `STy.target` mapping the scalars and pointers to the LP64
  target (`u8 → Ty.u8`, `u32 → Ty.u32`, `u64 → Ty.u64`, `int → Ty.i32`,
  `long → Ty.i64`, a pointer to `Ty.ptr` of its target) and the aggregates to
  `Ty.array` and `Ty.struct`. A decimal literal is
  typed by value (`numTy`: `int` when it fits, else `long`), an unsuffixed
  hexadecimal one by `hexNumTy` (`int`, then `uint32_t`, `long`, `uint64_t`);
  `promote` takes a sub-`int` type to `int`; `usualArith` and `usualConversion`
  are the usual arithmetic conversions. The JSON unit's expressions are `num`,
  `var`, `index`, unary, arithmetic, comparison, `&&`, `||` and the
  conditional; the module also carries the forms the WAL units need —
  `hexNum` for the hexadecimal literal, `shift`, `cast`, `addrOfIndex`,
  `ptrCmp`, `undef`, the struct field and array-field nodes `fieldLoad`,
  `addrOfField` and `decay`, and the library expressions `memcmp` and
  `bswap32` (`docs/c-semantics.md` section 5). Lvalues are variables and
  indexing; the typed statements are `skip`, `seq`, `decl`, `declCell`,
  `assign`, `ite`, `loop`, `ret`, `call` with a typed destination, and the
  library statement `externCall`, with the untyped `declUninit`, `do`/`while`
  and `+=` forms lowering to them (section 6). A declaration is at function-body
  top level only, and bodies are right-nested `seq` chains.
- `Sealean/C/Source/Typing.lean` states the syntax-directed judgment through
  `Assignable`, `Promote`, `ExprTyping`, `LValueTyping`, `ArgsTyping`,
  `StmtTyping`, `FuncTyping` and `ProgramTyping`, together with the checker
  `checkProgram` and its soundness lemma `checkProgram_sound`. The reader
  infers each expression's annotation and the kernel checks it.
- `Sealean/C/Source/Exec.lean` is the relational small-step semantics
  `SStep`/`SResume`/`SResumeRet`/`SRunN`/`SHaltsTo`/`SDiverges` over
  `(locals, memory, program, return type, statement, continuation)`.
  Expression evaluation reads each node's declared type; every conversion the
  typing records is performed (declaration, local and heap assignment, return,
  call argument, call destination) and an unconvertible value faults. Calls
  push real frames, with no summary constructor, and the entry binder
  `initState` binds the caller's arguments unchanged. Arithmetic delegates to
  `Val`: unsigned arithmetic wraps modulo the type width, while signed
  overflow, division by zero and an invalid shift are faults.
- `Sealean/C/Source/SourceRun.lean` gives the computable `sStepFun`/`sRunFun`,
  the agreement facts `SStep_iff_sStepFun` and `SRunN_iff_sRunFun`, the
  determinism facts `SStep_deterministic`, `SRunN_deterministic` and
  `SHaltsTo_deterministic`, the divergence/halting fact `SDiverges_not_halts`,
  the source contracts `CReturns`/`AllMaximalSourceRunsReturn`, and the fault
  predicates `CFaults`/`CFaultsWith`.
- `Sealean/C/Source/Compose.lean` gives the `SourceHelperRuns` interface, the
  fixed entry body `jsonParseBody`, the entry/helper signature shape
  `EntryCompositionShape`, the program-generic summary relation
  `SourceSummarySteps`, and the generic entry composition
  `sourceSummarySteps_holds p` / `sourceSummarySteps_CReturns p`.
- `Sealean/C/Source/Progress.lean` states the program-generic source-layer
  progress and classification API: `StmtRetSafe`/`ContRetSafe`, `StateSafe`,
  `AdmittedEntryState` (`checkProgram` plus named entry lookup, with no
  `shippedProgram`/`wellFormed`), `Reach`, `admittedEntry_progress`,
  `admittedEntry_not_stuck`, call/return boundary preservation, and the four
  classification predicates with distinct witnesses. Progress is over legacy
  `SStep` and applies only to reachable states of admitted entries; it means
  terminal or one continuing step, not termination (`spinProg` diverges). The
  stuck witness is necessarily non-admitted because typing admits `.ret none`
  only at `void`; `stuckState_not_admitted` and `callStuck_unadmitted` record
  that boundary.

**The independent source contract.** The contract is stated over the
translation unit's own source semantics, independently of the model, for an
arbitrary program `p`. `Sealean.C.Source.PublicContract (p : Program)`
(`Sealean/C/Source/Theorem.lean`) quantifies over every call admitted by
`SourceAdmittedCall p` — the four-argument ABI signature plus the model's
`sourceAdmittedCall` — and concludes, for one `SourceResult` carrying the
returned value and the final heap. `Sealean.C.Source.ShippedJsonParseCCorrect`
is the alias `PublicContract shippedProgram`. Copied from that file:

```lean
/-- **The public source-entry contract for a program `p`.** Every source-admitted
`json_parse` call has a return, every maximal run returns the same value and
heap, no run faults, the written region and the input bytes are preserved, the
returned word is the policy's status code, and the final heap decodes to the
reference observation. -/
def PublicContract (p : Program) : Prop :=
  ∀ (args : List Val) (m : Mem) (bs : Json.Bytes) (cap : Nat),
    SourceAdmittedCall p args m bs cap →
      ∃ r : SourceResult,
        CReturns p "json_parse" args m r ∧
          AllMaximalSourceRunsReturn p "json_parse" args m r ∧
          InputAndCallerFramePreserved args m r.mem ∧
          ReturnedStatusAgrees bs cap r ∧
          DecodePublicResult args r = ReferenceResult bs cap

/-- The shipped parser's contract: the generic public contract at the shipped
program. -/
def ShippedJsonParseCCorrect : Prop := PublicContract shippedProgram
```

Its five conjuncts read as follows:

- `CReturns` and `AllMaximalSourceRunsReturn`: some run of `json_parse` returns
  it, every maximal run returns the same value and heap, no run faults, and no
  run diverges. The relation is the relational small-step `SStep`/`SRunN`, not a
  computable runner; the theorem proves termination and terminal uniqueness for
  every admitted call, and `SStep_deterministic` with `SRunN_deterministic`
  (`Sealean/C/Source/SourceRun.lean`) establishes that every step and run has
  at most one successor.
- `InputAndCallerFramePreserved`: the run left every cell outside the tape
  region `[tape, tape + 8*cap)` unchanged and left every input byte unchanged.
  The `8 * cap` length is the weakening of the model's
  `16 + 8 * refLexCount bs cap`: this type does not know the committed count.
- `ReturnedStatusAgrees`: the returned word is the policy's status code.
- `DecodePublicResult args r = ReferenceResult bs cap`: the model's public
  decoder reads the source run's final heap back to `cEntryObservation bs cap`.

The generic theorem is `publicContract_of_helper_runs (p : Program)
(hentry : EntryCompositionShape p) (hhelp : SourceHelperRuns p) :
PublicContract p`, in `Sealean/C/Source/Public.lean`. It unfolds
`PublicContract p`, obtains the entry data from
`source_entry_public_data p hentry hhelp`, and closes the five conjuncts; the
entry data itself uses `sourceSummarySteps_holds p` and
`sourceSummarySteps_CReturns p` in `Sealean/C/Source/Compose.lean`. The entry
body `jsonParseBody` is fixed by `EntryCompositionShape p`, and
`entryCompositionShape_shipped` proves the shape at `shippedProgram`.
`sourceEntry_halts_of_helper_runs` is parameterized over `p` with
`EntryCompositionShape p` and `SourceHelperRuns p`; `sourceEntry_witness` is
the unconditional null-input run and `sourceSummarySteps_witness` is the
shipped summary witness, both retaining their `shippedProgram` instantiations.

`Sealean.C.Source.shipped_json_parse_c_correct` is the corollary
`publicContract_of_helper_runs shippedProgram entryCompositionShape_shipped
sourceHelperRuns_shipped`. Its subject is the `Program` term
`Sealean.C.Source.shippedProgram` that the reader emits from the pinned bytes
(sections 3, 6 and 8). `sourceHelperRuns_shipped`
(`Sealean/C/Source/HelperRuns.lean`) proves `SourceHelperRuns shippedProgram` —
one universal finite body run for each of the eight reachable helper targets:
`json_lex`, `json_machine`, `scan_token`, `scan_string`, `literal`,
`rfc_number`, `scan_number` and `grammar_step`. `shippedProgram` has nine
functions: the `json_parse` entry and the eight helper targets the source call
graph names (eight call targets).

The candidate fixture `tests/public-contract/CandidateProgram.lean` exercises
the generic theorem without a second composition proof. Its
`candidateProgram` changes only the `literal` helper body, wrapping it as
`SStmt.seq SStmt.skip f.body`; `candidate_entry_shape` proves
`EntryCompositionShape candidateProgram` and `candidate_changed_helpers` pins
that `changedBodyNames candidateProgram shippedProgram = ["literal"]`, that
all function names are unchanged, and that the `literal` lookup body is
`some (SStmt.seq SStmt.skip (bodyOf shippedProgram "literal"))`.
`candidate_program_ne_shipped` shows the candidate is distinct from the shipped
program, and `candidate_entry_changed_not_entry_shape` shows that wrapping the
`json_parse` entry body in `SStmt.skip` is rejected by
`EntryCompositionShape`. The theorem
`candidate_public_contract (hhelp : SourceHelperRuns candidateProgram) :
PublicContract candidateProgram` is a one-line application of
`publicContract_of_helper_runs candidateProgram candidate_entry_shape hhelp`.
`SourceHelperRuns candidateProgram` is a hypothesis there, not proved:
`HelperRuns.lean` keeps the eight universal run theorems at `shippedProgram`.
The driver `tests/public-contract/CandidateRun.lean` checks the candidate rows
at elaboration time and prints them only after every ascription has
elaborated; `tests/public-contract/check.sh` runs it and the census.

The generic theorem `publicContract_of_helper_runs` and four shipped theorems
are exported from `Sealean/C/Source/Public.lean`:
`shipped_json_parse_c_correct` (the contract above, where
`ShippedJsonParseCCorrect` is the alias of `PublicContract shippedProgram`),
`shipped_json_parse_c_public_decode` (the caller-visible tape: the two public
header words, the committed record prefix, and the decoded observation),
`shipped_json_parse_c_reference_agreement` (for every admitted call, the
policy's `ok` and refusal content of the decoded observation), and
`shipped_json_parse_c_witness` (the theorem instantiated at the admitted
two-space-then-`null` call at capacity three and at the admitted
capacity-refusing call at capacity two). The non-vacuity witnesses
`admitted_call_inhabited`, `reference_result_null` and the capacity-one
non-admission example are in `Sealean/C/Source/Theorem.lean`;
`Json.refStatus_null_two` is in `Sealean/Json/CBoundary.lean`; and
`sourceEntry_witness` is in `Sealean/C/Source/Compose.lean`.

The source program is also checked against the source typing judgment: the
kernel proves `ProgramTyping Sealean.C.Source.shippedProgram` through
`checkProgram_sound` applied to a `decide` of the checker's verdict
(`shippedProgram_typed_check` and `shippedProgram_typed`), and the same
checker rejects a one-statement program whose assignment is an
integer/pointer conversion (`illTyped_not_check`). A `Bool` verdict alone is
not the typing claim; the soundness lemma is what makes it one.

**Source-pin status.** `tools/check_parser_source.sh` pins the source digest
`ca08baf444f2ae191521589d4be899881e9fdd440988ac7685944d6a9daa7b37` and the
header digest `00fe41c0dc9c2c8d81d8777331f78c1979a25428e980994643492b29ea9cdf47`,
and its `--gate` mode re-elaborates `Sealean/C/SourceSemantics.lean`,
`Sealean/C/Source/Program.lean` and the source-body modules; on this tip it
printed `source gate OK (C revision
ca08baf444f2ae191521589d4be899881e9fdd440988ac7685944d6a9daa7b37)` with 16
axiom reports within `{propext, Classical.choice, Quot.sound}`. Section 8 has
the digests and the store lines; section 11 has the commands. The Lean source
pins live in `Sealean/Examples/ParserSlice.lean` (`parserHeaderPins`, shared by
`ParserFull` and `ParserScalars`) and were updated in the same change.

## 1. The theorem

The declaration is `Sealean/Json/CBoundary.lean:596`, reproduced here unchanged:

```lean
theorem jsonParse_entry_correct (cap : Nat) (r : Reference)
    (P : CReferencePremise cap r) (bs : Bytes) (args : List Val) (m : Mem)
    (hcall : jsonParseCall cap bs args m) :
    ∃ (db tb : Block) (do' to' : Offset) (n : Nat) (v : Val) (m' : Mem),
      args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
        n = bs.length ∧
        HaltsTo (initState jsonFullFunc args m) (.ret v m') ∧
        (∀ v' m'', HaltsTo (initState jsonFullFunc args m) (.ret v' m'') →
          v' = v ∧ m'' = m') ∧
        (∀ fl, ¬ HaltsTo (initState jsonFullFunc args m) (.fault fl)) ∧
        v = .int (Abi.statusCode (refStatus bs cap) : Int) ∧
        decodeHeapWords m' tb to' ((cEntryObservation bs cap).tokens.length) =
          some (cEntryObservation bs cap) ∧
        (match r.parse bs with
         | .ok t =>
             (cEntryObservation bs cap).status = .ok ∧
               (cEntryObservation bs cap).tokens = r.tokensOf t ∧
               ∃ w : JValue, walkValidDocument bs w ∧
                 withinLimits ⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩ bs w
         | .error e =>
             (cEntryObservation bs cap).status = r.statusOf e ∧
               (cEntryObservation bs cap).refusal = some (r.errorOf e))
```

The binders are the capacity `cap`, the reference `r`, the premise `P`, the
input bytes `bs`, the argument list `args` and the initial heap `m`; `hcall`
admits the call. The conclusion reads as follows.

- `args` is the four-argument call shape: input pointer, input length, tape
  pointer and capacity.
- `n = bs.length`, so the entry's length argument is the byte string's length.
- `HaltsTo (initState jsonFullFunc args m) (.ret v m')` is termination at a
  return.
- Every other halting return from the same initial state returns the same value
  and the same heap: the terminal result is unique.
- No run from the same initial state reaches a fault.
- `v` is the status code of `refStatus bs cap`.
- `decodeHeapWords` applied to the final heap, tape block, tape offset and token
  count returns the entry's observation `cEntryObservation bs cap`.
- On the reference's `.ok` branch the entry's status is `ok`, its token list is
  the reference's `tokensOf t`, and the accepted document is walk-valid and
  within `⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩`. On the `.error` branch the entry's
  status is the reference's `statusOf e` and its public refusal is the
  reference's `errorOf e`.

The entry-only precursor `Sealean.Json.jsonParse_entry`
(`Sealean/Json/CBoundary.lean:508`) carries the same run facts, the returned
status word and the decoded-heap equality, together with the written-region
frame; it has no reference premise or reference match. This form adds the
reference agreement through `P`. These two theorems keep the revision-1
ghost-count tape (`decodeHeapWords`, and a word 1 that is zero on success);
the revision-2 observable-count contract is `jsonParse_source_entry`, stated
over `sourceAdmittedCall`.

### The unconditional form

`Sealean.Json.jsonParse_entry_correct_cReference` removes `P` at the canonical
reference. It keeps every run fact of the conditional statement, adds
`jsonFullFunc.name = "json_parse"`, and replaces the `match` on `r.parse bs`
with two `refStatus`-keyed implications:

```lean
theorem jsonParse_entry_correct_cReference (cap : Nat) (bs : Bytes)
    (args : List Val) (m : Mem) (hcall : jsonParseCall cap bs args m) :
    jsonFullFunc.name = "json_parse" ∧
      ∃ (db tb : Block) (do' to' : Offset) (n : Nat) (v : Val) (m' : Mem),
        args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
          n = bs.length ∧
          HaltsTo (initState jsonFullFunc args m) (.ret v m') ∧
          (∀ v' m'', HaltsTo (initState jsonFullFunc args m) (.ret v' m'') →
            v' = v ∧ m'' = m') ∧
          (∀ fl, ¬ HaltsTo (initState jsonFullFunc args m) (.fault fl)) ∧
          v = .int (Abi.statusCode (refStatus bs cap) : Int) ∧
          decodeHeapWords m' tb to' ((cEntryObservation bs cap).tokens.length) =
            some (cEntryObservation bs cap) ∧
          (refStatus bs cap = .ok →
            (cEntryObservation bs cap).status = .ok ∧
              (cEntryObservation bs cap).tokens = refLex bs ∧
              ∃ w : JValue, walkValidDocument bs w ∧
                withinLimits ⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩ bs w) ∧
          (refStatus bs cap ≠ .ok →
            (cEntryObservation bs cap).status = refStatus bs cap ∧
              (cEntryObservation bs cap).refusal = some ⟨0, 0, 0, 0⟩)
```

`cReferenceParse` selects its `.ok` or `.error` branch by `refStatus bs cap`
(`cReference_parse_refuses` names the refusal branch), `cReference`'s
`statusOf` is the error's status field and its `errorOf` is `⟨0, 0, 0, 0⟩`, and
on `ok` the premise's `acceptTokens` identifies the tape's tokens with
`refLex bs` while `acceptDocument` supplies the walk-valid in-limits document.
The theorem is derived from `jsonParse_entry_correct` at
`r := cReference cap`, `P := cReference_premise cap`; it adds no parser proof.

## 2. Composition chain

In construction order, with module anchors:

- `jsonParse_entry_correct` is `jsonParse_entry` plus the five premise fields:
  the entry facts are obtained first, then the reference's parse result is
  matched and the premise supplies the `.ok` and `.error` branches.
- `jsonParse_entry` is `Examples.jsonFull_totalCorrect`
  (`Sealean/Examples/ParserFull.lean:9684`), `Examples.jsonFull_faultFree`
  (`:10006`), `Examples.bytes_unique` (`Sealean/Examples/ParserScalars.lean:3642`),
  `Examples.refLex_tokensWellFormed` (`Sealean/Examples/ParserFull.lean:8592`),
  `decodeHeapWords_eq` (`Sealean/Json/CBoundary.lean:289`) and
  `heapRecordWords_recordBytes` (`Sealean/Json/CBoundary.lean:133`).
- `jsonFull_totalCorrect` rests on the lexer and machine total-correctness
  theorems and on the reference policy `machineStatus`/`lexCode`/`refStatus`
  (`Sealean/Examples/ParserFull.lean:63`, `:78`, `:82`), `refLex` (`:49`) and
  `fullRefMaxTokens` (`:32`).
- The reference side is `Walk.tokenize` (`Sealean/Json/Walk.lean:581`), the
  structural machine `Examples.drive` (`Sealean/Examples/Grammar.lean:128`), the
  observation `Examples.observe` (`Sealean/Examples/FullGrammar.lean:317`),
  and the policy above.
- `json_parse_c_total_correct` is the reified-model-body theorem:
  `jsonParse_entry_correct_cReference` supplies the run facts and the reference
  policy for it, `jsonFull_totalCorrect` the frame, the
  `publicWords`/`decodePublicResult_public` block the count-word decode,
  `sourceSummarySteps_holds` the two summary sites, and `sourceReachableSteps`
  the transitive dependency on all eight kernel-to-source links.
- `shipped_json_parse_c_correct` is the independent source-program corollary:
  `publicContract_of_helper_runs` supplies the generic entry summary from
  `entryCompositionShape_shipped` and `sourceHelperRuns_shipped` (the eight
  universal helper body runs); `sourceSummarySteps_holds p` and
  `sourceSummarySteps_CReturns p` compose the entry over `p`, its
  `16 + 8 * refLexCount bs cap` frame for the summary and its `8 * cap` frame
  for the contract; `Sealean.C.Source.Theorem` fixes the contract type and
  `Sealean.C.Source.Public` proves it. The candidate theorem
  `candidate_public_contract` reuses the same generic chain at
  `candidateProgram` with `candidate_entry_shape` and its
  `SourceHelperRuns candidateProgram` hypothesis.

On the reference side, the canonical form is `cReference_specCorrect`
(`Sealean/Json/CReference.lean:384`), obtained through `cReference_premise`
(`:309`), `cEntry_agrees` (`:358`) and `cEntry_specCorrect` (`:378`). The general
premise form is conditional: `cEntry_specCorrect cap r P` assumes
`P : CReferencePremise cap r`; only the constructed canonical reference has its
premise discharged.

At the call boundary, `jsonParse_entry_correct_cReference` is
`jsonParse_entry_correct` at `r := cReference cap`, `P := cReference_premise cap`,
with the reference match rewritten by `cReference_parse_refuses` and
`cReference`'s status and error fields. It adds no parser proof. Its entry-level
instantiations are `jsonParse_entry_invalid`, `jsonParse_entry_capacity`,
`jsonParse_entry_depth` and `jsonParse_entry_longNumber`, packaged through
`fullWitnessCall` and `jsonParse_entry_policy_run`.

The chain written as identifiers is
`jsonParse_entry_correct` ← `jsonParse_entry` + `CReferencePremise` ←
`jsonFull_totalCorrect`, `jsonFull_faultFree`, `bytes_unique`,
`refLex_tokensWellFormed`, `decodeHeapWords_eq`, `heapRecordWords_recordBytes`;
the canonical reference side is `cReference_specCorrect` ←
`cEntry_specCorrect` ← `cEntry_agrees` ← `cReference_premise`. The reference
policy's machine reading is `machineStatus` ← `consume`, `stepStkInf`, and its
observation agreement is `refStatus_refObservation_general`
(`Sealean/Examples/ParserFull.lean:801`).

## 3. The data model

This is the Lean model's data model; no compiled representation is claimed. The
front end elaborates at an LP64 target, and that target is an assumption record
rather than a machine claim.

- A pointer is a `(block, offset)` pair (`Val.ptr`); a block is an abstract
  identity, not a physical address.
- Memory is a partial map from block identity to an allocation with an extent,
  per-byte contents and per-byte write permission (`Sealean/Core/Mem.lean:201`,
  `:153`). A cell holds a concrete byte, a fragment of a stored pointer, or
  undefined; a load of an undefined byte faults.
- Values are `Val.undef`, an `Int`-carried canonical integer `Val.int`, or a
  pointer `Val.ptr` (`Sealean/Core/Val.lean:19`).
- The tape is a run of 64-bit words (`Chunk.u64`, eight bytes). At revision 2
  the status word is at `to'`, the count-or-zero word at `to' + 8`, and one
  record word per committed token from `to' + 16` in document order. The
  revision-1 `decodeHeapWords`/`twoWords` vocabulary remains for the older
  model theorems; the public decoder is `decodePublicResult`.
- The observation is the `Json.Observation` (`Sealean/Json/Contract.lean:57`). At
  revision 2 the public path is `decodePublicResult` (`Sealean/Json/CBoundary.lean`):
  it loads the two header words, decodes them through `Abi.decodeHeader`
  (`Sealean/Json/Abi.lean:90`), takes the count from word 1 on success, reads
  exactly that many records through `heapRecordWordsOpt`, decodes them through
  `Abi.decodeTokens` (`Sealean/Json/Abi.lean:118`), and assembles the header's
  `observation`. The older `decodeHeapWords` remains only for revision-1 model
  theorems.
- The front end's target model is LP64: `int` 32 bits, `long` 64, pointers 64,
  `char` 8, with `uint8_t` modelled as `Ty.u8` (1 byte, alignment 1) and
  `uint64_t` as `Ty.u64` (8 bytes, alignment 8); integers are little-endian
  bytes. This is the elaboration's assumption record, checked as `TargetFacts`
  by `target_facts` (`Sealean/C/SourceSemantics.lean`), not a claim about a
  machine.
- The independent source type language (`Sealean/C/Source/Syntax.lean`) is
  `void`, `uint8_t`, `uint32_t`, `uint64_t`, `int`, `long` and one pointer
  level, mapped to the core types by `STy.target` at the same LP64 target:
  `uint8_t` is `Ty.u8`, `uint32_t` is `Ty.u32`, `uint64_t` is `Ty.u64`, `int`
  is `Ty.i32`, `long` is `Ty.i64`, and a pointer is `Ty.ptr` of the
  pointed-to type. The language also has the aggregate types `array` and
  `struct`, mapped to `Ty.array` and `Ty.struct`, which the WAL decoder unit
  uses. A decimal literal is typed by value —
  `int` when it fits, `long` when it fits, so `17179869184 = 2^34` is `long`;
  an unsuffixed hexadecimal literal takes `int`, `uint32_t`, `long` or
  `uint64_t`, whichever first represents it. An integer promotion takes
  `uint8_t` to `int`, and `uint32_t` is already at `int`'s rank, so it
  promotes to itself; the usual arithmetic conversions give `uint64_t` for a
  `long`/`uint64_t` pair (the unsigned operand's rank is not smaller);
  assignment is type-based — the identity, any integer-to-integer conversion,
  or two identical pointer types, with no integer/pointer conversion.
- The source syntax keeps the declared type of every local, types a comparison
  as `int`, and makes a call a statement with a typed destination. Bodies and
  compound statements are right-nested `seq` chains with `skip` for the empty
  statement, which is the core statement form's shape; a local is declared at
  the top level of a function body only.
- The source memory is the model memory and the source-to-model relation is the
  identity on `(Val, Mem)`: `SourceResult` is a model value and a model heap.
  The relational execution performs every conversion the typing judgment
  records — declaration, local and heap assignment, return, call argument and
  call destination — and an unconvertible value faults rather than being
  stored. The entry binder binds the caller's argument values unchanged; their
  conversion is the caller's side of the ABI boundary.

## 4. Entry limits

- Input domain: `bs.length < 2 ^ 30`. There is no length refusal inside the
  domain: a record word stores `kind + start * 16 + stop * 2 ^ 34`, so a token
  offset must be below `2 ^ 30` for the ABI decode to be faithful, and the
  entry's precondition states that same bound. `JSON_MAX_INPUT` and its
  eight-byte guard are gone from `c/json_parser.c` and `c/json_parser.h`.
  `JSON_MAX_TOKENS` is likewise removed; the header's ABI comment states the
  input bound, the depth limit and the two-word tape minimum.
- Nesting depth: 8 (`JSON_MAX_DEPTH`, `c/json_parser.h:6`), enforced by the
  machine's nine-level stack bound.
- Capacity minimum and bound: `2 ≤ cap` with `cap < 2 ^ 64`, and the tape is
  8-byte aligned. `sourceAdmittedCall` and `jsonFullPre` state both bounds, and
  a smaller capacity is outside the admitted contract even though the header
  stores are in bounds by `jsonTapePre`. The header's ABI comment states that
  `cap` counts 64-bit tape words with the two-header-word minimum and that the
  caller owns the tape.
- Record budget: `fullRefMaxTokens cap = if 2 ≤ cap then cap - 2 else 0`
  (`Sealean/Examples/ParserFull.lean:32`), because `cap` counts the two header
  words and the records.
- The source admission: `sourceAdmittedCall` (`Sealean/Json/CBoundary.lean`)
  requires `args = [.ptr db do', .int n, .ptr tb to', .int cap]`,
  `n = bs.length`, `2 ≤ cap`, `cap < 2 ^ 64`, `jsonTapePre` (`to' % 8 = 0`,
  both header words in bounds and writable, and word 2 in bounds and writable
  when `3 ≤ cap`), `jsonTapeRecordsPre` (every word `w` with `2 ≤ w < cap` in
  bounds and writable), `jsonFullInputPre` (`n < 2 ^ 30`, the input in bounds
  and readable), `fullDisjointInputTape` (`db ≠ tb ∨ to' + 8*cap ≤ do' ∨
  do' + n ≤ to'`, both header words included), and the input-bytes assertion
  `(Assertion.bytes db do' bs).holds m`. These conjuncts are the theorem's
  caller-visible domain, not trusted facts.

  The closure theorem confines writes to the tape's `8*cap`-byte region and
  preserves every input byte; on success word 1 is the committed count and
  the committed prefix holds exactly that many initialized record words; on
  refusal the status and the `⟨0, 0, 0, 0⟩` payload follow the documented
  policy. The tighter `16 + 8 * refLexCount bs cap` frame belongs to the
  reified-model-body theorem `json_parse_c_total_correct`, not to the source
  theorem.
- Lexer return protocol: the lexer returns `count * 16 + statusCode` and the
  entry decodes `s = r % 16`, `count = r / 16`. The packing is injective for
  every admitted count because `statusCode < 16` and
  `count ≤ (refLex bs).length ≤ bs.length < 2 ^ 30`.
- Status precedence (`Sealean/Examples/ParserFull.lean:82`): within the input
  domain, `outOfCapacity` (the record budget `cap - 2` against `refLex bs`)
  comes first, then a tokenizer failure is `invalid`, and the remaining inputs
  are read from the machine: `ok` on capped acceptance, `depthExceeded` at a
  push the nine-frame stack refuses, and `invalid` otherwise. The reference
  policy also has a representability refusal at `2 ^ 30 ≤ bs.length` for byte
  strings outside the entry's admitted domain; no admitted call takes it, so
  the shipped entry never returns `inputTooLong` (status `2`).
- The unconditional entry theorem `jsonParse_entry_correct_cReference` is stated
  for every `hcall : jsonParseCall cap bs args m`. `jsonParseCall` carries
  `n = bs.length` and `jsonFullPre`'s `n < 2 ^ 30`, so the theorem has no length
  case split and covers every admitted input length. Its four entry witnesses
  exercise statuses `1` (`jsonParse_entry_invalid`, `1 2` at capacity 5), `4`
  (`jsonParse_entry_capacity`, `[1]` at capacity 3), `3`
  (`jsonParse_entry_depth`, the 19-byte nine-deep input at capacity 21) and `0`
  (`jsonParse_entry_longNumber`, the 21-digit numeral at capacity 3); no
  admitted call returns `inputTooLong` (status `2`).
- `depthExceeded` is a limit outcome and carries no validity claim: neither
  `refStatus_refObservation` nor `refStatus_refObservation_general` compares it
  with `observe` on a structurally invalid tape, and
  `refStatus_depthExceeded_no_document` states the divergence witness.
- The refusal payload is `⟨0, 0, 0, 0⟩`: off success the entry stores the status
  in word 0 and zero in word 1, so the public refusal fields are all zero. On
  success word 1 is the committed record count, not an offset.
- The reified-model-body theorem's written region is
  `16 + 8 * refLexCount bs cap` (`Sealean/Examples/ParserFull.lean`
  `jsonFullPost`); the independent source theorem's frame is the weaker
  `8 * cap` region above.

## 5. Axiom set

The allowed set is `propext`, `Classical.choice` and `Quot.sound`; `sorryAx` is
absent; any other axiom in a reported theorem is a scope change.

The gate is:

```bash
bash tests/checks/axioms.sh
```

It re-elaborates `Sealean/Checks.lean`, runs the `#guard` facts, and exits
nonzero when a `#print axioms` report names an axiom outside the allowed set or
when `sorryAx` appears. The reporting file is `Sealean/Checks.lean`; the script
reads its report lines and proves none of the statements itself. The gate covers
the theorems printed in that file and nothing else.

`Sealean/Checks.lean` imports `Sealean.C.Source.Public`, and its four
source-theorem rows are exactly
`#print axioms Sealean.C.Source.shipped_json_parse_c_correct`,
`#print axioms Sealean.C.Source.shipped_json_parse_c_public_decode`,
`#print axioms Sealean.C.Source.shipped_json_parse_c_reference_agreement` and
`#print axioms Sealean.C.Source.shipped_json_parse_c_witness`. At the source
and header digests of section 8, `bash tests/checks/axioms.sh` exits 0, every
reported axiom set is within `{propext, Classical.choice, Quot.sound}`, and no
report names `sorryAx` (section 11).

The new `CBoundary` entries are the revision-2 decoder contracts
`Json.publicCount` through `Json.decodePublicResult_none_of_missing_prefix`,
the admission lemmas `Json.sourceAdmittedCall_cap_two`,
`Json.fullDisjoint_header_safe`, `Json.oldDisjoint_admits_overlap`, the
status-store regression `Json.oldStatusStore_regression`, the entry contract
`Json.jsonParse_source_entry` with the null-run witness
`Json.decodePublicResult_null_run`, and `Json.jsonParse_entry_correct_cReference`,
`Json.fullWitnessCall`, `Json.jsonParse_entry_policy_run`,
`Json.jsonParse_entry_invalid`, `Json.jsonParse_entry_capacity`,
`Json.jsonParse_entry_depth` and `Json.jsonParse_entry_longNumber`. The
source-entry declarations are reported there too: `Json.statusCode_lt_sixteen`,
`Json.lexCode_div16`, `Json.jsonLexKernel_exec_source`,
`Json.jsonMachineKernel_exec_source`, `Json.sourceJsonLex_totalCorrect`,
`Json.sourceJsonMachine_totalCorrect`, `Json.sourceJsonParse_totalCorrect`,
`Json.sourceSummarySteps`, `Json.sourceSummarySteps_holds`,
`Json.jsonFrame_input_preserved`, `Json.jsonFrame_other_cells`,
`Json.frame_length_le_cap`, `Json.json_parse_c_total_correct`,
`Json.sourceReachableSteps`, `Json.refStatus_null_two`,
`Json.boundaryWitnessMem`, and the five witnesses `Json.json_parse_c_invalid`,
`Json.json_parse_c_capacity`, `Json.json_parse_c_depth`,
`Json.json_parse_c_boundary_offset` and `Json.json_parse_c_null_decodes`. The
`ParserFull` report adds the policy facts `Examples.refLex_longNumber`,
`Examples.refStatus_spaced_two`, `Examples.refStatus_array_capacity`,
`Examples.refStatus_tooDeep` and `Examples.refStatus_longNumber`. The
`CReference` report covers `Json.cEntryObservation` through
`Json.cEntryObservation_null`, including `Json.cReference_premise` and
`Json.cReference_specCorrect`.
The source-ABI report adds `Sealean.C.Source.shipped_json_parse_c_correct`,
`Sealean.C.Source.shipped_json_parse_c_public_decode`,
`Sealean.C.Source.shipped_json_parse_c_reference_agreement` and
`Sealean.C.Source.shipped_json_parse_c_witness`. Read the names from
`Sealean/Checks.lean` rather than a line number. `Sealean/C/Source/Public.lean`
also prints `#print axioms Sealean.C.Source.publicContract_of_helper_runs` and
the private helper's report `#print axioms source_entry_public_data` alongside
those four rows, and `Sealean/C/Source/Compose.lean` prints
`#print axioms entryCompositionShape_shipped` alongside the source composition
rows. `tests/public-contract/check.sh` requires a census of the generic
theorems, the four shipped theorems and the candidate theorems, listed in
`tests/public-contract/AxiomCheck.lean`, using `#print axioms`; every report
must be within `{propext, Classical.choice, Quot.sound}` and no report may
name `sorryAx`. No new axiom is introduced.

## 6. The trusted boundary

The five `CReferencePremise` fields (`Sealean/Json/CReference.lean:28`) are the
only Lean-LLVM equalities the conditional theorem `jsonParse_entry_correct`
assumes:

- `acceptStatus`: if the reference parses `bs` to `t`, the entry's status is
  `ok`.
- `acceptTokens`: if the reference parses `bs` to `t`, the reference's
  `tokensOf t` is the entry's committed token list `refLex bs`.
- `acceptDocument`: if the reference parses `bs` to `t`, there is a walk-valid
  document over `bs` within `⟨2 ^ 30 - 1, 8, fullRefMaxTokens cap⟩`.
- `refuseStatus`: if the reference refuses with `e`, the entry's status is the
  reference's `statusOf e`.
- `refuseRefusal`: if the reference refuses with `e`, the public refusal
  `⟨0, 0, 0, 0⟩` is the reference's `errorOf e`.

They are hypotheses. `cReference` (`Sealean/Json/CReference.lean:278`) is a
canonical reference constructed inside Lean, and `cReference_premise` (`:309`)
discharges all five for it at every capacity. Therefore
`jsonParse_entry_correct_cReference` has no `CReferencePremise` argument: it is
unconditional about the constructed canonical reference only, and the five
fields remain hypotheses for any other reference. Nothing here constructs
Lean-LLVM's parser or proves an equality with `decodeNativeOut`. The reference
status and `observe` agree on every tokenized, structurally valid input below
`2 ^ 30` (`refStatus_refObservation_general`); they diverge on a tape whose
first failure is a refused push followed by a trailing syntax error, and
`refStatus_depthExceeded_no_document` states that witness rather than hiding
it.

**Three assumptions under the source theorem.** Read separately from the list
below, they are:

1. The source reader and lowering in `Sealean/C/Source/Program.lean`, and the
   pinned bytes it reads with `include_str`: tokenising, header expansion,
   parsing, the choice of each expression's annotation, and term construction
   are trusted. The digest-and-line pins and the census and typing controls
   exercise that trust, and no elaboration-preservation theorem is claimed.
2. The Lean 4.35.0 kernel, pinned by `lean-toolchain` as
   `leanprover/lean4:v4.35.0`.
3. No C-compiler, machine-code or Lean-LLVM correspondence claim is made, and
   stock compilation of the C remains a separate unclaimed assumption.

The `sourceAdmittedCall` premises are the theorem's caller-visible domain, not
trusted facts. `EntryCompositionShape p` is also a caller-visible hypothesis of
`publicContract_of_helper_runs`, proved for `shippedProgram` by
`entryCompositionShape_shipped`; and `SourceHelperRuns candidateProgram` is a
hypothesis in the candidate test. Neither adds a trust assumption to the
shipped theorem. The digest-and-line binding of section 8 applies to
`shippedProgram` through `Sealean/C/Source/Program.lean`, not to an arbitrary
`p` under the generic theorem.

The trusted items beyond the theorem are:

- The Lean kernel and the pinned toolchain, Lean 4.35.0 (`lean-toolchain`).
- The three axioms of section 5.
- The digest-and-canonical-line binding from `c/json_parser.c` and
  `c/json_parser.h` to the modelled body. The digest and line pins are the
  textual half; the checked half is the elaboration certificate, which makes
  `sourceJsonParse` definitionally equal to `jsonFullFunc` at the pinned bytes.
  This is a term equality, not a refinement proof: `jsonFullFunc` is a `Func`
  term, and `jsonFullFunc_name` (`Sealean/Json/CBoundary.lean:271`) fixes only
  its name.
- The C front end (`Sealean/C/Frontend.lean`), the model elaboration: the
  lexer, header expansion, parser, typing and lowering are trusted, and the
  kernel checks only that each emitted definition is definitionally equal to
  its proved model. There is no elaboration-preservation theorem;
  `--negative` and the digest pins exercise that trust
  (`Sealean/C/SourceSemantics.lean`, assumptions 1-10).
- The source reader (`Sealean/C/Source/Program.lean`), the independent source
  program reader: tokenising, header
  expansion, parsing, the choice of each expression's C type annotation and the
  emitted term construction are trusted. The kernel checks the emitted `Program`
  term, and the reader refuses rather than guessing: a missing include guard,
  `<stdint.h>` or `json_parser.h`, a header/definition disagreement, an
  unadmitted construct, and a declaration inside a nested block are elaboration
  errors. The header's `#define` names are recorded as strings
  (`shippedMacros`) and never expanded, so a macro name in a body is read as an
  ordinary identifier. The annotations are checked, not
  trusted: `checkProgram`'s verdict on the emitted term is a kernel fact
  (`ProgramTyping shippedProgram`), so an annotation the judgment rejects fails
  the module. The reader's own controls run at elaboration: a comment-only edit
  of the translation unit must leave the emitted program equal to
  `shippedProgram`, and replacing the entry's conditional header store must
  change it or make the reader refuse it. The textual half of that binding is
  the digest-and-line pin of section 8. What stays trusted is term production
  itself, and no elaboration-preservation theorem is claimed.
- The absence of a runtime library: the translation unit includes only
  `json_parser.h` and calls no allocator, `memcpy`, locale or I/O function, so
  none enters the statement.
- Stock compilation of the C: no claim is made that a compiler compiles
  `c/json_parser.c` to the behaviour of the model, and no compiled binary is
  related to the theorem. That correspondence is unproved and is not an axiom
  of the proof.
- The caller preconditions `jsonFullPre` states
  (`Sealean/Examples/ParserFull.lean:8425`): the argument shape, `2 ≤ cap`,
  `cap < 2^64`, the tape's writability and record permissions, the input's
  readability, and the revision-1 record-window clause
  `db ≠ tb ∨ to' + 8 * cap ≤ do' ∨ do' + n ≤ to' + 16`. The stronger source
  admission `sourceAdmittedCall` replaces that clause with
  `fullDisjointInputTape`'s `db ≠ tb ∨ to' + 8 * cap ≤ do' ∨ do' + n ≤ to'`,
  which both header words leave outside the input.
- Input lifetime: records carry byte offsets into the caller's input, so the
  caller must keep `data` alive to read token spans. The theorem speaks only
  about the call's final heap.

## 7. Reference boundary

The reference is the model tokenizer `Walk.tokenize` plus the structural machine
and the policy `refStatus`/`refLex`, observed through `Examples.observe`. It
is not Lean-LLVM's parser, and it is not a compiled binary.

The contract's observation and reference result are these definitions, from
`Sealean/Json/CReference.lean` and `Sealean/C/Source/Theorem.lean`:

```lean
def cEntryObservation (bs : Bytes) (cap : Nat) : Observation :=
  { status := refStatus bs cap
    refusal := if refStatus bs cap = .ok then none else some ⟨0, 0, 0, 0⟩
    tokens := if refStatus bs cap = .ok then refLex bs else [] }
```

```lean
def ReferenceResult (bs : Json.Bytes) (cap : Nat) : Option Json.Observation :=
  some (Json.cEntryObservation bs cap)
```

On `ok` the observation's status is `ok`, its refusal is `none`, and its
tokens are `refLex bs`; on refusal the status is `refStatus bs cap`, the
refusal payload is `some ⟨0, 0, 0, 0⟩`, and the tokens are `[]`.

`CReferencePremise` has five fields: `acceptStatus`, `acceptTokens`,
`acceptDocument`, `refuseStatus` and `refuseRefusal` (section 6). `cReference`
is the canonical reference built from that policy; `cReference_premise`
discharges all five fields for `cReference cap` at every capacity, and
`cReference_specCorrect` follows for the constructed canonical reference. The
conditional `cEntry_specCorrect` leaves the premise to the caller for any other
reference. The unconditional model entry theorem
`jsonParse_entry_correct_cReference` specializes the conditional form to
`cReference`; it does not identify `cReference` with Lean-LLVM's parser or
`decodeNativeOut`. The independent source theorem
`shipped_json_parse_c_correct` assumes no `CReferencePremise`: its
`ReferenceResult` is the constructed `some (Json.cEntryObservation bs cap)`,
which `PublicContract p` retains. The generic theorem's hypotheses are
`EntryCompositionShape p` and `SourceHelperRuns p`, not a reference premise.

## 8. Source and artifact identity

Source at ABI revision 2; the header is the revision that removes the
token-count macro and documents the ABI facts.

| File | sha256 |
| --- | --- |
| `c/json_parser.c` | `ca08baf444f2ae191521589d4be899881e9fdd440988ac7685944d6a9daa7b37` |
| `c/json_parser.h` | `00fe41c0dc9c2c8d81d8777331f78c1979a25428e980994643492b29ea9cdf47` |

`tools/check_parser_source.sh` pins the two digests in the table above and the
two entry store lines below, and its `--gate` mode re-elaborates
`Sealean/C/SourceSemantics.lean`, `Sealean/C/Source/Program.lean` and the
source-body modules (section 11). The entry lines are the declaration in the
header and the definition in the source; the store lines are:

```c
  tape[0] = s;
  tape[1] = s == 0 ? r / 16 : 0;
```

`bash tools/check_parser_source.sh` pins both digests, checks that the entry
declaration is present in the header, checks the header's contract lines, checks
that the entry definition is present in the source, checks that every canonical
body line is present as an exact whole line, checks the four *absences* the
guard and macro removals make load-bearing — the `n > JSON_MAX_INPUT` line, the
`JSON_MAX_INPUT` macro in both files, the `JSON_MAX_TOKENS` macro in both
files, and `scan_number`'s `return i * (1 - over)`, so a reintroduced guard,
macro or overflow sentinel fails the check — and checks the three proof targets
`machineStatus`, `refStatus` and `jsonFull_totalCorrect` by exact declaration
line. It establishes a textual binding, not semantic equivalence: a source edit
that invalidates the binding fails the check rather than changing the theorem.
The independent source program has the same identity.
`Sealean.C.Source.shippedProgram` is the `Program` term the reader emits at
elaboration from the
two files in the table above (`Sealean/C/Source/Program.lean`, `include_str`):
the digests and canonical body lines above fix which bytes are read, a plain
`lake build` does not track the C file, and `lake env lean
./Sealean/C/Source/Program.lean` re-reads and re-emits it. The checked half is
the census (`shippedProgram_census`, `shippedProgram_entry`,
`shippedProgram_functions`, `shippedProgram_calls`), the typing verdict
(`shippedProgram_typed_check`, `shippedProgram_typed`) with the rejecting
control `illTyped_not_check`, together with the reader's elaboration-time
controls, so a load-bearing line changing shape fails the build. This is a term
derived from the bytes, not a compiled artifact.

The two elaboration-time reader controls are: a comment-only edit of the
translation unit must leave the emitted program equal to `shippedProgram`, and
replacing the entry's conditional header store must change the emitted program
or make the reader refuse it. They run inside the `sourceProgram` command, so a
failure fails elaboration.

The reader's preprocessing options are fixed, and it refuses anything else.
`#include "json_parser.h"` resolves against the pinned header bytes; the
header's `#ifndef`/`#define`/`#endif` guard is honoured and `#endif` is
required; `#include <stdint.h>` is required and modelled as the LP64
exact-width typedefs (`uint8_t` is `Ty.u8`, `uint64_t` is `Ty.u64`); comments
are stripped; the header's `#define` names are recorded as strings in
`shippedMacros`, and their bodies are not expanded or otherwise interpreted; a
`#define` in the translation unit is rejected; no other preprocessor directive
is admitted; macros are never expanded, so a macro name in a body would be an
ordinary identifier and fail typing unless it named a local, and no shipped body
uses one; and no compiler flag or compiled artifact is involved. The entry
symbol is `json_parse`, and its prototype in the header must agree with the
definition in the translation unit on the return type and the four parameter
types.

The C source is the ABI revision 2 text and the header is the revision above;
the model also includes the entry composition in
`Sealean/Json/CBoundary.lean`, `Sealean/Examples/ParserFull.lean` and
`Sealean/Checks.lean`, and the independent source program is proved in
`Sealean/C/Source/Public.lean`. The build and axiom reports are reproduced by
the commands in section 11.

## 9. Evidence for every roadmap item

Status is `proved`, `conditional`, or `delivered` for this page.

| Item | Claim | Evidence | Status |
| --- | --- | --- | --- |
| A | Final theorem type and ABI revision 2: observable success count, full input/tape disjointness including both header words, decoder over the returned prefix | `jsonParse_source_entry`, `decodePublicResult_public`, `decodePublicResult_congr`, `decodePublicResult_none_of_missing_prefix`, `publicCount_eq_tokens_length`, `fullDisjoint_header_safe`, `oldDisjoint_admits_overlap`, `oldStatusStore_regression`, `fullWitnessSourceCall`, `decodePublicResult_null_run` (`Sealean/Json/CBoundary.lean`); `tapeCountWord`/`tapeWords` and the count-store model in `Sealean/Examples/ParserFull.lean`; `c/json_parser.c`, `c/json_parser.h`; `lake build`, `bash tests/checks/axioms.sh` | proved at the model level by the listed evidence; the independent source-program form is row E, with `json_parse_c_total_correct` the reified-model-body companion |
| S1 | The relational step is computable, the fuel runner is sound, and runs are deterministic | `Step_stepFun`, `Step_iff_stepFun`, `run_sound`, `run_deterministic`, `HaltsTo_deterministic` (`Sealean/Semantics/Run.lean`) | proved |
| C1 | The shipped scalar entry's whitespace and null slice, bound to the C text | `jsonParse_totalCorrect`, `jsonParse_verified`, `jsonParse_faultFree`, `jsonParse_null_slice`, `jsonParse_invalid_return`, `jsonParse_limit_return` (`Sealean/Examples/ParserSlice.lean`); `bash tools/check_parser_source.sh --gate` (green on this tip) | proved |
| C2 | The scalar-value arms: string, escape, UTF-8, number and literal | `scalar_null_then`, `scalar_string_then`, `scalar_number_then`, `scalar_literal_then`, `jsonScalars_totalCorrect`, `jsonScalars_verified` (`Sealean/Examples/ParserScalars.lean`) | proved |
| C3 | The full parser: total correctness, fault freedom, reference status and tape, with witnesses | `jsonFull_totalCorrect`, `jsonFull_verified`, `jsonFull_faultFree`, `jsonFullWitness_null`, `jsonFullWitness_array`, `jsonFullWitness_trailing`, `jsonFullWitness_capacity` (`Sealean/Examples/ParserFull.lean`) | proved |
| C6 | Arbitrary input length: no length alone returns `inputTooLong` inside `n < 2^30`, long numerals and deep documents are decided by depth 8 and the caller's capacity | `jsonFull_totalCorrect`, `refStatus_refObservation_general`, `refStatus_ne_depthExceeded_of_short`, `refStatus_depthExceeded_no_document`, `jsonFullWitness_array_nine`, `jsonFullWitness_longNumber`, `jsonFullWitness_tooDeep` (`Sealean/Examples/ParserFull.lean`); `bash tools/check_parser_source.sh --gate` (green on this tip) | proved |
| C4 | The call boundary: entry arguments and heap, decoded tape, reference agreement (revision-1 ghost-count form; the revision-2 count form is `jsonParse_source_entry`) | `jsonParse_entry_correct`, `jsonParse_entry`, `jsonParse_entry_correct_cReference`, `jsonParse_entry_invalid`, `jsonParse_entry_capacity`, `jsonParse_entry_depth`, `jsonParse_entry_longNumber` (`Sealean/Json/CBoundary.lean`); `cReference_premise`, `cReference_specCorrect` (`Sealean/Json/CReference.lean`) | proved; conditional only under a general premise, unconditional at `cReference` |
| C7 | The unconditional entry composition for every admitted input length: the shipped `json_parse`, with `ok`, `invalid`, capacity and depth policy outcomes (revision-1 ghost-count form; revision 2 is `jsonParse_source_entry`) | `jsonParse_entry_correct_cReference`, `jsonParse_entry_policy_run`, `jsonParse_entry_invalid`, `jsonParse_entry_capacity`, `jsonParse_entry_depth`, `jsonParse_entry_longNumber`, `fullWitnessCall` (`Sealean/Json/CBoundary.lean`); `refLex_longNumber` (`Sealean/Examples/ParserFull.lean`); `bash tests/checks/axioms.sh` | proved |
| C5 | This report and its gates | this page; `bash tests/checks/axioms.sh`; `bash tools/check_parser_source.sh --gate` (green on this tip) | delivered |
| E | Public source entry: the independent source program at `sourceAdmittedCall`, with termination, terminal uniqueness, fault freedom, the status word, the frame with input and unrelated-cell preservation, the `decodePublicResult` observation, the committed prefix and the `cReference` policy; the reified-model-body theorem is the companion | `PublicContract`, `publicContract_of_helper_runs`, `shipped_json_parse_c_correct`, `shipped_json_parse_c_public_decode`, `shipped_json_parse_c_reference_agreement`, `shipped_json_parse_c_witness` (`Sealean/C/Source/Public.lean`); `ShippedJsonParseCCorrect` (`Sealean/C/Source/Theorem.lean`); `EntryCompositionShape`, `entryCompositionShape_shipped` (`Sealean/C/Source/Compose.lean`); `sourceHelperRuns_shipped` (`Sealean/C/Source/HelperRuns.lean`); `json_parse_c_total_correct` (the reified-model-body companion), `sourceSummarySteps`, `sourceSummarySteps_holds`, `sourceReachableSteps`, `json_parse_c_invalid`, `json_parse_c_capacity`, `json_parse_c_depth`, `json_parse_c_boundary_offset`, `json_parse_c_null_decodes` (`Sealean/Json/CBoundary.lean`); `tests/public-contract/CandidateProgram.lean`; `tests/public-contract/check.sh` | proved at the source-semantics boundary; no compiled correspondence claimed |
| P4 | Parameterize the public source contract and helper summary over the program | `SourceSummarySteps`, `PublicContract`, `publicContract_of_helper_runs`, `entryCompositionShape_shipped`, `sourceSummarySteps_holds`, `sourceSummarySteps_CReturns`, `sourceEntry_halts_of_helper_runs`, `shipped_json_parse_c_correct` (`Sealean/C/Source/Compose.lean`, `Sealean/C/Source/Theorem.lean`, `Sealean/C/Source/Public.lean`); `tests/public-contract/CandidateProgram.lean`; `tests/public-contract/CandidateRun.lean`; `tests/public-contract/check.sh`; `bash tests/public-contract/check.sh --docs` | proved at the source-semantics boundary; shipped instance unconditional and candidate instance conditional on `SourceHelperRuns candidateProgram` |
| V1 | The source gate re-elaborates the independent reader so a cached `Program.olean` cannot stand in for the pinned bytes | `bash tools/check_parser_source.sh --gate` (re-elaborates `Sealean/C/Source/Program.lean`) and the `--negative` reader control | delivered |
| V2 | The ten-case native harness is tracked with a failing mutation control | `tests/checks/abi.sh`, `tests/abi/abi_smoke.c`, `bash tests/checks/abi.sh` and `bash tests/checks/abi.sh --negative` (green on this tip) | delivered |

### Regressions

| Case | Witness | Anchor |
| --- | --- | --- |
| success, count word | `json_parse_c_null_decodes`, `decodePublicResult_null_run` | `Sealean/Json/CBoundary.lean:1503`, `:1048` |
| invalid input | `json_parse_c_invalid` | `Sealean/Json/CBoundary.lean:1394` |
| out of capacity | `json_parse_c_capacity` | `Sealean/Json/CBoundary.lean:1412` |
| depth exceeded | `json_parse_c_depth` | `Sealean/Json/CBoundary.lean:1430` |
| boundary offset | `json_parse_c_boundary_offset` | `Sealean/Json/CBoundary.lean:1455` |
| input/tape overlap | `oldDisjoint_admits_overlap`, `fullDisjoint_header_safe`, `sourceAdmittedCall_cap_two` | `Sealean/Json/CBoundary.lean:1001`, `:903`, `:897` |
| revision-1 status store | `oldStatusStore_regression` | `Sealean/Json/CBoundary.lean:1039` |
| word-1 count decode | `publicCount_eq_tokens_length`, `decodePublicResult_public` | `Sealean/Json/CBoundary.lean:325`, `:452` |

## 10. The removed token macro

`c/json_parser.h` no longer defines `JSON_MAX_TOKENS`. The proved entry and the
model use the caller's record budget `fullRefMaxTokens cap = cap - 2`, which is
what the header's ABI comment states: `cap` counts the two header words and the
records, and the entry writes at most `cap - 2` record words. The C unit never
read the macro, whose fixed 8 disagreed with that budget at every capacity
except 10 — overstating it for `cap < 10` and understating it for `cap > 10` —
so the definition was dead and misleading. The source gate pins the new header
digest and rejects a reintroduced `JSON_MAX_TOKENS` or `JSON_MAX_INPUT` in
either file; `JSON_MAX_INPUT` remains absent, and the entry has no length macro.

## 11. Reproduction

Build and gate commands, from the repository root:

```bash
lake build
bash tests/checks/axioms.sh
bash tools/check_parser_source.sh --gate
bash tools/check_parser_source.sh --negative
bash tests/checks/abi.sh
bash tests/checks/abi.sh --negative
bash tests/public-contract/check.sh
bash tests/public-contract/check.sh --docs
```

`lake build` elaborates the semantics, the checks and the source modules;
`tests/checks/axioms.sh` re-elaborates
`Sealean/Checks.lean` and applies the axiom policy of section 5;
`tools/check_parser_source.sh --gate` applies the digest and canonical-line
binding of section 8 and then re-elaborates `Sealean/C/SourceSemantics.lean`,
`Sealean/C/Source/Program.lean` and the source-body modules (`String`,
`Literal`, `Digit`, `GrammarTable`, `Lex`), so the C bytes are read again rather
than taken from a cached elaboration.

`tests/checks/abi.sh` sets `CC` (default `cc`), compiles
`tests/abi/abi_smoke.c` against `c/json_parser.c` into a throwaway binary and
runs ten cases; with `--negative` it cuts the count store to `tape[1] = 0;` in a
temporary copy and requires
`abi: negative control rejected the count-store mutation`.

`tests/public-contract/check.sh` builds
`Sealean.C.Source.Theorem`, `Sealean.C.Source.Compose` and
`Sealean.C.Source.Public`, scans the owned Lean files for `sorry`, stages and
elaborates `tests/public-contract/CandidateProgram.lean` into a temporary
olean directory, runs the `CandidateRun.lean` rows, and requires the
`AxiomCheck.lean` census (the generic theorems, the four shipped theorems and
the candidate theorems) within `{propext, Classical.choice, Quot.sound}` with
no `sorryAx`; `--docs` checks the recorded tokens in this page with a deletion
control; `--gate` delegates to `bash tools/check_parser_source.sh --gate`.
`tests/checks/axioms.sh` still covers the four unchanged shipped source rows in
`Sealean/Checks.lean`.

Observed on the revision carrying this change, run from the repository root
under the pinned toolchain `leanprover/lean4:v4.35.0` (`lean-toolchain`):
`bash tests/public-contract/check.sh` exited 0, printing `PASS sorry-scan`,
`PASS candidate-program`, the five `PASS candidate-...` rows and
`5 passed, 0 failed`, and `PASS axioms`; `bash tests/public-contract/check.sh
--docs` exited 0, printing `PASS docs-coverage`. A targeted
`lake build --verbose Sealean.C.Source.Public` exited 0 with
`Build completed successfully (54 jobs).` The wider repository commands —
`lake build`, `bash tests/checks/axioms.sh`, the source gate and the ABI
harness — are listed above and are run on the revision under test; their
observed counts on a merged revision are recorded there rather than carried
over here.

## 12. What is not claimed

- No compiled binary or machine code. The ABI harness compiles a throwaway
  test binary at test time; nothing compiled is tracked or committed, and the
  harness makes no claim about a compiler, a lowering, a machine, or the Lean
  model.
- No compiler, lowering, or target correspondence; the repository models C
  semantics and does not lower to LLVM (`AGENTS.md`).
- No Lean-LLVM parser, `Reference` instance, or equality with
  `decodeNativeOut`. `jsonParse_entry_correct_cReference` is unconditional only
  with respect to the constructed canonical `cReference`, not with respect to
  Lean-LLVM's parser, `decodeNativeOut`, or the compiled C binary.
- No refinement relation between the C text and the emitted `Func` or `Program`
  term: the front end and the source reader are trusted, and the kernel checks
  only that each emitted definition equals its proved model and that the
  emitted `Program` term satisfies the typing judgment and the census. The
  digest and canonical-line pins are the textual half of that trust.
- No length policy beyond the `n < 2 ^ 30` representability bound, and no
  capacity or depth policy beyond the pinned limits of section 4.
- No thread, aliasing, or undefined-behavior claim beyond the modelled memory
  and `jsonFullPre`.
- No performance claim; the SIMD producer report is a separate page.
- No unconditional claim for an arbitrary program: `PublicContract p` is
  conditional on `EntryCompositionShape p` and `SourceHelperRuns p`; only
  `shippedProgram` is discharged unconditionally here via
  `sourceHelperRuns_shipped`. No claim is made for arbitrary C programs or for
  a compiled artifact.

The independent source semantics is a Lean model of the admitted subset, and no
claim is made that it coincides with ISO C, a C compiler, machine code or
Lean-LLVM outside the stated subset and call boundary.
