# C JSON parser proof report

This page is the final report for the shipped C JSON parser entry. It names the
theorem that is proved, the axioms the proof may use, the data model and the
entry limits, the source and artifact identity, the evidence behind each
roadmap item, and the trust boundary. It is a status record: the theorem is a
kernel-checked statement about a Lean model of the shipped `json_parse` entry as
changed by work item C6 at revision `2618efd02217875a95428a7773fdb9137c148365`
(base `b07fb5c064cf531adf17935e0705e8529d98f84c`), and it is not a statement
about a compiled program.

**Verdict.** The model-side result is complete at the call boundary.
`Sealean.Json.jsonParse_entry_correct` starts from the entry's actual arguments
and initial heap, proves termination, terminal uniqueness and fault freedom,
identifies the returned status word with the reference status, and identifies
the decoded final heap with the entry's observation and the reference's outcome.
Lean-LLVM field equalities enter only as the five named fields of
`CReferencePremise`. **No compiled binary, compiler, lowering or machine
correspondence is claimed**; the boundary is section 12.

## 1. The theorem

The declaration is `Sealean/Json/CBoundary.lean:198`, reproduced here unchanged:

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
(`Sealean/Json/CBoundary.lean:125`) carries the same run facts, the returned
status word and the decoded-heap equality, together with the written-region
frame; it has no reference premise or reference match. The final theorem adds
the reference agreement through `P`.

## 2. Composition chain

In construction order, with module anchors:

- `jsonParse_entry_correct` is `jsonParse_entry` plus the five premise fields:
  the entry facts are obtained first, then the reference's parse result is
  matched and the premise supplies the `.ok` and `.error` branches.
- `jsonParse_entry` is `Examples.jsonFull_totalCorrect`
  (`Sealean/Examples/ParserFull.lean:9654`), `Examples.jsonFull_faultFree`
  (`:9937`), `Examples.bytes_unique` (`Sealean/Examples/ParserScalars.lean:3670`),
  `Examples.refLex_tokensWellFormed` (`Sealean/Examples/ParserFull.lean:8603`),
  `decodeHeapWords_eq` (`Sealean/Json/CBoundary.lean:106`) and
  `heapRecordWords_recordBytes` (`Sealean/Json/CBoundary.lean:52`).
- `jsonFull_totalCorrect` rests on the lexer and machine total-correctness
  theorems and on the reference policy `machineStatus`/`lexCode`/`refStatus`
  (`Sealean/Examples/ParserFull.lean:63`, `:78`, `:82`), `refLex` (`:49`) and
  `fullRefMaxTokens` (`:32`).
- The reference side is `Walk.tokenize` (`Sealean/Json/Walk.lean:581`), the
  structural machine `Examples.drive` (`Sealean/Examples/Grammar.lean:127`), the
  observation `Examples.observe` (`Sealean/Examples/FullGrammar.lean:317`),
  and the policy above.

On the reference side, the canonical form is `cReference_specCorrect`
(`Sealean/Json/CReference.lean:384`), obtained through `cReference_premise`
(`:309`), `cEntry_agrees` (`:358`) and `cEntry_specCorrect` (`:378`). The general
premise form is conditional: `cEntry_specCorrect cap r P` assumes
`P : CReferencePremise cap r`; only the constructed canonical reference has its
premise discharged.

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

This is the Lean model's data model; no compiler, ABI layout or machine
representation is claimed.

- A pointer is a `(block, offset)` pair (`Val.ptr`); a block is an abstract
  identity, not a physical address.
- Memory is a partial map from block identity to an allocation with an extent,
  per-byte contents and per-byte write permission (`Sealean/Core/Mem.lean:201`,
  `:153`). A cell holds a concrete byte, a fragment of a stored pointer, or
  undefined; a load of an undefined byte faults.
- Values are `Val.undef`, an `Int`-carried canonical integer `Val.int`, or a
  pointer `Val.ptr` (`Sealean/Core/Val.lean:19`).
- The tape is a run of 64-bit words (`Chunk.u64`, eight bytes). The status word
  is at `to'`, the offset word at `to' + 8`, and one record word per token from
  `to' + 16` in document order.
- The observation is the `Json.Observation` (`Sealean/Json/Contract.lean:57`) built
  by `decodeHeapWords` (`Sealean/Json/CBoundary.lean:23`): it loads the two header words, decodes them
  through `Abi.decodeHeader` (`Sealean/Json/Abi.lean:90`), decodes the record
  words through `Abi.decodeTokens` (`Sealean/Json/Abi.lean:118`), and assembles
  the header's `observation`.

## 4. Entry limits

- Input domain: `bs.length < 2 ^ 30`. There is no length refusal inside the
  domain: a record word stores `kind + start * 16 + stop * 2 ^ 34`, so a token
  offset must be below `2 ^ 30` for the ABI decode to be faithful, and the
  entry's precondition states that same bound. `JSON_MAX_INPUT` and its
  eight-byte guard are gone from `c/json_parser.c` and `c/json_parser.h`.
- Nesting depth: 8 (`JSON_MAX_DEPTH`, `c/json_parser.h:6`), enforced by the
  machine's nine-level stack bound.
- Record budget: `fullRefMaxTokens cap = if 2 ≤ cap then cap - 2 else 0`
  (`Sealean/Examples/ParserFull.lean:32`), because `cap` counts the two header
  words and the records.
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
  the shipped entry never returns `2`.
- `depthExceeded` is a limit outcome and carries no validity claim: neither
  `refStatus_refObservation` nor `refStatus_refObservation_general` compares it
  with `observe` on a structurally invalid tape, and
  `refStatus_depthExceeded_no_document` states the divergence witness.
- The refusal payload is `⟨0, 0, 0, 0⟩`: the entry stores only the status and
  clears the offset word, so the public refusal fields are all zero.
- The written region is `16 + 8 * refLexCount bs cap`
  (`Sealean/Examples/ParserFull.lean` `jsonFullPost`).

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

The ten `CBoundary` declarations are printed at `Sealean/Checks.lean:301-310`,
ending with `Json.jsonParse_entry_correct` at `:310`, and the eighteen
`CReference` declarations are printed at `:283-300`, ending with
`Json.cEntryObservation_null` at `:300`.

## 6. The trusted boundary

The five `CReferencePremise` fields (`Sealean/Json/CReference.lean:28`) are the
only Lean-LLVM equalities the final theorem assumes:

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
discharges all five for it at every capacity. Nothing here constructs
Lean-LLVM's parser or proves an equality with `decodeNativeOut`. The reference
status and `observe` agree on every tokenized, structurally valid input below
`2 ^ 30` (`refStatus_refObservation_general`); they diverge on a tape whose
first failure is a refused push followed by a trailing syntax error, and
`refStatus_depthExceeded_no_document` states that witness rather than hiding
it.

The trusted items beyond the theorem are:

- The Lean kernel and the pinned toolchain, Lean 4.35.0 (`lean-toolchain`).
- The three axioms of section 5.
- The digest-and-canonical-line binding from `c/json_parser.c` to the modelled
  body text. This is a text binding, not a refinement proof: `jsonFullFunc` is a
  `Func` term, and `jsonFullFunc_name` (`Sealean/Json/CBoundary.lean:96`) fixes
  only its name.
- The caller preconditions `jsonFullPre` states
  (`Sealean/Examples/ParserFull.lean:8455`): the argument shape, `n < 2^30`,
  `cap < 2^64`, the tape's writability and record permissions, the input's
  readability, and the input-versus-record-window disjointness clause
  `db ≠ tb ∨ to' + 8 * cap ≤ do' ∨ do' + n ≤ to' + 16`.
- Input lifetime: records carry byte offsets into the caller's input, so the
  caller must keep `data` alive to read token spans. The theorem speaks only
  about the call's final heap.

## 7. Reference boundary

The reference is the model tokenizer `Walk.tokenize` plus the structural machine
and the policy `refStatus`/`refLex`, observed through `Examples.observe`. It
is not Lean-LLVM's parser. `cReference cap` is the canonical reference built
from that policy, and the conditional `cEntry_specCorrect` leaves the premise to
the caller.

## 8. Source and artifact identity

Source revision `2618efd02217875a95428a7773fdb9137c148365` (work item C6,
2026-12-07), on base `b07fb5c064cf531adf17935e0705e8529d98f84c`.

| File | sha256 |
| --- | --- |
| `c/json_parser.c` | `8312010c67d0d3e34a49ea29346ab4b90b7e362ff111235df708b70dc5325ba9` |
| `c/json_parser.h` | `af3aeb50795f76b856b47731789382caadbcf545cfd5ec2e2f4968a696d55992` |

The entry lines the check requires are the declaration in the header and the
definition in the source:

```c
uint64_t json_parse(const uint8_t *data, uint64_t n, uint64_t *tape, uint64_t cap);
uint64_t json_parse(const uint8_t *data, uint64_t n, uint64_t *tape, uint64_t cap) {
```

`bash tools/check_parser_source.sh` pins both digests, checks that the entry
declaration is present in the header, checks the header's contract lines, checks
that the entry definition is present in the source, checks that every canonical
body line is present as an exact whole line, checks the three *absences* the
guard removal makes load-bearing — the `n > JSON_MAX_INPUT` line, the
`JSON_MAX_INPUT` macro in both files, and `scan_number`'s
`return i * (1 - over)`, so a reintroduced guard or overflow sentinel fails the
check — and checks the three proof targets `machineStatus`, `refStatus` and
`jsonFull_totalCorrect` by exact declaration line. It establishes a textual
binding, not semantic equivalence: a source edit that invalidates the binding
fails the check rather than changing the theorem. The model side is this C6
revision; its `lake build` and axiom report are reproduced by the commands in
section 11.

## 9. Evidence for every roadmap item

Status is `proved`, `conditional`, or `delivered` for this page.

| Item | Claim | Evidence | Status |
| --- | --- | --- | --- |
| S1 | The relational step is computable, the fuel runner is sound, and runs are deterministic | `Step_stepFun`, `Step_iff_stepFun`, `run_sound`, `run_deterministic`, `HaltsTo_deterministic` (`Sealean/Semantics/Run.lean`) | proved |
| C1 | The shipped scalar entry's whitespace and null slice, bound to the C text | `jsonParse_totalCorrect`, `jsonParse_verified`, `jsonParse_faultFree`, `jsonParse_null_slice`, `jsonParse_invalid_return`, `jsonParse_limit_return` (`Sealean/Examples/ParserSlice.lean`); `bash tools/check_parser_source.sh` | proved |
| C2 | The scalar-value arms: string, escape, UTF-8, number and literal | `scalar_null_then`, `scalar_string_then`, `scalar_number_then`, `scalar_literal_then`, `jsonScalars_totalCorrect`, `jsonScalars_verified` (`Sealean/Examples/ParserScalars.lean`) | proved |
| C3 | The full parser: total correctness, fault freedom, reference status and tape, with witnesses | `jsonFull_totalCorrect`, `jsonFull_verified`, `jsonFull_faultFree`, `jsonFullWitness_null`, `jsonFullWitness_array`, `jsonFullWitness_trailing`, `jsonFullWitness_capacity` (`Sealean/Examples/ParserFull.lean`) | proved |
| C6 | Arbitrary input length: no length alone returns `inputTooLong` inside `n < 2^30`, long numerals and deep documents are decided by depth 8 and the caller's capacity | `jsonFull_totalCorrect`, `refStatus_refObservation_general`, `refStatus_ne_depthExceeded_of_short`, `refStatus_depthExceeded_no_document`, `jsonFullWitness_array_nine`, `jsonFullWitness_longNumber`, `jsonFullWitness_tooDeep` (`Sealean/Examples/ParserFull.lean`); `bash tools/check_parser_source.sh` | proved |
| C4 | The call boundary: entry arguments and heap, decoded tape, reference agreement | `jsonParse_entry_correct`, `jsonParse_entry` (`Sealean/Json/CBoundary.lean`); `cReference_premise`, `cReference_specCorrect` (`Sealean/Json/CReference.lean`) | proved; conditional only under a general premise, unconditional at `cReference` |
| C5 | This report and its gates | this page; `bash tests/checks/axioms.sh`; `bash tools/check_parser_source.sh` | delivered |

## 10. The carried macro mismatch

`c/json_parser.h:7` defines `JSON_MAX_TOKENS ((uint64_t)8)`. The proved entry
and the model use the caller's record budget `fullRefMaxTokens cap = cap - 2`,
and the C unit never reads `JSON_MAX_TOKENS`. This is a stated defect: the macro
is a fixed 8 that does not track the caller's `cap`, so it disagrees with the
proved budget `cap - 2` — overstating it for `cap < 10` and understating it for
`cap > 10`, agreeing only at `cap = 10`. The proof does not depend on the macro,
and fixing it is outside this page's scope. `JSON_MAX_INPUT` is removed; the
entry has no length macro.

## 11. Reproduction

Build and gate commands, from the repository root:

```bash
lake build
bash tests/checks/axioms.sh
bash tools/check_parser_source.sh
```

`lake build` elaborates both modules; `tests/checks/axioms.sh` re-elaborates
`Sealean/Checks.lean` and applies the axiom policy of section 5;
`tools/check_parser_source.sh` applies the digest and canonical-line binding of
section 8.

## 12. What is not claimed

- No compiled binary or machine code.
- No compiler, lowering, or target correspondence; the repository models C
  semantics and does not lower to LLVM (`AGENTS.md`).
- No Lean-LLVM parser, `Reference` instance, or equality with
  `decodeNativeOut`.
- No relation between the C text and the `Func` term stronger than the digest
  and canonical-line check.
- No length policy beyond the `n < 2 ^ 30` representability bound, and no
  capacity or depth policy beyond the pinned limits of section 4.
- No thread, aliasing, or undefined-behavior claim beyond the modelled memory
  and `jsonFullPre`.
- No performance claim; the SIMD producer report is a separate page.
