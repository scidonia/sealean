# newuidmap C-semantics bridge: base-0 conversion contracts

This page records the D3a base-0 conversion contracts in
`Sealean/Newuidmap/Bridge/Conversion.lean`: the byte-level accepted grammar,
scan position, saturation bounds and return effects for `strtoumax` and
`strtoimax`, the oracle contract over them, the executor `externStep` carrier,
the pinned-consumer theorems, and the axiom census that binds them. It builds on
the conversion pilot's measured gap in
[newuidmap-semantics.md](newuidmap-semantics.md) §7; the serialization bridge
contracts are on
[newuidmap-semantics-serialization.md](newuidmap-semantics-serialization.md).

## 1. Scope and status

- **Proved.** A byte-level base-0 contract for `strtoumax`/`strtoimax`
  (`StrtoumaxBase0Post`, `StrtoimaxBase0Post`, `Base0Post`,
  `Base0OracleContract`), byte aliases and accepted-grammar corollaries over the
  existing character parser, row-input bound and acceptance corollaries,
  six concrete value/endptr/errno witnesses, an executor `externStep` carrier,
  and pinned-consumer theorems stated only over public names of
  `Sealean/Newuidmap/Bridge/Pinned.lean`.
- **Not claimed.** No source-program bridge for the conversion helper: the
  source relation still faults at the `strtoumax` extern call as recorded by
  S0 (`sStep_strtoumax_externCall`), and this module does not add a source
  transition. The frozen `Sealean.Extern.strtoumaxPost` and `strtoimaxPost`
  contracts are unchanged; the new predicates are bridge-layer contracts over
  `Sealean.Extern.World` and `Val`.
- **Scope wall (W1).** A global `Base0OracleContract witnessOracle` is **not**
  asserted. Public `WitnessBase0Post` is stated with `witnessBase0Scan =
  parseDigits` (decimal, capped at `imaxValue`), and the answer restriction that
  keeps `witnessOracle` away from leading-zero/hex strings lives in private
  helpers; `WitnessBase0Post` therefore disagrees with raw base-0
  `scanSignedNum` on inputs such as `"010"` and `"0x10"`. `V16` instead proves
  the exact base-0 post at the pinned witness argument strings, and `V17`/`V18`
  prove concrete pinned-consumer consumption.
- **Owned paths.** `Sealean/Newuidmap/Bridge/Conversion.lean`,
  `tests/newuidmap/bridge/conversion`, and this page.

## 2. Byte map, grammar, bounds and return effects

The byte-to-character map is the canonical identity on byte values; the accepted
grammar is the existing `Sealean.Newuidmap` grammar, not a second reading of it:

```lean
def bytesToChars (s : List UInt8) : List Char :=
  s.map (fun b => Char.ofNat b.toNat)

def ByteDenotes (s : List UInt8) (v : Nat) : Prop :=
  Sealean.Newuidmap.Denotes (bytesToChars s) v

def ByteAccepts (s : List UInt8) (lo hi v : Nat) : Prop :=
  Sealean.Newuidmap.Accepts (bytesToChars s) lo hi v
```

The accepted base-0 grammar on C-string bytes is therefore: skip C whitespace
(space, tab, LF, VT, FF, CR), take an optional `+` or `-` sign, and scan a base-0
numeral. A leading `0x`/`0X` followed by at least one hexadecimal digit is
hexadecimal; a leading `0` followed by an octal digit is octal; a leading `1`–`9`
with decimal digits is decimal; a lone `0` yields value `0` with the suffix after
the `0`; `0x` with no hex digit yields value `0` with `x` left unconsumed; a
non-digit first character yields no scan (`none`).

The scan position, precondition and world effect are stated as:

```lean
def Base0ScanAt (s : List UInt8) (sg : Sealean.Newuidmap.Sign)
    (mag k : Nat) : Prop :=
  ∃ rest : List Char,
    Sealean.Newuidmap.scanSignedNum (bytesToChars s) =
      some ⟨sg, mag, rest⟩ ∧
    k = s.length - rest.length

def Base0Pre (w : Sealean.Extern.World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr b _, .ptr eb eo, .int 0] =>
         decide (b ≠ 0) && decide (eb ≠ 0) &&
           w.mem.inBounds eb eo 8 && w.mem.writable eb eo 8 &&
           decide (eo % 8 = 0)
     | _ => false)

def Base0End (w w' : Sealean.Extern.World) (eb : Block) (eo : Offset)
    (p : Val) (errno : Option Sealean.Extern.Errno) : Prop :=
  ∃ m' : Sealean.Mem,
    w.mem.store .ptr eb eo p = .ok m' ∧
      w' = { w with mem := m', errno := errno }
```

`Base0Pre` fixes the call shape `(s, &end, 0)`, requires a non-null string block
and end pointer, and requires the 8-byte end cell to be in bounds, writable and
8-byte aligned. `Base0End` states that the end-pointer store succeeds and that the
only changed world fields are `mem` (the stored heap) and `errno`; every other
world component is framed.

The clamped values and overflow flags are:

```lean
def strtoumaxBase0Value (sg : Sealean.Newuidmap.Sign) (mag : Nat) :
    Int × Bool :=
  if Sealean.Newuidmap.convU64Max < mag then
    ((Sealean.Newuidmap.convU64Max : Int), true)
  else if sg = .minus ∧ 0 < mag then
    (((2 ^ 64 - mag : Nat) : Int), false)
  else ((mag : Int), false)

def strtoimaxBase0Value (sg : Sealean.Newuidmap.Sign) (mag : Nat) :
    Int × Bool :=
  if sg = .minus then
    if mag ≤ 2 ^ 63 then ((-(mag : Int)), false)
    else ((-((2 ^ 63 : Nat) : Int)), true)
  else
    if mag ≤ Sealean.Extern.imaxValue then ((mag : Int), false)
    else ((Sealean.Extern.imaxValue : Int), true)
```

For `strtoumax`, magnitude above `ULONG_MAX = 2^64 - 1` saturates to `ULONG_MAX`
with the overflow flag `true` (hence `ERANGE`) regardless of sign; an in-range
minus yields the modular negation `2^64 - mag` in `[1, ULONG_MAX]` with flag
`false`; zero and in-range positive values yield `mag` with flag `false`. For
`strtoimax`, negative magnitudes at most `2^63` yield `-mag` without `ERANGE`
(so `-2^63` is in range), larger negative magnitudes saturate to `INTMAX_MIN =
-2^63` with `ERANGE`, positive magnitudes at most `imaxValue = 2^63 - 1` are
plain, and larger positives saturate to `INTMAX_MAX = 2^63 - 1` with `ERANGE`.

The exact postconditions fix the returned value, the end-pointer store and the
errno frame:

```lean
def StrtoumaxBase0Post (w : Sealean.Extern.World) (args : List Val)
    (w' : Sealean.Extern.World) (v : Val) : Prop :=
  ∃ (b eb : Block) (o eo : Offset) (s : List UInt8),
    args = [.ptr b o, .ptr eb eo, .int 0] ∧
    Sealean.Extern.CStringAt w.mem b o s ∧
    ((Sealean.Newuidmap.scanSignedNum (bytesToChars s) = none ∧
        v = .int 0 ∧ Base0End w w' eb eo (.ptr b o) w.errno) ∨
     (∃ (sg : Sealean.Newuidmap.Sign) (mag k : Nat),
        Base0ScanAt s sg mag k ∧
        v = .int (strtoumaxBase0Value sg mag).1 ∧
        Base0End w w' eb eo (.ptr b (o + k))
          (if (strtoumaxBase0Value sg mag).2 then some .erange else w.errno)))

def StrtoimaxBase0Post (w : Sealean.Extern.World) (args : List Val)
    (w' : Sealean.Extern.World) (v : Val) : Prop :=
  ∃ (b eb : Block) (o eo : Offset) (s : List UInt8),
    args = [.ptr b o, .ptr eb eo, .int 0] ∧
    Sealean.Extern.CStringAt w.mem b o s ∧
    ((Sealean.Newuidmap.scanSignedNum (bytesToChars s) = none ∧
        v = .int 0 ∧ Base0End w w' eb eo (.ptr b o) w.errno) ∨
     (∃ (sg : Sealean.Newuidmap.Sign) (mag k : Nat),
        Base0ScanAt s sg mag k ∧
        v = .int (strtoimaxBase0Value sg mag).1 ∧
        Base0End w w' eb eo (.ptr b (o + k))
          (if (strtoimaxBase0Value sg mag).2 then some .erange else w.errno)))

def Base0Post (name : String) (w : Sealean.Extern.World) (args : List Val)
    (w' : Sealean.Extern.World) (v : Val) : Prop :=
  (name = "strtoumax" ∧ StrtoumaxBase0Post w args w' v) ∨
  (name = "strtoimax" ∧ StrtoimaxBase0Post w args w' v)

def Base0OracleContract (o : Sealean.C.Source.ExternOracle) : Prop :=
  ∀ (name : String) (w : Sealean.Extern.World) (args : List Val)
    (w' : Sealean.Extern.World) (v : Val),
    (name = "strtoumax" ∨ name = "strtoimax") →
    Base0Pre w args = true →
    o w name args = some (w', v) →
    Base0Post name w args w' v
```

In return-effect terms: a failed scan returns `.int 0`, stores the original string
pointer `b + o` at `&end`, and leaves `errno` as it was; a successful scan returns
the clamped value, stores `b + (o + k)` where `k` is the consumed byte count, and
sets `errno` to `some .erange` exactly on the overflow flag, otherwise leaving the
incoming `w.errno`. The only heap mutation is the 8-byte pointer store into the
end cell; all other world fields, including the file table, are unchanged.

## 3. Corollaries over bytes and row inputs

The byte-level corollaries are direct instances of the character-level lemmas in
`Sealean/Newuidmap/Conversion.lean` applied at `bytesToChars s`; no second grammar
induction is introduced.

| ID | theorem | statement summary |
| --- | --- | --- |
| V1 | `byteDenotes_iff_denotes` | `ByteDenotes s v ↔ Denotes (bytesToChars s) v` (definitional `Iff.rfl`) |
| V2 | `base0Accepts_iff_accepts` | `ByteAccepts s lo hi v ↔ Accepts (bytesToChars s) lo hi v` (definitional `Iff.rfl`) |
| V3 | `base0_parseRef_ok_iff` | for `hi ≤ convU64Max`, `parseRef (bytesToChars s) lo hi` has status `ok` and value `v` iff `ByteAccepts s lo hi v` |
| V4 | `parseRowsBytes_sound` | a successful `parseRowsBytes` yields rows with `upper ≤ rowUpperMax`, `lower ≤ rowUpperMax`, `1 ≤ count`, and both `upper + count` and `lower + count` at most `convU32Max` |
| V5 | `parseRowsBytes_accepts` | a successful `parseRowsBytes` satisfies `RowsAccept` on the mapped character inputs |
| V6 | `a2iRefBytes_eq_zero_iff` | `a2iRef (bytesToChars s) lo hi = 0` iff the parse status is `ok` |
| V7 | `a2iRefBytes_eq_neg_one_iff` | `a2iRef (bytesToChars s) lo hi = -1` iff the parse status is not `ok` |
| V8 | `a2iErrnoBytes_eq_range_iff` | `a2iErrno (bytesToChars s) lo hi = some .range` iff the parse status is `range` |

`ByteRowInputs` packages three byte lists (`upper`, `lower`, `count`) and
`parseRowsBytes` maps each through `bytesToChars` before calling
`Sealean.Newuidmap.parseRows`. V4 and V5 transfer the row-bound and accepted-field
facts to the byte layer, so a byte-level parse inherits the same row bounds as the
character-level transcription.

## 4. Witnesses V9–V14

The six witness theorems instantiate the full postcondition on the concrete heap
`base0FixtureWorld s`: block `1` holds `s` followed by a NUL, block `2` is an
8-byte writable end cell, and the next block identity is `3`. Each proves both
`Base0Pre … = true` and existence of a post-world satisfying the relevant
`StrtoumaxBase0Post`/`StrtoimaxBase0Post` at the named value; the overflow
witnesses also fix `w'.errno = some .erange`.

| ID | theorem | bytes | returned value | consumed `k` | errno |
| --- | --- | --- | --- | --- | --- |
| V9 | `strtoumaxBase0_hex_witness` | `"0x10"` | `16` | `4` | unchanged (`none`) |
| V10 | `strtoumaxBase0_octal_witness` | `"010"` | `8` | `3` | unchanged (`none`) |
| V11 | `strtoumaxBase0_negative_witness` | `"-1"` | `ULONG_MAX` | `2` | unchanged (`none`) |
| V12 | `strtoumaxBase0_overflow_witness` | 20 nines | `ULONG_MAX` | `20` | `some .erange` |
| V13 | `strtoimaxBase0_min_witness` | `"-9223372036854775808"` | `INTMAX_MIN` (`-2^63`) | `20` | unchanged (`none`) |
| V14 | `strtoimaxBase0_overflow_witness` | `"9223372036854775808"` | `INTMAX_MAX` (`2^63 - 1`) | `19` | `some .erange` |

The witnesses distinguish base 0 from decimal (`"010"` is octal `8` and `"0x10"`
is hexadecimal `16`), exercise modular negation without saturation (`"-1"`), and
pin the two overflow boundaries with `ERANGE` and the exact end-pointer advanced
by the consumed count.

## 5. Extern step carrier V15 and pinned consumers V16–V18

**V15 — `externStep_base0_post`.**

```lean
theorem externStep_base0_post {o : Sealean.C.Source.ExternOracle}
    {st : WState} {name : String} {vs : List Val} {st' : WState} {v : Val}
    {ps : List LibParam} {ret : STy} {vs' : List Val}
    {e0 : Option Sealean.Extern.Errno} {r : Sealean.Extern.SymbolSpec}
    (hname : name = "strtoumax" ∨ name = "strtoimax")
    (hrow : Sealean.C.Source.rowOf? name = some r)
    (hsig : Sealean.C.Source.libSig name = some (ps, ret))
    (hadapt : Sealean.C.Source.Admission.adaptLibVals vs ps = .ok vs')
    (he0 : Sealean.C.Source.Admission.readErrno st.obj.mem = .ok e0)
    (hpre : Base0Pre { st.world with mem := st.obj.mem, errno := e0 }
        (Sealean.C.Source.adaptArgs name vs') = true)
    (hcontract : Base0OracleContract o)
    (h : Sealean.C.Source.Admission.externStep o st name vs =
        .ok (st', v)) :
    ∃ w' : Sealean.Extern.World,
      o { st.world with mem := st.obj.mem, errno := e0 } name
          (Sealean.C.Source.adaptArgs name vs') = some (w', v) ∧
      Base0Post name
        { st.world with mem := st.obj.mem, errno := e0 }
        (Sealean.C.Source.adaptArgs name vs') w' v ∧
      st'.world = { w' with mem := st'.obj.mem } ∧
      Sealean.C.Source.Admission.readErrno st'.obj.mem = .ok w'.errno
```

The carrier unfolds `externStep` on the registered row branch: the adapted
arguments and read errno construct the world passed to the oracle, the oracle
answer is fed to `Base0OracleContract` to obtain `Base0Post`, and the post
`writeErrno` determines `st'.world` and the errno readback through
`readErrno_writeErrno`. It deliberately does not route through
`Sealean.C.Source.Admission.externStep_post`, whose frozen precondition is the
base-10 `strtoPre`.

**V16 — `witnessOracle_base0_witnessArgs`.**

```lean
theorem witnessOracle_base0_witnessArgs {name : String} {args : List Val}
    {w' : Sealean.Extern.World} {v : Val}
    (hname : name = "strtoumax" ∨ name = "strtoimax")
    (hargs : args = [.ptr witnessArgUpperBlock 0, .ptr witnessSelfmapRangeBlock 0, .int 0] ∨
      args = [.ptr witnessArgLowerBlock 0, .ptr witnessSelfmapRangeBlock 0, .int 0] ∨
      args = [.ptr witnessArgCountBlock 0, .ptr witnessSelfmapRangeBlock 0, .int 0])
    (hans : witnessOracle witnessState.world name args = some (w', v)) :
    Base0Post name witnessState.world args w' v
```

This derives the exact base-0 post (not just decimal `WitnessBase0Post`) on the
three pinned argument strings `"1000"`, `"100000"` and `"1"` from public
`witnessOracle_realizes`/`WitnessBase0Post` plus the public witness state cells
and `witnessArgStrings`, connecting the decimal `parseDigits` answer to the raw
base-0 scan on digit-only strings. No private helper of `Pinned.lean` is named in
the statement or proof.

**V17 — `pinned_conversion_externStep`.**

```lean
theorem pinned_conversion_externStep :
    ∃ (st' : WState) (v : Val),
      Sealean.C.Source.Admission.externStep witnessOracle witnessState "strtoumax"
          [.ptr witnessArgUpperBlock 0, .ptr witnessSelfmapRangeBlock 0, .int 0]
        = .ok (st', v) ∧
      v = .int (witnessRowUpper : Int) ∧
      Sealean.C.Source.Admission.readErrno st'.obj.mem = .ok none
```

The concrete pinned executor call consumes the conversion contract at the upper
witness string `"1000"`, returning `.int 1000` with no `ERANGE`. Its end-pointer
argument is `.ptr witnessSelfmapRangeBlock 0`, so the store writes the pointer
`.ptr witnessArgUpperBlock 4` at offset `0` of `witnessSelfmapRangeBlock`;
offset `4` is the consumed end within the upper-string block. The V17 statement
itself asserts only the successful result, returned value and `errno` readback.

**V18 — `pinned_conversion_consumer`.**

```lean
theorem pinned_conversion_consumer :
    WitnessOracleContract witnessOracle ∧
    (∃ stMap stVerify stWrite : WState, ∃ mapsPtr : Val, ∃ mapsBlk : Block,
      runUnit witnessCtx witnessOracle "idmapping" "get_map_ranges"
          witnessFuel witnessState [.int 1, .int 3, .ptr witnessArgvBlock 0]
        = .ok (stMap, mapsPtr) ∧
      mapsPtr = .ptr mapsBlk 0 ∧
      loadScalar stMap.obj { block := mapsBlk, off := 0 } .u64 =
        .ok (.int (witnessRowUpper : Int)) ∧
      loadScalar stMap.obj { block := mapsBlk, off := 8 } .u64 =
        .ok (.int (witnessRowLower : Int)) ∧
      loadScalar stMap.obj { block := mapsBlk, off := 16 } .u64 =
        .ok (.int (witnessRowCount : Int)) ∧
      runUnit witnessCtx witnessOracle "newuidmap" "verify_ranges"
          witnessFuel stMap [.ptr witnessPwBlock 0, .int 1, mapsPtr]
        = .ok (stVerify, .undef) ∧
      runUnit witnessCtx witnessOracle "idmapping" "write_mapping"
          witnessFuel stVerify [.int 0, .int 1, mapsPtr,
            .ptr witnessMapPathBlock 0, .int (witnessPwUid : Int)]
        = .ok (stWrite, .undef) ∧
      stWrite.world.files witnessMapPathBytes = witnessRowBytes) ∧
    (∃ st' v, externStep witnessOracle witnessState "strtoumax"
        [.ptr witnessArgUpperBlock 0, .ptr witnessSelfmapRangeBlock 0, .int 0]
        = .ok (st', v) ∧ v = .int (witnessRowUpper : Int))
```

V18 combines `witnessOracle_realizes` and `witness_stages` with the concrete
`externStep` consumption of V17. It asserts `WitnessOracleContract witnessOracle`
and the full pinned-row stage chain, not a global `Base0OracleContract`; the
reason is the W1 scope wall in §1. V16 is the standalone exact-post contract
over the three pinned witness argument strings and is not a premise of V18;
V17 derives its own concrete upper-string post, and V18's proof consumes V17
and `witness_stages` (a deviation from the plan's step 1.8 wording).

## 6. Checks and negative controls

The harness is `bash tests/newuidmap/bridge/conversion/run.sh`; it builds
`Sealean.Newuidmap.Bridge.Interface` and `Sealean.Newuidmap.Bridge.Conversion`,
elaborates `Check.lean`, `Fixtures.lean` and `ContractFixtures.lean`, checks the
module source scan, the per-name axiom census and the negative controls.

The rows are:

| row | what it checks |
| --- | --- |
| B1 | at least `Conversion.lean` and `Interface.lean` exist in the bridge directory |
| B2 | the source layer emits exactly one `sourceProgram` command, the JSON reader |
| B3 | the construct gap on both sides, with confirmed counts for `get_map_ranges` |
| B4 | errno is absent from `SState` and present in contract `World`; executor return shape |
| B5 | the S0 page's declared `census rows: 5`, `guard rows: 5` and `Fixtures.lean`'s 5 guards |
| B6 | this page's declared counts, module digest and required contract tokens |
| B7 | `ContractFixtures.lean` has 8 `#guard` rows and the module declares every required token, with `sStep_strtoumax_externCall` as affirmative control |
| module scan | no declaration-position `sorry`, `axiom` or `native_decide` in `Conversion.lean` |
| axioms | exactly one report for each of the 32 census names, allowed set only, no `sorryAx` |
| negative `sorryAx` | after the baseline census passes, appending `theorem injected_sorry : True := by sorry` reports `sorryAx` |
| negative `page-count` | after the baseline page is accepted, mutating `guard rows: 8` to `guard rows: 9` is rejected |
| negative `page-token` | after the baseline page is accepted, removing `externStep_base0_post` is rejected |

The page declares:

```text
contract rows: 18
guard rows: 8
axioms: 32
module digest: sha256:5d0ecd98a5eca506e8e2feff7d740489a20fd5dee8a276ac7f001391ec1d24e0
```

Observed on the remote worker under the shared Lean lock: `lake build
Sealean.Newuidmap.Bridge.Interface Sealean.Newuidmap.Bridge.Conversion
Sealean.Newuidmap.Bridge.Serialization` exited 0 (`Build completed successfully
(84 jobs).`); `lake env lean tests/newuidmap/bridge/conversion/Check.lean`
exited 0 with 32 axiom reports; `ContractFixtures.lean` and `Fixtures.lean` each
exited 0 with no output; `bash tests/newuidmap/bridge/conversion/run.sh` exited 0
with all B1–B7 rows and the three negative controls passing (exact row output in
§8). The harness has no `--negative` switch: its three negative controls run in
the default pass after their affirmative controls. `ContractFixtures.lean`'s
eight `#guard` rows cover the byte map, hex/octal/decimal parse values, negative
and overflow status, the two `strtoumaxBase0Value` branches, byte-row parsing and
the signed minimum branch.

## 7. Axiom census and kernel receipt

The 32 reports of `tests/newuidmap/bridge/conversion/Check.lean`, observed from
the remote elaboration (all within `{propext, Classical.choice, Quot.sound}`, no
`sorryAx`):

| declaration | observed axioms |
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
| `byteDenotes_iff_denotes` | `propext` |
| `base0Accepts_iff_accepts` | `propext` |
| `base0_parseRef_ok_iff` | `propext`, `Quot.sound` |
| `parseRowsBytes_sound` | `propext`, `Quot.sound` |
| `parseRowsBytes_accepts` | `propext`, `Quot.sound` |
| `a2iRefBytes_eq_zero_iff` | `propext`, `Quot.sound` |
| `a2iRefBytes_eq_neg_one_iff` | `propext`, `Quot.sound` |
| `a2iErrnoBytes_eq_range_iff` | `propext` |
| `strtoumaxBase0_hex_witness` | `propext`, `Quot.sound` |
| `strtoumaxBase0_octal_witness` | `propext`, `Quot.sound` |
| `strtoumaxBase0_negative_witness` | `propext`, `Quot.sound` |
| `strtoumaxBase0_overflow_witness` | `propext`, `Quot.sound` |
| `strtoimaxBase0_min_witness` | `propext`, `Quot.sound` |
| `strtoimaxBase0_overflow_witness` | `propext`, `Quot.sound` |
| `externStep_base0_post` | `propext`, `Classical.choice`, `Quot.sound` |
| `witnessOracle_base0_witnessArgs` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_conversion_externStep` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_conversion_consumer` | `propext`, `Classical.choice`, `Quot.sound` |

The module has no `sorry`, no `axiom` declaration and no `native_decide`. The
receipt evidence directory is the external `evidence-d3a` directory, with the
receipt artifacts:

```text
evidence-d3a/conversion/proof-receipt.json
evidence-d3a/conversion/assumptions.txt
evidence-d3a/conversion/axioms.txt
evidence-d3a/conversion/axioms-report.json
evidence-d3a/conversion/module.olean.trace
evidence-d3a/conversion/build.log
```

The receipt binds `Sealean.Newuidmap.Bridge.Conversion` at source
`sha256:5d0ecd98a5eca506e8e2feff7d740489a20fd5dee8a276ac7f001391ec1d24e0`
(`Sealean/Newuidmap/Bridge/Conversion.lean`), target `Sealean`, toolchain
`leanprover/lean4:v4.35.0`, a fresh whole-module build
(`Build completed successfully (79 jobs).`), and this 32-row assumption set with
no `sorryAx`. The receipt file `proof-receipt.json` has sha256
`b7f9ac5f569688a4ab7711957a209954a772ca93f0a2e5367d82d4957042ecec`;
`assumptions.txt` and `axioms.txt` have sha256
`8ba5e54a5c3c3ba7f607a467adb025f7250274ab13728f3bd63011e97b40e41d`;
`axioms-report.json` has sha256
`57bf8cc6cf765534014abd762d94600f98a3290cf9f55aa11806aa12904c60ce`;
`module.olean.trace` has sha256
`d52378da96f05841508a608810237ed4960e73b37c2b2f1c15fc7c4b1096176e`;
`build.log` has sha256
`40d8fdae149e54ef94b427630325e47091020e4a7886d650630fadfc09b3a53a`;
and `base-pins.json` has sha256
`bcb5e98fdcca23bd20ac2d74d69b530273dc32631800f4b43ee59800cc9d0a5f`. The
`omp-proof axioms` replay exits 0 with all 32 rows and every `excess` list empty.

## 8. Observed harness output

Observed commands and outputs from the repository root on the remote worker under
the shared Lean lock:

```text
$ lake build Sealean.Newuidmap.Bridge.Interface Sealean.Newuidmap.Bridge.Conversion Sealean.Newuidmap.Bridge.Serialization
Build completed successfully (84 jobs).
$ lake env lean tests/newuidmap/bridge/conversion/Check.lean
exit 0; 32 'depends on axioms' reports (see §7)
$ lake env lean tests/newuidmap/bridge/conversion/ContractFixtures.lean
exit 0; no output
$ lake env lean tests/newuidmap/bridge/conversion/Fixtures.lean
exit 0; no output
$ bash tests/newuidmap/bridge/conversion/run.sh
exit 0
PASS census-b1
PASS census-b2
PASS census-b3
PASS census-b4
PASS census-b5
PASS census-b6
PASS census-b7
PASS module-scan
PASS negative-sorryAx
PASS negative-page-count
PASS negative-page-token
```

No `FAIL` line was emitted; the full run includes the Check.lean census, both
fixture files and the three negative controls behind their affirmative controls.
The final remote gate record `evidence-d3a/gates-final.log` (sha256
`da26d29b57bf456ca469a2f1faaa5570cb2da00bb1c533e6344905b293d0c70f`) shows
exit 0 for the full `lake build` (125 jobs), `tests/checks/axioms.sh`, this
conversion harness,
both serialization harness modes, the authorization gate (47 reports, 11 rows,
13 body/row observations), the pinned gate (37 passed, 0 failed), the pinned
witness gate (10 passed, 0 failed) and the coverage ladder (including
`--axioms`).

## 9. Trusted and excluded

- **Trusted, unchanged.** The frozen extern inventory and its semantics
  (`Sealean/Semantics/ExternInventory.lean` and family), the memory and world
  model, the existing character parser and accepted grammar in
  `Sealean/Newuidmap/Conversion.lean`, and the public witness facts of
  `Sealean/Newuidmap/Bridge/Pinned.lean`.
- **Excluded.** Compiler, binary, ABI, linker and machine-code correspondence;
  kernel application of a user namespace mapping; the NSS plugin; live and
  `commonio` store equality; the numeric-login-name correspondence; and any
  source-program bridge over the conversion helper.
