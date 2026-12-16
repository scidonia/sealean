# Environment refinement (`/etc/subuid` parse and owner resolution)

This page is the normative record of the environment refinement in
`Sealean/Newuidmap/RefinementEnv.lean`: the pinned `newuidmap` environment
layer's `/etc/subuid` line parse, load, owner resolution, owner matching and
covering decision, transcribed as Lean functions and proved equal to the
theory's `parseLine`, `loadRows`, `numField`, `resolveName`, `findRange`,
`scan`, `haveRange` and `FileBackend.scan`, with the statements read over the
theory's `rowsOf` store and `snapOf` snapshot.

The model-level record is `docs/planning/newuidmap-env.md` (N13). The pinned
source is the shadow-utils tree of `docs/planning/newuidmap-source-pin.md` at
revision `038dee1d`; the admitted units are R4's closure
(`c/newuidmap/admission/closure.tsv`), which includes `subordinateio`,
`commonio`, `xgetpwnam` and `xgetpwuid`.

## 1. Scope and boundary

- **A Lean transcription, not an execution of the pinned C.** The module states
  total Lean functions over `List Char`, `List PwEntry` and `List (List Char)`,
  and proves propositions about them. It does not claim that the C functions
  compile to them, that the typed IR is this recursion, or that the binary
  behaves this way. The correspondence of the transcriptions to the admitted
  typed bodies is a **trusted-transcription boundary**: a stated premise, checked
  structurally by `tests/newuidmap/refinement/env/transcripts.tsv` (construct
  counts, parameter/variadic shape and the direct-call/referenced-global
  signature), and not proof evidence. The gate does not compare the Lean transcription to the IR; it freezes the typed body's census.
- **The parse and the resolution are unconditional.** `cSplitColon_eq`,
  `cParseLine_eq`, `cLoadRows_eq`, `cGetUid_eq` and `cResolveName_eq` quantify
  over every input.
- **The matching and covering decision are conditional on the non-numeric
  regime.** `cFindRange_corresponds`, `cScan_eq`, `cHaveRange_eq`,
  `cHaveRange_covers`, `cHaveRange_iff_covers` and `cEnv_authorized` carry
  `PwNamesUnique db`, `NonNumericNames db`, `NonNumericOwners db ls` and
  `owner ∈ (snapOf db u).names`.
- **The numeric-login-name limit is proved, not caveated.**
  `numericName_cGrants_modelDenies` and `numericName_cRefuses_modelGrants`
  exhibit the two directions of disagreement at one admitted database and
  caller, and `numericName_no_uniform_correspondence` proves that no uniform
  grant-or-refusal equality holds over all admitted inputs. The conditional
  hypotheses are therefore not removable.
- **Out of scope.** Source execution, compiler and binary correspondence, kernel
  application of a mapping, store equality with the C `commonio` store, and the
  NSS backend remain outside the claim, as `docs/planning/newuidmap-env.md` §13
  records.

The module imports exactly `Sealean.Newuidmap.Env`,
`Sealean.Newuidmap.Refinement` and `Init.Omega`, adds no Mathlib or Lake
dependency, and introduces no axiom.

## 2. The pinned functions and the transcription

| C construct | Lean transcription |
| --- | --- |
| `strsep2arr_a(rangebuf, ":", fields)` (`lib/string/strtok/strsep2arr.h:21-24`; call at `lib/subordinateio.c:111`) | `cSplitColon` |
| `subordinate_parse` (`lib/subordinateio.c:97-130`) | `cParseLine` |
| `commonio_open`'s `name_is_nis` skip (`lib/commonio.c:614`; `name_is_nis` at `:486-489`) and `commonio_next` (`lib/commonio.c:1173-1196`) | `cLoadRows` |
| `get_uid` (`lib/atoi/getnum.h:43-47`) | `cScanDec`, `cGetUid` |
| `getpw_uid_or_nam` (`lib/shadow/passwd/getpw.h:21-27`) | `cResolveName` |
| `is_same_user` (`lib/subordinateio.c:160-179`) | `cSameUser` |
| `find_range` (`lib/subordinateio.c:211-273`) | `cFirstPass`, `cSecondPass`, `cFindRange` |
| `have_range` (`lib/subordinateio.c:560-606`) | `cScan`, `cHaveRange` |

`cSplitColon` is an independent `strsep`-step recursion: it consumes a maximal
separator-free field with `takeWhile`/`dropWhile`, then the separator, then the
rest. `strsep2arr_a`'s macro answers `-1` exactly when the split has not produced
`countof(fields)=3` fields; `strsep2arr` itself returns `-1` with
`errno = E2BIG` only for a line carrying more than three, so
`subordinate_parse`'s three-field refusal is the refusal of a split that is not
exactly three fields. The split therefore carries the trailing-separator and
extra-field cases. `cLoadRows` filters a NIS line
before the parse (`nisLine`, N13's frozen `name_is_nis`) and keeps only the lines
the parse accepts.

`get_uid` is `a2i(uid_t, &uid, str, NULL, 10, , )`: one decimal token, the whole
field consumed, a sign admitted only for zero, and a value within `uid_t`. The
module transcribes `strtoumax` at base 10 as `cScanDec`, and fuses the
`strtou_` bounds and whole-field classification, the `strtou_noneg` probe's
negative rule and the `a2i` macro into `cGetUid`; `cGetUid_eq` proves the fused
function equals `numField`.
`cResolveName` keeps C's branch: a numeric field goes through `getpwuid`, a
non-numeric one through `getpwnam`.

`cFindRange` walks `cLoadRows ls`. Its first pass returns the first row with the
stored owner bytes equal to the caller's name and the queried uid inside the row;
its second pass returns the first row containing the uid whose owner field and
the caller's name resolve to the same uid through `cResolveName` (`cSameUser`).
`cScan` is `have_range`'s loop with the request's last uid fixed and the frontier
advanced to the answered row's exclusive end; `cHaveRange` is the zero-count
refusal followed by that loop.

## 3. The parse, the load and the resolution

The three unconditional parse statements and the two resolution statements:

```lean
theorem cSplitColon_eq (l : List Char) : cSplitColon l = splitColon l

theorem cParseLine_eq (l : List Char) : cParseLine l = parseLine l

theorem cLoadRows_eq (ls : List (List Char)) : cLoadRows ls = loadRows ls

theorem cGetUid_eq (s : List Char) : cGetUid s = numField s

theorem cResolveName_eq (db : List PwEntry) (field : String) :
    cResolveName db field = resolveName db field
```

`cSplitColon_eq` is the field-sequence equality for every line. `cParseLine_eq`
composes it with R5's `a2i_refines`: `cParseLine`'s two `cA2i` calls at the
bounds `0 … idMax` and `0 … min (idMax + 1 - start) idMax` are `parseLine`'s two
`parseRef` calls. `cLoadRows_eq` is the load equality. `cGetUid_eq` is the
numeric-field equality: the independent base-10 chain and N13's executable
`numField` agree on every field, including `"1000"`, `"010"` (base 10, not octal),
`"-1"` (refused: the sign is admitted only for zero), `"0x10"` (refused: the
whole field is not decimal), `"4294967296"` (refused: above `uid_t`) and
`"  +0"` (accepted). `cResolveName_eq` rewrites through `cGetUid_eq`, so the
numeric branch and the name fall-back are the model's.

## 4. The owner matching and the covering decision

Under the four premises, the C lookup answers the model lookup's interval at
every queried uid:

```lean
theorem cFindRange_corresponds {db : List PwEntry} {ls : List (List Char)} {u : Nat}
    (hdb : PwNamesUnique db) (hn : NonNumericNames db) (ho : NonNumericOwners db ls)
    {owner : String} (howner : owner ∈ (snapOf db u).names) (v : Nat) :
    (cFindRange db ls owner v).map (fun r => (r.row.start, r.row.count)) =
      (findRange (snapOf db u) (rowsOf db ls) owner v).map
        (fun r => (r.row.start, r.row.count))
```

`NonNumericNames db` says no passwd entry's login name is a decimal numeral;
`NonNumericOwners db ls` says no stored owner field is one. Under them the
stored bytes are the resolved principal's name, the caller's name resolves by
name to the caller's uid, and a row dropped by `rowsOf` (an unresolvable field)
satisfies neither C test. The statement is by interval, which is all the loop
consumes.

The loop and the covering decision follow pointwise:

```lean
theorem cScan_eq {db : List PwEntry} {ls : List (List Char)} {u : Nat}
    (hdb : PwNamesUnique db) (hn : NonNumericNames db) (ho : NonNumericOwners db ls)
    {owner : String} (howner : owner ∈ (snapOf db u).names) (start stop : Nat) :
    cScan db ls owner start stop =
      scan (findRange (snapOf db u) (rowsOf db ls)) owner start stop

theorem cHaveRange_eq {db : List PwEntry} {ls : List (List Char)} {u : Nat}
    (hdb : PwNamesUnique db) (hn : NonNumericNames db) (ho : NonNumericOwners db ls)
    {owner : String} (howner : owner ∈ (snapOf db u).names) (start count : Nat) :
    cHaveRange db ls owner start count =
      (FileBackend.scan (snapOf db u) (rowsOf db ls)).hasRange owner start count
```

`cHaveRange_eq` is the covering-decision equality: the C answer and the file
backend's answer are the same boolean for every request. `cHaveRange_covers`
turns a positive C answer into policy `Covers` over `rowsOf db ls`, discharging
`FileBackend.scan`'s coherence premise from `PwNamesUnique` rather than assuming
it. `cHaveRange_iff_covers` states the two-sided reading at a nonempty request:

```lean
theorem cHaveRange_covers {db : List PwEntry} {ls : List (List Char)} {u : Nat}
    (hdb : PwNamesUnique db) (hn : NonNumericNames db) (ho : NonNumericOwners db ls)
    {owner : String} (howner : owner ∈ (snapOf db u).names) {start count : Nat}
    (hpos : cHaveRange db ls owner start count = true) :
    Covers (rowsOf db ls) (snapOf db u) ⟨0, start, count⟩

theorem cHaveRange_iff_covers {db : List PwEntry} {ls : List (List Char)} {u : Nat}
    (hdb : PwNamesUnique db) (hn : NonNumericNames db) (ho : NonNumericOwners db ls)
    {owner : String} (howner : owner ∈ (snapOf db u).names) {start count : Nat}
    (hcount : 0 < count) :
    cHaveRange db ls owner start count = true ↔
      Covers (rowsOf db ls) (snapOf db u) ⟨0, start, count⟩
```

`cEnv_authorized` is the composition the flow consumes: a granted parsed row is
`Authorized` over the environment's store and snapshot.

```lean
theorem cEnv_authorized {db : List PwEntry} {ls : List (List Char)} {u : Nat}
    (hdb : PwNamesUnique db) (hn : NonNumericNames db) (ho : NonNumericOwners db ls)
    {owner : String} (howner : owner ∈ (snapOf db u).names) {r : ParsedRow}
    (hgrant : cHaveRange db ls owner r.lower r.count = true) :
    Authorized (rowsOf db ls) (snapOf db u) r.toMap
```

The hypotheses are the environment premises: a passwd snapshot with unique names
(N13's A3), no numeric login name, no numeric stored owner field, and the
caller's name among the snapshot's names. The gate's concrete rows are the two numeric configurations of §5. For the
conditional statements, the positive `Covers` witness and its third-uid negative
control are the ones `tests/newuidmap/env/Check.lean` records for the same
`File.lean` theorems; this gate does not recompute the C scan at that store. The
conditional statement therefore rests on `scanBackend_covers` and the numeric
disposition, not on a duplicated positive fixture here. The kernel proofs of
§4 are what exercise the advance branch; the concrete gate rows instantiate the
numeric statements and the empty-store conditional equality.

## 5. The numeric-login-name disposition

`numericDb = [⟨"1000", 7⟩]` is N13's A5 database: the entry named `"1000"` has
uid `7`. The two directions are proved:

```lean
theorem numericName_cGrants_modelDenies :
    PwNamesUnique numericDb ∧ ("1000" : String) ∈ (snapOf numericDb 7).names ∧
      cHaveRange numericDb [numericLineOwner] "1000" 100 2 = true ∧
      (FileBackend.scan (snapOf numericDb 7)
        (rowsOf numericDb [numericLineOwner])).hasRange "1000" 100 2 = false

theorem numericName_cRefuses_modelGrants :
    PwNamesUnique numericDb ∧ ("1000" : String) ∈ (snapOf numericDb 7).names ∧
      cHaveRange numericDb [numericLineUid] "1000" 100 2 = false ∧
      (FileBackend.scan (snapOf numericDb 7)
        (rowsOf numericDb [numericLineUid])).hasRange "1000" 100 2 = true
```

with `numericLineOwner = ['1','0','0','0',':','1','0','0',':','2']` and
`numericLineUid = ['7',':','1','0','0',':','2']`. In the first, the stored bytes
`"1000"` match the caller's name, so C's first pass grants; the model reads the
field as uid `1000`, finds no entry, drops the row and refuses. In the second,
the field `"7"` resolves by uid to `⟨"1000",7⟩` and the model matches by name, so
the model grants; C's first pass compares `"7"` with `"1000"` and fails, and its
second pass resolves the caller's own string `"1000"` to uid `1000`, whose
`getpwuid` is empty, so `is_same_user` is false and `have_range` refuses.

The bundled disposition and the no-uniform-correspondence result:

```lean
theorem numericName_two_sided :
    (PwNamesUnique numericDb ∧ ("1000" : String) ∈ (snapOf numericDb 7).names ∧
      cHaveRange numericDb [numericLineOwner] "1000" 100 2 = true ∧
      (FileBackend.scan (snapOf numericDb 7)
        (rowsOf numericDb [numericLineOwner])).hasRange "1000" 100 2 = false) ∧
    (PwNamesUnique numericDb ∧ ("1000" : String) ∈ (snapOf numericDb 7).names ∧
      cHaveRange numericDb [numericLineUid] "1000" 100 2 = false ∧
      (FileBackend.scan (snapOf numericDb 7)
        (rowsOf numericDb [numericLineUid])).hasRange "1000" 100 2 = true)

theorem numericName_no_uniform_correspondence :
    ¬ (∀ (db : List PwEntry) (ls : List (List Char)) (u : Nat) (owner : String)
        (start count : Nat), PwNamesUnique db → owner ∈ (snapOf db u).names →
        cHaveRange db ls owner start count =
          (FileBackend.scan (snapOf db u) (rowsOf db ls)).hasRange owner start count)
```

Both witnesses satisfy the two premises the numeric statements carry —
`PwNamesUnique numericDb` and the caller's name membership — while the two
non-numeric premises of §4 fail by construction: the database's name is the
numeral `"1000"` and the relevant stored field is a numeral (`"1000"` in the
first direction, `"7"` in the second). The disagreement is therefore exactly the
failure of `NonNumericNames`/`NonNumericOwners`, and it is inside the admitted
input space. The last theorem proves that the non-numeric conditions cannot be
dropped: the claim is narrowed to the non-numeric regime by an explicitly proved
two-sided counterexample, not by a caveat.

## 6. The trusted-transcription boundary and the premises

The Lean transcriptions are compared with the admitted typed bodies only
structurally. `tests/newuidmap/refinement/env/transcripts.tsv` freezes one row per
C function (`subordinate_parse`, `find_range`, `is_same_user`, `have_range`,
`strsep2arr`, `name_is_nis`, `commonio_next`) and the gate checks each row's
construct counts, parameter/variadic shape, direct-call and referenced-global
signatures and indirect-call count against the R0 dumps, plus the row's literal
anchor in the raw AST. `absences.tsv` records the four (unit, function)
inline definitions — `getpw_uid_or_nam` and `get_uid`, each in `xgetpwnam` and
`xgetpwuid` — that the typed table does not carry as `FunctionDecl`s; their
correspondence is stated, not checked. The gate's five mutation controls (drop a
row, add a row, change a construct count, change a call signature, change a
global signature) each must be rejected.

The trusted base of the refinement is: the decoding of `List Char` as the C byte
string (N13's A1), `id_t`'s 32-bit width (A2), the passwd snapshot and its
uniqueness (A3), `get_uid`/`getpwuid`/`getpwnam`'s tie to the snapshot (A4), the
stability of the passwd database between load and query (A5), and the
structured-transcription premise above. The elisions are `have_range`'s
`!db->isopen` open/close branch and `find_range`'s subuid/subgid filename guard:
the store is the open subuid store, so that branch is not reached and the guard
passes. The model's own second-pass guard `owner ∈ snap.names` is not in C; §4
shows it is harmless exactly under `owner ∈ (snapOf db u).names`.

## 7. Fixtures and the census

`tests/newuidmap/refinement/env/Check.lean` carries exactly one `#print axioms`
report for each of the 15 theorems and the two condition propositions
`NonNumericNames` and `NonNumericOwners` — 17 reports. Every report names only
`propext`, `Classical.choice` and `Quot.sound`; none names `sorryAx`. The
allowed set is written `propext, Classical.choice, Quot.sound`. The
`#guard` rows exercise the decidable structural functions (the split, the parse,
the load, the numeric field and the resolution) and the two lookup intervals;
`#guard` is never used for `cScan`/`cHaveRange`, which are well-founded
recursions. The `example`s restate the no-uniform-correspondence claim,
instantiate the numeric statements, establish the three premises at `aliceDb`,
and state the conditional equality at the empty store.

guard rows: 26

The observed census classes are: the split, the parse and the load
(`propext`, `Quot.sound`); the numeric field and the resolution (`propext`,
`Classical.choice`, `Quot.sound`); the matching, the loop, the covering
decision and the numeric disposition (`propext`, `Classical.choice`,
`Quot.sound`). The two interface propositions report the allowed set. The module
introduces no axiom of its own.

## 8. Kernel receipt

The kernel receipt is the wrapper capture in the evidence directory outside the
repository, with `build.log`, `module.olean.trace`, `assumptions.txt`,
`axioms.txt`, `base-pins.json` and `proof-receipt.json`. The receipt binds the
module's source sha256 to the committed bytes, the target `Sealean`, the pinned
toolchain `leanprover/lean4:v4.35.0`, the import closure and the compile
provenance, and its assumption rows are the 17 census reports within the allowed
set. The receipt is produced from a fresh compile of the source bytes that are
committed; a cached replay is not evidence about new bytes.

## 9. Reproduction

Every Lean command below runs with the pinned toolchain of `lean-toolchain`.

```bash
lake build Sealean.Newuidmap.RefinementEnv
lake env lean tests/newuidmap/refinement/env/Check.lean
bash tests/newuidmap/refinement/env/run.sh
bash tests/newuidmap/refinement/env/run.sh --transcript --docs \
  --dumps "$HOME/r0-build2/admission" --source "$HOME/shadow-src" \
  --build "$HOME/r0-build2"
```

`run.sh` locates the repository root itself and honours `LAKE`; it builds the
module, scans for `sorry`, elaborates `Check.lean`, requires one report per name,
rejects any axiom outside the allowed set and any `sorryAx`, runs the negative
axiom control, checks `source-digest.tsv`, and with `--transcript` builds the
NSS shim when `--nss` is omitted, runs `TranscriptRunEnv.lean` over the R0
dumps, compares the frozen rows and the recorded absences, and runs the five
mutation controls. With `--docs` it checks this page's tokens and the
`guard rows:` count.
