# newuidmap environment layer

This page is the normative record of the environment layer's `/etc/subuid` line
parse and owner resolution, as modelled and proved in
`Sealean/Newuidmap/Env.lean` (namespace `Sealean.Newuidmap`): the line format and
its field split, the reused base-0 conversion, the numeric-name resolution rule,
the row store `rowsOf` and the passwd snapshot `snapOf`, the coherence of the
store with the snapshot, the two environment theorems that supply the coherence
premise `File.lean` and `Pilot.lean` take, the checked fixtures, the axiom census
and the commands that reproduce it.

The handoff `docs/planning/sealean-newuidmap-theory-handoff.md` splits the work
into three layers — policy, C source and representation, environment. This page
belongs to the environment layer: it builds the row store `commonio_open` loads
and resolves its owners, stated against the authorization vocabulary of
`docs/planning/newuidmap-policy.md` (`Principal`, `Delegation`,
`IdentitySnapshot`, `Covers`, `Authorized`) and against the file backend of
`docs/planning/newuidmap-file.md` (`SnapshotCoherent`, `FileBackend.scan`,
`scanBackend_covers`, `scanBackend_complete`). The theory plan is
`docs/planning/ROADMAP.newuidmap.md`; the follow-up is that roadmap's N13 entry
(`docs/planning/ROADMAP.newuidmap.md:189`).

## 1. Scope and boundary

The contracts are relative to an observed text and an observed passwd snapshot.
The C functions are modelled, not executed.

- **Lean functions and Lean theorems.** The module states `parseLine`,
  `loadRows`, `numField`, `resolveName`, `rowsOf` and `snapOf` as Lean functions
  and proves propositions about them. It makes no claim that
  `lib/subordinateio.c` compiles to them, that the C control flow is this
  recursion, or that the binary behaves this way; source execution is the source
  layer's work (`docs/planning/newuidmap-source-pin.md`,
  `docs/planning/c-frontend.md`).
- **The text is given.** The model takes `ls : List (List Char)` of line
  contents, one list per line, with the newline already removed — the state
  `commonio_open`'s `stpsep` leaves its buffer in. It does not model the
  `open`/`fdopen` outcomes, the getline buffer, or the whole-file failure of an
  unterminated final line (section 12, A1).
- **The passwd snapshot is given.** `db : List PwEntry` is the observed
  `getpwnam`/`getpwuid` answer set. `getpwnam` and `getpwuid` are not executed or
  modelled; the tie between the snapshot and a live NSS database is admitted
  (section 12, A3–A5).
- **The store is built, not compared.** `rowsOf` builds the row store from the
  text and the snapshot. It is not claimed equal to the store `commonio_open`
  builds; that is a refinement requiring the source layer.
- **No kernel, no `/proc`.** Kernel application of a mapping, the
  `/proc/<pid>/uid_map` write and every syscall outcome are outside the claim,
  as `Sealean/Newuidmap/Extern.lean:8-12` and
  `docs/planning/newuidmap-extern.md` §1 state.
- **NSS stays a separate contract.** `NssHandle`, `NssHandle.Sound`,
  `haveSubUids`'s `some` branch and `haveSubUids_nss_*` are untouched. No
  declaration in this module names a plugin, and the NSS backend remains a
  pending obligation.
- **Module shape.** One file, importing exactly
  `Sealean.Newuidmap.Conversion`, `Sealean.Newuidmap.Pilot` and
  `Init.Omega`. `Pilot` supplies `pilot_file_authorized`, and through it `File`,
  `Verify` and `Write`; the module adds no Mathlib dependency, no Lake
  dependency and no axiom.

## 2. Why this component first

The roadmap offers three environment follow-ups (N13): the file's parse and
owner resolution, a concrete NSS plugin, or a stronger target/kernel boundary.
This module takes the first, because it is the one whose premises the theory
already half-supplies.

- **The parse and the resolution are pure.** `subordinate_parse`
  (`lib/subordinateio.c:97-130`) is a function of one line of text, and
  `getpw_uid_or_nam` (`lib/shadow/passwd/getpw.h:21-27`) is a function of a name
  and a passwd snapshot. Neither needs a syscall, a heap or a compiler. The
  conversion the parser calls is already frozen: N2's `parseRef`, `okValue` and
  `Accepts` (`Sealean/Newuidmap/Conversion.lean:140-201`) are the base-0
  unsigned conversion `subordinate_parse` calls with base `0`
  (`docs/planning/newuidmap-conversion.md`). The remaining work is a
  derivation — build the store and the snapshot, and prove the name↔uid tie that
  `File.lean` had to assume.
- **NSS stays an interface.** `NssHandle.Sound`
  (`Sealean/Newuidmap/Extern.lean:249-253`) is already stated and consumed as an
  interface by `haveSubUids`. Proving anything about a plugin needs the plugin's
  implementation, which the pinned tree does not contain; a plugin item would add a
  second admitted structure and a pending contract, i.e. more assumption rather
  than more theorem. It remains a separate obligation, as
  `docs/planning/newuidmap-extern.md` records.
- **The kernel boundary stays an assumption.** The semantics stops at
  observation: a `Kernel` is an abstract transition, and "the instruction
  stream, the compiler, the binary and the operating system are outside the
  claim" (`Sealean/Newuidmap/Extern.lean:8-12`). A theorem at that boundary
  could only restate the interface, because kernel application would be assumed
  rather than proved.

## 3. The pinned C and its model

At revision `038dee1` the pinned text is the shadow-utils tree of
`docs/planning/newuidmap-source-pin.md`. The constructs below are what the module
models; the ones marked *not modelled* are consumed from another layer.

| C construct | Lean model |
| --- | --- |
| `subordinate_parse` (`lib/subordinateio.c:97-130`) | `parseLine` (`Sealean/Newuidmap/Env.lean:81-94`) |
| `strlen(line) >= sizeof(rangebuf)` with `rangebuf[1024]` (`:107`) | `parseLine`'s `l.length < 1024` guard |
| `strcpy (rangebuf, line)` (`:109`) | the line is already a `List Char`; no copy is modelled |
| `strsep2arr_a(rangebuf, ":", fields)` (`:111`) | `splitColon` (`Env.lean:61-72`) |
| `SUBID_NFIELDS = 3` (`libsubid/subid.h.in:178`) | exactly three fields: `[f0, f1, f2]` |
| the three `streq(fields[i], "")` refusals (`:114-119`) | `f0 = [] ∨ f1 = [] ∨ f2 = [] ⇒ none` |
| `range.owner = fields[0]` (`:120`) | `RawRow.ownerField` (`Env.lean:30-34`) |
| `a2i(unsigned long, &range.start, fields[1], NULL, 0, 0, maxof(id_t))` (`:121`) | `Accepts f1 0 idMax st` through `parseRef`/`okValue` |
| `a2i(…, &range.count, fields[2], …, MIN(maxof(id_t) + 1LL - range.start, maxof(id_t)))` (`:123-124`) | `Accepts f2 0 (Nat.min (idMax + 1 - st) idMax) ct` |
| `name_is_nis` (`lib/commonio.c:486-489`) | `nisLine` (`Env.lean:75-77`) |
| `commonio_open`'s `getline` loop, `stpsep`, NIS skip and `cio_parse` (`lib/commonio.c:601-635`) | `loadRows`: filter NIS lines, then `filterMap parseLine` (`Env.lean:98-99`) |
| `commonio_next` skipping a `NULL` `eptr` (`lib/commonio.c:1173-1197`) | a refused line contributes no row; the load continues |
| `getpw_uid_or_nam` (`lib/shadow/passwd/getpw.h:21-27`) | `resolveName` (`Env.lean:137-140`) |
| `get_uid` = `a2i(uid_t, …, base 10, …, …)` with type defaults (`lib/atoi/getnum.h:43-47`) | `NumField`/`numField` (`Env.lean:116-135`) |
| `find_range` first pass (`lib/subordinateio.c:224-236`, `streq` at `:232`) | *not modelled here*: `File.lean`'s `findRange` compares the resolved principal's name and the snapshot's names, not the stored bytes. At `db = [⟨"1000",7⟩]`, line `1000:100:2`: the model stores no row and denies, while `streq("1000","1000")` grants; line `7:100:2` under caller `"1000"`: the model stores `⟨7,"1000"⟩` and grants, while `streq("7","1000")` refuses (section 12, A5; F16) |
| `find_range` second pass and `is_same_user` (`lib/subordinateio.c:254-269`, `:160-179`) | *not modelled here*: the model matches the resolved principal's name against the snapshot's names; C resolves both strings through `getpw_uid_or_nam` and compares uids. For caller `"1000"` on line `7:100:2`, C resolves `"1000"` to uid `1000`, `getpwuid` returns `NULL`, and `is_same_user` refuses where the model grants (section 12, A5; F16) |
| `subordinate_put` (`lib/subordinateio.c:132-150`) | *not modelled here*: serialization is `docs/planning/newuidmap-serialize.md` |

Two details of the mapping matter.

- **The field split is `strsep`'s.** `splitColon` yields a final empty field after
  a trailing separator and a single empty field for the empty line, exactly as
  `strsep` does; the refusal of an empty line therefore happens at
  `parseLine`'s field count, not at the split. Section 5 states the two
  directions.
- **Resolution moves to load time.** C resolves a row's owner string when
  `find_range` queries it; `rowsOf` resolves it while the store is built. The
  model is faithful while the passwd database is stable between the load and the
  query; section 12, A5 states that admission and the two-sided disagreement the
  numeric-login-name regime produces.

## 4. Vocabulary

The module's public definitions, without their proof bodies
(`Sealean/Newuidmap/Env.lean:21-154`):

```lean
structure PwEntry where
  name : String
  uid : Nat
  deriving DecidableEq, Repr

structure RawRow where
  ownerField : String
  start : Nat
  count : Nat
  deriving DecidableEq, Repr

def idMax : Nat := convU32Max

def isColon (c : Char) : Bool := c.toNat = 58

def ColonFree (cs : List Char) : Prop := ∀ c ∈ cs, c ≠ ':'

def splitColon : List Char → List (List Char)
  | [] => [[]]
  | cs =>
      let f := cs.takeWhile (fun c => !isColon c)
      let r := cs.dropWhile (fun c => !isColon c)
      match _h : r with
      | [] => [f]
      | _ :: tl => f :: splitColon tl

def nisLine : List Char → Bool
  | [] => false
  | c :: _ => c.toNat = 43 ∨ c.toNat = 45

def parseLine (l : List Char) : Option RawRow :=
  if l.length < 1024 then
    match splitColon l with
    | [f0, f1, f2] =>
        if f0 = [] ∨ f1 = [] ∨ f2 = [] then none
        else
          match okValue (parseRef f1 0 idMax) with
          | none => none
          | some st =>
              match okValue (parseRef f2 0 (Nat.min (idMax + 1 - st) idMax)) with
              | none => none
              | some ct => some ⟨String.ofList f0, st, ct⟩
    | _ => none
  else none

def loadRows (ls : List (List Char)) : List RawRow :=
  (ls.filter (fun l => !nisLine l)).filterMap parseLine

def PwNamesUnique (db : List PwEntry) : Prop :=
  ∀ e₁ ∈ db, ∀ e₂ ∈ db, e₁.name = e₂.name → e₁ = e₂

def pwByName (db : List PwEntry) (name : String) : Option PwEntry :=
  db.find? (fun e => decide (e.name = name))

def pwByUid (db : List PwEntry) (uid : Nat) : Option PwEntry :=
  db.find? (fun e => decide (e.uid = uid))

def principal (e : PwEntry) : Principal := ⟨e.uid, e.name⟩

def NumField (s : List Char) (v : Nat) : Prop :=
  ∃ (pre : List Char) (sg : Sign) (body : List Char),
    s = pre ++ Sign.toChars sg ++ body ∧ AllSpace pre ∧
      body ≠ [] ∧ AllDigits isDig body ∧ v = decVal body ∧ SignAllows sg v ∧
      v ≤ convU32Max

def signOk : Sign → Nat → Bool
  | .minus, v => v = 0
  | _, _ => true

def numField (s : List Char) : Option Nat :=
  let t := s.dropWhile isSpace
  let p := stripSign t
  if p.2.isEmpty || !(p.2.all isDig) then none
  else
    let v := decVal p.2
    if signOk p.1 v && decide (v ≤ convU32Max) then some v else none

def resolveName (db : List PwEntry) (field : String) : Option Principal :=
  match numField field.toList with
  | some u => (pwByUid db u).map principal
  | none => (pwByName db field).map principal

def namesOfUid (db : List PwEntry) (u : Nat) : List String :=
  (db.filter (fun e => decide (e.uid = u))).map (fun e => e.name)

def snapOf (db : List PwEntry) (u : Nat) : IdentitySnapshot := ⟨u, namesOfUid db u⟩

def rowsOf (db : List PwEntry) (ls : List (List Char)) : List Delegation :=
  (loadRows ls).filterMap (fun r =>
    match resolveName db r.ownerField with
    | some p => some ⟨p, r.start, r.count⟩
    | none => none)
```

`PwEntry` and `RawRow` are this layer's records; `Principal`, `Delegation`,
`IdentitySnapshot` and the `Covers`/`Authorized` vocabulary are Policy's.
`idMax` is `subordinate_parse`'s `maxof(id_t)` on the admitted LP64 profile,
already `convU32Max` in N2 — the module reuses the constant rather than stating a
width of its own. `Accepts`, `okValue`, `parseRef`, `Sign`, `Sign.toChars`,
`SignAllows`, `stripSign`, `isSpace`, `isDig`, `decVal`, `AllDigits` and
`AllSpace` are N2's, cited rather than redefined.

## 5. The file format

`splitColon` is `strsep`'s split at every `':'`; `ColonFree` says a field holds
no separator. The two theorems pin the split against the syntax it accepts:

```lean
theorem splitColon_spec {l f0 f1 f2 : List Char} (h : splitColon l = [f0, f1, f2]) :
    l = f0 ++ ':' :: (f1 ++ ':' :: f2) ∧ ColonFree f0 ∧ ColonFree f1 ∧ ColonFree f2

theorem splitColon_complete {l f0 f1 f2 : List Char}
    (hl : l = f0 ++ ':' :: (f1 ++ ':' :: f2))
    (h0 : ColonFree f0) (h1 : ColonFree f1) (h2 : ColonFree f2) :
    splitColon l = [f0, f1, f2]
```

`splitColon_spec` rebuilds the line from the three fields and states each field is
colon-free; `splitColon_complete` is the converse. A line with exactly two
separators is the one shape that splits into three fields; `"a:b:c:"` splits to
four fields with an empty fourth, and `"a:b"` to two, so both fail `parseLine`'s
three-field match and are refused there.

`parseLine` is `subordinate_parse` minus the newline:

```lean
theorem parseLine_sound {l : List Char} {r : RawRow} (h : parseLine l = some r) :
    l.length < 1024 ∧ ∃ f0 f1 f2 : List Char, splitColon l = [f0, f1, f2] ∧
      f0 ≠ [] ∧ f1 ≠ [] ∧ f2 ≠ [] ∧ r.ownerField = String.ofList f0 ∧
      Accepts f1 0 idMax r.start ∧
      Accepts f2 0 (Nat.min (idMax + 1 - r.start) idMax) r.count

theorem parseLine_complete {l f0 f1 f2 : List Char} {st ct : Nat}
    (hsplit : splitColon l = [f0, f1, f2]) (h0 : f0 ≠ []) (h1 : f1 ≠ [])
    (h2 : f2 ≠ []) (hlen : l.length < 1024)
    (hs : Accepts f1 0 idMax st)
    (hc : Accepts f2 0 (Nat.min (idMax + 1 - st) idMax) ct) :
    parseLine l = some ⟨String.ofList f0, st, ct⟩
```

The pair is the whole acceptance condition: the length bound, exactly three
nonempty colon-free fields, the start converted in `[0, idMax]`, and the count in
`[0, min (idMax + 1 - start) idMax]`. `Accepts` is N2's accepted language, so the
file format and the conversion are one frozen interface rather than two.

`loadRows` is `commonio_open`'s load over already-split lines: a NIS line is
skipped before the parse, and a line the parse refuses contributes no row and
does not fail the load.

```lean
theorem loadRows_sound {ls : List (List Char)} {r : RawRow} (h : r ∈ loadRows ls) :
    ∃ l ∈ ls, nisLine l = false ∧ parseLine l = some r
```

`loadRows_sound` is the only provenance statement for a raw row: every row comes
from a non-NIS line of the text that `parseLine` accepted. `nisLine` tests the
line's first character for `+` (43) or `-` (45), as `name_is_nis` tests for
`+`/`-`; a NIS line therefore carries no row, and a refused line is skipped
rather than ending the load.

The acceptance examples are exact: `"alice:100:2"` parses to
`⟨"alice", 100, 2⟩`; `"alice:100"`, `"alice:100:"`, `"alice:100:2:3"`,
`":100:2"` and `""` all refuse; a line of 1024 characters refuses while a refused
line beside a good one leaves the good one in the load.

## 6. The conversion, reused

The two numeric fields are not re-parsed. `parseLine` calls N2's `parseRef` at
base `0` and takes its value only when the status is `ok`:

- the start's bounds are `0` and `idMax` — `maxof(id_t)`;
- the count's upper bound is `Nat.min (idMax + 1 - st) idMax`, the C
  `MIN(maxof(id_t) + 1LL - range.start, maxof(id_t))`;
- `idMax + 1` does not wrap, because `st ≤ idMax` in every reachable call.

Base `0` is observable: the start field `0x64` is 100 and the count field `010`
is 8, both decimal in the model's arithmetic but hexadecimal/octal at the parse.
`Accepts` carries `Denotes`, whose body may be hexadecimal, octal or decimal, so
the base-0 language is N2's, not a re-typed decimal parser.

The conversion's own upper bound is `convU64Max`; `parseLine_complete` discharges
that obligation with `idMax ≤ convU64Max`, so the call never asks `parseRef` for a
bound it cannot admit. `okValue` returns `some` exactly when the status is `ok`.

## 7. Owner resolution

`getpw_uid_or_nam` tries the numeric parse first and falls back to the name
lookup. The model states both, with the numeric rule as a two-sided contract:

```lean
theorem numField_sound {s : List Char} {v : Nat} (h : numField s = some v) :
    NumField s v

theorem numField_complete {s : List Char} {v : Nat} (h : NumField s v) :
    numField s = some v
```

`NumField` is `get_uid`'s accepted language at base 10: optional leading
whitespace, an optional sign that is admitted only for zero, a nonempty digit
run, the whole field consumed, and a value that fits `uid_t`. `numField` is its
executable form. The rule is observable in the fixtures: `"1000"` is 1000,
`"010"` is 10 (base 10, not octal), `"-1"` refuses because a negative is only
admitted for zero, and `"0x10"` refuses because the whole field is not a decimal
numeral.

```lean
theorem resolveName_spec {db : List PwEntry} {field : String} {p : Principal}
    (h : resolveName db field = some p) :
    (∃ e ∈ db, p = principal e) ∧
      ((∃ u, numField field.toList = some u ∧ p.uid = u) ∨ p.name = field)
```

The first conjunct is what the coherence proof consumes: the principal comes from
the database, not from the field's text. The second records which branch ran — a
numeric field resolved through `pwByUid`, so the principal's name is the entry's
canonical name (`"1000"` under a snapshot `⟨"alice", 1000⟩` yields
`⟨1000, "alice"⟩`), and a non-numeric field resolved through `pwByName`, so the
principal's name is the field itself. `"carol"` resolves to nothing.

An unresolvable owner field contributes no row. That is how `rowsOf` treats a
name absent from the snapshot; section 12, A5 states the difference this makes
when a login name is itself a decimal numeral.

## 8. The snapshot and the store

`rowsOf` binds each parsed row's owner field to a resolved principal; `snapOf`
records the caller's uid and every name in the snapshot carrying that uid.

```lean
theorem rowsOf_sound {db : List PwEntry} {ls : List (List Char)} {d : Delegation}
    (h : d ∈ rowsOf db ls) :
    ∃ r ∈ loadRows ls, resolveName db r.ownerField = some d.owner ∧
      d.start = r.start ∧ d.count = r.count

theorem rowsOf_complete {db : List PwEntry} {ls : List (List Char)} {l : List Char}
    {r : RawRow} {p : Principal} (hl : l ∈ ls) (hnis : nisLine l = false)
    (hp : parseLine l = some r) (hres : resolveName db r.ownerField = some p) :
    ⟨p, r.start, r.count⟩ ∈ rowsOf db ls

theorem rowsOf_bounds {db : List PwEntry} {ls : List (List Char)} {d : Delegation}
    (h : d ∈ rowsOf db ls) :
    d.start ≤ idMax ∧ d.count ≤ idMax ∧ d.count ≤ idMax + 1 - d.start
```

`rowsOf_sound` is the store's provenance: nothing invented, and the interval
untouched. `rowsOf_complete` is the converse at a resolvable line: nothing the
load could keep is silently dropped. `rowsOf_bounds` carries
`parseLine_sound`'s two bounds to the stored delegation, so a consumer never
re-derives them.

```lean
theorem snapshotCoherent_rowsOf {db : List PwEntry} {ls : List (List Char)}
    {u : Nat} (hdb : PwNamesUnique db) :
    SnapshotCoherent (rowsOf db ls) (snapOf db u)
```

`SnapshotCoherent` is `File.lean`'s environment predicate
(`Sealean/Newuidmap/File.lean:105-106`): for every stored row, its owner's name
is in the snapshot's names exactly when its owner's uid is the snapshot's uid.
The proof uses `PwNamesUnique` for the forward direction — a name match gives an
entry with uid `u`, and uniqueness makes it the stored principal's entry — and
the snapshot's own construction for the reverse. The hypothesis is load-bearing:
a snapshot with two entries named `"alice"` refutes `PwNamesUnique`, and the
store built under it is not coherent with the caller's snapshot.

## 9. The environment theorems

The two headlines are the file backend's and the pilot's coherence premise,
discharged from a text and a snapshot.

```lean
theorem env_scan_covers {db : List PwEntry} {ls : List (List Char)} {u : Nat}
    (hdb : PwNamesUnique db) {owner : String} (howner : owner ∈ (snapOf db u).names)
    {start count : Nat}
    (hpos : (FileBackend.scan (snapOf db u) (rowsOf db ls)).hasRange owner start count = true) :
    Covers (rowsOf db ls) (snapOf db u) ⟨0, start, count⟩

theorem env_authorized {db : List PwEntry} {ls : List (List Char)} {u : Nat}
    (hdb : PwNamesUnique db) {owner : String} (howner : owner ∈ (snapOf db u).names)
    {r : ParsedRow}
    (hgrant : (FileBackend.scan (snapOf db u) (rowsOf db ls)).hasRange owner r.lower r.count = true) :
    Authorized (rowsOf db ls) (snapOf db u) r.toMap
```

`env_scan_covers` composes `snapshotCoherent_rowsOf` with
`scanBackend_covers` (`Sealean/Newuidmap/File.lean:325-328`): the premise that
the store is coherent with the snapshot, which `File.lean` took, is now produced
from the text and the snapshot. `env_authorized` is the same composition at
`pilot_file_authorized` (`Sealean/Newuidmap/Pilot.lean:166-177`): a granted
request is `Authorized` over the store the environment built, not over a store
and a coherence assumption supplied from outside.

The hypotheses are the environment premises: a passwd snapshot with unique names
(A3), the caller's name among the snapshot's names for that uid, and a positive
scan answer. The conclusion is policy `Covers`/`Authorized` over `rowsOf db ls`.
A positive answer is not automatic: the same store refuses the uid just past a
row's interval, and the fixtures record both answers.

## 10. Fixtures

The census and the fixtures are `tests/newuidmap/env/Check.lean`. The `#guard`
rows are exactly **23**: `tests/newuidmap/env/run.sh` reads the `guard rows`
marker below and requires it to equal the number of `#guard` lines in
`Check.lean`:

| group | rows | `#guard` count |
| --- | --- | --- |
| three fields, `"alice:100:2"` | `parseLine … = some ⟨"alice", 100, 2⟩` | 1 |
| base-0 reuse, `"alice:0x64:010"` | `= some ⟨"alice", 100, 8⟩` | 1 |
| refusals | `"alice:100"`, `"alice:100:"`, `"alice:100:2:3"`, `":100:2"`, `""` all `none` | 5 |
| the 1024 bound | a 1024-character line refuses; a refused line does not affect the load | 2 |
| bounds | `4294967295:1` accepted; `4294967296:1` and `0:4294967296` refused | 3 |
| NIS | `"+nis:100:2"` yields no row; `"-x:1:1"` beside a good line yields only the good row | 2 |
| resolution's branches | `"1000"` and `"alice"` resolve; `"carol"` does not | 3 |
| the numeric rule | `"1000"`, `"010"`, `"-1"`, `"0x10"` | 4 |
| canonical name | `"1000:100:2"` stores `⟨⟨1000, "alice"⟩, 100, 2⟩` | 1 |
| unresolvable owner | `"carol:100:2"` stores nothing | 1 |
| **total** | `grep -cE '^[[:space:]]*#guard' tests/newuidmap/env/Check.lean` | **23** |

guard rows: 23

| fixture | values | checked proposition |
| --- | --- | --- |
| F16 | numeric login name, model side of both directions | with `db₁ = [⟨"1000",7⟩]`: `Covers (rowsOf db₁ [line "7:100:2"]) (snapOf db₁ 7) ⟨0,100,2⟩` via `env_scan_covers`, and `rowsOf db₁ [line "1000:100:2"] = []` |

F16 is an `example`, so the guard count stays 23. The rest of the file is
`example`s, which are not counted:

- `not_covers_nil` at the empty store, so the negative control is stated;
- `loadRows_sound` at the `"alice:100:2"` line, `rowsOf_complete` at that line and
  principal, and `rowsOf_bounds` over the maximal row;
- the maximal row's store: `rowsOf pwdb ["alice:4294967295:1"]` is that one row,
  while `rowsOf pwdb ["alice:4294967295:2"]` is `[]`;
- `Covers (rowsOf pwdb [line "alice:100:2"]) (snapOf pwdb 1000) ⟨0, 100, 2⟩`
  through `env_scan_covers`, with the scan answer obtained from
  `scanBackend_complete` at a hand-proved coverage, not from `decide` on the
  scan;
- the same store's `hasRange "alice" 100 3 = false`, the negative control at the
  third uid;
- the alias snapshot `[⟨"alice",1000⟩, ⟨"a2",1000⟩]` with the row `"a2:98:5"`:
  `Covers` of `100/3` through the uid pass, and `hasRange "alice" 100 3 = true`;
- the duplicate-name snapshot: `¬ PwNamesUnique` and `¬ SnapshotCoherent` over
  the store it builds.

`decide` cannot evaluate `scan`/`findRange`/`haveRange` (well-founded recursion,
as `docs/planning/newuidmap-file.md` §11 records), so no fixture decides a scan
answer; the positive premises come from the kernel theorems above. `#guard` is
used only for the structural functions `parseLine`, `loadRows`, `rowsOf`,
`resolveName` and `numField`. No `native_decide` is used: it would introduce
`Lean.ofReduceBool`, outside the allowed axiom set.

## 11. Axiom census and reproduction

The census is `tests/newuidmap/env/Check.lean:18-33`: one `#print axioms` line
for each of the 14 theorems and the two interface propositions `PwNamesUnique`
and `NumField` — 16 names. `tests/newuidmap/env/run.sh` builds
`Sealean.Newuidmap.Env`, elaborates the census, requires exactly one report per
name, rejects any axiom outside `propext`, `Classical.choice`, `Quot.sound`,
fails on `sorryAx`, and requires the page's `guard rows` count to equal the
`#guard` rows of section 10.

| group | declarations | observed footprint |
| --- | --- | --- |
| field split and line parse | `splitColon_spec`, `splitColon_complete`, `parseLine_sound`, `parseLine_complete`, `loadRows_sound` | `propext`, `Quot.sound` |
| numeric field | `numField_sound`, `numField_complete` | `propext`, `Quot.sound` |
| resolution and store | `resolveName_spec`, `rowsOf_sound`, `rowsOf_complete`, `rowsOf_bounds` | `propext`, `Classical.choice`, `Quot.sound` |
| coherence and environment | `snapshotCoherent_rowsOf`, `env_scan_covers`, `env_authorized` | `propext`, `Classical.choice`, `Quot.sound` |
| interface propositions | `PwNamesUnique` | none |
| | `NumField` | `propext` |

Observed, every report names only `propext`, `Classical.choice` and
`Quot.sound`. The seven declarations from `resolveName_spec` onward are the ones
whose reports include `Classical.choice`; the reports do not localize it
further, and the module introduces no axiom of its own. No report names
`sorryAx`. Counted by class: one declaration depends on no axiom, one on
`propext` alone, seven on `propext` and `Quot.sound`, and seven additionally on
`Classical.choice`.

The recorded evidence is a build log reporting `Build completed successfully
(25 jobs)` for `Sealean.Newuidmap.Env`, `lake env lean Sealean/Newuidmap/Env.lean`
exited 0 with no diagnostics, a census log containing the 16 reports above and
`run.sh exit=0`, and a kernel
receipt. The receipt names the module `Sealean/Newuidmap/Env.lean`, its source
sha256 `c58777f6…`, its olean sha256 `5777af13…`, and toolchain
`leanprover/lean4:v4.35.0`, and records a fresh build. Its `sha256` field equals
`sha256sum Sealean/Newuidmap/Env.lean` in the checkout. The receipt and the logs
are external, uncommitted evidence produced by the kernel-receipt tool; they are
not part of the repository. A separate build runner may be used, and its receipt
is the same artifact. The census's dependency block and an allowance file naming
`propext`, `Classical.choice`, `Quot.sound` and no carriers accompany the
receipt.

The census is reproducible from the repository with the pinned toolchain of
`lean-toolchain`:

```bash
lake build Sealean.Newuidmap.Env
lake env lean tests/newuidmap/env/Check.lean
bash tests/newuidmap/env/run.sh
LAKE="$HOME/.elan/bin/lake" bash tests/newuidmap/env/run.sh
```

`run.sh` locates the repository root itself, honours `LAKE` when set, and
otherwise prefers an `elan` install's `lake`. The census is an explicit step, not
part of `lake build`, because the `Sealean` library globs cover the library
modules only.

## 12. Assumption inventory

The model's trusted base is the following seven admissions. They are premises,
not theorems; none is proved, and each names the surface it covers.

- **A1 — file format, as modelled.** **Decoding (admitted).** `List Char` denotes
  the C byte string under the admitted ASCII domain: every byte of the file is
  `< 0x80`, so one byte decodes to one character and the character count is the
  byte count. That is what makes `parseLine`'s `l.length < 1024` the C guard
  `strlen(line) < sizeof(rangebuf)` (`lib/subordinateio.c:107`) rather than a
  weaker bound, and what makes the model's character comparisons the byte
  comparisons `streq` applies to the owner field (`lib/subordinateio.c:232`) and
  `name_is_nis` applies to the first byte (`lib/commonio.c:486-489`). A line
  containing a byte `>= 0x80` is outside the admitted domain: neither its length
  bound nor its name comparison is claimed to match the C. A line is the getline
  content with its newline already removed by `stpsep` (`lib/commonio.c:604`);
  the model takes `ls : List (List Char)` of line contents and does not model the
  newline. Its limits: `strlen(line) < 1024` (`subordinate_parse`'s `rangebuf`,
  `lib/subordinateio.c:107-108`), exactly two
  `':'` separators with no empty field, no embedded NUL byte (a NUL would
  truncate the C `strlen`; excluded), and a leading `+`/`-` marking a NIS line
  that carries no row (`name_is_nis`, `lib/commonio.c:486-489`). A line that
  fails any check contributes no row and does not fail the load
  (`commonio_next` skips a `NULL` `eptr`, `lib/commonio.c:1173-1197`). **Admitted,
  not modelled:** that every line is newline-terminated — a final unterminated
  line makes `commonio_open` reject the whole file (`stpsep` returns `NULL` and
  the open fails, `lib/commonio.c:604-606, 655-664`). Also excluded: the
  `open`/`fdopen`/`WITH_TCB` outcomes, line ordering effects, and
  `KEEP_NIS_AT_END`.
- **A2 — `id_t` width.** `maxof(id_t)` = `2^32 - 1` = N2's `convU32Max`, i.e. the
  pinned LP64 profile with `uid_t` a 32-bit `unsigned int` (the admission of
  `docs/planning/newuidmap-source-pin.md` §2-3; `lib/typetraits.h` `maxof`).
  `unsigned long` is 64-bit, so N2's `convU64Max` bounds the conversion itself. A
  profile change re-bases `idMax` and nothing else.
- **A3 — passwd snapshot and its uniqueness.** One `db : List PwEntry` is the
  observed `getpwnam`/`getpwuid` answer set. `PwNamesUnique db` is admitted: a
  login name identifies one entry. It is *not* assumed that uids are unique — an
  alias (two names, one uid) is a modelled case and is what exercises
  `find_range`'s second pass. Not modelled: NSS ordering, `nsswitch.conf`, LDAP,
  `+`/`-` netgroup entries inside passwd, and duplicate names, which A3 excludes
  rather than resolves.
- **A4 — numeric-name resolution.** `getpw_uid_or_nam`
  (`lib/shadow/passwd/getpw.h:26`) is
  `get_uid(u, &uid) == 0 ? getpwuid(uid) : getpwnam(u)`, and `get_uid` is
  `a2i(uid_t, uid, uidstr, NULL, 10, , )` (`lib/atoi/getnum.h:44-46`), whose
  blank `min`/`max` arguments default to `minof(uid_t)`/`maxof(uid_t)`
  (`lib/atoi/a2i.h:25-26`), over `strtou_`, whose rule is "one token, then
  `**endp == '\0'`" (`lib/atoi/strtoi/strtou.h:47-56`). `NumField`/`numField`
  freeze that language. **Narrower than C in one respect, stated:** the model
  resolves a field only when it is a decimal numeral or a name; it does not model
  a `pw_name` that itself begins with `+`/`-`, which `name_is_nis` already
  excludes from the file. **Wider nowhere.** The *tie* between `numField`'s
  answer and the machine's `getpwuid` result is admitted (A3), not proved.
- **A5 — snapshot-to-resolution relation.** A row's owner is resolved *at load*
  (`rowsOf`) and the caller's name is checked against the *same* `db` (`snapOf`).
  C resolves at query time, so the model is faithful only while the passwd
  database is stable between `commonio_open` and `find_range`; that stability is
  admitted.

  The store is not C's store. `rowsOf` resolves the owner field before
  any comparison and omits a row whose field does not resolve, while `find_range`
  compares the stored bytes with the caller's `pw_name` in its first pass
  (`lib/subordinateio.c:232`) and, in its second, resolves *both* strings through
  `getpw_uid_or_nam` and compares the resulting uids
  (`lib/subordinateio.c:211-273`). The model instead carries the resolved
  principal's name and matches it against the snapshot's names. Where a login
  name is itself a decimal numeral the two disagree in **both** directions, at
  one observed database `db = [⟨"1000", 7⟩]` — an entry named `"1000"` with uid
  `7`:

  - line `1000:100:2`: `numField` reads the field as uid `1000`, no entry
    carries that uid, so `rowsOf db … = []` and the model denies, while
    `streq("1000", "1000")` matches in C's first pass and `have_range` grants.
  - line `7:100:2` under the same caller `"1000"` (uid `7`): `numField` reads
    the field as uid `7`, resolves it to `⟨"1000", 7⟩`, so
    `rowsOf db … = [⟨⟨7,"1000"⟩,100,2⟩]`, `"1000" ∈ (snapOf db 7).names`,
    `File.findRange`'s first pass matches the stored name, and the model grants;
    C's first pass compares `streq("7","1000")`, false, and its second resolves
    the caller's string `"1000"` through `get_uid` to uid `1000`, whose
    `getpwuid` is NULL, so `is_same_user` is false and `have_range` refuses.
  Both examples satisfy every theorem premise (`PwNamesUnique` holds, and
  `"1000"` is a name of uid `7` in the snapshot), so neither is a
  counterexample to the coherence and environment theorems: the `Covers` and
  `Authorized` conclusions are about the model's own rows and snapshot relation,
  whose `NameHit` compares the resolved principal's name, while C's
  `is_same_user` resolves the *caller's own name* numerically instead of using
  its `pw_uid`. What must not be read into the module is a correspondence:
  **no grant-or-refusal agreement with `have_range` or `verify_range` is claimed
  for a snapshot whose login name is a numeric string, in either direction**,
  and store equality with the C `commonio` store is likewise unclaimed (A6). A
  future correspondence claim would have to exclude numeric login names — an
  assumption about the passwd source that A3 does not make — or model the
  numeric-first resolution of the caller's own name, which this module does not.
  F16 pins both model-side facts at that database. A caller whose own name is
  absent from the snapshot is outside every statement, exactly as
  `docs/planning/newuidmap-file.md` §8 records.
- **A6 — observed versus admitted.** Observed inputs: the text `ls` and the
  passwd snapshot `db`. Proved: the split's two directions, the line format's
  soundness and completeness, the conversion bounds, the resolution rule, the
  store's provenance and bounds, the coherence, and the two environment
  theorems. Admitted: A1's newline termination, no-NUL and ASCII-decoding
  limits, A2's width, A3's uniqueness and the passwd tie, A4's `getpwuid` tie,
  A5's stability and its two-sided disagreement with `have_range` in the
  numeric-login-name regime. Unclaimed entirely: store equality with the C
  `commonio` store (a refinement), grant-or-refusal correspondence with
  `have_range`/`verify_range` in the numeric-login-name regime, source
  execution, compiler/binary correspondence, kernel application, and the NSS
  backend.
- **A7 — arithmetic.** The model is over `Nat`; `idMax + 1 - st` does not wrap
  because `st ≤ idMax`. No representability claim is made for an arbitrary row
  beyond `rowsOf_bounds`.

## 13. What is not claimed

- **Kernel application.** No theorem says a mapping in `/proc/<pid>/uid_map`
  takes effect, or that any syscall succeeds.
- **Source execution.** No theorem says `lib/subordinateio.c` or
  `lib/commonio.c` executes as this model; the differential harness
  (`docs/planning/newuidmap-differential.md`) samples the pinned conversion, not
  the load.
- **Compiler and binary correspondence.** No claim is made about what the pinned
  C compiles to, or about the behavior of the installed `newuidmap` binary.
- **Store equality.** `rowsOf db ls` is not claimed equal to the store
  `commonio_open` builds for the same file; that refinement belongs to the source
  layer.
- **NSS.** The `some` branch of `haveSubUids` and every other NSS behaviour are
  outside this page; the NSS backend remains a separate contract, as
  `docs/planning/newuidmap-extern.md` records.
- **A live passwd database.** The snapshot is an observed input; `getpwnam`,
  `getpwuid`, `nsswitch.conf` and a running service are not modeled, and A5's
  stability between load and query is admitted rather than proved.
