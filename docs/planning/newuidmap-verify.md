# newuidmap verifier composition

This page is the normative record of the check `newuidmap` performs over a parsed
mapping request before it writes anything, as modelled and proved in
`Sealean/Newuidmap/Verify.lean` (namespace `Sealean.Newuidmap`): the pinned range
check and its branch order, the verifier bundle and its two constructions, the
fail-stop row traversal, the request composition of the parser with the check and
the theorem that an accepted request commits only `Authorized` rows, the
kernel-boundary connection to the `have_sub_uids` observation, the endpoint
corollary, the checked fixtures, and the axiom footprint of the twenty
declarations.

The handoff `docs/planning/sealean-newuidmap-theory-handoff.md` splits the work
into three layers — policy, C source and representation, environment. This page
sits above all three: it consumes the parser of
`docs/planning/newuidmap-conversion.md` (N2) and the authorization vocabulary of
`docs/planning/newuidmap-policy.md` (N1), together with the observations and
interface propositions of `docs/planning/newuidmap-extern.md` (N5). The store
that answers the file backend is `docs/planning/newuidmap-file.md` (N8); the
syntax admission that fixes the check's C shape is
`docs/planning/newuidmap-grammar.md` (N4). The ordering of the layers is in
`docs/planning/ROADMAP.newuidmap.md`.

## 1. Scope and boundary

The composition is over the parser's rows and the check's Boolean. Both pinned
functions are modelled, not executed.

- **A Lean composition, not an executed program.** The module states Lean
  functions and proves propositions about them. It makes no claim that
  `src/newuidmap.c` compiles to these definitions, that the binary reaches them,
  or that the kernel applies the resulting mapping. The pilot composition
  (`docs/planning/newuidmap-pilot.md`) consumes this check and the write request
  (N10) at the model's `write_full` call step; it composes the model-level
  authority and request, and claims no admitted C `Program` execution.
- **No C module is imported.** The parser's triples come from N2's `parseRows`;
  the check is restated here over N5's `haveSubUids`. Nothing under `Sealean/C/`
  is imported, so no admitted `Program` is a premise of any theorem below
  (section 10).
- **N4 contributes no Lean statement.** The grammar admission fixes the check's
  C shape as `units/check.c.i` and compares it as a whole emitted `Program`
  (`docs/planning/newuidmap-grammar.md`). Its `have_sub_uids` call is an admitted
  library signature, and an executed `externCall` of that name faults
  `undefinedValue` until the extern contracts connect it. The branch order
  reproduced in section 2 is therefore read from the pinned C text, not derived
  from the admission; the composition's other premises are N5's, and they enter
  as hypotheses in sections 3 and 7.
- **The parser's facts are N2's.** `parseRows`, `RowsAccept`, `parseRows_spec`
  and `parseRows_sound` are cited with their statements unchanged; this module
  adds `ParsedRow.toMap`, which reads a parsed row as a policy `MapRange`.
- **N5's byte obligation is split, and its equality is not asserted.** The pure
  wrapper `haveSubUids` takes only the `String` key `owner`, and `Verifier`
  stores that key, so the check and the `sound` field never mention bytes. The
  kernel-boundary theorems of section 7 instantiate the kernel's observed
  `ownerBytes` parameter at `nameBytes v.owner` and consume the positive
  `have_sub_uids` post, which is the obligation
  `docs/planning/newuidmap-extern.md` places on the verifier-composition layer;
  the tie `ownerBytes = nameBytes owner` itself is a caller obligation, not a
  theorem, because `nameBytes` is `@[extern]` in Lean 4.35.0 and does not reduce
  under the kernel (`docs/planning/newuidmap-extern.md` §2). No declaration here
  asserts that equality.
- **N8 is not imported.** `Verifier.ofFile` takes N5's `FileBackend.Sound` as a
  hypothesis and sets `rows := file.rows`, so N8's `scanBackend_sound` can be
  supplied at the construction site without an import edge from this module.
- **The NSS tie remains the consumer's obligation.** `Verifier.ofNss` takes
  `NssHandle.Sound` and the plugin-permission-to-rows tie as hypotheses; N5
  records that no configured plugin realizes `NssHandle.Sound`, and the
  `alicePlugin` below is a fixture, not a general realization.
- **No write, allocation or serialization claim.** `Authorized` is a proposition
  about delegation rows and a resolved snapshot. The bytes written to
  `/proc/<pid>/uid_map`, the write's failure handling and the allocation of the
  request buffer are outside this page.

## 2. The pinned verifier

`verify_range` (`src/newuidmap.c:31-46`) is three tests in a fixed order:

```c
static bool verify_range(struct passwd *pw, struct map_range *range)
{
	/* An empty range is invalid */
	if (range->count == 0)
		return false;

	/* Test /etc/subuid */
	if (have_sub_uids(pw->pw_name, range->lower, range->count))
		return true;

	/* Allow a process to map its own uid */
	if ((range->count == 1) && (pw->pw_uid == range->lower))
		return true;

	return false;
}
```

`verify_ranges` (`src/newuidmap.c:48-66`) walks the `ranges` entries and, on the
first `verify_range` failure, prints the rejected interval and
`exit(EXIT_FAILURE)`. The function itself writes nothing; its caller reaches the
write only after the whole array has been accepted, so no prefix is ever
committed. The Lean mirror models the verdict and the traversal, not the log line
or the exit:

| C construct | Lean mirror |
| --- | --- |
| `range->count == 0` → `false` | `decide (m.count ≠ 0)` guards the conjunction |
| `have_sub_uids(pw->pw_name, range->lower, range->count)` → `true` | `haveSubUids v.nss v.file v.owner m.outside m.count` |
| `range->count == 1 && pw->pw_uid == range->lower` → `true` | `decide (m.count = 1) && decide (m.outside = v.snap.uid)` |
| `return false` | the `&&`/`||` expression is `false` |
| loop exits on the first failure; `void` return | `verifyRows` returns `Option`; a failure returns `none` |

The `&&`/`||` order is the C order: the empty check is evaluated first, only a
nonempty request consults the backend, and only a negative backend answer
consults the self-map. That order is load-bearing. `haveSubUids`'s NSS branch has
no zero-count guard — the zero rule `FileBackend.Zero` belongs to the file branch
alone (`docs/planning/newuidmap-extern.md` §5) — so an empty request must be
refused before any backend is consulted. The parser cannot produce a zero count
(`parseRow_sound` gives `1 ≤ count`), so the branch is unreachable from
`parseRows`; it is mirrored and proved anyway, because the check is stated at the
pinned function's shape rather than at the parser's reachable inputs.

The record view is `ParsedRow.toMap`; the C `struct map_range` is
`{ upper, lower, count }` (`lib/idmapping.h:14-18`), and policy's `MapRange` is
`{ inside, outside, count }` with the same correspondence as `MapRange.ofC`:

```lean
def ParsedRow.toMap (r : ParsedRow) : MapRange :=
  { inside := r.upper, outside := r.lower, count := r.count }
```

So `upper` fills `inside`, `lower` fills `outside`, and `count` is shared, the
same correspondence as `MapRange.ofC` at the same C record. `Covers`,
`Authorized` and `MapRange.Mem` read only `outside` and `count`; the `inside`
field is carried for the format layer.

## 3. The bundle

The check's inputs are bundled in one structure, so a theorem quantifies over a
single `v` rather than over four independent backends:

```lean
structure Verifier where
  snap : IdentitySnapshot
  nss : Option NssHandle
  file : FileBackend
  owner : String
  rows : List Delegation
  sound : ∀ (start count : Nat),
    haveSubUids nss file owner start count = true →
      Covers rows snap ⟨0, start, count⟩
```

`sound` is N5's interface at the bundle's shape: a positive wrapper answer over
the whole requested interval is justified by snapshot-owned rows of `rows`. It is
a field, not an axiom: each construction discharges it from the constructor's
hypotheses, and a consumer that supplies a different backend must supply the
corresponding proof.

`rows` and `file.rows` are distinct fields on purpose. `ofFile` sets
`rows := file.rows`, because the file branch's answer is justified against the
store it was read from. `ofNss` takes `rows` separately, because the plugin's
permission policy is tied to a delegation list that need not be the file
backend's store; in that construction the check consults only the plugin
(`haveSubUids` selects the `some` branch and ignores its `file` argument), and
`file` is carried so that a bundle has one shape.

The file construction:

```lean
def Verifier.ofFile (snap : IdentitySnapshot) (owner : String) (file : FileBackend)
    (hf : file.Sound snap) (howner : owner ∈ snap.names) : Verifier where
  snap := snap
  nss := none
  file := file
  owner := owner
  rows := file.rows
  sound := fun start count hpos =>
    haveSubUids_file_covers hf howner (by simpa [haveSubUids] using hpos)
```

With `nss := none` the wrapper is the file branch, so N5's
`haveSubUids_file_covers` turns `hf : file.Sound snap` and
`howner : owner ∈ snap.names` into exactly the `sound` field's conclusion. The
caller's name membership is the same tie `FileBackend.Sound` carries; a bundle
whose owner is not in the snapshot cannot be built this way.

The NSS construction:

```lean
def Verifier.ofNss (snap : IdentitySnapshot) (owner : String) (hh : NssHandle)
    (file : FileBackend) (rows : List Delegation) (hs : hh.Sound)
    (htie : ∀ u, hh.permits owner u →
      ∃ d ∈ rows, OwnerResolves snap d ∧ InRange d.start d.count u) : Verifier where
  snap := snap
  nss := some hh
  file := file
  owner := owner
  rows := rows
  sound := fun start count hpos => haveSubUids_nss_covers hs htie hpos
```

`hs` is the plugin's soundness and `htie` is the snapshot tie: every uid the
plugin permits for the bound owner has a snapshot-owned row of `rows` covering
it. Both are hypotheses. N5 proves neither for a configured plugin, and nothing
here constructs an `NssHandle` except the fixture of section 8.

## 4. The check

```lean
def verifyRange (v : Verifier) (m : MapRange) : Bool :=
  decide (m.count ≠ 0) &&
    (haveSubUids v.nss v.file v.owner m.outside m.count ||
      (decide (m.count = 1) && decide (m.outside = v.snap.uid)))
```

Three `Prop` forms pin the Boolean down. The positive form names the accepted
branches:

```lean
theorem verifyRange_true_iff (v : Verifier) (m : MapRange) :
    verifyRange v m = true ↔
      m.count ≠ 0 ∧
        (haveSubUids v.nss v.file v.owner m.outside m.count = true ∨
          (m.count = 1 ∧ m.outside = v.snap.uid))
```

The negative form names the rejection conditions exactly — a zero count, or a
negative backend answer that the self-map does not rescue:

```lean
theorem verifyRange_eq_false_iff (v : Verifier) (m : MapRange) :
    verifyRange v m = false ↔
      m.count = 0 ∨
        (haveSubUids v.nss v.file v.owner m.outside m.count = false ∧
          ¬ (m.count = 1 ∧ m.outside = v.snap.uid))
```

Soundness, the item's per-row obligation:

```lean
theorem verifyRange_sound {v : Verifier} {m : MapRange}
    (h : verifyRange v m = true) : Authorized v.rows v.snap m
```

The proof reads the two disjuncts of `verifyRange_true_iff`. On the backend
branch, `0 < m.count` comes from the empty guard and `v.sound` gives
`Covers v.rows v.snap ⟨0, m.outside, m.count⟩`; `Covers` reads only `outside`
and `count` through `MapRange.Mem`, so that interval record is the row's own
`m`, and `Authorized.of_covers` concludes. On the self-map branch,
`Authorized.selfMap` applies directly to `count = 1` and `outside = snap.uid`.

**No completeness is claimed.** The module proves no converse of
`verifyRange_sound`, and the check is not a decision procedure for coverage.
N5's `FileBackend.Sound` is one-directional — a positive answer implies coverage,
not the reverse — so a backend may answer `false` on an interval that its store
covers, and `verifyRange` then rejects a request that policy would authorize.
N8's completeness statements are conditional on the lookup interface and are not
a premise here. The check is a conservative filter whose rejections are not
refutations.

## 5. The traversal

```lean
def verifyRows (v : Verifier) : List ParsedRow → Option (List ParsedRow)
  | [] => some []
  | r :: rs =>
      if verifyRange v r.toMap then
        match verifyRows v rs with
        | some rs' => some (r :: rs')
        | none => none
      else none
```

The recursion is structural on the list; it needs no fuel and no measure. Its two
`Prop` forms are an identity and a witness:

```lean
theorem verifyRows_some_iff {v : Verifier} {rs out : List ParsedRow} :
    verifyRows v rs = some out ↔
      out = rs ∧ ∀ r ∈ rs, verifyRange v r.toMap = true

theorem verifyRows_none_iff {v : Verifier} {rs : List ParsedRow} :
    verifyRows v rs = none ↔ ∃ r ∈ rs, verifyRange v r.toMap = false
```

`verifyRows_some_iff` is the list identity: acceptance returns exactly the input
list, with no reordering, filtering or duplication, and every row of it accepted.
That is what makes the committed list the parsed list in section 6.
`verifyRows_none_iff` names a failing row, so a rejection is witnessed by a row
that is actually in the request.

**Fail-stop.** The definition builds no partial result: a cons is returned only
after the whole tail has returned `some`, so a rejection anywhere in the list
yields `none` and no prefix. In the pinned C the same fact is the `exit` inside
the loop, before `write_mapping` is reached; here it is the type — a failed
traversal has no list to commit. The empty request is accepted with the empty
list, matching the pinned loop's zero iterations.

## 6. The request composition

```lean
def verifyInputs (v : Verifier) (is : List RowInputs) : Option (List ParsedRow) :=
  match parseRows is with
  | none => none
  | some rs => verifyRows v rs
```

A parse failure is a rejection before any row is checked; otherwise the parsed
list is traversed. Both outcomes have an exact form:

```lean
theorem verifyInputs_some_iff {v : Verifier} {is : List RowInputs}
    {out : List ParsedRow} :
    verifyInputs v is = some out ↔
      parseRows is = some out ∧ ∀ r ∈ out, verifyRange v r.toMap = true

theorem verifyInputs_none_iff {v : Verifier} {is : List RowInputs} :
    verifyInputs v is = none ↔
      parseRows is = none ∨
        ∃ rs, parseRows is = some rs ∧ ∃ r ∈ rs, verifyRange v r.toMap = false
```

The negative form is the dichotomy a caller needs: either the parser refused the
request, or it accepted a list and one row of that list is rejected.

**The verifier implication.** The main theorem composes the parser's facts with
the check's soundness:

```lean
theorem verifyInputs_authorized {v : Verifier} {is : List RowInputs}
    {rs : List ParsedRow} (h : verifyInputs v is = some rs) :
    parseRows is = some rs ∧ RowsAccept is rs ∧
      ∀ r ∈ rs, Authorized v.rows v.snap r.toMap
```

The three conjuncts are the three things a commit step needs. `parseRows is =
some rs` says the committed list is the parse result — there is no other list
between parse and commit, because `verifyRows_some_iff` returns its input.
`RowsAccept is rs` is N2's input/row correspondence, the named parser interface
the outcome says composes; `parseRows_spec` supplies it from the same hypothesis.
The last conjunct is `verifyRange_sound` at every row, so every committed row is
`Authorized` for the bundle's `rows` and `snap`. The theorem is conditional on
`v.sound`, so the authorization claim is exactly as strong as the backend
evidence the bundle was built with.

**Endpoint representability.** The parser's bounds give the arithmetic layer what
it needs without a second check:

```lean
theorem verifyInputs_endpointRepresentable {v : Verifier} {is : List RowInputs}
    {rs : List ParsedRow} (h : verifyInputs v is = some rs) :
    ∀ r ∈ rs, EndpointRepresentable r.upper r.count ∧
      EndpointRepresentable r.lower r.count
```

The proof takes `parseRows_sound`'s last two conjuncts, `r.lower + r.count ≤
convU32Max` and `r.upper + r.count ≤ convU32Max`, at `convU32Max = 4294967295`
and `2 ^ 64 = 18446744073709551616`, so both endpoint sums are at most `2 ^ 64`.
`EndpointRepresentable start count` is `start + count ≤ 2 ^ 64`, and every
`lastUid` of such a row is at most `u64Max` by policy's `lastUid_le_u64Max`. The
bounds are the parser's own three calls; no claim is made about a caller that
supplies different bounds, and none about the backend's rows.

## 7. The kernel boundary

N5's kernel `haveSubUidsKernel owner ownerBytes h file` takes the observed owner
bytes beside the `String` key. The two theorems below connect that observation to
this composition by instantiating `ownerBytes := nameBytes v.owner`; the
obligation `docs/planning/newuidmap-extern.md` places on this layer is discharged
here without asserting an equality the kernel cannot see.

```lean
theorem verify_of_nameBytes_at_caller {v : Verifier} {b : Block} {o : Offset}
    {m : Mem} {lower count : Nat}
    (hpost : (haveSubUidsKernel v.owner (nameBytes v.owner) v.nss v.file).post
      [.ptr b o, .int (lower : Int), .int (count : Int)] m (.int 1) m) :
    Covers v.rows v.snap ⟨0, lower, count⟩
```

```lean
theorem authorized_of_nameBytes_at_caller {v : Verifier} {b : Block} {o : Offset}
    {m : Mem} {r : ParsedRow}
    (hpost : (haveSubUidsKernel v.owner (nameBytes v.owner) v.nss v.file).post
      [.ptr b o, .int (r.lower : Int), .int (r.count : Int)] m (.int 1) m)
    (hcount : 0 < r.count) :
    Authorized v.rows v.snap r.toMap
```

`hpost` is the positive post of the observation at a pointer to the caller's name
bytes, the outside id and the count, with value `1` and an unchanged heap.
N5's `haveSubUidsKernel_true` turns that post into
`haveSubUids v.nss v.file v.owner lower count = true`, and `v.sound` then gives
the interval. The row-level corollary adds the row's `0 < r.count` and applies
`Authorized.of_covers` at `r.toMap`, with `lower := r.lower` and
`count := r.count`.

**Why the equality is not a theorem.** `nameBytes s = s.toUTF8.toList`, and
`String.toUTF8` is `@[extern]` in Lean 4.35.0, so `nameBytes "alice"` does not
reduce under the kernel and `decide` cannot prove a byte fact about it. No proof
of `ownerBytes = nameBytes owner` exists in this setting, which is why N5 leaves
it a caller obligation. Instantiating the parameter at `nameBytes v.owner` makes
the obligation visible at the call site — the post a consumer supplies is the one
at those bytes — instead of hiding it behind an asserted equality.

The module witnesses that instantiation concretely. `nameAt_nameMem` is generic
in the byte list and never unfolds `nameBytes`:

```lean
theorem nameAt_nameMem (b : Block) (bs : List UInt8) :
    NameAt (nameMem b bs) b 0 bs
```

`nameMem b bs` is a heap whose block `b` holds `bs` followed by a NUL byte;
`twoRowKernelPost` is the positive post for the two-row fixture at
`nameMem 5 (nameBytes "alice")`:

```lean
theorem twoRowKernelPost :
    (haveSubUidsKernel "alice" (nameBytes "alice") none twoRowFile).post
      [.ptr 5 0, .int (100 : Int), .int (2 : Int)]
      (nameMem 5 (nameBytes "alice")) (.int 1) (nameMem 5 (nameBytes "alice"))
```

**What is not proved here.** The post itself is the extern call rule's output at
the call site — `haveSubUidsKernel_satisfies` and the effectful step of
`Sealean/Semantics/Extern.lean` — and it remains an obligation of any component
that models that call. The pilot composition of
`docs/planning/newuidmap-pilot.md` does not supply it: it starts from the
verifier's `sound` field, and its authority is the model's file scan. This page
proves only the implication from that post to `Covers` and `Authorized`.

## 8. Fixtures

The module's checked-witness section holds kernel-checked `example`s and the named
witness theorems; `tests/newuidmap/verify/Check.lean` holds ten `#guard` rows
(`guard rows: 10`), which the evaluator computes and which are not kernel
evidence. `alice` is uid `1000` with names `["alice"]`; `aliceRow start count` is
a row owned by that principal; every input field below is a literal `List Char`,
and no fixture uses `String.toUTF8`.

| fixture | values | checked proposition |
| --- | --- | --- |
| accepted two-row request | `row100 = ⟨['1','0','0','0'], ['1','0','0'], ['2']⟩`, `row102 = ⟨['1','0','0','1'], ['1','0','2'], ['2']⟩`; `coverRows = [aliceRow 100 2, aliceRow 102 2]`; `twoRowFile` answers exactly the two intervals | `verifyInputs twoRowVerifier [row100, row102] = some [parsedRow100, parsedRow102]`; `verifyRows … = some …`; per-row `Authorized` by `verifyInputs_authorized`; the endpoint corollary at both rows |
| accepted NSS branch | `alicePlugin` permits exactly `[100, 102)` and is tied to `coverRows` | `nssVerifier.nss = some alicePlugin` in the module; `verifyInputs nssVerifier [row100] = some [parsedRow100]` as `#guard` row G8 |
| self-map with empty delegations | `emptyVerifier` (`rows = []`, backend always `false`), `selfMapRange` from policy | `verifyInputs emptyVerifier [⟨['1','0','0','0'], ['1','0','0','0'], ['1']⟩] = some [⟨1000, 1000, 1⟩]`; `Authorized emptyVerifier.rows emptyVerifier.snap selfMapRange`; `¬ Covers emptyVerifier.rows emptyVerifier.snap selfMapRange` by `not_covers_nil` |
| zero-count rejection | `rangeAt 100 0` at `twoRowVerifier` | `verifyRange twoRowVerifier (rangeAt 100 0) = false`; unreachable from `parseRows`, whose `parseRow_sound` gives `1 ≤ count` |
| gapped backend is unbuildable | `gappedFile` claims `(300, 3)` with rows `[aliceRow 300 1, aliceRow 302 1]` | `¬ gappedFile.Sound alice`, evaluated at uid `301`; no `Verifier.ofFile` application can exist for it; `verifyRange twoRowVerifier (rangeAt 300 3) = false` as G3 |
| fail-stop | `row105 = ⟨['1','0','0','2'], ['1','0','5'], ['2']⟩`, parsed but not answered | `verifyRows twoRowVerifier [⟨1002, 105, 2⟩] = none` by `verifyRows_none_iff`; `verifyInputs twoRowVerifier [row100, row105] = none` (G6) and `[row105, row100] = none` (G7) |
| concrete parse instance | `row100`, `row102` | `parseRows [row100, row102] = some [parsedRow100, parsedRow102]` by `decide` (G9); `RowsAccept …` by `parseRows_spec` |
| traversal identity | one parsed row | `verifyRows twoRowVerifier [parsedRow100] = some [parsedRow100]` as G10 |
| kernel-boundary heap | `nameMem 5 (nameBytes "alice")` stores the bytes with a NUL terminator | `Covers twoRowVerifier.rows twoRowVerifier.snap ⟨0, 100, 2⟩` by `verify_of_nameBytes_at_caller`; `Authorized … parsedRow100.toMap` by `authorized_of_nameBytes_at_caller` |

The ten `#guard` rows are, in file order:

| row | evaluated proposition |
| --- | --- |
| G1 | `verifyInputs twoRowVerifier [row100, row102] = some [parsedRow100, parsedRow102]` |
| G2 | `verifyRows twoRowVerifier [parsedRow100, parsedRow102] = some [parsedRow100, parsedRow102]` |
| G3 | `verifyRange twoRowVerifier (rangeAt 300 3) = false` |
| G4 | `verifyRange twoRowVerifier (rangeAt 100 0) = false` |
| G5 | `verifyInputs emptyVerifier [⟨['1','0','0','0'], ['1','0','0','0'], ['1']⟩] = some [⟨1000, 1000, 1⟩]` |
| G6 | `verifyInputs twoRowVerifier [row100, row105] = none` |
| G7 | `verifyInputs twoRowVerifier [row105, row100] = none` |
| G8 | `verifyInputs nssVerifier [row100] = some [parsedRow100]` |
| G9 | `parseRows [row100, row102] = some [parsedRow100, parsedRow102]` |
| G10 | `verifyRows twoRowVerifier [parsedRow100] = some [parsedRow100]` |

The witness theorems `twoRowFile_sound`, `emptyFile_sound`,
`gappedFile_not_sound`, `alicePlugin_sound`, `alicePlugin_tie`, `nameAt_nameMem`
and `twoRowKernelPost` are part of the census below. `alicePlugin_tie` is a
fixture instance of the NSS tie, not a general realization: it exhibits one
plugin whose permission policy is backed by `coverRows` under `alice`.

## 9. Axiom census and reproduction

The census is `tests/newuidmap/verify/Check.lean`, elaborated by
`tests/newuidmap/verify/run.sh`. It carries one `#print axioms` row for each of
the twenty declarations below; the plain data definitions are not printed, and
the two constructors are, because their values carry the soundness proofs. Every
reported axiom is one of `propext`, `Classical.choice` and `Quot.sound`, and no
report names `sorryAx`.

| declaration | axiom report |
| --- | --- |
| `verifyRange_true_iff` | `propext` |
| `verifyRange_eq_false_iff` | `propext` |
| `verifyRange_sound` | `propext`, `Quot.sound` |
| `verifyRows_some_iff` | `propext` |
| `verifyRows_none_iff` | `propext` |
| `verifyInputs_some_iff` | `propext` |
| `verifyInputs_none_iff` | `propext`, `Quot.sound` |
| `verifyInputs_authorized` | `propext`, `Quot.sound` |
| `verifyInputs_endpointRepresentable` | `propext`, `Quot.sound` |
| `verify_of_nameBytes_at_caller` | `propext`, `Quot.sound` |
| `authorized_of_nameBytes_at_caller` | `propext`, `Quot.sound` |
| `twoRowFile_sound` | `propext` |
| `emptyFile_sound` | none |
| `gappedFile_not_sound` | `propext` |
| `alicePlugin_sound` | `propext` |
| `alicePlugin_tie` | `propext` |
| `nameAt_nameMem` | `propext`, `Quot.sound` |
| `twoRowKernelPost` | `propext`, `Quot.sound` |
| `Verifier.ofFile` | `propext` |
| `Verifier.ofNss` | `propext` |

Counted by class: eleven declarations depend on `propext` alone, eight on
`propext` and `Quot.sound`, and `emptyFile_sound` on no axiom at all; none
reports `Classical.choice`.

The kernel receipt for the module fixes the toolchain and the artifacts:
toolchain `leanprover/lean4:v4.35.0`, target `Sealean`, module source sha256
`ace0d05dd7a7423e961598ab51e7ace3e0e941851ff8b4d892fa5cb9965a1476`, OLean sha256
`55f85caa094a4b1b8aff00775ed1562e5d33ec55af8e0c3ee4c85bd14f2f2207`, 669 import
records, 670 bound OLean parts, and 20 assumption rows. The receipt file's sha256
is `d2ee7fd1334974075dbb7d9c7f4feec5e60756188877367486688ee3ae0855a1`, and the
receipt's `assumptions.txt` and `axioms.txt` share sha256
`71ad8d654a6aa71e6c8c35a80262781c449c4344b2e495f69ffbfdd530b6e43b`; the census
records no excess axiom on any declaration. The module and the whole project
build green, `bash tests/checks/axioms.sh` is green, and `run.sh` exits 0 with
twenty exactly-once reports and the ten-guard self-check.

The commands, from the repository root with the pinned Lean 4.35.0 of
`lean-toolchain`:

```bash
lake build Sealean.Newuidmap.Verify
lake env lean tests/newuidmap/verify/Check.lean
bash tests/newuidmap/verify/run.sh
LAKE="$HOME/.elan/bin/lake" bash tests/newuidmap/verify/run.sh
```

`run.sh` locates the repository root itself, builds the module, elaborates the
census file, prints the reports, requires exactly one report per listed
declaration, rejects any reported axiom outside the allowed three, fails on
`sorryAx`, and requires `Check.lean` to carry exactly ten `#guard` rows. It
honours `LAKE` when set and otherwise prefers an `elan` install's `lake`. The
census is an explicit step, not part of `lake build`, because the `Sealean`
globs cover the library modules only.

## 10. Module shape

One file, `Sealean/Newuidmap/Verify.lean`, importing exactly
`Sealean.Newuidmap.Conversion` and `Sealean.Newuidmap.Extern`:

- `Conversion` imports `Init.Omega` and `Init.Data.List.Lemmas`;
- `Extern` imports `Sealean.Newuidmap.Policy`, `Sealean.Semantics.Extern` and
  `Sealean.Contracts.Footprint`.

There is no Mathlib dependency, no `Sealean/C/*` import, and no
`lakefile.toml` change: the `Sealean` library globs `["Sealean", "Sealean.*"]`
cover the new module. The module adds no axiom, and contains no `sorry`,
`partial`, `unsafe` or `native_decide`. Every function it defines is total and
computable; the only `Prop`-valued components are the `sound` field of
`Verifier` and the statements of the theorems. All declarations are in namespace
`Sealean.Newuidmap`.
