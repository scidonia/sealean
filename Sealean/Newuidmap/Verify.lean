/-
Verifier composition for `newuidmap`: the parser's accepted rows and the
authorization check compose, so an accepted request commits only rows that are
`Authorized` for the bound caller and snapshot.
-/

import Sealean.Newuidmap.Conversion
import Sealean.Newuidmap.Extern

namespace Sealean.Newuidmap

/-! ## The bound caller and the subid backends -/

/-- One verifier context: the bound caller's resolved identity and name, the subid
backends, and the delegation rows a positive `have_sub_uids` answer is justified
against. `sound` is the interface the check consumes: a positive backend answer
covers the whole requested interval with snapshot-owned rows. -/
structure Verifier where
  snap : IdentitySnapshot
  nss : Option NssHandle
  file : FileBackend
  owner : String
  rows : List Delegation
  sound : ∀ (start count : Nat),
    haveSubUids nss file owner start count = true →
      Covers rows snap ⟨0, start, count⟩

/-- The file-backend construction of a verifier context. -/
def Verifier.ofFile (snap : IdentitySnapshot) (owner : String) (file : FileBackend)
    (hf : file.Sound snap) (howner : owner ∈ snap.names) : Verifier where
  snap := snap
  nss := none
  file := file
  owner := owner
  rows := file.rows
  sound := fun start count hpos =>
    haveSubUids_file_covers hf howner (by simpa [haveSubUids] using hpos)

/-- The NSS construction of a verifier context: the plugin-soundness interface and
the tie from plugin permission to snapshot-owned rows. -/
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

/-- The policy view of a parsed row: `upper` is the inside id, `lower` the outside
id, and `count` is shared. -/
def ParsedRow.toMap (r : ParsedRow) : MapRange :=
  { inside := r.upper, outside := r.lower, count := r.count }

/-! ## The check -/

/-- `verify_range`'s branch order: an empty request is refused, a positive
`have_sub_uids` answer authorizes, and the singleton self-map authorizes. -/
def verifyRange (v : Verifier) (m : MapRange) : Bool :=
  decide (m.count ≠ 0) &&
    (haveSubUids v.nss v.file v.owner m.outside m.count ||
      (decide (m.count = 1) && decide (m.outside = v.snap.uid)))

theorem verifyRange_true_iff (v : Verifier) (m : MapRange) :
    verifyRange v m = true ↔
      m.count ≠ 0 ∧
        (haveSubUids v.nss v.file v.owner m.outside m.count = true ∨
          (m.count = 1 ∧ m.outside = v.snap.uid)) := by
  simp [verifyRange, Bool.and_eq_true, Bool.or_eq_true]

theorem verifyRange_eq_false_iff (v : Verifier) (m : MapRange) :
    verifyRange v m = false ↔
      m.count = 0 ∨
        (haveSubUids v.nss v.file v.owner m.outside m.count = false ∧
          ¬ (m.count = 1 ∧ m.outside = v.snap.uid)) := by
  have hnot : verifyRange v m = false ↔ ¬ verifyRange v m = true := by
    cases h : verifyRange v m <;> simp
  rw [hnot, verifyRange_true_iff]
  constructor
  · intro h
    by_cases hz : m.count = 0
    · exact Or.inl hz
    · refine Or.inr ⟨?_, ?_⟩
      · cases hb : haveSubUids v.nss v.file v.owner m.outside m.count with
        | false => rfl
        | true => exact absurd ⟨hz, Or.inl hb⟩ h
      · intro hself
        exact h ⟨hz, Or.inr hself⟩
  · rintro (hz | ⟨hf, hself⟩)
    · intro hcon
      exact hcon.1 hz
    · intro hcon
      rcases hcon.2 with hb | hs
      · rw [hf] at hb
        cases hb
      · exact hself hs

theorem verifyRange_sound {v : Verifier} {m : MapRange}
    (h : verifyRange v m = true) : Authorized v.rows v.snap m := by
  obtain ⟨hne, hbranch⟩ := (verifyRange_true_iff v m).mp h
  have hpos : 0 < m.count := by omega
  rcases hbranch with hsub | ⟨hcount, houtside⟩
  · exact Authorized.of_covers hpos (by
      simpa [Covers, MapRange.Mem] using v.sound m.outside m.count hsub)
  · exact Authorized.selfMap hcount houtside

/-! ## The fail-stop traversal -/

/-- `verify_ranges` as a fail-stop traversal: a rejected row yields no list, so a
prefix is never committed. -/
def verifyRows (v : Verifier) : List ParsedRow → Option (List ParsedRow)
  | [] => some []
  | r :: rs =>
      if verifyRange v r.toMap then
        match verifyRows v rs with
        | some rs' => some (r :: rs')
        | none => none
      else none

theorem verifyRows_some_iff {v : Verifier} {rs out : List ParsedRow} :
    verifyRows v rs = some out ↔
      out = rs ∧ ∀ r ∈ rs, verifyRange v r.toMap = true := by
  induction rs generalizing out with
  | nil =>
      constructor
      · intro h
        have h' : ([] : List ParsedRow) = out := Option.some.inj h
        exact ⟨h'.symm, by intro r hr; cases hr⟩
      · rintro ⟨rfl, -⟩
        rfl
  | cons r rs ih =>
      have hstep : verifyRows v (r :: rs) =
          (if verifyRange v r.toMap then
            (match verifyRows v rs with
             | some rs' => some (r :: rs')
             | none => none) else none) := rfl
      constructor
      · intro h
        rw [hstep] at h
        by_cases hc : verifyRange v r.toMap = true
        · rw [ite_eq_left hc] at h
          cases hrs : verifyRows v rs with
          | none =>
              simp only [hrs] at h
              cases h
          | some rs' =>
              simp only [hrs, Option.some.injEq] at h
              obtain ⟨hrs', hall⟩ := (ih (out := rs')).mp hrs
              subst hrs'
              subst h
              exact ⟨rfl, by
                intro x hx
                rcases List.mem_cons.mp hx with rfl | hx
                · exact hc
                · exact hall x hx⟩
        · rw [ite_eq_right hc] at h
          cases h
      · rintro ⟨rfl, hall⟩
        have hc : verifyRange v r.toMap = true :=
          hall r (List.mem_cons.mpr (Or.inl rfl))
        have hrest : verifyRows v rs = some rs :=
          (ih (out := rs)).mpr ⟨rfl, fun x hx => hall x (List.mem_cons.mpr (Or.inr hx))⟩
        rw [hstep, ite_eq_left hc, hrest]

theorem verifyRows_none_iff {v : Verifier} {rs : List ParsedRow} :
    verifyRows v rs = none ↔ ∃ r ∈ rs, verifyRange v r.toMap = false := by
  induction rs with
  | nil =>
      constructor
      · intro h
        have h' : (some ([] : List ParsedRow)) = none := h
        cases h'
      · rintro ⟨r, hr, -⟩
        cases hr
  | cons r rs ih =>
      have hstep : verifyRows v (r :: rs) =
          (if verifyRange v r.toMap then
            (match verifyRows v rs with
             | some rs' => some (r :: rs')
             | none => none) else none) := rfl
      constructor
      · intro h
        rw [hstep] at h
        by_cases hc : verifyRange v r.toMap = true
        · rw [ite_eq_left hc] at h
          cases hrs : verifyRows v rs with
          | none =>
              obtain ⟨x, hx, hf⟩ := ih.mp hrs
              exact ⟨x, List.mem_cons.mpr (Or.inr hx), hf⟩
          | some rs' =>
              simp only [hrs] at h
              cases h
        · refine ⟨r, List.mem_cons.mpr (Or.inl rfl), ?_⟩
          cases hb : verifyRange v r.toMap with
          | false => rfl
          | true => exact absurd hb hc
      · rintro ⟨x, hx, hf⟩
        rw [hstep]
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [ite_eq_right (by rw [hf]; simp)]
        · by_cases hc : verifyRange v r.toMap = true
          · rw [ite_eq_left hc, ih.mpr ⟨x, hx, hf⟩]
          · rw [ite_eq_right hc]

/-! ## The request composition -/

/-- Parse the request, then verify every parsed row. -/
def verifyInputs (v : Verifier) (is : List RowInputs) : Option (List ParsedRow) :=
  match parseRows is with
  | none => none
  | some rs => verifyRows v rs

theorem verifyInputs_some_iff {v : Verifier} {is : List RowInputs}
    {out : List ParsedRow} :
    verifyInputs v is = some out ↔
      parseRows is = some out ∧ ∀ r ∈ out, verifyRange v r.toMap = true := by
  cases h : parseRows is with
  | none =>
      have hdef : verifyInputs v is = none := by rw [verifyInputs, h]
      rw [hdef]
      simp
  | some rs =>
      have hdef : verifyInputs v is = verifyRows v rs := by rw [verifyInputs, h]
      rw [hdef, verifyRows_some_iff]
      simp only [Option.some.injEq]
      constructor
      · rintro ⟨h1, hall⟩
        subst h1
        exact ⟨rfl, hall⟩
      · rintro ⟨h1, hall⟩
        subst h1
        exact ⟨rfl, hall⟩

theorem verifyInputs_none_iff {v : Verifier} {is : List RowInputs} :
    verifyInputs v is = none ↔
      parseRows is = none ∨
        ∃ rs, parseRows is = some rs ∧ ∃ r ∈ rs, verifyRange v r.toMap = false := by
  cases h : parseRows is with
  | none =>
      have hdef : verifyInputs v is = none := by rw [verifyInputs, h]
      rw [hdef]
      simp
  | some rs =>
      have hdef : verifyInputs v is = verifyRows v rs := by rw [verifyInputs, h]
      rw [hdef, verifyRows_none_iff]
      constructor
      · rintro ⟨x, hx, hf⟩
        exact Or.inr ⟨rs, rfl, x, hx, hf⟩
      · rintro (hn | ⟨rs', hsome, x, hx, hf⟩)
        · cases hn
        · simp only [Option.some.injEq] at hsome
          subst hsome
          exact ⟨x, hx, hf⟩

/-- The verifier implication: if the request is accepted, the committed list is the
parsed list, it satisfies the parser's accepted triples, and every committed row is
`Authorized` for the bundle's caller and snapshot. -/
theorem verifyInputs_authorized {v : Verifier} {is : List RowInputs}
    {rs : List ParsedRow} (h : verifyInputs v is = some rs) :
    parseRows is = some rs ∧ RowsAccept is rs ∧
      ∀ r ∈ rs, Authorized v.rows v.snap r.toMap := by
  obtain ⟨hparse, hall⟩ := verifyInputs_some_iff.mp h
  exact ⟨hparse, parseRows_spec hparse, fun r hr => verifyRange_sound (hall r hr)⟩

/-- The parser's bounds at the policy's admission predicate: every committed row's
endpoints are representable, so the C-facing layer may form their endpoint sums
without 64-bit wrap. -/
theorem verifyInputs_endpointRepresentable {v : Verifier} {is : List RowInputs}
    {rs : List ParsedRow} (h : verifyInputs v is = some rs) :
    ∀ r ∈ rs, EndpointRepresentable r.upper r.count ∧
      EndpointRepresentable r.lower r.count := by
  obtain ⟨hparse, -⟩ := verifyInputs_some_iff.mp h
  intro r hr
  obtain ⟨-, -, -, hlc, huc⟩ := parseRows_sound hparse r hr
  have h32 : convU32Max = 4294967295 := by decide
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [h32] at hlc huc
  constructor
  · unfold EndpointRepresentable
    rw [h64]
    omega
  · unfold EndpointRepresentable
    rw [h64]
    omega

/-! ## The kernel boundary -/

/-- The kernel-boundary form of N5's assignment: the `have_sub_uids` post at
`ownerBytes := nameBytes v.owner` and the row's endpoints gives coverage. -/
theorem verify_of_nameBytes_at_caller {v : Verifier} {b : Block} {o : Offset}
    {m : Mem} {lower count : Nat}
    (hpost : (haveSubUidsKernel v.owner (nameBytes v.owner) v.nss v.file).post
      [.ptr b o, .int (lower : Int), .int (count : Int)] m (.int 1) m) :
    Covers v.rows v.snap ⟨0, lower, count⟩ := by
  exact v.sound lower count (haveSubUidsKernel_true hpost)

/-- The row-level kernel-boundary corollary: the same post yields `Authorized`
for the parsed row. -/
theorem authorized_of_nameBytes_at_caller {v : Verifier} {b : Block} {o : Offset}
    {m : Mem} {r : ParsedRow}
    (hpost : (haveSubUidsKernel v.owner (nameBytes v.owner) v.nss v.file).post
      [.ptr b o, .int (r.lower : Int), .int (r.count : Int)] m (.int 1) m)
    (hcount : 0 < r.count) :
    Authorized v.rows v.snap r.toMap := by
  refine Authorized.of_covers ?_ ?_
  · simpa [ParsedRow.toMap] using hcount
  · simpa [ParsedRow.toMap, Covers, MapRange.Mem] using
      verify_of_nameBytes_at_caller (v := v) (b := b) (o := o) (m := m)
        (lower := r.lower) (count := r.count) hpost

/-! ## Checked witnesses -/

def rangeAt (start count : Nat) : MapRange :=
  { inside := 0, outside := start, count := count }

def coverRows : List Delegation := [aliceRow 100 2, aliceRow 102 2]

def twoRowFile : FileBackend where
  hasRange := fun _ start count =>
    decide ((start = 100 ∧ count = 2) ∨ (start = 102 ∧ count = 2))
  rows := coverRows

theorem twoRowFile_sound : twoRowFile.Sound alice := by
  intro owner start count howner hpos u hu
  have h := of_decide_eq_true hpos
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨aliceRow 100 2, ?_, by decide, hu⟩
    show aliceRow 100 2 ∈ coverRows
    simp [coverRows]
  · refine ⟨aliceRow 102 2, ?_, by decide, hu⟩
    show aliceRow 102 2 ∈ coverRows
    simp [coverRows]

def twoRowVerifier : Verifier :=
  Verifier.ofFile alice "alice" twoRowFile twoRowFile_sound (by decide)

def emptyFile : FileBackend where
  hasRange := fun _ _ _ => false
  rows := []

theorem emptyFile_sound : emptyFile.Sound alice := by
  intro owner start count _ hpos u hu
  have h : emptyFile.hasRange owner start count = false := rfl
  rw [h] at hpos
  cases hpos

def emptyVerifier : Verifier :=
  Verifier.ofFile alice "alice" emptyFile emptyFile_sound (by decide)

def gappedFile : FileBackend where
  hasRange := fun _ start count => decide (start = 300 ∧ count = 3)
  rows := [aliceRow 300 1, aliceRow 302 1]

theorem gappedFile_not_sound : ¬ gappedFile.Sound alice := by
  intro h
  have hcov := h "alice" 300 3 (by decide) (by decide) 301 (by decide)
  obtain ⟨d, hd, -, hin⟩ := hcov
  have hrows : gappedFile.rows = [aliceRow 300 1, aliceRow 302 1] := rfl
  rw [hrows] at hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with hd | hd
  · subst hd
    exact absurd hin (by decide)
  · subst hd
    exact absurd hin (by decide)

def alicePlugin : NssHandle where
  hasRange := fun _ start count _ =>
    if start = 100 ∧ count = 2 then (.success, true) else (.success, false)
  permits := fun _ u => InRange 100 2 u

theorem alicePlugin_sound : alicePlugin.Sound := by
  intro owner start count hres u hu
  by_cases h : start = 100 ∧ count = 2
  · obtain ⟨rfl, rfl⟩ := h
    exact hu
  · simp [alicePlugin, h] at hres

theorem alicePlugin_tie : ∀ u, alicePlugin.permits "alice" u →
    ∃ d ∈ coverRows, OwnerResolves alice d ∧ InRange d.start d.count u := by
  intro u hu
  exact ⟨aliceRow 100 2, by simp [coverRows], by decide, hu⟩

def nssVerifier : Verifier :=
  Verifier.ofNss alice "alice" alicePlugin emptyFile coverRows
    alicePlugin_sound alicePlugin_tie

def row100 : RowInputs := ⟨['1','0','0','0'], ['1','0','0'], ['2']⟩
def row102 : RowInputs := ⟨['1','0','0','1'], ['1','0','2'], ['2']⟩
def row105 : RowInputs := ⟨['1','0','0','2'], ['1','0','5'], ['2']⟩

def parsedRow100 : ParsedRow := ⟨1000, 100, 2⟩
def parsedRow102 : ParsedRow := ⟨1001, 102, 2⟩

/-- One block holding the bytes `bs` and a NUL terminator. -/
def nameBlk (bs : List UInt8) : Alloc where
  size := bs.length + 1
  data := fun i => if i < bs.length then .byte (bs.getD i 0) else .byte 0
  writable := fun _ => true

/-- A heap with `bs` stored at block `b`, offset `0`. -/
def nameMem (b : Block) (bs : List UInt8) : Mem where
  blocks := fun b' => if b' = b then some (nameBlk bs) else none
  next := b + 1

theorem nameAt_nameMem (b : Block) (bs : List UInt8) :
    NameAt (nameMem b bs) b 0 bs := by
  constructor
  · intro i hi
    rw [Nat.zero_add]
    have hsz : i < bs.length + 1 := by omega
    simp [nameMem, nameBlk, Mem.cell?, hsz, hi]
  · rw [Nat.zero_add]
    have hsz : bs.length < bs.length + 1 := by omega
    have hne : ¬ bs.length < bs.length := by omega
    simp [nameMem, nameBlk, Mem.cell?, hsz, hne]

/-- The two-row caller's positive `have_sub_uids` post at `nameBytes "alice"`. -/
theorem twoRowKernelPost :
    (haveSubUidsKernel "alice" (nameBytes "alice") none twoRowFile).post
      [.ptr 5 0, .int (100 : Int), .int (2 : Int)]
      (nameMem 5 (nameBytes "alice")) (.int 1) (nameMem 5 (nameBytes "alice")) := by
  refine ⟨5, 0, 100, 2, rfl, nameAt_nameMem 5 (nameBytes "alice"), ?_, rfl⟩
  decide

example : (⟨1000, 100, 2⟩ : ParsedRow).toMap = (⟨1000, 100, 2⟩ : MapRange) := rfl

example : twoRowVerifier.rows = coverRows ∧ twoRowVerifier.snap = alice := ⟨rfl, rfl⟩
example : twoRowVerifier.file = twoRowFile := rfl
example : nssVerifier.nss = some alicePlugin := rfl
example : verifyRange twoRowVerifier (rangeAt 100 2) = true := by decide
example : verifyRange twoRowVerifier (rangeAt 100 2) = true :=
  (verifyRange_true_iff twoRowVerifier (rangeAt 100 2)).mpr
    ⟨by decide, Or.inl (by decide)⟩
example : verifyRange emptyVerifier (rangeAt 100 2) = false :=
  (verifyRange_eq_false_iff emptyVerifier (rangeAt 100 2)).mpr
    (Or.inr ⟨by decide, by decide⟩)
example : Authorized twoRowVerifier.rows twoRowVerifier.snap (rangeAt 100 2) :=
  verifyRange_sound (by decide)
example : verifyRows twoRowVerifier [parsedRow100, parsedRow102] =
    some [parsedRow100, parsedRow102] := by decide
example : verifyRows twoRowVerifier [parsedRow100, parsedRow102] =
    some [parsedRow100, parsedRow102] :=
  verifyRows_some_iff.mpr ⟨rfl, by
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> decide⟩
example : verifyRows twoRowVerifier [⟨1002, 105, 2⟩] = none :=
  verifyRows_none_iff.mpr ⟨⟨1002, 105, 2⟩, by simp, by decide⟩
example : verifyInputs twoRowVerifier [row100, row102] =
    some [parsedRow100, parsedRow102] := by decide
example : verifyInputs twoRowVerifier [row100, row102] =
    some [parsedRow100, parsedRow102] :=
  verifyInputs_some_iff.mpr ⟨by decide, by
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> decide⟩
example : verifyInputs twoRowVerifier [row100, row105] = none :=
  verifyInputs_none_iff.mpr
    (Or.inr ⟨[parsedRow100, ⟨1002, 105, 2⟩], by decide,
      ⟨⟨1002, 105, 2⟩, by simp, by decide⟩⟩)
example : ∀ r ∈ ([parsedRow100, parsedRow102] : List ParsedRow),
    Authorized twoRowVerifier.rows twoRowVerifier.snap r.toMap :=
  (verifyInputs_authorized (v := twoRowVerifier) (is := [row100, row102])
    (rs := [parsedRow100, parsedRow102]) (by decide)).2.2
example : ∀ r ∈ ([parsedRow100, parsedRow102] : List ParsedRow),
    EndpointRepresentable r.upper r.count ∧
      EndpointRepresentable r.lower r.count :=
  verifyInputs_endpointRepresentable (v := twoRowVerifier) (is := [row100, row102])
    (rs := [parsedRow100, parsedRow102]) (by decide)

example : verifyInputs emptyVerifier [⟨['1','0','0','0'], ['1','0','0','0'], ['1']⟩] =
    some [⟨1000, 1000, 1⟩] := by decide
example : Authorized emptyVerifier.rows emptyVerifier.snap selfMapRange :=
  verifyRange_sound (by decide)
example : ¬ Covers emptyVerifier.rows emptyVerifier.snap selfMapRange :=
  not_covers_nil (m := selfMapRange) (snap := alice) (by decide)
example : verifyRange twoRowVerifier (rangeAt 100 0) = false := by decide

example : parseRows [row100, row102] = some [parsedRow100, parsedRow102] := by decide
example : RowsAccept [row100, row102] [parsedRow100, parsedRow102] :=
  parseRows_spec (by decide)

example : Covers twoRowVerifier.rows twoRowVerifier.snap ⟨0, 100, 2⟩ :=
  verify_of_nameBytes_at_caller (v := twoRowVerifier) (b := 5) (o := 0)
    (m := nameMem 5 (nameBytes "alice")) (lower := 100) (count := 2)
    twoRowKernelPost

example : Authorized twoRowVerifier.rows twoRowVerifier.snap parsedRow100.toMap :=
  authorized_of_nameBytes_at_caller (v := twoRowVerifier) (b := 5) (o := 0)
    (m := nameMem 5 (nameBytes "alice")) (r := parsedRow100)
    twoRowKernelPost (by decide)

end Sealean.Newuidmap
