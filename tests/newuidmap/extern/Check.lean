/-
The executable and axiom checks for `newuidmap`'s extern contracts.

Every theorem the extern page and the mapping wrapper rest on is reported here.
`run.sh` elaborates this file, runs the `#guard` facts, and requires each report
to name only the repository's allowed axioms, with no `sorryAx`.
-/
import Sealean.Newuidmap.Extern

namespace Sealean.Newuidmap

open Sealean.Contracts

/-! ## Axiom census -/

#print axioms Sealean.extern_step_effect
#print axioms Sealean.Newuidmap.nameAt_of_nameAtB
#print axioms Sealean.Newuidmap.passwdAt_of_passwdAtB
#print axioms Sealean.Newuidmap.statAt_of_statAtB
#print axioms Sealean.Newuidmap.decode_encode_u32
#print axioms Sealean.Newuidmap.NssHandle.Sound
#print axioms Sealean.Newuidmap.FileBackend.Sound
#print axioms Sealean.Newuidmap.FileBackend.Zero
#print axioms Sealean.Newuidmap.NssHandle.hasRangeUid_eq_true
#print axioms Sealean.Newuidmap.haveSubUids_nss_true
#print axioms Sealean.Newuidmap.haveSubUids_nss_status_false
#print axioms Sealean.Newuidmap.haveSubUids_nss_not_found_false
#print axioms Sealean.Newuidmap.haveSubUids_file
#print axioms Sealean.Newuidmap.haveSubUids_zero
#print axioms Sealean.Newuidmap.haveSubUids_positive
#print axioms Sealean.Newuidmap.haveSubUids_file_permits
#print axioms Sealean.Newuidmap.haveSubUids_file_covers
#print axioms Sealean.Newuidmap.haveSubUids_nss_permits
#print axioms Sealean.Newuidmap.haveSubUids_nss_covers
#print axioms Sealean.Newuidmap.covers_interval_iff
#print axioms Sealean.Newuidmap.covers_subinterval
#print axioms Sealean.Newuidmap.covers_point
#print axioms Sealean.Newuidmap.authorized_of_positive
#print axioms Sealean.Newuidmap.InRange.zero_false
#print axioms Sealean.Newuidmap.getuidKernel_satisfies
#print axioms Sealean.Newuidmap.getgidKernel_satisfies
#print axioms Sealean.Newuidmap.getMyPwentKernel_satisfies
#print axioms Sealean.Newuidmap.fstatKernel_satisfies
#print axioms Sealean.Newuidmap.openPidfdKernel_satisfies
#print axioms Sealean.Newuidmap.samedevOpenatKernel_satisfies
#print axioms Sealean.Newuidmap.writeFullKernel_satisfies
#print axioms Sealean.Newuidmap.writeFullKernel_rejects
#print axioms Sealean.Newuidmap.closeKernel_satisfies
#print axioms Sealean.Newuidmap.logStreamKernel_satisfies
#print axioms Sealean.Newuidmap.logSetPrognameKernel_satisfies
#print axioms Sealean.Newuidmap.logSetLogfdKernel_satisfies
#print axioms Sealean.Newuidmap.syslogKernel_satisfies
#print axioms Sealean.Newuidmap.getdefBoolKernel_satisfies
#print axioms Sealean.Newuidmap.getdefULongKernel_satisfies
#print axioms Sealean.Newuidmap.wantSubuidFile_eq_true
#print axioms Sealean.Newuidmap.wantSubuidFile_nss_false
#print axioms Sealean.Newuidmap.wantSubuidFile_zero_false
#print axioms Sealean.Newuidmap.haveSubUidsKernel_satisfies
#print axioms Sealean.Newuidmap.haveSubUidsKernel_true
#print axioms Sealean.Newuidmap.haveSubUidsKernel_positive
#print axioms Sealean.Newuidmap.guardOk_iff
#print axioms Sealean.Newuidmap.guard_rejects_uid
#print axioms Sealean.Newuidmap.guard_rejects_gid
#print axioms Sealean.Newuidmap.guard_rejects_target_uid
#print axioms Sealean.Newuidmap.guard_rejects_target_gid
#print axioms Sealean.Newuidmap.guard_accepts_aux_gid
#print axioms Sealean.Newuidmap.effectful_calls_step
#print axioms Sealean.Newuidmap.subUidOpenKernel_satisfies

/-! ## Fixtures -/

/-- Load outcomes compare structurally, so the record relations and their
computable forms decide equality of `load` results. -/
private instance : DecidableEq (Except Fault Val) :=
  fun a b =>
    match a, b with
    | .ok x, .ok y =>
        if h : x = y then isTrue (by rw [h])
        else isFalse (by intro hh; cases hh; exact h rfl)
    | .error e, .error e' =>
        if h : e = e' then isTrue (by rw [h])
        else isFalse (by intro hh; cases hh; exact h rfl)
    | .ok _, .error _ => isFalse (by intro hh; cases hh)
    | .error _, .ok _ => isFalse (by intro hh; cases hh)

/-- The observed owner bytes: `alice`. -/
def aliceName : List UInt8 := [97, 108, 105, 99, 101]

/-- The stored name: the owner bytes and the terminator. -/
def aliceStored : List UInt8 := aliceName ++ [0]

def fixturePasswd : PasswdEntry := ⟨aliceName, 1000, 1000⟩

def fixtureStat : TargetStat := ⟨1000, 1000⟩

def fixtureCreds : Credentials := ⟨1000, 1000⟩

def fixtureSnap : IdentitySnapshot := ⟨1000, ["alice"]⟩

/-- The plugin fixture: `alice` over `100/2` is the only positive answer. `bad`
answers found under an error status and `bob` answers not-found, so the status
and found conjuncts each carry weight. -/
def fixtureNss : NssHandle where
  hasRange := fun owner start count _ =>
    if owner = "alice" ∧ start = 100 ∧ count = 2 then (.success, true)
    else if owner = "bob" then (.success, false)
    else if owner = "bad" then (.error, true)
    else (.unknownUser, false)
  permits := fun owner u => owner = "alice" ∧ InRange 100 2 u

/-- The delegation rows covering `100/2`, one row per uid. -/
def fixtureRows : List Delegation :=
  [⟨⟨1000, "alice"⟩, 100, 1⟩, ⟨⟨1000, "alice"⟩, 101, 1⟩]

/-- The file-backend fixture: it answers `true` for `alice` over exactly `100/2`,
and its two rows each cover one uid of that interval. -/
def fixtureFile : FileBackend where
  hasRange := fun owner start count =>
    decide (owner = "alice" ∧ start = 100 ∧ count = 2)
  rows := fixtureRows

/-- An allocation whose bytes are the given list; every other cell is
undefined and the whole extent is writable. -/
def byteAlloc (size : Nat) (bytes : List UInt8) : Alloc where
  size := size
  data := fun j => if j < bytes.length then .byte (bytes.getD j 0) else .undef
  writable := fun _ => true

/-- The passwd record: name pointer at 0, uid 1000 at 16, gid 1000 at 20. -/
def recordBlk : Alloc :=
  (((Alloc.fresh 24).writeRange 0 (Chunk.encode .ptr (.ptr 2 0))).writeRange
    16 (Chunk.encode .u32 (.int 1000))).writeRange 20 (Chunk.encode .u32 (.int 1000))

/-- The name block. -/
def nameBlk : Alloc := byteAlloc 6 aliceStored

/-- The 144-byte target stat record: uid 1000 at 28, gid 1000 at 32. -/
def statBlk : Alloc :=
  ((Alloc.fresh 144).writeRange 28 (Chunk.encode .u32 (.int 1000))).writeRange
    32 (Chunk.encode .u32 (.int 1000))

/-- The combined call block: 144 bytes with the owner name at 0 and the stat ids
at 28/32, so one block meets both calls' preconditions. -/
def callBlk : Alloc :=
  (((Alloc.fresh 144).writeRange 0 (aliceStored.map MemVal.byte)).writeRange
    28 (Chunk.encode .u32 (.int 1000))).writeRange 32 (Chunk.encode .u32 (.int 1000))

/-- The passwd heap: record block 1, name block 2. -/
def fixtureMem : Mem where
  blocks := fun b =>
    if b = 1 then some recordBlk else if b = 2 then some nameBlk else none
  next := 3

/-- The stat heap: the 144-byte record at block 3. -/
def fixtureStatMem : Mem where
  blocks := fun b => if b = 3 then some statBlk else none
  next := 4

/-- The combined call heap: the 144-byte block 3 holding both observations. -/
def fixtureCallMem : Mem where
  blocks := fun b => if b = 3 then some callBlk else none
  next := 4

/-- The mapping request, `1000 1000 1`, as the bytes a `write_full` call names. -/
def requestBytes : List UInt8 := "1000 1000 1".toUTF8.toList

/-- A 12-byte buffer holding the request. -/
def requestBlk : Alloc := byteAlloc 12 requestBytes

/-- The request heap: the buffer at block 4. -/
def fixtureRequestMem : Mem where
  blocks := fun b => if b = 4 then some requestBlk else none
  next := 5

/-! ## Interface fixtures -/

theorem fixtureNss_sound : fixtureNss.Sound := by
  intro owner start count hres u hu
  simp only [fixtureNss] at hres
  split at hres
  · rename_i hA
    obtain ⟨rfl, rfl, rfl⟩ := hA
    exact ⟨rfl, hu⟩
  · split at hres
    · simp at hres
    · split at hres
      · simp at hres
      · simp at hres

theorem fixtureFile_sound : fixtureFile.Sound fixtureSnap := by
  intro owner start count howner hres u hu
  have hA : owner = "alice" ∧ start = 100 ∧ count = 2 := by
    simpa [fixtureFile] using hres
  obtain ⟨ho, hs, hc⟩ := hA
  subst ho
  subst hs
  subst hc
  have hu' : u = 100 ∨ u = 101 := by
    have h1 : 100 ≤ u := hu.1
    have h2 : u - 100 < 2 := hu.2
    omega
  rcases hu' with rfl | rfl
  · exact ⟨⟨⟨1000, "alice"⟩, 100, 1⟩, by decide, by decide, by decide⟩
  · exact ⟨⟨⟨1000, "alice"⟩, 101, 1⟩, by decide, by decide, by decide⟩

theorem fixtureFile_zero : fixtureFile.Zero := by
  intro owner start
  simp [fixtureFile]

/-! ## Record layouts -/

/-- The name bytes at block 2 are the stored owner name. -/
example : NameAtB fixtureMem 2 0 aliceName = true := by decide

example : NameAt fixtureMem 2 0 aliceName := nameAt_of_nameAtB (by decide)

/-- The passwd record decides by computation: the name pointer and two ids. -/
example : PasswdAtB fixtureMem 1 fixturePasswd = true := by decide

example : PasswdAt fixtureMem 1 fixturePasswd := passwdAt_of_passwdAtB (by decide)

/-- The stat record decides by computation: two `u32` chunks. -/
example : StatAtB fixtureStatMem 3 fixtureStat = true := by decide

example : StatAt fixtureStatMem 3 fixtureStat := statAt_of_statAtB (by decide)

/-- The 32-bit round trip at `1000` and at the largest representable word. -/
example : Chunk.decode .u32 (Chunk.encode .u32 (.int 1000)) = .int 1000 := by decide

example : Chunk.decode .u32 (Chunk.encode .u32 (.int ((2 : Int) ^ 32 - 1))) =
    .int ((2 : Int) ^ 32 - 1) := by decide

#guard NameAtB fixtureMem 2 0 aliceName
#guard PasswdAtB fixtureMem 1 fixturePasswd
#guard StatAtB fixtureCallMem 3 fixtureStat
#guard NameAtB fixtureCallMem 3 0 aliceName

/-! ## The subid wrapper -/

#guard haveSubUids (some fixtureNss) fixtureFile "alice" 100 2
#guard !haveSubUids (some fixtureNss) fixtureFile "bad" 100 2
#guard !haveSubUids (some fixtureNss) fixtureFile "bob" 100 2
#guard haveSubUids none fixtureFile "alice" 100 2
#guard haveSubUids none fixtureFile "alice" 100 0 == false
#guard wantSubuidFile none 65536
#guard !wantSubuidFile none 0
#guard !wantSubuidFile (some fixtureNss) 65536

/-- A positive plugin answer at `alice`/`100/2`. -/
example : fixtureNss.hasRange "alice" 100 2 .uid = (.success, true) := by decide

example : fixtureNss.hasRangeUid "alice" 100 2 = true := by decide

/-- Without a handle the wrapper is the file backend's answer, by definition. -/
example : haveSubUids none fixtureFile "alice" 100 2 =
    fixtureFile.hasRange "alice" 100 2 := rfl

/-! ## The interval consequences -/

theorem fixtureFile_covers : Covers fixtureFile.rows fixtureSnap ⟨0, 100, 2⟩ :=
  haveSubUids_file_covers (file := fixtureFile) (snap := fixtureSnap)
    (owner := "alice") fixtureFile_sound (by simp [fixtureSnap]) (by decide)

/-- The file branch at the wrapper: pointwise coverage for every uid. -/
example : ∀ u, InRange 100 2 u →
    ∃ d ∈ fixtureFile.rows, OwnerResolves fixtureSnap d ∧ InRange d.start d.count u :=
  haveSubUids_file_permits (file := fixtureFile) (snap := fixtureSnap)
    (owner := "alice") fixtureFile_sound (by simp [fixtureSnap]) (by decide)

/-- The file branch of the interval theorem: with no NSS handle, a positive
answer gives pointwise coverage. -/
example :
    (∃ hh, (none : Option NssHandle) = some hh ∧
      ∀ u, InRange 100 2 u → hh.permits "alice" u) ∨
    (∀ u, InRange 100 2 u →
      ∃ d ∈ fixtureFile.rows, OwnerResolves fixtureSnap d ∧ InRange d.start d.count u) :=
  haveSubUids_positive (h := none) (file := fixtureFile) (snap := fixtureSnap)
    (owner := "alice") (start := 100) (count := 2)
    (fun hh hh' => by cases hh') fixtureFile_sound (by simp [fixtureSnap])
    (by decide)

/-- The literal view and the pointwise view agree at `100/2`. -/
example : Covers fixtureFile.rows fixtureSnap ⟨0, 100, 2⟩ ↔
    ∀ u, InRange 100 2 u →
      ∃ d ∈ fixtureFile.rows, OwnerResolves fixtureSnap d ∧ InRange d.start d.count u :=
  covers_interval_iff

/-- Start and interior point of the covered interval. -/
example :
    ∃ d ∈ fixtureFile.rows, OwnerResolves fixtureSnap d ∧ InRange d.start d.count 100 :=
  covers_point fixtureFile_covers (by decide)

example :
    ∃ d ∈ fixtureFile.rows, OwnerResolves fixtureSnap d ∧ InRange d.start d.count 101 :=
  covers_point fixtureFile_covers (by decide)

/-- The admitted subinterval `101/1` stays covered. -/
example : Covers fixtureFile.rows fixtureSnap ⟨0, 101, 1⟩ :=
  covers_subinterval (start' := 101) (count' := 1) fixtureFile_covers (by
    intro u hu
    obtain ⟨h1, h2⟩ := hu
    exact ⟨by omega, by omega⟩)

/-- A positive count and coverage are authorization. -/
example : Authorized fixtureFile.rows fixtureSnap ⟨0, 100, 2⟩ :=
  authorized_of_positive (by decide) fixtureFile_covers

/- An interior gap is not coverage: `300` and `302` are covered, `301` is not. -/
#guard pointCovered gappedRows fixtureSnap 300
#guard !pointCovered gappedRows fixtureSnap 301
#guard pointCovered gappedRows fixtureSnap 302
#guard !coversDecision gappedRows fixtureSnap gappedMap

/-- The NSS branch of the interval theorem: the plugin's positive answer covers
every uid of `100/2`. -/
example :
    (∃ hh, (some fixtureNss) = some hh ∧
      ∀ u, InRange 100 2 u → hh.permits "alice" u) ∨
    (∀ u, InRange 100 2 u →
      ∃ d ∈ fixtureFile.rows, OwnerResolves fixtureSnap d ∧ InRange d.start d.count u) :=
  haveSubUids_positive (h := some fixtureNss) (file := fixtureFile) (snap := fixtureSnap)
    (owner := "alice") (start := 100) (count := 2)
    (fun hh hh' => by cases hh'; exact fixtureNss_sound)
    fixtureFile_sound (by simp [fixtureSnap]) (by decide)

/-- The NSS disjunct itself: `fixtureNss` permits both uids of `100/2`. -/
example : ∃ hh, (some fixtureNss) = some hh ∧
    ∀ u, InRange 100 2 u → hh.permits "alice" u :=
  ⟨fixtureNss, rfl, fun _ hu => ⟨rfl, hu⟩⟩

/-- The NSS branch pointwise. -/
example : ∀ u, InRange 100 2 u → fixtureNss.permits "alice" u :=
  haveSubUids_nss_permits (file := fixtureFile) fixtureNss_sound (by decide)

example : fixtureNss.permits "alice" 100 := ⟨rfl, by decide⟩

example : fixtureNss.permits "alice" 101 := ⟨rfl, by decide⟩

/-- The NSS branch as `Covers`, tied to the fixture rows. -/
example : Covers fixtureFile.rows fixtureSnap ⟨0, 100, 2⟩ :=
  haveSubUids_nss_covers (hh := fixtureNss) (file := fixtureFile) (snap := fixtureSnap)
    (ds := fixtureFile.rows) (owner := "alice") (start := 100) (count := 2)
    fixtureNss_sound
    (by
      intro u hu
      obtain ⟨-, hin⟩ := hu
      exact fixtureFile_sound "alice" 100 2 (by simp [fixtureSnap]) (by decide) u hin)
    (by decide)

/-! ## The identity/target guard -/

/-- `GuardOk` is a proposition rather than a reducible one, so instance search
does not synthesize `Decidable (GuardOk …)`; the cases are proved against the
guard theorems instead of being guarded. -/
example : GuardOk fixtureCreds fixturePasswd fixtureStat false :=
  ⟨rfl, Or.inr rfl, rfl, rfl⟩

example : GuardOk ⟨1000, 1001⟩ fixturePasswd ⟨1000, 1001⟩ true :=
  guard_accepts_aux_gid rfl rfl rfl

example : ¬ GuardOk ⟨1001, 1000⟩ fixturePasswd fixtureStat false :=
  guard_rejects_uid (by decide)

example : ¬ GuardOk ⟨1000, 1000⟩ ⟨aliceName, 1000, 1001⟩ fixtureStat false :=
  guard_rejects_gid (by decide)

example : ¬ GuardOk fixtureCreds fixturePasswd ⟨1001, 1000⟩ false :=
  guard_rejects_target_uid (by decide)

example : ¬ GuardOk ⟨1000, 1001⟩ fixturePasswd fixtureStat false :=
  guard_rejects_target_gid (by decide)

example : GuardOk fixtureCreds fixturePasswd fixtureStat false ↔
    ¬ (fixtureCreds.uid ≠ fixturePasswd.uid ∨
      (false = false ∧ fixtureCreds.gid ≠ fixturePasswd.gid) ∨
      fixturePasswd.uid ≠ fixtureStat.uid ∨ fixtureCreds.gid ≠ fixtureStat.gid) :=
  guardOk_iff

/-- The empty interval has no members. -/
example : ¬ InRange 5 0 5 := by decide

/-! ## The mapping buffer write -/

#guard requestBytes == [49, 48, 48, 48, 32, 49, 48, 48, 48, 32, 49]
#guard (writeFullKernel 4 0 11 0).pre [.int 1, .ptr 4 0, .int 11] fixtureRequestMem
#guard !((writeFullKernel 4 0 11 0).pre [.int 1, .ptr 4 0, .int 12] fixtureRequestMem)

/-- A result other than `0` or `-1` satisfies no `write_full` post. -/
example : ¬ (writeFullKernel 4 0 11 2).post [.int 0, .ptr 4 0, .int 11]
    fixtureRequestMem (.int 2) fixtureRequestMem :=
  writeFullKernel_rejects 4 0 11 2 (by decide) (by decide) fixtureRequestMem

/-- `write_full` reports `0` on the 12-byte request buffer. -/
example : (writeFullKernel 4 0 11 0).exec [.int 1, .ptr 4 0, .int 11] fixtureRequestMem
    = .ok (.int 0) fixtureRequestMem := by
  simp [writeFullKernel]
  decide

example : (writeFullKernel 4 0 11 0).post [.int 1, .ptr 4 0, .int 11] fixtureRequestMem
    (.int 0) fixtureRequestMem := by
  simp [writeFullKernel]

/-- `write_full` reports `-1` on the same buffer; the heap is unchanged. -/
example : (writeFullKernel 4 0 11 (-1)).exec [.int 1, .ptr 4 0, .int 11] fixtureRequestMem
    = .ok (.int (-1)) fixtureRequestMem := by
  simp [writeFullKernel]
  decide

example : (writeFullKernel 4 0 11 (-1)).post [.int 1, .ptr 4 0, .int 11] fixtureRequestMem
    (.int (-1)) fixtureRequestMem := by
  simp [writeFullKernel]

/-! ## The passwd and stat calls -/

/-- `get_my_pwent` returns the record pointer on the passwd fixture. -/
example : (getMyPwentKernel fixturePasswd 1 true).exec [] fixtureMem
    = .ok (.ptr 1 0) fixtureMem := by
  simp [getMyPwentKernel]

/-- The passwd post at the fixture: the record pointer and the resolved entry. -/
example : (getMyPwentKernel fixturePasswd 1 true).post [] fixtureMem
    (.ptr 1 0) fixtureMem := by
  obtain ⟨v, m', hexec, hpost⟩ :=
    getMyPwentKernel_satisfies fixturePasswd 1 true [] fixtureMem (by decide)
  rcases hpost with ⟨-, hv, hm, hpa⟩ | ⟨hfalse, -, -⟩
  · subst hv
    subst hm
    exact Or.inl ⟨rfl, rfl, rfl, hpa⟩
  · simp at hfalse

/-- A failed lookup returns the null pointer. -/
example : (getMyPwentKernel fixturePasswd 1 false).exec [] fixtureMem
    = .ok (.ptr 0 0) fixtureMem := by
  simp [getMyPwentKernel]

/-- The `fstat` success transition writes the stat record in place. -/
example : (fstatKernel 4 fixtureStat 3 true).exec [.int 4, .ptr 3 0] fixtureStatMem
    = .ok (.int 0) (statWrite fixtureStatMem 3 fixtureStat) := by
  simp [fstatKernel]
  decide

/-- The `fstat` success post at the fixture. -/
example : ∃ v m', (fstatKernel 4 fixtureStat 3 true).exec [.int 4, .ptr 3 0]
      fixtureStatMem = .ok v m' ∧
    (fstatKernel 4 fixtureStat 3 true).post [.int 4, .ptr 3 0] fixtureStatMem v m' :=
  fstatKernel_satisfies 4 fixtureStat 3 true [.int 4, .ptr 3 0] fixtureStatMem
    (by decide)

/-- The `fstat` failure outcome: `-1` and the heap unchanged. -/
example : (fstatKernel 4 fixtureStat 3 false).exec [.int 4, .ptr 3 0] fixtureStatMem
    = .ok (.int (-1)) fixtureStatMem := by
  simp [fstatKernel]

example : ∃ v m', (fstatKernel 4 fixtureStat 3 false).exec [.int 4, .ptr 3 0]
      fixtureStatMem = .ok v m' ∧
    (fstatKernel 4 fixtureStat 3 false).post [.int 4, .ptr 3 0] fixtureStatMem v m' :=
  fstatKernel_satisfies 4 fixtureStat 3 false [.int 4, .ptr 3 0] fixtureStatMem
    (by decide)

/-! ## The remaining observations -/

example : (getuidKernel ⟨1000, 1000⟩).exec [] Mem.empty = .ok (.int 1000) Mem.empty := by
  simp [getuidKernel]

example : (getuidKernel ⟨1000, 1000⟩).post [] Mem.empty (.int 1000) Mem.empty := by
  simp [getuidKernel]

example : (getgidKernel ⟨1000, 1001⟩).exec [] Mem.empty = .ok (.int 1001) Mem.empty := by
  simp [getgidKernel]

example : (getgidKernel ⟨1000, 1001⟩).post [] Mem.empty (.int 1001) Mem.empty := by
  simp [getgidKernel]

example : (openPidfdKernel 3).exec [.int 0] Mem.empty = .ok (.int 3) Mem.empty := by
  simp [openPidfdKernel]

example : (openPidfdKernel 3).post [.int 0] Mem.empty (.int 3) Mem.empty := by
  simp [openPidfdKernel]

example : (openPidfdKernel (-2)).exec [.int 0] Mem.empty = .ok (.int (-2)) Mem.empty := by
  simp [openPidfdKernel]

example : (openPidfdKernel (-2)).post [.int 0] Mem.empty (.int (-2)) Mem.empty := by
  simp [openPidfdKernel]

example : (samedevOpenatKernel 4).exec [.int 0] Mem.empty = .ok (.int 4) Mem.empty := by
  simp [samedevOpenatKernel]

example : (samedevOpenatKernel 4).post [.int 0] Mem.empty (.int 4) Mem.empty := by
  simp [samedevOpenatKernel]

example : (samedevOpenatKernel (-1)).exec [.int 0] Mem.empty = .ok (.int (-1)) Mem.empty := by
  simp [samedevOpenatKernel]

example : (samedevOpenatKernel (-1)).post [.int 0] Mem.empty (.int (-1)) Mem.empty := by
  simp [samedevOpenatKernel]

example : (closeKernel 0).exec [.int 3] Mem.empty = .ok (.int 0) Mem.empty := by
  simp [closeKernel]

example : (closeKernel 0).post [.int 3] Mem.empty (.int 0) Mem.empty := by
  simp [closeKernel]

example : (closeKernel (-1)).exec [.int 3] Mem.empty = .ok (.int (-1)) Mem.empty := by
  simp [closeKernel]

example : (closeKernel (-1)).post [.int 3] Mem.empty (.int (-1)) Mem.empty := by
  simp [closeKernel]

example : (logStreamKernel 12).exec [.int 0] Mem.empty = .ok (.int 12) Mem.empty := by
  simp [logStreamKernel]

example : (logStreamKernel 12).post [.int 0] Mem.empty (.int 12) Mem.empty := by
  simp [logStreamKernel]

example : (syslogKernel 1).exec [.int 0] Mem.empty = .ok (.int 1) Mem.empty := by
  simp [syslogKernel]

example : (syslogKernel 1).post [.int 0] Mem.empty (.int 1) Mem.empty := by
  simp [syslogKernel]

example : logSetPrognameKernel.exec [.int 0] Mem.empty = .ok .undef Mem.empty := by
  simp [logSetPrognameKernel]

example : logSetPrognameKernel.post [.int 0] Mem.empty .undef Mem.empty := by
  simp [logSetPrognameKernel]

example : logSetLogfdKernel.exec [.ptr 2 0] Mem.empty = .ok .undef Mem.empty := by
  simp [logSetLogfdKernel]

example : logSetLogfdKernel.post [.ptr 2 0] Mem.empty .undef Mem.empty := by
  simp [logSetLogfdKernel]

example : (getdefBoolKernel "GRANT_AUX_GROUP_SUBIDS" false).exec [.int 0] Mem.empty
    = .ok (.int 0) Mem.empty := by
  simp [getdefBoolKernel]

example : (getdefBoolKernel "GRANT_AUX_GROUP_SUBIDS" false).post [.int 0] Mem.empty
    (.int 0) Mem.empty := by
  simp [getdefBoolKernel]

example : (getdefULongKernel "SUB_UID_COUNT" 65536).exec [.int 0] Mem.empty
    = .ok (.int 65536) Mem.empty := by
  simp [getdefULongKernel]

example : (getdefULongKernel "SUB_UID_COUNT" 65536).post [.int 0] Mem.empty
    (.int 65536) Mem.empty := by
  simp [getdefULongKernel]

example : (subUidOpenKernel 1).exec [.int 0] Mem.empty = .ok (.int 1) Mem.empty := by
  simp [subUidOpenKernel]

example : (subUidOpenKernel 1).post [.int 0] Mem.empty (.int 1) Mem.empty := by
  simp [subUidOpenKernel]

example : (subUidOpenKernel 0).exec [.int 0] Mem.empty = .ok (.int 0) Mem.empty := by
  simp [subUidOpenKernel]

example : (subUidOpenKernel 0).post [.int 0] Mem.empty (.int 0) Mem.empty := by
  simp [subUidOpenKernel]

/-! ## The effectful calls on one heap -/

/-- The combined heap meets the `have_sub_uids` precondition: the owner name is
at offset 0 of the 144-byte block. -/
example : (haveSubUidsKernel "alice" aliceName (some fixtureNss) fixtureFile).pre
    [.ptr 3 0, .int 100, .int 2] fixtureCallMem = true := by
  decide

/-- One `have_sub_uids` call on the combined heap: the positive answer `1` is
bound and the backend answer is the wrapper's. -/
example :
    ∃ m', (haveSubUidsKernel "alice" aliceName (some fixtureNss) fixtureFile).exec
        [.ptr 3 0, .int 100, .int 2] fixtureCallMem = .ok (.int 1) m' := by
  obtain ⟨v, m', hexec, hpost⟩ :=
    haveSubUidsKernel_satisfies "alice" aliceName (some fixtureNss) fixtureFile
      [.ptr 3 0, .int 100, .int 2] fixtureCallMem (by decide)
  obtain ⟨b', o', start, count, hargs, -, hv, -⟩ := hpost
  simp only [List.cons.injEq, and_true, Val.int.injEq] at hargs
  obtain ⟨-, hs, hc⟩ := hargs
  have hs' : start = 100 := by omega
  have hc' : count = 2 := by omega
  subst hs'
  subst hc'
  have hv1 : v = .int 1 := by
    rw [hv]
    simp [haveSubUids, NssHandle.hasRangeUid, fixtureNss]
  subst hv1
  exact ⟨m', hexec⟩

/-- The positive run's post: `.int 1` with the name bytes at block 3 and the
heap unchanged. -/
theorem fixtureCall_post : (haveSubUidsKernel "alice" aliceName (some fixtureNss) fixtureFile).post
    [.ptr 3 0, .int 100, .int 2] fixtureCallMem (.int 1) fixtureCallMem := by
  obtain ⟨v, m', -, hpost⟩ :=
    haveSubUidsKernel_satisfies "alice" aliceName (some fixtureNss) fixtureFile
      [.ptr 3 0, .int 100, .int 2] fixtureCallMem (by decide)
  obtain ⟨b', o', start, count, hargs, hname, hv, hm⟩ := hpost
  have hargsList := hargs
  simp only [List.cons.injEq, and_true, Val.int.injEq] at hargs
  have hs : (100 : Int) = (start : Int) := hargs.2.1
  have hc : (2 : Int) = (count : Int) := hargs.2.2
  have hs' : start = 100 := by omega
  have hc' : count = 2 := by omega
  subst hs'
  subst hc'
  subst hm
  have hv1 : v = .int 1 := by
    rw [hv]
    simp [haveSubUids, NssHandle.hasRangeUid, fixtureNss]
  subst hv1
  exact ⟨b', o', 100, 2, hargsList, hname,
    by simp [haveSubUids, NssHandle.hasRangeUid, fixtureNss], rfl⟩

/-- The kernel's `.int 1` is the wrapper's positive answer. -/
example : haveSubUids (some fixtureNss) fixtureFile "alice" 100 2 = true :=
  haveSubUidsKernel_true fixtureCall_post

/-- The interval theorem at the kernel boundary, on the combined heap. -/
example :
    (∃ hh, (some fixtureNss) = some hh ∧ ∀ u, InRange 100 2 u → hh.permits "alice" u) ∨
      (∀ u, InRange 100 2 u →
        ∃ d ∈ fixtureFile.rows, OwnerResolves fixtureSnap d ∧ InRange d.start d.count u) :=
  haveSubUidsKernel_positive (h := some fixtureNss) (file := fixtureFile)
    (snap := fixtureSnap) (start := 100) (count := 2)
    (fun hh hh' => by cases hh'; exact fixtureNss_sound)
    fixtureFile_sound (by simp [fixtureSnap]) fixtureCall_post

/-- Both calls on the combined heap: `fstat` writes the stat record within
`range 3 0 144` and `have_sub_uids` reads the name and the backend answer with
no writes, each binding its result and resuming. -/
example :
    FstatStep (fun _ => none) fixtureCallMem .stop none 4 fixtureStat 3 ∧
      HaveSubUidsStep (fun _ => none) fixtureCallMem .stop none "alice"
        aliceName (some fixtureNss) fixtureFile 3 :=
  effectful_calls_step (env := fun _ => none) (m := fixtureCallMem) (k := .stop)
    (dest := none) (fd := 4) (st := fixtureStat) (b := 3) (owner := "alice")
    (ownerBytes := aliceName) (h := some fixtureNss) (file := fixtureFile)
    rfl (by decide) rfl (by decide) (by decide)

end Sealean.Newuidmap
