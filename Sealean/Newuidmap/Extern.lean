/-
The extern contracts of `newuidmap`: the observations it reads from outside the
heap (credentials, the resolved passwd entry, the target `stat`, descriptors and
results, the subid backends, configuration values, the log streams), the named
heap relations those observations live at, the kernels that expose them, and the
identity/target guard.

Each observation is a value together with a relation on the heap where it lives.
A kernel is the abstract observable transition: its instruction stream, the
compiler, the binary and the OS are outside the claim. The subid backends'
soundness propositions are interface conditions realized by the file-backend and
NSS-plugin items; this module states and consumes them.
-/

import Sealean.Newuidmap.Policy
import Sealean.Semantics.Extern
import Sealean.Contracts.Footprint

namespace Sealean.Newuidmap

open Sealean.Contracts

/-- Load outcomes compare structurally, so the record relations below and their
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

/-! ## Observations and record layouts -/

/-- The subid kind a backend query selects. -/
inductive SubidIdType where
  | uid
  | gid
deriving DecidableEq, Repr

/-- The backend status of a subid query, as the C `subid_status` values. -/
inductive SubidStatus where
  | success
  | unknownUser
  | errorConn
  | error
deriving DecidableEq, Repr

/-- The caller's real credentials. -/
structure Credentials where
  uid : Nat
  gid : Nat
deriving DecidableEq, Repr

/-- A resolved `struct passwd` entry: the owner's name bytes and the two ids this
item reads. -/
structure PasswdEntry where
  nameBytes : List UInt8
  uid : Nat
  gid : Nat
deriving DecidableEq, Repr

/-- The target `struct stat` fields this item reads. -/
structure TargetStat where
  uid : Nat
  gid : Nat
deriving DecidableEq, Repr

/-- Byte offset of `pw_name` in the passwd record. -/
def pwNameOff : Offset := 0
/-- Byte offset of `pw_uid` in the passwd record. -/
def pwUidOff : Offset := 16
/-- Byte offset of `pw_gid` in the passwd record. -/
def pwGidOff : Offset := 20

/-- Byte offset of `st_uid` in the target stat record. -/
def statUidOff : Offset := 28
/-- Byte offset of `st_gid` in the target stat record. -/
def statGidOff : Offset := 32
/-- Size of the target stat record. -/
def statSize : Nat := 144

/-! ## Byte-relation vocabulary -/

/-- The byte encoding of a name, supplied by a call site as the observed
`ownerBytes`. No contract asserts the tie to a `String` key: the encoding is
`@[extern]` and not kernel-reducible. -/
def nameBytes (s : String) : List UInt8 := s.toUTF8.toList

/-- The NUL-terminated byte string `bs` is stored at `(b, o)`. -/
def NameAt (m : Mem) (b : Block) (o : Offset) (bs : List UInt8) : Prop :=
  (∀ i : Nat, i < bs.length →
      m.cell? b (o + i) = some (.byte (bs.getD i 0))) ∧
    m.cell? b (o + bs.length) = some (.byte 0)

/-- The computable form of `NameAt`: the same bytes, decided. -/
def NameAtB (m : Mem) (b : Block) (o : Offset) (bs : List UInt8) : Bool :=
  (List.range bs.length).all
      (fun i => decide (m.cell? b (o + i) = some (.byte (bs.getD i 0)))) &&
    decide (m.cell? b (o + bs.length) = some (.byte 0))

/-- The passwd entry `p` is stored in the record at `b`: the name bytes at
`pw_name`, and the two ids at their declared offsets. -/
def PasswdAt (m : Mem) (b : Block) (p : PasswdEntry) : Prop :=
  ∃ nb no, m.load .ptr b pwNameOff = .ok (.ptr nb no) ∧ NameAt m nb no p.nameBytes ∧
    m.load .u32 b pwUidOff = .ok (.int (p.uid : Int)) ∧
    m.load .u32 b pwGidOff = .ok (.int (p.gid : Int))

/-- The computable form of `PasswdAt`. -/
def PasswdAtB (m : Mem) (b : Block) (p : PasswdEntry) : Bool :=
  match m.load .ptr b pwNameOff with
  | .ok (.ptr nb no) =>
      NameAtB m nb no p.nameBytes &&
        decide (m.load .u32 b pwUidOff = .ok (.int (p.uid : Int))) &&
        decide (m.load .u32 b pwGidOff = .ok (.int (p.gid : Int)))
  | _ => false

/-- The target stat `st` is stored in the record at `b`. -/
def StatAt (m : Mem) (b : Block) (st : TargetStat) : Prop :=
  m.load .u32 b statUidOff = .ok (.int (st.uid : Int)) ∧
    m.load .u32 b statGidOff = .ok (.int (st.gid : Int))

/-- The computable form of `StatAt`. -/
def StatAtB (m : Mem) (b : Block) (st : TargetStat) : Bool :=
  decide (m.load .u32 b statUidOff = .ok (.int (st.uid : Int))) &&
    decide (m.load .u32 b statGidOff = .ok (.int (st.gid : Int)))

/-- A `Bool` name relation carries the `Prop` relation the consumer reads. -/
theorem nameAt_of_nameAtB {m : Mem} {b : Block} {o : Offset} {bs : List UInt8} (h : NameAtB m b o bs = true) : NameAt m b o bs := by
  simp only [NameAtB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, h.2⟩
  intro i hi
  exact h.1 i (List.mem_range.mpr hi)

/-- A `Bool` passwd relation carries the `Prop` relation the consumer reads. -/
theorem passwdAt_of_passwdAtB {m : Mem} {b : Block} {p : PasswdEntry} (h : PasswdAtB m b p = true) : PasswdAt m b p := by
  cases hload : m.load .ptr b pwNameOff with
  | error f => simp [PasswdAtB, hload] at h
  | ok v =>
      cases v with
      | undef => simp [PasswdAtB, hload] at h
      | int x => simp [PasswdAtB, hload] at h
      | ptr nb no =>
          simp only [PasswdAtB, hload, Bool.and_eq_true, and_assoc,
            decide_eq_true_eq] at h
          exact ⟨nb, no, hload, nameAt_of_nameAtB h.1, h.2.1, h.2.2⟩

/-- A `Bool` stat relation carries the `Prop` relation the consumer reads. -/
theorem statAt_of_statAtB {m : Mem} {b : Block} {st : TargetStat} (h : StatAtB m b st = true) : StatAt m b st := by
  simp only [StatAtB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, h.2⟩

private theorem encodeInt_u32 (x : Int) :
    Chunk.encodeInt .u32 x =
      [MemVal.byte (UInt8.ofNat ((x / 1) % 256).toNat),
       MemVal.byte (UInt8.ofNat ((x / 256) % 256).toNat),
       MemVal.byte (UInt8.ofNat ((x / 65536) % 256).toNat),
       MemVal.byte (UInt8.ofNat ((x / 16777216) % 256).toNat)] := by
  simp only [Chunk.encodeInt, Chunk.size]
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.map_cons, List.map_nil, List.length_nil, List.length_cons,
    show (256 : Int) ^ 0 = 1 from rfl,
    show (256 : Int) ^ 1 = 256 from rfl,
    show (256 : Int) ^ 2 = 65536 from rfl,
    show (256 : Int) ^ 3 = 16777216 from rfl]

private theorem decodeBytes_byte4 (a b c d : UInt8) :
    Chunk.decodeBytes [MemVal.byte a, MemVal.byte b, MemVal.byte c, MemVal.byte d] =
      some ((a.toNat : Int) + 256 * ((b.toNat : Int) + 256 * ((c.toNat : Int) + 256 * (d.toNat : Int)))) := by
  simp [Chunk.decodeBytes]

private theorem decodeBytes_encodeInt_u32 {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 32) :
    Chunk.decodeBytes (Chunk.encodeInt .u32 x) = some x := by
  rw [encodeInt_u32, decodeBytes_byte4, Option.some.injEq]
  have hbyte : ∀ n : Nat, (UInt8.ofNat n).toNat = n % 256 := fun n => rfl
  simp only [hbyte]
  have hm : ∀ d : Int, ((x / d) % 256).toNat % 256 = ((x / d) % 256).toNat := by
    intro d
    have hnon : 0 ≤ (x / d) % 256 := Int.emod_nonneg _ (by decide)
    have hnlt : ((x / d) % 256).toNat < 256 := by
      have hcast : ((((x / d) % 256).toNat : Nat) : Int) = (x / d) % 256 :=
        Int.toNat_of_nonneg hnon
      omega
    exact Nat.mod_eq_of_lt hnlt
  have hc : ∀ d : Int, ((((x / d) % 256).toNat : Nat) : Int) = (x / d) % 256 := by
    intro d
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
  simp only [hm, hc, Int.ediv_one]
  have e1 : x / 65536 = x / 256 / 256 := by
    rw [show (65536 : Int) = 256 * 256 by decide]
    exact (Int.ediv_ediv_of_nonneg (x := x) (y := 256) (z := 256) (by decide)).symm
  have e2 : x / 16777216 = x / 256 / 256 / 256 := by
    rw [show (16777216 : Int) = 256 * (256 * 256) by decide,
      ← Int.ediv_ediv_of_nonneg (x := x) (y := 256) (z := 256 * 256) (by decide),
      ← Int.ediv_ediv_of_nonneg (x := x / 256) (y := 256) (z := 256) (by decide)]
  rw [e1, e2]
  have hA : x % 256 + x / 256 * 256 = x := Int.emod_add_ediv_mul x 256
  have hB : (x / 256) % 256 + (x / 256) / 256 * 256 = x / 256 :=
    Int.emod_add_ediv_mul (x / 256) 256
  have hC : ((x / 256) / 256) % 256 + ((x / 256) / 256) / 256 * 256 =
      (x / 256) / 256 := Int.emod_add_ediv_mul ((x / 256) / 256) 256
  have hD : (((x / 256) / 256) / 256) % 256 +
      (((x / 256) / 256) / 256) / 256 * 256 = ((x / 256) / 256) / 256 :=
    Int.emod_add_ediv_mul (((x / 256) / 256) / 256) 256
  have hq0 : 0 ≤ x / 256 := Int.ediv_nonneg h0 (by decide)
  have hq1 : 0 ≤ x / 256 / 256 := Int.ediv_nonneg hq0 (by decide)
  have hq2 : 0 ≤ x / 256 / 256 / 256 := Int.ediv_nonneg hq1 (by decide)
  have hq : 0 ≤ x / 256 / 256 / 256 / 256 := Int.ediv_nonneg hq2 (by decide)
  have hx : x < 4294967296 := by
    have hp : (2 : Int) ^ 32 = 4294967296 := by decide
    rw [← hp]
    exact h1
  omega

/-- A 32-bit encode/decode round trip on representable integers. -/
theorem decode_encode_u32 (x : Int) (h0 : 0 ≤ x) (h1 : x < 2 ^ 32) : Chunk.decode .u32 (Chunk.encode .u32 (.int x)) = .int x := by
  have henc : Chunk.encode .u32 (.int x) = Chunk.encodeInt .u32 x := rfl
  rw [henc]
  have hdec := decodeBytes_encodeInt_u32 (x := x) h0 h1
  simp [Chunk.decode, hdec, Chunk.interpret, Chunk.signed, Val.normalize, Chunk.size]
  simpa using Int.emod_eq_of_lt h0 h1

/-- The `u32` decode of an encoded word, stated where a store's read-back reads
it. -/
private theorem decode_encodeInt_u32 (x : Int) (h0 : 0 ≤ x) (h1 : x < 2 ^ 32) :
    Chunk.decode .u32 (Chunk.encodeInt .u32 x) = .int x := by
  simpa [Chunk.encode] using decode_encode_u32 x h0 h1

/-! ## Backend interfaces and the wrapper -/

/-- An NSS subid plugin: its `has_range` answer and the permission policy the
positive answers are supposed to encode. -/
structure NssHandle where
  hasRange : String → Nat → Nat → SubidIdType → SubidStatus × Bool
  permits : String → Nat → Prop

/-- The NSS answer as the wrapper's boolean: success and found. -/
def NssHandle.hasRangeUid (h : NssHandle) (owner : String) (start count : Nat) : Bool :=
  match h.hasRange owner start count .uid with
  | (.success, found) => found
  | _ => false

/-- A positive plugin answer for the owner and interval entails permission for
every uid of that interval. This is the plugin-soundness interface. -/
def NssHandle.Sound (h : NssHandle) : Prop :=
  ∀ (owner : String) (start count : Nat),
    h.hasRange owner start count .uid = (.success, true) →
      ∀ u, InRange start count u → h.permits owner u

/-- The file subid backend: its `has_range` answer and the delegation rows it
scanned. -/
structure FileBackend where
  hasRange : String → Nat → Nat → Bool
  rows : List Delegation

/-- A positive file answer for an owner that resolves into the snapshot entails
coverage of the interval by snapshot-owned rows. This is the file-backend
item's obligation. -/
def FileBackend.Sound (b : FileBackend) (snap : IdentitySnapshot) : Prop :=
  ∀ (owner : String) (start count : Nat),
    owner ∈ snap.names → b.hasRange owner start count = true →
      ∀ u, InRange start count u →
        ∃ d ∈ b.rows, OwnerResolves snap d ∧ InRange d.start d.count u

/-- The file backend answers `false` for an empty interval. -/
def FileBackend.Zero (b : FileBackend) : Prop :=
  ∀ (owner : String) (start : Nat), b.hasRange owner start 0 = false

/-- The `have_sub_uids` backend selection: an NSS handle when present, the file
backend otherwise. The NSS branch has no zero-count guard; the file branch's
zero rule is `FileBackend.Zero`. -/
def haveSubUids (h : Option NssHandle) (file : FileBackend) (owner : String)
    (start count : Nat) : Bool :=
  match h with
  | some hh => hh.hasRangeUid owner start count
  | none => file.hasRange owner start count

/-! ## Wrapper and interval consequences -/

/-- A successful-status, found plugin answer is a positive wrapper answer. -/
theorem NssHandle.hasRangeUid_eq_true {h : NssHandle} {owner : String} {start count : Nat} (hpos : h.hasRangeUid owner start count = true) : h.hasRange owner start count .uid = (.success, true) := by
  cases hres : h.hasRange owner start count .uid with
  | mk st found =>
      cases st <;> cases found <;>
        simp [NssHandle.hasRangeUid, hres] at hpos ⊢

/-- The `success && found` wrapper branch. -/
theorem haveSubUids_nss_true {hh : NssHandle} {file : FileBackend} {owner : String} {start count : Nat} (hres : hh.hasRange owner start count .uid = (.success, true)) : haveSubUids (some hh) file owner start count = true := by
  simp [haveSubUids, NssHandle.hasRangeUid, hres]

/-- A found answer under an error status is not permission. -/
theorem haveSubUids_nss_status_false {hh : NssHandle} {file : FileBackend} {owner : String} {start count : Nat} {st : SubidStatus} {found : Bool} (hres : hh.hasRange owner start count .uid = (st, found)) (hst : st ≠ .success) : haveSubUids (some hh) file owner start count = false := by
  simp only [haveSubUids, NssHandle.hasRangeUid, hres]
  cases st <;> simp_all

/-- Success with `found = false` is a negative answer. -/
theorem haveSubUids_nss_not_found_false {hh : NssHandle} {file : FileBackend} {owner : String} {start count : Nat} (hres : hh.hasRange owner start count .uid = (.success, false)) : haveSubUids (some hh) file owner start count = false := by
  simp [haveSubUids, NssHandle.hasRangeUid, hres]

/-- Without an NSS handle the file backend answers. -/
theorem haveSubUids_file {file : FileBackend} {owner : String} {start count : Nat} : haveSubUids none file owner start count = file.hasRange owner start count := by
  simp [haveSubUids]

/-- The file backend's zero rule is the wrapper's zero negative. -/
theorem haveSubUids_zero {file : FileBackend} {owner : String} {start : Nat} (hz : file.Zero) : haveSubUids none file owner start 0 = false := by
  simpa [haveSubUids] using hz owner start

/-- A positive `have_sub_uids` answer implies interval permission on whichever
backend answered. -/
theorem haveSubUids_positive {h : Option NssHandle} {file : FileBackend} {snap : IdentitySnapshot} {owner : String} {start count : Nat} (hns : ∀ hh, h = some hh → hh.Sound) (hf : file.Sound snap) (howner : owner ∈ snap.names) (hpos : haveSubUids h file owner start count = true) : (∃ hh, h = some hh ∧ ∀ u, InRange start count u → hh.permits owner u) ∨ (∀ u, InRange start count u → ∃ d ∈ file.rows, OwnerResolves snap d ∧ InRange d.start d.count u) := by
  cases h with
  | none =>
      right
      have hp : file.hasRange owner start count = true := by
        simpa [haveSubUids] using hpos
      exact hf owner start count howner hp
  | some hh =>
      left
      have hb : hh.hasRangeUid owner start count = true := by
        simpa [haveSubUids] using hpos
      refine ⟨hh, rfl, ?_⟩
      exact hns hh rfl owner start count (NssHandle.hasRangeUid_eq_true hb)

/-- The file branch of the interval theorem. -/
theorem haveSubUids_file_permits {file : FileBackend} {snap : IdentitySnapshot} {owner : String} {start count : Nat} (hf : file.Sound snap) (howner : owner ∈ snap.names) (hpos : file.hasRange owner start count = true) : ∀ u, InRange start count u → ∃ d ∈ file.rows, OwnerResolves snap d ∧ InRange d.start d.count u := by
  exact hf owner start count howner hpos

/-- The file branch as the policy's `Covers`. -/
theorem haveSubUids_file_covers {file : FileBackend} {snap : IdentitySnapshot} {owner : String} {start count : Nat} (hf : file.Sound snap) (howner : owner ∈ snap.names) (hpos : file.hasRange owner start count = true) : Covers file.rows snap ⟨0, start, count⟩ := by
  intro u hu
  exact hf owner start count howner hpos u hu

/-- The NSS branch of the interval theorem. -/
theorem haveSubUids_nss_permits {hh : NssHandle} {file : FileBackend} {owner : String} {start count : Nat} (hs : hh.Sound) (hpos : haveSubUids (some hh) file owner start count = true) : ∀ u, InRange start count u → hh.permits owner u := by
  intro u hu
  have hb : hh.hasRangeUid owner start count = true := by
    simpa [haveSubUids] using hpos
  exact hs owner start count (NssHandle.hasRangeUid_eq_true hb) u hu

/-- The NSS branch as the policy's `Covers`, with the snapshot tie supplied by
the consumer. -/
theorem haveSubUids_nss_covers {hh : NssHandle} {file : FileBackend} {snap : IdentitySnapshot} {ds : List Delegation} {owner : String} {start count : Nat} (hs : hh.Sound) (htie : ∀ u, hh.permits owner u → ∃ d ∈ ds, OwnerResolves snap d ∧ InRange d.start d.count u) (hpos : haveSubUids (some hh) file owner start count = true) : Covers ds snap ⟨0, start, count⟩ := by
  intro u hu
  exact htie u (haveSubUids_nss_permits hs hpos u hu)

/-- The literal `MapRange` view and the pointwise interval view are the same
proposition. -/
theorem covers_interval_iff {ds : List Delegation} {snap : IdentitySnapshot} {start count : Nat} : Covers ds snap ⟨0, start, count⟩ ↔ ∀ u, InRange start count u → ∃ d ∈ ds, OwnerResolves snap d ∧ InRange d.start d.count u := by
  constructor
  · intro h u hu
    exact h u hu
  · intro h u hu
    exact h u hu

/-- A covered interval covers every admitted subinterval. -/
theorem covers_subinterval {ds : List Delegation} {snap : IdentitySnapshot} {start count start' count' : Nat} (h : Covers ds snap ⟨0, start, count⟩) (hsub : ∀ u, InRange start' count' u → InRange start count u) : Covers ds snap ⟨0, start', count'⟩ := by
  intro u hu
  exact h u (hsub u hu)

/-- Every uid of a covered interval is covered by a snapshot-owned row. -/
theorem covers_point {ds : List Delegation} {snap : IdentitySnapshot} {start count u : Nat} (h : Covers ds snap ⟨0, start, count⟩) (hu : InRange start count u) : ∃ d ∈ ds, OwnerResolves snap d ∧ InRange d.start d.count u := by
  exact h u hu

/-- A positive count and coverage give authorization. -/
theorem authorized_of_positive {ds : List Delegation} {snap : IdentitySnapshot} {start count : Nat} (hpos : 0 < count) (h : Covers ds snap ⟨0, start, count⟩) : Authorized ds snap ⟨0, start, count⟩ := by
  exact ⟨hpos, Or.inl h⟩

/-- The empty interval has no members. -/
theorem InRange.zero_false {start u : Nat} : ¬ InRange start 0 u := by
  intro h
  omega

/-! ## Kernels -/

/-- The real-uid observation. -/
def getuidKernel (c : Credentials) : Kernel where
  name := "getuid"
  pre := fun _ _ => true
  exec := fun _ m => .ok (.int (c.uid : Int)) m
  post := fun _ m v m' => v = .int (c.uid : Int) ∧ m' = m

/-- The real-gid observation. -/
def getgidKernel (c : Credentials) : Kernel where
  name := "getgid"
  pre := fun _ _ => true
  exec := fun _ m => .ok (.int (c.gid : Int)) m
  post := fun _ m v m' => v = .int (c.gid : Int) ∧ m' = m

/-- The resolved caller passwd entry: the record pointer on success, NULL on
failure, the heap unchanged. -/
def getMyPwentKernel (p : PasswdEntry) (b : Block) (found : Bool) : Kernel where
  name := "get_my_pwent"
  pre := fun args m =>
    match args with
    | [] => if found then PasswdAtB m b p else true
    | _ => false
  exec := fun args m =>
    match args with
    | [] => if found then .ok (.ptr b 0) m else .ok (.ptr 0 0) m
    | _ => .fault .undefinedValue
  post := fun args m v m' =>
    (found = true ∧ v = .ptr b 0 ∧ m' = m ∧ PasswdAt m b p) ∨
      (found = false ∧ v = .ptr 0 0 ∧ m' = m)

/-- The heap after `fstat` writes the two observed ids into the target record. -/
def statWrite (m : Mem) (b : Block) (st : TargetStat) : Mem :=
  { m with blocks := fun x =>
      if x = b then
        (match m.blocks b with
         | none => none
         | some blk =>
             some ((blk.writeRange statUidOff (Chunk.encode .u32 (.int (st.uid : Int)))).writeRange
               statGidOff (Chunk.encode .u32 (.int (st.gid : Int)))))
      else m.blocks x }

/-- The target `stat` observation: on success the two ids are written into the
caller's record within `range b 0 statSize` and the result is `0`; on failure the
result is `-1` and the heap is unchanged. -/
def fstatKernel (fd : Nat) (st : TargetStat) (b : Block) (ok : Bool) : Kernel where
  name := "fstat"
  pre := fun args m =>
    match args with
    | [.int f, .ptr b' 0] =>
        decide (0 ≤ f) && decide (f = (fd : Int)) && decide (b' = b) &&
          (if ok then m.inBounds b 0 statSize && decide (st.uid < 2 ^ 32) &&
            decide (st.gid < 2 ^ 32) else true)
    | _ => false
  exec := fun args m =>
    match args with
    | [.int f, .ptr b' 0] =>
        if decide (0 ≤ f) && decide (f = (fd : Int)) && decide (b' = b) &&
            (if ok then m.inBounds b 0 statSize && decide (st.uid < 2 ^ 32) &&
              decide (st.gid < 2 ^ 32) else true) then
          (if ok then .ok (.int 0) (statWrite m b st) else .ok (.int (-1)) m)
        else .fault .invalidPointer
    | _ => .fault .undefinedValue
  post := fun args m v m' =>
    (ok = true ∧ v = .int 0 ∧ StatAt m' b st ∧
        (⟨Footprint.range b 0 statSize, .int 0⟩ : CallEffect).Holds m m') ∨
      (ok = false ∧ v = .int (-1) ∧ m' = m)

/-- The `openat2` result on the target pid: descriptor or negative error,
nothing else observed. -/
def openPidfdKernel (res : Int) : Kernel where
  name := "open_pidfd"
  pre := fun args _ => match args with | [_] => true | _ => false
  exec := fun _ m => .ok (.int res) m
  post := fun _ m v m' => v = .int res ∧ m' = m

/-- The `samedev_openat` result: descriptor or negative error; the path walk is
outside the heap. -/
def samedevOpenatKernel (res : Int) : Kernel where
  name := "samedev_openat"
  pre := fun args _ => match args with | [_] => true | _ => false
  exec := fun _ m => .ok (.int res) m
  post := fun _ m v m' => v = .int res ∧ m' = m

/-- The mapping-buffer write: the request names `count` bytes at `buf`, the
result is `0` or `-1`, and the heap is unchanged (the external write is outside
the heap; a partial prefix on failure is outside `Mem`). -/
def writeFullKernel (buf : Block) (off count : Nat) (res : Int) : Kernel where
  name := "write_full"
  pre := fun args m =>
    match args with
    | [.int fd, .ptr b o, .int n] =>
        decide (0 ≤ fd) && decide (b = buf) && decide (o = off) &&
          decide (n = (count : Int)) && m.inBounds buf off count
    | _ => false
  exec := fun args m =>
    match args with
    | [.int fd, .ptr b o, .int n] =>
        if decide (0 ≤ fd) && decide (b = buf) && decide (o = off) &&
            decide (n = (count : Int)) && m.inBounds buf off count then
          .ok (.int res) m
        else .fault .invalidPointer
    | _ => .fault .undefinedValue
  post := fun _ m v m' => v = .int res ∧ m' = m ∧ (res = 0 ∨ res = -1)

/-- The descriptor release: `0` or `-1`, heap unchanged. -/
def closeKernel (res : Int) : Kernel where
  name := "close"
  pre := fun args _ => match args with | [.int fd] => decide (0 ≤ fd) | _ => false
  exec := fun _ m => .ok (.int res) m
  post := fun _ m v m' => v = .int res ∧ m' = m ∧ (res = 0 ∨ res = -1)

/-- A log-stream write: the byte count is the observation, caller memory is
unchanged. -/
def logStreamKernel (res : Int) : Kernel where
  name := "log_stream"
  pre := fun _ _ => true
  exec := fun _ m => .ok (.int res) m
  post := fun _ m v m' => v = .int res ∧ m' = m

/-- A syslog write: the result is the observation, caller memory is unchanged. -/
def syslogKernel (res : Int) : Kernel where
  name := "syslog"
  pre := fun _ _ => true
  exec := fun _ m => .ok (.int res) m
  post := fun _ m v m' => v = .int res ∧ m' = m

/-- Set the log program name; no caller memory changes. -/
def logSetPrognameKernel : Kernel where
  name := "log_set_progname"
  pre := fun args _ => match args with | [_] => true | _ => false
  exec := fun _ m => .ok .undef m
  post := fun _ m v m' => v = .undef ∧ m' = m

/-- Set the log stream; no caller memory changes. -/
def logSetLogfdKernel : Kernel where
  name := "log_set_logfd"
  pre := fun args _ => match args with | [_] => true | _ => false
  exec := fun _ m => .ok .undef m
  post := fun _ m v m' => v = .undef ∧ m' = m

/-- A `login.defs` boolean read. -/
def getdefBoolKernel (key : String) (val : Bool) : Kernel where
  name := "getdef_bool:" ++ key
  pre := fun args _ => match args with | [_] => true | _ => false
  exec := fun _ m => .ok (.int (if val then 1 else 0)) m
  post := fun _ m v m' => v = .int (if val then 1 else 0) ∧ m' = m

/-- A `login.defs` unsigned-long read. -/
def getdefULongKernel (key : String) (val : Nat) : Kernel where
  name := "getdef_ulong:" ++ key
  pre := fun args _ => match args with | [_] => true | _ => false
  exec := fun _ m => .ok (.int (val : Int)) m
  post := fun _ m v m' => v = .int (val : Int) ∧ m' = m

/-- `commonio_open`'s convention: `1` on success, `0` on failure. -/
def subUidOpenKernel (res : Int) : Kernel where
  name := "sub_uid_open"
  pre := fun args _ => match args with | [_] => true | _ => false
  exec := fun _ m => .ok (.int res) m
  post := fun _ m v m' => v = .int res ∧ m' = m ∧ (res = 0 ∨ res = 1)

/-- The file backend is consulted exactly when no NSS handle is configured and
the configured `SUB_UID_COUNT` is non-zero. -/
def wantSubuidFile (h : Option NssHandle) (subUidCount : Nat) : Bool :=
  h.isNone && decide (subUidCount ≠ 0)

/-- The `have_sub_uids` observation: it reads the owner bytes, requires
non-negative endpoints, returns the wrapper's answer as `1`/`0`, and leaves the
heap unchanged. -/
def haveSubUidsKernel (owner : String) (ownerBytes : List UInt8)
    (h : Option NssHandle) (file : FileBackend) : Kernel where
  name := "have_sub_uids"
  pre := fun args m =>
    match args with
    | [.ptr b o, .int start, .int count] =>
        NameAtB m b o ownerBytes && decide (0 ≤ start) && decide (0 ≤ count)
    | _ => false
  exec := fun args m =>
    match args with
    | [.ptr b o, .int start, .int count] =>
        if NameAtB m b o ownerBytes && decide (0 ≤ start) && decide (0 ≤ count) then
          .ok (.int (if haveSubUids h file owner start.toNat count.toNat then 1 else 0)) m
        else .fault .undefinedValue
    | _ => .fault .undefinedValue
  post := fun args m v m' =>
    ∃ (b : Block) (o : Offset) (start count : Nat),
      args = [.ptr b o, .int (start : Int), .int (count : Int)] ∧
        NameAt m b o ownerBytes ∧
        v = .int (if haveSubUids h file owner start count then 1 else 0) ∧ m' = m

/-- The `fstat` success effect: a write of the stat record's bytes. -/
def statEffect (b : Block) : CallEffect :=
  ⟨Footprint.range b 0 statSize, .int 0⟩

/-- The `have_sub_uids` effect: no writes, result `1` on the positive branch. -/
def subidEffect : CallEffect :=
  ⟨Footprint.empty, .int 1⟩

/-! ## Kernel contracts -/

/-- `getuid` meets its contract. -/
theorem getuidKernel_satisfies (c : Credentials) : Kernel.Satisfies (getuidKernel c) := by
  intro args m _
  exact ⟨.int (c.uid : Int), m, rfl, rfl, rfl⟩

/-- `getgid` meets its contract. -/
theorem getgidKernel_satisfies (c : Credentials) : Kernel.Satisfies (getgidKernel c) := by
  intro args m _
  exact ⟨.int (c.gid : Int), m, rfl, rfl, rfl⟩

/-- `get_my_pwent` meets its contract. -/
theorem getMyPwentKernel_satisfies (p : PasswdEntry) (b : Block) (found : Bool) : Kernel.Satisfies (getMyPwentKernel p b found) := by
  intro args m hpre
  match args with
  | [] =>
      cases found with
      | false => exact ⟨.ptr 0 0, m, rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩
      | true =>
          simp [getMyPwentKernel] at hpre
          exact ⟨.ptr b 0, m, rfl,
            Or.inl ⟨rfl, rfl, rfl, passwdAt_of_passwdAtB hpre⟩⟩
  | _ :: _ => simp [getMyPwentKernel] at hpre

private theorem statWrite_size (blk : Alloc) (st : TargetStat) :
    ((blk.writeRange statUidOff (Chunk.encode .u32 (.int (st.uid : Int)))).writeRange
        statGidOff (Chunk.encode .u32 (.int (st.gid : Int)))).size = blk.size := by
  simp [Alloc.writeRange_size]

private theorem writeRange_data_before {blk : Alloc} {off j : Offset} {vals : List MemVal}
    (hj : j < off) :
    (blk.writeRange off vals).data j = blk.data j := by
  apply Alloc.writeRange_out (blk := blk) (off := off) (vals := vals) (j := j)
  rintro ⟨h1, -⟩
  exact absurd h1 (Nat.not_le_of_lt hj)

private theorem writeRange_data_after {blk : Alloc} {off j : Offset} {vals : List MemVal}
    (hlen : vals.length = 4) (hj : off + 4 ≤ j) :
    (blk.writeRange off vals).data j = blk.data j := by
  apply Alloc.writeRange_out (blk := blk) (off := off) (vals := vals) (j := j)
  rintro ⟨-, h2⟩
  rw [hlen] at h2
  exact absurd hj (Nat.not_le_of_lt h2)

private theorem statWrite_data_out {blk : Alloc} {st : TargetStat} {j : Offset}
    (hj : 36 ≤ j) :
    ((blk.writeRange statUidOff (Chunk.encode .u32 (.int (st.uid : Int)))).writeRange
        statGidOff (Chunk.encode .u32 (.int (st.gid : Int)))).data j = blk.data j := by
  have hgidLen : (Chunk.encode .u32 (.int (st.gid : Int))).length = 4 := by
    simp [Chunk.encode, Chunk.encodeInt, Chunk.size]
  have huidLen : (Chunk.encode .u32 (.int (st.uid : Int))).length = 4 := by
    simp [Chunk.encode, Chunk.encodeInt, Chunk.size]
  rw [writeRange_data_after (off := statGidOff) (j := j)
    (vals := Chunk.encode .u32 (.int (st.gid : Int))) hgidLen
    (Nat.le_trans (by decide : statGidOff + 4 ≤ 36) hj)]
  exact writeRange_data_after (off := statUidOff) (j := j)
    (vals := Chunk.encode .u32 (.int (st.uid : Int))) huidLen
    (Nat.le_trans (by decide : statUidOff + 4 ≤ 36) hj)

private theorem statWrite_cells_uid {blk : Alloc} {st : TargetStat} :
    (List.range (Chunk.size .u32)).map
      (fun i => ((blk.writeRange statUidOff (Chunk.encode .u32 (.int (st.uid : Int)))).writeRange
        statGidOff (Chunk.encode .u32 (.int (st.gid : Int)))).data (statUidOff + i)) =
      Chunk.encodeInt .u32 (st.uid : Int) := by
  rw [show Chunk.size .u32 = 4 from rfl]
  apply List.map_congr_left
  intro i hi
  have hi4 : i < 4 := List.mem_range.mp hi
  have hb : statUidOff + i < statGidOff := by
    simpa [statUidOff, statGidOff] using Nat.add_lt_add_left hi4 28
  have hout := writeRange_data_before
    (blk := blk.writeRange statUidOff (Chunk.encode .u32 (.int (st.uid : Int))))
    (off := statGidOff) (vals := Chunk.encode .u32 (.int (st.gid : Int)))
    (j := statUidOff + i) hb
  rw [hout]
  rw [Alloc.writeRange_at blk statUidOff (Chunk.encode .u32 (.int (st.uid : Int))) (i := i) hi4]
  simp only [Chunk.encode, Chunk.encodeInt, Chunk.size, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  rw [List.getElem?_eq_getElem (l := List.range 4) (i := i) (by simpa using hi4)]
  simp

private theorem statWrite_cells_gid {blk : Alloc} {st : TargetStat} :
    (List.range (Chunk.size .u32)).map
      (fun i => ((blk.writeRange statUidOff (Chunk.encode .u32 (.int (st.uid : Int)))).writeRange
        statGidOff (Chunk.encode .u32 (.int (st.gid : Int)))).data (statGidOff + i)) =
      Chunk.encodeInt .u32 (st.gid : Int) := by
  rw [show Chunk.size .u32 = 4 from rfl]
  apply List.map_congr_left
  intro i hi
  have hi4 : i < 4 := List.mem_range.mp hi
  rw [Alloc.writeRange_at (blk.writeRange statUidOff (Chunk.encode .u32 (.int (st.uid : Int))))
    statGidOff (Chunk.encode .u32 (.int (st.gid : Int))) (i := i) hi4]
  simp only [Chunk.encode, Chunk.encodeInt, Chunk.size, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  rw [List.getElem?_eq_getElem (l := List.range 4) (i := i) (by simpa using hi4)]
  simp

private theorem encode_u32_any_undef (x : Int) :
    (Chunk.encodeInt .u32 x).any (fun cell => cell == MemVal.undef) = false := by
  simp [Chunk.encodeInt, Chunk.size, List.any_map]

private theorem statWrite_load_uid {m : Mem} {b : Block} {blk : Alloc} {st : TargetStat}
    (hblk : m.blocks b = some blk) (hsize : statSize ≤ blk.size)
    (hbound : st.uid < 2 ^ 32) :
    (statWrite m b st).load .u32 b statUidOff = .ok (.int (st.uid : Int)) := by
  have hblocks : (statWrite m b st).blocks b =
      some ((blk.writeRange statUidOff (Chunk.encode .u32 (.int (st.uid : Int)))).writeRange
        statGidOff (Chunk.encode .u32 (.int (st.gid : Int)))) := by
    simp [statWrite, hblk]
  have hnot : ¬ statUidOff + Chunk.size .u32 >
      ((blk.writeRange statUidOff (Chunk.encode .u32 (.int (st.uid : Int)))).writeRange
        statGidOff (Chunk.encode .u32 (.int (st.gid : Int)))).size := by
    rw [statWrite_size]
    exact Nat.not_lt.mpr (Nat.le_trans (by decide : statUidOff + Chunk.size .u32 ≤ statSize) hsize)
  have hal : ¬ statUidOff % Chunk.align .u32 ≠ 0 := by
    intro h
    exact h (by decide)
  have hany := encode_u32_any_undef (st.uid : Int)
  have hbound' : (st.uid : Int) < 2 ^ 32 := by exact_mod_cast hbound
  have hcells : (List.range (Chunk.size .u32)).map
      (fun i => ((blk.writeRange statUidOff (Chunk.encode .u32 (.int (st.uid : Int)))).writeRange
        statGidOff (Chunk.encode .u32 (.int (st.gid : Int)))).data (statUidOff + i)) =
      Chunk.encodeInt .u32 (st.uid : Int) := by
    rw [show Chunk.size .u32 = 4 from rfl]
    exact statWrite_cells_uid
  simp only [Mem.load, hblocks]
  rw [if_neg hnot, if_neg hal]
  simp only [hcells]
  rw [hany]
  simp
  rw [decode_encodeInt_u32 (x := (st.uid : Int)) (by omega) hbound']

private theorem statWrite_load_gid {m : Mem} {b : Block} {blk : Alloc} {st : TargetStat}
    (hblk : m.blocks b = some blk) (hsize : statSize ≤ blk.size)
    (hbound : st.gid < 2 ^ 32) :
    (statWrite m b st).load .u32 b statGidOff = .ok (.int (st.gid : Int)) := by
  have hblocks : (statWrite m b st).blocks b =
      some ((blk.writeRange statUidOff (Chunk.encode .u32 (.int (st.uid : Int)))).writeRange
        statGidOff (Chunk.encode .u32 (.int (st.gid : Int)))) := by
    simp [statWrite, hblk]
  have hnot : ¬ statGidOff + Chunk.size .u32 >
      ((blk.writeRange statUidOff (Chunk.encode .u32 (.int (st.uid : Int)))).writeRange
        statGidOff (Chunk.encode .u32 (.int (st.gid : Int)))).size := by
    rw [statWrite_size]
    exact Nat.not_lt.mpr (Nat.le_trans (by decide : statGidOff + Chunk.size .u32 ≤ statSize) hsize)
  have hal : ¬ statGidOff % Chunk.align .u32 ≠ 0 := by
    intro h
    exact h (by decide)
  have hany := encode_u32_any_undef (st.gid : Int)
  have hbound' : (st.gid : Int) < 2 ^ 32 := by exact_mod_cast hbound
  have hcells : (List.range (Chunk.size .u32)).map
      (fun i => ((blk.writeRange statUidOff (Chunk.encode .u32 (.int (st.uid : Int)))).writeRange
        statGidOff (Chunk.encode .u32 (.int (st.gid : Int)))).data (statGidOff + i)) =
      Chunk.encodeInt .u32 (st.gid : Int) := by
    rw [show Chunk.size .u32 = 4 from rfl]
    exact statWrite_cells_gid
  simp only [Mem.load, hblocks]
  rw [if_neg hnot, if_neg hal]
  simp only [hcells]
  rw [hany]
  simp
  rw [decode_encodeInt_u32 (x := (st.gid : Int)) (by omega) hbound']

private theorem statEffect_holds {m : Mem} {b : Block} {blk : Alloc} {st : TargetStat}
    (hblk : m.blocks b = some blk) :
    (statEffect b).Holds m (statWrite m b st) := by
  have hblocks : (statWrite m b st).blocks b =
      some ((blk.writeRange statUidOff (Chunk.encode .u32 (.int (st.uid : Int)))).writeRange
        statGidOff (Chunk.encode .u32 (.int (st.gid : Int)))) := by
    simp [statWrite, hblk]
  have hsize : ((blk.writeRange statUidOff (Chunk.encode .u32 (.int (st.uid : Int)))).writeRange
        statGidOff (Chunk.encode .u32 (.int (st.gid : Int)))).size = blk.size :=
    statWrite_size blk st
  unfold CallEffect.Holds statEffect
  refine ⟨by simp [statWrite], ?_, ?_⟩
  · intro c hc
    by_cases hcb : c = b
    · subst hcb
      exfalso
      apply hc 0
      simp [Footprint.mem_range_iff, statSize]
    · simp [statWrite, hcb]
  · intro l hl
    by_cases hlb : l.block = b
    · subst hlb
      have hoff : ¬ (0 ≤ l.off ∧ l.off < 0 + statSize) := by
        intro hmem
        exact hl (by simpa [Footprint.mem_range_iff] using hmem)
      have hlt : ¬ l.off < statSize := by
        intro hlt
        exact hoff ⟨Nat.zero_le _, hlt⟩
      have hstat : statSize ≤ l.off := Nat.le_of_not_lt hlt
      have hoffge : 36 ≤ l.off :=
        Nat.le_trans (by decide : 36 ≤ statSize) hstat
      have hdata : ((blk.writeRange statUidOff (Chunk.encode .u32 (.int (st.uid : Int)))).writeRange
          statGidOff (Chunk.encode .u32 (.int (st.gid : Int)))).data l.off = blk.data l.off :=
        statWrite_data_out (blk := blk) (st := st) (j := l.off) hoffge
      simp [Mem.cell?, hblocks, hblk, hsize, hdata]
    · simp [Mem.cell?, statWrite, hlb]

/-- `fstat` meets its contract. -/
theorem fstatKernel_satisfies (fd : Nat) (st : TargetStat) (b : Block) (ok : Bool) : Kernel.Satisfies (fstatKernel fd st b ok) := by
  intro args m hpre
  cases args with
  | nil => simp [fstatKernel] at hpre
  | cons a as =>
      cases as with
      | cons b1 bs =>
          cases bs with
          | cons c2 cs => simp [fstatKernel] at hpre
          | nil =>
              cases a with
              | int f =>
                  cases b1 with
                  | ptr blk off' =>
                      cases off' with
                      | zero =>
                          cases ok with
                          | false =>
                              refine ⟨.int (-1), m, ?_, Or.inr ⟨rfl, rfl, rfl⟩⟩
                              simpa [fstatKernel, decide_eq_true_eq, Bool.and_eq_true,
                                and_assoc] using hpre
                          | true =>
                              have hpre' : (0 ≤ f) ∧ (f = (fd : Int)) ∧ (blk = b) ∧
                                  (m.inBounds b 0 statSize = true) ∧
                                  (st.uid < 2 ^ 32) ∧ (st.gid < 2 ^ 32) := by
                                simpa [fstatKernel, Bool.and_eq_true, decide_eq_true_eq,
                                  and_assoc] using hpre
                              obtain ⟨-, -, -, hinb, huid, hgid⟩ := hpre'
                              revert hinb
                              cases hb : m.blocks b with
                              | none =>
                                  intro hinb
                                  simp [Mem.inBounds, hb] at hinb
                              | some blk0 =>
                                  intro hinb
                                  have hsize : statSize ≤ blk0.size := by
                                    simpa [Mem.inBounds, hb, decide_eq_true_eq] using hinb
                                  refine ⟨.int 0, statWrite m b st, ?_,
                                    Or.inl ⟨rfl, rfl, ?_, ?_⟩⟩
                                  · simpa [fstatKernel, decide_eq_true_eq, Bool.and_eq_true,
                                      and_assoc] using hpre
                                  · exact ⟨statWrite_load_uid hb hsize huid,
                                      statWrite_load_gid hb hsize hgid⟩
                                  · exact statEffect_holds hb
                      | succ k => simp [fstatKernel] at hpre
                  | _ => simp [fstatKernel] at hpre
              | _ => simp [fstatKernel] at hpre
      | nil => simp [fstatKernel] at hpre

/-- `open_pidfd` meets its contract. -/
theorem openPidfdKernel_satisfies (res : Int) : Kernel.Satisfies (openPidfdKernel res) := by
  intro args m _
  exact ⟨.int res, m, rfl, rfl, rfl⟩

/-- `samedev_openat` meets its contract. -/
theorem samedevOpenatKernel_satisfies (res : Int) : Kernel.Satisfies (samedevOpenatKernel res) := by
  intro args m _
  exact ⟨.int res, m, rfl, rfl, rfl⟩

/-- `write_full` meets its contract for its two outcomes. -/
theorem writeFullKernel_satisfies (buf : Block) (off count : Nat) (res : Int) (h : res = 0 ∨ res = -1) : Kernel.Satisfies (writeFullKernel buf off count res) := by
  intro args m hpre
  cases args with
  | nil => simp [writeFullKernel] at hpre
  | cons a as =>
      cases as with
      | nil => simp [writeFullKernel] at hpre
      | cons b bs =>
          cases bs with
          | nil => simp [writeFullKernel] at hpre
          | cons c cs =>
              cases cs with
              | cons d ds => simp [writeFullKernel] at hpre
              | nil =>
                  cases a with
                  | undef => simp [writeFullKernel] at hpre
                  | ptr p q => simp [writeFullKernel] at hpre
                  | int fd =>
                      cases b with
                      | undef => simp [writeFullKernel] at hpre
                      | int x => simp [writeFullKernel] at hpre
                      | ptr blk off' =>
                          cases c with
                          | undef => simp [writeFullKernel] at hpre
                          | ptr p q => simp [writeFullKernel] at hpre
                          | int n =>
                              have hcond : (decide (0 ≤ fd) && decide (blk = buf) &&
                                  decide (off' = off) && decide (n = (count : Int)) &&
                                  m.inBounds buf off count) = true := by
                                simpa [writeFullKernel] using hpre
                              have hexec : (writeFullKernel buf off count res).exec
                                  [.int fd, .ptr blk off', .int n] m = .ok (.int res) m := by
                                simp only [writeFullKernel]
                                rw [if_pos hcond]
                              exact ⟨.int res, m, hexec, rfl, rfl, h⟩

/-- `write_full`'s post is not satisfied by an arbitrary result. -/
theorem writeFullKernel_rejects (buf : Block) (off count : Nat) (res : Int) (hne : res ≠ 0) (hne' : res ≠ -1) (m : Mem) : ¬ (writeFullKernel buf off count res).post [.int 0, .ptr buf off, .int (count : Int)] m (.int res) m := by
  intro hp
  simp only [writeFullKernel] at hp
  rcases hp with ⟨-, -, hbad⟩
  rcases hbad with h0 | hm1
  · exact hne h0
  · exact hne' hm1

/-- `close` meets its contract for its two outcomes. -/
theorem closeKernel_satisfies (res : Int) (h : res = 0 ∨ res = -1) : Kernel.Satisfies (closeKernel res) := by
  intro args m _
  exact ⟨.int res, m, rfl, rfl, rfl, h⟩

/-- The log stream meets its contract. -/
theorem logStreamKernel_satisfies (res : Int) : Kernel.Satisfies (logStreamKernel res) := by
  intro args m _
  exact ⟨.int res, m, rfl, rfl, rfl⟩

/-- `log_set_progname` meets its contract. -/
theorem logSetPrognameKernel_satisfies : Kernel.Satisfies logSetPrognameKernel := by
  intro args m _
  exact ⟨.undef, m, rfl, rfl, rfl⟩

/-- `log_set_logfd` meets its contract. -/
theorem logSetLogfdKernel_satisfies : Kernel.Satisfies logSetLogfdKernel := by
  intro args m _
  exact ⟨.undef, m, rfl, rfl, rfl⟩

/-- `SYSLOG` meets its contract. -/
theorem syslogKernel_satisfies (res : Int) : Kernel.Satisfies (syslogKernel res) := by
  intro args m _
  exact ⟨.int res, m, rfl, rfl, rfl⟩

/-- `getdef_bool` meets its contract. -/
theorem getdefBoolKernel_satisfies (key : String) (val : Bool) : Kernel.Satisfies (getdefBoolKernel key val) := by
  intro args m _
  exact ⟨.int (if val then 1 else 0), m, rfl, rfl, rfl⟩

/-- `getdef_ulong` meets its contract. -/
theorem getdefULongKernel_satisfies (key : String) (val : Nat) : Kernel.Satisfies (getdefULongKernel key val) := by
  intro args m _
  exact ⟨.int (val : Int), m, rfl, rfl, rfl⟩

/-- `sub_uid_open` meets its contract for its two outcomes. -/
theorem subUidOpenKernel_satisfies (res : Int) (h : res = 0 ∨ res = 1) : Kernel.Satisfies (subUidOpenKernel res) := by
  intro args m _
  exact ⟨.int res, m, rfl, rfl, rfl, h⟩

/-- The file backend is wanted exactly when no NSS handle is configured and the
count is non-zero. -/
theorem wantSubuidFile_eq_true {h : Option NssHandle} {c : Nat} : wantSubuidFile h c = true ↔ h = none ∧ c ≠ 0 := by
  cases h with
  | none => simp [wantSubuidFile]
  | some hh => simp [wantSubuidFile]

/-- An NSS handle disables the file backend. -/
theorem wantSubuidFile_nss_false {hh : NssHandle} {c : Nat} : wantSubuidFile (some hh) c = false := by
  simp [wantSubuidFile]

/-- A zero count disables the file backend. -/
theorem wantSubuidFile_zero_false {h : Option NssHandle} : wantSubuidFile h 0 = false := by
  simp [wantSubuidFile]

/-- `have_sub_uids` meets its contract. -/
theorem haveSubUidsKernel_satisfies (owner : String) (ownerBytes : List UInt8) (h : Option NssHandle) (file : FileBackend) : Kernel.Satisfies (haveSubUidsKernel owner ownerBytes h file) := by
  intro args m hpre
  cases args with
  | nil => simp [haveSubUidsKernel] at hpre
  | cons a as =>
      cases as with
      | nil => simp [haveSubUidsKernel] at hpre
      | cons b bs =>
          cases bs with
          | nil => simp [haveSubUidsKernel] at hpre
          | cons c cs =>
              cases cs with
              | cons d ds => simp [haveSubUidsKernel] at hpre
              | nil =>
                  cases a with
                  | undef => simp [haveSubUidsKernel] at hpre
                  | int x => simp [haveSubUidsKernel] at hpre
                  | ptr blk off' =>
                      cases b with
                      | undef => simp [haveSubUidsKernel] at hpre
                      | ptr p q => simp [haveSubUidsKernel] at hpre
                      | int start =>
                          cases c with
                          | undef => simp [haveSubUidsKernel] at hpre
                          | ptr p q => simp [haveSubUidsKernel] at hpre
                          | int count =>
                              have hcond : (NameAtB m blk off' ownerBytes && decide (0 ≤ start) &&
                                  decide (0 ≤ count)) = true := by
                                simpa [haveSubUidsKernel] using hpre
                              have hexec : (haveSubUidsKernel owner ownerBytes h file).exec
                                  [.ptr blk off', .int start, .int count] m =
                                    .ok (.int (if haveSubUids h file owner start.toNat count.toNat then 1 else 0)) m := by
                                simp only [haveSubUidsKernel]
                                rw [if_pos hcond]
                              simp only [haveSubUidsKernel, Bool.and_eq_true, and_assoc,
                                decide_eq_true_eq] at hpre
                              refine ⟨.int (if haveSubUids h file owner start.toNat count.toNat then 1 else 0),
                                m, hexec, ?_⟩
                              refine ⟨blk, off', start.toNat, count.toNat, ?_,
                                nameAt_of_nameAtB hpre.1, rfl, rfl⟩
                              simp [Int.toNat_of_nonneg hpre.2.1,
                                Int.toNat_of_nonneg hpre.2.2]

/-- The kernel's `.int 1` result is the wrapper's positive answer. -/
theorem haveSubUidsKernel_true {owner : String} {ownerBytes : List UInt8} {h : Option NssHandle} {file : FileBackend} {b : Block} {o : Offset} {start count : Nat} {m : Mem} (hpost : (haveSubUidsKernel owner ownerBytes h file).post [.ptr b o, .int (start : Int), .int (count : Int)] m (.int 1) m) : haveSubUids h file owner start count = true := by
  simp only [haveSubUidsKernel] at hpost
  rcases hpost with ⟨b', o', s, c, hargs, -, hv, -⟩
  simp only [List.cons.injEq, and_true, Val.int.injEq] at hargs
  obtain ⟨-, hs, hc⟩ := hargs
  have hs' : s = start := by omega
  have hc' : c = count := by omega
  subst s
  subst c
  split at hv
  · assumption
  · simp at hv

/-- The interval theorem at the kernel boundary. -/
theorem haveSubUidsKernel_positive {owner : String} {ownerBytes : List UInt8} {h : Option NssHandle} {file : FileBackend} {snap : IdentitySnapshot} {start count : Nat} {b : Block} {o : Offset} {m : Mem} (hns : ∀ hh, h = some hh → hh.Sound) (hf : file.Sound snap) (howner : owner ∈ snap.names) (hpost : (haveSubUidsKernel owner ownerBytes h file).post [.ptr b o, .int (start : Int), .int (count : Int)] m (.int 1) m) : (∃ hh, h = some hh ∧ ∀ u, InRange start count u → hh.permits owner u) ∨ (∀ u, InRange start count u → ∃ d ∈ file.rows, OwnerResolves snap d ∧ InRange d.start d.count u) := by
  exact haveSubUids_positive hns hf howner (haveSubUidsKernel_true hpost)

/-! ## The identity/target guard -/

/-- `newuidmap`'s identity/target check as a proposition: real uid vs `pw_uid`;
real gid vs `pw_gid` unless `GRANT_AUX_GROUP_SUBIDS`; `pw_uid` vs `st_uid`; real
gid vs `st_gid`. -/
def GuardOk (c : Credentials) (p : PasswdEntry) (st : TargetStat) (grantAux : Bool) : Prop :=
  c.uid = p.uid ∧ (grantAux = true ∨ c.gid = p.gid) ∧ p.uid = st.uid ∧ c.gid = st.gid

/-- The guard holds exactly when none of the four rejections applies. -/
theorem guardOk_iff {c : Credentials} {p : PasswdEntry} {st : TargetStat} {grantAux : Bool} : GuardOk c p st grantAux ↔ ¬ (c.uid ≠ p.uid ∨ (grantAux = false ∧ c.gid ≠ p.gid) ∨ p.uid ≠ st.uid ∨ c.gid ≠ st.gid) := by
  unfold GuardOk
  constructor
  · intro h hneg
    rcases h with ⟨hA, hBC, hD, hE⟩
    rcases hneg with hA' | (⟨hg, hC'⟩ | hD' | hE')
    · exact hA' hA
    · rcases hBC with hB | hC
      · rw [hB] at hg
        exact Bool.noConfusion hg
      · exact hC' hC
    · exact hD' hD
    · exact hE' hE
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply Classical.byContradiction
      intro hA
      exact h (Or.inl hA)
    · by_cases hB : grantAux = true
      · exact Or.inl hB
      · right
        apply Classical.byContradiction
        intro hC
        have hg : grantAux = false := by cases grantAux <;> simp_all
        exact h (Or.inr (Or.inl ⟨hg, hC⟩))
    · apply Classical.byContradiction
      intro hD
      exact h (Or.inr (Or.inr (Or.inl hD)))
    · apply Classical.byContradiction
      intro hE
      exact h (Or.inr (Or.inr (Or.inr hE)))

/-- A uid disagreement rejects. -/
theorem guard_rejects_uid {c : Credentials} {p : PasswdEntry} {st : TargetStat} {grantAux : Bool} (h : c.uid ≠ p.uid) : ¬ GuardOk c p st grantAux := by
  intro hg
  exact h hg.1

/-- A gid disagreement rejects without the aux-group bypass. -/
theorem guard_rejects_gid {c : Credentials} {p : PasswdEntry} {st : TargetStat} (h : c.gid ≠ p.gid) : ¬ GuardOk c p st false := by
  intro hg
  rcases hg with ⟨-, hg2, -⟩
  rcases hg2 with hf | hgd
  · exact Bool.noConfusion hf
  · exact h hgd

/-- A passwd/target uid disagreement rejects. -/
theorem guard_rejects_target_uid {c : Credentials} {p : PasswdEntry} {st : TargetStat} {grantAux : Bool} (h : p.uid ≠ st.uid) : ¬ GuardOk c p st grantAux := by
  intro hg
  exact h hg.2.2.1

/-- A target gid disagreement rejects. -/
theorem guard_rejects_target_gid {c : Credentials} {p : PasswdEntry} {st : TargetStat} {grantAux : Bool} (h : c.gid ≠ st.gid) : ¬ GuardOk c p st grantAux := by
  intro hg
  exact h hg.2.2.2

/-- The aux-group bypass accepts a `pw_gid` mismatch; the other three conjuncts
still hold. -/
theorem guard_accepts_aux_gid {c : Credentials} {p : PasswdEntry} {st : TargetStat} (hu : c.uid = p.uid) (htu : p.uid = st.uid) (htg : c.gid = st.gid) : GuardOk c p st true := by
  exact ⟨hu, Or.inl rfl, htu, htg⟩

/-! ## Verified call targets and the effectful step -/

/-- The `fstat` call target; its contract travels with it. -/
def fstatVerified (fd : Nat) (st : TargetStat) (b : Block) (ok : Bool) : VerifiedKernel :=
  ⟨fstatKernel fd st b ok, fstatKernel_satisfies fd st b ok⟩

/-- The `have_sub_uids` call target; its contract travels with it. -/
def haveSubUidsVerified (owner : String) (ownerBytes : List UInt8)
    (h : Option NssHandle) (file : FileBackend) : VerifiedKernel :=
  ⟨haveSubUidsKernel owner ownerBytes h file,
    haveSubUidsKernel_satisfies owner ownerBytes h file⟩

/-- The `fstat` call's step: the two ids are written within `range b 0 statSize`,
the result is bound, and the caller resumes. -/
def FstatStep (env : Env) (m : Mem) (k : Cont) (dest : Option VarName)
    (fd : Nat) (st : TargetStat) (b : Block) : Prop :=
  ∃ m', (fstatKernel fd st b true).exec [.int (fd : Int), .ptr b 0] m = .ok (.int 0) m' ∧
    (fstatKernel fd st b true).post [.int (fd : Int), .ptr b 0] m (.int 0) m' ∧
    (statEffect b).Holds m m' ∧
    Step ⟨env, m, .extern (fstatVerified fd st b true) [.const (.int (fd : Int)) .u64, .const (.ptr b 0) (.ptr .void)] dest, k⟩
      (finish (bindDest env dest (.int 0)) m' k)

/-- The `have_sub_uids` call's step: the answer `1` is bound with no writes, and
the caller resumes. -/
def HaveSubUidsStep (env : Env) (m : Mem) (k : Cont) (dest : Option VarName)
    (owner : String) (ownerBytes : List UInt8) (h : Option NssHandle)
    (file : FileBackend) (b : Block) : Prop :=
  ∃ m', (haveSubUidsKernel owner ownerBytes h file).exec [.ptr b 0, .int 100, .int 2] m = .ok (.int 1) m' ∧
    (haveSubUidsKernel owner ownerBytes h file).post [.ptr b 0, .int 100, .int 2] m (.int 1) m' ∧
    subidEffect.Holds m m' ∧
    Step ⟨env, m, .extern (haveSubUidsVerified owner ownerBytes h file) [.const (.ptr b 0) (.ptr .u8), .const (.int 100) .u64, .const (.int 2) .u64] dest, k⟩
      (finish (bindDest env dest (.int 1)) m' k)

/-- The effectful rule used by this item's two call contracts: the `fstat` write
and the read-only `have_sub_uids` call both step under their declared effects. -/
theorem effectful_calls_step {env : Env} {m : Mem} {k : Cont} {dest : Option VarName}
    {fd : Nat} {st : TargetStat} {b : Block} {owner : String} {ownerBytes : List UInt8} {h : Option NssHandle} {file : FileBackend}
    (hstArgs : evalExprs env m [.const (.int (fd : Int)) .u64, .const (.ptr b 0) (.ptr .void)] = .ok [.int (fd : Int), .ptr b 0])
    (hstPre : (fstatKernel fd st b true).pre [.int (fd : Int), .ptr b 0] m = true)
    (hsubArgs : evalExprs env m [.const (.ptr b 0) (.ptr .u8), .const (.int 100) .u64, .const (.int 2) .u64] = .ok [.ptr b 0, .int 100, .int 2])
    (hsubPre : (haveSubUidsKernel owner ownerBytes h file).pre [.ptr b 0, .int 100, .int 2] m = true)
    (hpos : haveSubUids h file owner 100 2 = true) :
    FstatStep env m k dest fd st b ∧ HaveSubUidsStep env m k dest owner ownerBytes h file b := by
  constructor
  · have hpost : ∀ v m', (fstatKernel fd st b true).post
        [.int (fd : Int), .ptr b 0] m v m' →
        v = (statEffect b).result ∧ (statEffect b).Holds m m' := by
      intro v m' hp
      rcases hp with ⟨-, hv, -, he⟩ | ⟨hfalse, -, -⟩
      · exact ⟨by simpa [statEffect] using hv, he⟩
      · simp at hfalse
    obtain ⟨m', hexec, hp, he, hstep⟩ :=
      extern_step_effect (kd := fstatVerified fd st b true)
        (args := [.const (.int (fd : Int)) .u64, .const (.ptr b 0) (.ptr .void)])
        (dest := dest) (k := k) (vs := [.int (fd : Int), .ptr b 0])
        (e := statEffect b) hstArgs hstPre hpost
    exact ⟨m', hexec, hp, he, hstep⟩
  · have hpost : ∀ v m', (haveSubUidsKernel owner ownerBytes h file).post
        [.ptr b 0, .int 100, .int 2] m v m' →
        v = subidEffect.result ∧ subidEffect.Holds m m' := by
      intro v m' hp
      rcases hp with ⟨b', o', start, count, hargs, -, hv, hm⟩
      simp only [List.cons.injEq, and_true, Val.int.injEq] at hargs
      obtain ⟨-, hs, hc⟩ := hargs
      have hs' : start = 100 := by omega
      have hc' : count = 2 := by omega
      subst hs'
      subst hc'
      subst hm
      exact ⟨by simp [subidEffect, hv, hpos],
        ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩
    obtain ⟨m', hexec, hp, he, hstep⟩ :=
      extern_step_effect (kd := haveSubUidsVerified owner ownerBytes h file)
        (args := [.const (.ptr b 0) (.ptr .u8), .const (.int 100) .u64,
          .const (.int 2) .u64])
        (dest := dest) (k := k) (vs := [.ptr b 0, .int 100, .int 2])
        (e := subidEffect) hsubArgs hsubPre hpost
    exact ⟨m', hexec, hp, he, hstep⟩

end Sealean.Newuidmap
