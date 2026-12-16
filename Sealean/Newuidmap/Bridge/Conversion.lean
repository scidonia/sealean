/-
The conversion pilot's measured gap: seven kernel-checked facts about the
emitted source program, the extern layer and the registered conversion
contract.

The emitted translation unit is the JSON reader's, and holds no conversion
function, so `a2i` has no return in the bridge's vocabulary. The source
execution has no address for a register local, so the `a2i` call sites stop at
`&v`. The extern layer gives `strtoumax` a signature and no transition, so a
`strtoumax` call step can only fault. The registered contract is base-10 only
in both halves and its dispatch yields nothing at base 0, and the source layer
projects only the heap out of the contract world, so `errno` is not observable.
-/
import Sealean.Newuidmap.Bridge.Interface
import Sealean.C.Source.Program
import Sealean.C.Source.Theorem
import Sealean.C.Source.ExternStep
import Sealean.Semantics.ExternString
import Sealean.Newuidmap.Conversion
import Sealean.C.Source.Admission.Exec
import Sealean.C.Source.Admission.Reconcile
import Sealean.Newuidmap.Bridge.Pinned

set_option maxRecDepth 1000000

namespace Sealean.Newuidmap.Bridge

open Sealean.C.Source
open Sealean.C.Obj
open Sealean.C.Source.Admission

/-! ## The emitted program holds no conversion function -/

/-- The emitted translation unit has no conversion function, and `a2i` never
returns on it: the conversion chain is not a function of the emitted program. -/
theorem shippedProgram_no_conversion (args : List Val) (m : Mem)
    (r : SourceResult) :
    programLookup shippedProgram "a2i" = none ∧
      programLookup shippedProgram "strtou_noneg" = none ∧
      programLookup shippedProgram "strtou_" = none ∧
      programLookup shippedProgram "strtoi_" = none ∧
      programLookup shippedProgram "strtoumax" = none ∧
      ¬ CReturns shippedProgram "a2i" args m r := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨f, hf, -⟩
  have h : Program.lookup shippedProgram "a2i" = none := by decide
  rw [h] at hf
  cases hf

/-! ## The extern layer -/

/-- `strtoumax` has a registered signature and no transition: the extern
transition table has one entry (`memcpy`), and every other name faults. -/
theorem extern_layer_strtoumax :
    libSig "strtoumax" = some ([.objPtr, .objPtr, .size], .u64) ∧
      (∀ (name : String), name ≠ "memcpy" → ∀ (m : Mem) (vs : List Val),
        externExec name m vs = .error .undefinedValue) := by
  constructor
  · decide
  · intro name h m vs
    simp [externExec, h]

/-- A state at a `strtoumax` call can only fault: no continuation ever reads a
parse result from the call. -/
theorem sStep_strtoumax_externCall {env : Env} {m : Mem} {p : Program}
    {retTy : STy} {args : List SExpr} {dest : Option (VarName × STy)}
    {k : SCont} {o : SOutcome}
    (h : SStep ⟨env, m, p, retTy, .externCall "strtoumax" args dest, k⟩ o) :
    ∃ f : Fault, o = .fault f := by
  have hs := extern_layer_strtoumax.1
  have hex : ∃ f : Fault, externCallExec env m "strtoumax" args = .error f := by
    simp only [externCallExec, hs]
    cases hh : evalLibArgs env m args [.objPtr, .objPtr, .size] with
    | error f => exact ⟨f, rfl⟩
    | ok vs =>
        exact ⟨.undefinedValue,
          extern_layer_strtoumax.2 "strtoumax" (by decide) m vs⟩
  obtain ⟨f, hf⟩ := hex
  cases h with
  | externOk _ hx _ _ => rw [hx] at hf; cases hf
  | externCallFault _ _ => exact ⟨_, rfl⟩
  | externDestCastFault _ _ _ => exact ⟨_, rfl⟩
  | externUnresolved _ => exact ⟨_, rfl⟩

/-! ## The registered contract is base-10 only -/

/-- The registered `strtoumax` row covers neither half of a base-0 call: its
precondition and both postcondition branches require the base-10 argument. -/
theorem strtoumax_contract_base_zero (w w' : Sealean.Extern.World) (v : Val)
    (b : Block) (o : Offset) (eb : Block) (eo : Offset) :
    Sealean.Extern.strtoPre w [.ptr b o, .ptr eb eo, .int 0] = false ∧
      ¬ Sealean.Extern.strtoumaxPost w [.ptr b o, .ptr eb eo, .int 0] w' v := by
  constructor
  · simp [Sealean.Extern.strtoPre]
  · intro h
    rcases h with ⟨_, _, _, _, _, _, _, hargs, _⟩ |
      ⟨_, _, _, _, _, _, _, hargs, _⟩
    · exact absurd hargs (by simp)
    · exact absurd hargs (by simp)

/-- The contract dispatch, not only the predicates, yields nothing at base 0. -/
theorem contractCall_strtoumax_base_zero (w : Sealean.Extern.World)
    (b : Block) (o : Offset) (eb : Block) (eo : Offset) :
    contractCall Sealean.Extern.strtoumaxContract w
      [.ptr b o, .ptr eb eo, .int 0] = none := by
  simp [contractCall, Sealean.Extern.strtoumaxContract,
    Sealean.Extern.strtoumaxCore, Sealean.Extern.Core.toContract,
    Sealean.Extern.strtoPre]

/-- The source layer's extern projection forgets `errno`: every
contract-dispatched result reaches the execution heap through `memOfWorld`,
which reads only `mem`. -/
theorem memOfWorld_errno_blind (w : Sealean.Extern.World)
    (e : Option Sealean.Extern.Errno) :
    memOfWorld { w with errno := e } = memOfWorld w := by
  rfl

/-! ## A local has no address -/

/-- A register local has no address in the source execution: `evalAddr` on a
variable faults `addressOfLocal`, so an address-taken scalar local stops a run. -/
theorem evalAddr_local_faults (env : Env) (m : Mem) (x : VarName) (t : STy) :
    Sealean.C.Source.evalAddr env m (.var x t) = .error .addressOfLocal := by
  rfl

/-! ## Base-0 conversion contracts -/

/-- Canonical byte-to-char map: UInt8 b ↦ Char.ofNat b.toNat. -/
def bytesToChars (s : List UInt8) : List Char :=
  s.map (fun b => Char.ofNat b.toNat)

/-- Byte-level accepted grammar: the existing accepted grammar on the canonical
byte→char map. No duplicate byte grammar is introduced. -/
def ByteDenotes (s : List UInt8) (v : Nat) : Prop :=
  Sealean.Newuidmap.Denotes (bytesToChars s) v

def ByteAccepts (s : List UInt8) (lo hi v : Nat) : Prop :=
  Sealean.Newuidmap.Accepts (bytesToChars s) lo hi v

/-- A scanned base-0 numeral over C-string bytes: consumed byte count k is the
difference between the byte length and the returned unparsed suffix length. -/
def Base0ScanAt (s : List UInt8) (sg : Sealean.Newuidmap.Sign)
    (mag k : Nat) : Prop :=
  ∃ rest : List Char,
    Sealean.Newuidmap.scanSignedNum (bytesToChars s) =
      some ⟨sg, mag, rest⟩ ∧
    k = s.length - rest.length

/-- Extern precondition for base-0 strtoumax/strtoimax: well-formed world,
three arguments `(s, &end, 0)`, non-null string/end pointers, an aligned
writable 8-byte end cell. -/
def Base0Pre (w : Sealean.Extern.World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr b _, .ptr eb eo, .int 0] =>
         decide (b ≠ 0) && decide (eb ≠ 0) &&
           w.mem.inBounds eb eo 8 && w.mem.writable eb eo 8 &&
           decide (eo % 8 = 0)
     | _ => false)

/-- The exact return effect: endptr store succeeds and the only world fields
changed are `mem` (to the post-store heap) and `errno`. -/
def Base0End (w w' : Sealean.Extern.World) (eb : Block) (eo : Offset)
    (p : Val) (errno : Option Sealean.Extern.Errno) : Prop :=
  ∃ m' : Sealean.Mem,
    w.mem.store .ptr eb eo p = .ok m' ∧
      w' = { w with mem := m', errno := errno }

/-- Unsigned base-0 result and overflow flag. `true` means ERANGE saturation.
On magnitude overflow the C unsigned result saturates to ULONG_MAX regardless
of sign; on non-overflow minus the modular negation is in [1, ULONG_MAX]. -/
def strtoumaxBase0Value (sg : Sealean.Newuidmap.Sign) (mag : Nat) :
    Int × Bool :=
  if Sealean.Newuidmap.convU64Max < mag then
    ((Sealean.Newuidmap.convU64Max : Int), true)
  else if sg = .minus ∧ 0 < mag then
    (((2 ^ 64 - mag : Nat) : Int), false)
  else ((mag : Int), false)

/-- Signed 64-bit base-0 result and overflow flag. Positive overflow saturates
to INTMAX_MAX (2^63-1); negative overflow saturates to INTMAX_MIN (-2^63). -/
def strtoimaxBase0Value (sg : Sealean.Newuidmap.Sign) (mag : Nat) :
    Int × Bool :=
  if sg = .minus then
    if mag ≤ 2 ^ 63 then ((-(mag : Int)), false)
    else ((-((2 ^ 63 : Nat) : Int)), true)
  else
    if mag ≤ Sealean.Extern.imaxValue then ((mag : Int), false)
    else ((Sealean.Extern.imaxValue : Int), true)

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

structure ByteRowInputs where
  upper : List UInt8
  lower : List UInt8
  count : List UInt8

def ByteRowInputs.toChars (i : ByteRowInputs) :
    Sealean.Newuidmap.RowInputs :=
  ⟨bytesToChars i.upper, bytesToChars i.lower, bytesToChars i.count⟩

def parseRowsBytes (is : List ByteRowInputs) :
    Option (List Sealean.Newuidmap.ParsedRow) :=
  Sealean.Newuidmap.parseRows (is.map ByteRowInputs.toChars)

/-- Concrete base-0 fixture heap: block 1 holds string s plus NUL, block 2 is
an 8-byte writable end cell, next identity 3. -/
def base0FixtureMem (s : List UInt8) : Sealean.Mem :=
  { blocks := fun b =>
      if b = 1 then some (Sealean.Extern.stringBlock s)
      else if b = 2 then some (Alloc.fresh 8)
      else none
    next := 3 }

def base0FixtureWorld (s : List UInt8) : Sealean.Extern.World :=
  { Sealean.Extern.World.empty with mem := base0FixtureMem s }

/-! ## Private helpers for the byte-level proofs -/

private theorem byte_map_getD (bs : List UInt8) (i : Nat) :
    (bs.map (fun b => MemVal.byte b)).getD i (.byte 0) =
      MemVal.byte (bs.getD i 0) := by
  induction bs generalizing i with
  | nil => cases i <;> rfl
  | cons b bs ih =>
      cases i with
      | zero => rfl
      | succ k =>
          simp only [List.map_cons, List.getD_cons_succ]
          exact ih k

private theorem witnessState_cell_upper (i : Nat) :
    witnessState.world.mem.cell? witnessArgUpperBlock i =
      if i < 5 then
        some (.byte ((([49, 48, 48, 48] : List UInt8) ++ [0]).getD i 0))
      else none := by
  have hblk : witnessState.world.mem.blocks witnessArgUpperBlock =
      some ({ size := 5, data := fun i => ((([49, 48, 48, 48] : List UInt8) ++ [0]).map MemVal.byte).getD i (.byte 0), writable := fun _ => true } : Alloc) := by
    rfl
  unfold Mem.cell?
  rw [hblk]
  simp only [byte_map_getD]

private theorem witnessState_cell_lower (i : Nat) :
    witnessState.world.mem.cell? witnessArgLowerBlock i =
      if i < 7 then
        some (.byte ((([49, 48, 48, 48, 48, 48] : List UInt8) ++ [0]).getD i 0))
      else none := by
  have hblk : witnessState.world.mem.blocks witnessArgLowerBlock =
      some ({ size := 7, data := fun i => ((([49, 48, 48, 48, 48, 48] : List UInt8) ++ [0]).map MemVal.byte).getD i (.byte 0), writable := fun _ => true } : Alloc) := by
    rfl
  unfold Mem.cell?
  rw [hblk]
  simp only [byte_map_getD]

private theorem witnessState_cell_count (i : Nat) :
    witnessState.world.mem.cell? witnessArgCountBlock i =
      if i < 2 then
        some (.byte ((([49] : List UInt8) ++ [0]).getD i 0))
      else none := by
  have hblk : witnessState.world.mem.blocks witnessArgCountBlock =
      some ({ size := 2, data := fun i => ((([49] : List UInt8) ++ [0]).map MemVal.byte).getD i (.byte 0), writable := fun _ => true } : Alloc) := by
    rfl
  unfold Mem.cell?
  rw [hblk]
  simp only [byte_map_getD]

private theorem cstringAt_eq_target {m : Mem} {b : Block} {s target : List UInt8}
    (h : Sealean.Extern.CStringAt m b 0 s)
    (hcell : ∀ i, m.cell? b i =
      if i < target.length + 1 then
        some (.byte ((target ++ [0]).getD i 0))
      else none)
    (hpos : ∀ i, i < target.length → target.getD i 0 ≠ 0) :
    s = target := by
  unfold Sealean.Extern.CStringAt Sealean.Extern.CStringAtB at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hmemB, hnulB⟩ := h
  have hmem := Sealean.Extern.memBytesEqB_eq.mp hmemB
  simp only [decide_eq_true_eq] at hnulB
  rw [Nat.zero_add, hcell s.length] at hnulB
  have hlt : s.length < target.length + 1 := by
    by_cases hge : s.length < target.length + 1
    · exact hge
    · rw [if_neg hge] at hnulB
      cases hnulB
  have hlen_le : s.length ≤ target.length := Nat.lt_succ_iff.mp hlt
  have hlen : s.length = target.length := by
    by_cases hlt' : s.length < target.length
    · exfalso
      rw [if_pos (Nat.lt_succ_of_lt hlt')] at hnulB
      rw [Sealean.Extern.getD_append_left target [0] hlt'] at hnulB
      simp only [Option.some.injEq, MemVal.byte.injEq] at hnulB
      exact hpos s.length hlt' hnulB
    · omega
  apply List.ext_getElem
  · exact hlen
  · intro i h1 h2
    have hi : i < target.length := by simpa [hlen] using h1
    have hcell_i := hmem i h1
    rw [Nat.zero_add, hcell i, if_pos (Nat.lt_succ_of_lt hi)] at hcell_i
    simp only [Option.some.injEq, MemVal.byte.injEq] at hcell_i
    rw [Sealean.Extern.getD_append_left target [0] hi] at hcell_i
    have hsi : s.getD i 0 = s[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
      rfl
    have hti : target.getD i 0 = target[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
      rfl
    rw [← hsi, ← hti]
    exact hcell_i.symm

private theorem mem_store_blocks_other {m m' : Mem} {c : Chunk} {b : Block}
    {o : Offset} {v : Val} (h : m.store c b o v = .ok m') {x : Block}
    (hx : x ≠ b) : m'.blocks x = m.blocks x := by
  unfold Mem.store at h
  cases hb : m.blocks b with
  | none => simp [hb] at h
  | some blk =>
      rw [hb] at h
      by_cases h1 : o + c.size > blk.size
      · simp [h1] at h
      · by_cases h2 : o % c.align ≠ 0
        · simp [h1, h2] at h
        · by_cases h3 : (!blk.canWrite o c.size) = true
          · simp [h1, h2, h3] at h
          · have h3f : (!blk.canWrite o c.size) = false := by
              cases hcw : (!blk.canWrite o c.size) <;> simp_all
            simp only [h1, h2, h3f, Bool.false_eq_true, ite_false,
              Except.ok.injEq] at h
            rw [← h]
            simp [hx]

private theorem mem_store_cell_other {m m' : Mem} {c : Chunk} {b : Block}
    {o : Offset} {v : Val} (h : m.store c b o v = .ok m') {x : Block}
    (hx : x ≠ b) (y : Offset) : m'.cell? x y = m.cell? x y := by
  rw [Mem.cell?, Mem.cell?, mem_store_blocks_other h hx]

private theorem witnessErrnoAlloc_blocks :
    witnessState.world.mem.blocks Sealean.Extern.errnoBlock =
      some ({ size := 4, data := fun i => (List.replicate 4 (MemVal.byte (0 : UInt8))).getD i (MemVal.byte 0), writable := fun _ => true } : Alloc) := by
  rfl

private theorem writeErrno_ok_witness {m : Mem} {eff : Block → Offset → Option OTy}
    (hblocks : m.blocks errnoCellBlock =
      some ({ size := 4, data := fun i => (List.replicate 4 (MemVal.byte (0 : UInt8))).getD i (MemVal.byte 0), writable := fun _ => true } : Alloc)) :
    ∃ obj', writeErrno { mem := m, eff := eff } none = .ok obj' := by
  cases hw : writeErrno { mem := m, eff := eff } none with
  | ok obj' => exact ⟨obj', rfl⟩
  | error f =>
      exfalso
      unfold writeErrno storeScalar at hw
      simp only [chunkOf?, errnoCodeOf] at hw
      unfold Mem.store at hw
      rw [hblocks] at hw
      simp [Chunk.size, Chunk.align, Alloc.canWrite, List.range] at hw

private theorem base0Posts_of_witness_exact
    {args : List Val} {w' : Sealean.Extern.World} {v : Val}
    {b : Block} {target : List UInt8} {N K : Nat}
    (hargs : args = [.ptr b 0, .ptr witnessSelfmapRangeBlock 0, .int 0])
    (hC : Sealean.Extern.CStringAt witnessState.world.mem b 0 target)
    (hcell : ∀ i, witnessState.world.mem.cell? b i =
      if i < target.length + 1 then
        some (.byte ((target ++ [0]).getD i 0))
      else none)
    (hpos : ∀ i, i < target.length → target.getD i 0 ≠ 0)
    (hscanTarget : Sealean.Newuidmap.scanSignedNum (bytesToChars target) =
      some ⟨Sealean.Newuidmap.Sign.none, N, []⟩)
    (hscanEq : witnessBase0Scan target = some (N, K))
    (hK : K = target.length)
    (hvalU : strtoumaxBase0Value Sealean.Newuidmap.Sign.none N = ((N : Int), false))
    (hvalI : strtoimaxBase0Value Sealean.Newuidmap.Sign.none N = ((N : Int), false))
    (h : WitnessBase0Post witnessState.world args w' v) :
    StrtoumaxBase0Post witnessState.world args w' v ∧
    StrtoimaxBase0Post witnessState.world args w' v := by
  obtain ⟨b', eb, o, eo, s, val, cnt, m', hargs', hCs, hscanW, hv, hstore, hw'⟩ := h
  rw [hargs] at hargs'
  rw [List.cons.injEq] at hargs'
  obtain ⟨hptr1, htail1⟩ := hargs'
  simp only [Val.ptr.injEq] at hptr1
  obtain ⟨hb', ho⟩ := hptr1
  rw [List.cons.injEq] at htail1
  obtain ⟨hptr2, htail2⟩ := htail1
  simp only [Val.ptr.injEq] at hptr2
  obtain ⟨heb, heo⟩ := hptr2
  have hb2 : b' = b := hb'.symm
  have ho2 : o = 0 := ho.symm
  have heb2 : eb = witnessSelfmapRangeBlock := heb.symm
  have heo2 : eo = 0 := heo.symm
  subst b'; subst o; subst eb; subst eo
  have hsb : s = target := cstringAt_eq_target hCs hcell hpos
  rw [hsb] at hscanW
  rw [hscanEq] at hscanW
  simp only [Option.some.injEq, Prod.mk.injEq] at hscanW
  obtain ⟨hvalEq, hcntEq⟩ := hscanW
  subst hvalEq; subst hcntEq
  have hv' : v = .int (N : Int) := by simpa using hv
  have hEndU : Base0End witnessState.world w' witnessSelfmapRangeBlock 0
      (.ptr b (0 + K))
      (if (strtoumaxBase0Value Sealean.Newuidmap.Sign.none N).2 then
        some Sealean.Extern.Errno.erange else witnessState.world.errno) := by
    rw [hvalU]
    simp only [Bool.false_eq_true, ite_false]
    unfold Base0End
    refine ⟨m', hstore, ?_⟩
    rw [hw']
  have hEndI : Base0End witnessState.world w' witnessSelfmapRangeBlock 0
      (.ptr b (0 + K))
      (if (strtoimaxBase0Value Sealean.Newuidmap.Sign.none N).2 then
        some Sealean.Extern.Errno.erange else witnessState.world.errno) := by
    rw [hvalI]
    simp only [Bool.false_eq_true, ite_false]
    unfold Base0End
    refine ⟨m', hstore, ?_⟩
    rw [hw']
  constructor
  · unfold StrtoumaxBase0Post
    refine ⟨b, witnessSelfmapRangeBlock, 0, 0, target, hargs, hC, Or.inr ?_⟩
    refine ⟨Sealean.Newuidmap.Sign.none, N, K, ⟨[], hscanTarget, ?_⟩, ?_, hEndU⟩
    · rw [hK]; simp
    · rw [hvalU]; exact hv'
  · unfold StrtoimaxBase0Post
    refine ⟨b, witnessSelfmapRangeBlock, 0, 0, target, hargs, hC, Or.inr ?_⟩
    refine ⟨Sealean.Newuidmap.Sign.none, N, K, ⟨[], hscanTarget, ?_⟩, ?_, hEndI⟩
    · rw [hK]; simp
    · rw [hvalI]; exact hv'

/-! ## Base-0 conversion theorem signatures -/

theorem byteDenotes_iff_denotes (s : List UInt8) (v : Nat) :
    ByteDenotes s v ↔ Sealean.Newuidmap.Denotes (bytesToChars s) v := by
  exact Iff.rfl

theorem base0Accepts_iff_accepts (s : List UInt8) (lo hi v : Nat) :
    ByteAccepts s lo hi v ↔ Sealean.Newuidmap.Accepts (bytesToChars s) lo hi v := by
  exact Iff.rfl

theorem base0_parseRef_ok_iff (s : List UInt8) {lo hi v : Nat}
    (hhi : hi ≤ Sealean.Newuidmap.convU64Max) :
    ((Sealean.Newuidmap.parseRef (bytesToChars s) lo hi).status =
        Sealean.Newuidmap.ConvStatus.ok ∧
      (Sealean.Newuidmap.parseRef (bytesToChars s) lo hi).value = v) ↔
    ByteAccepts s lo hi v := by
  unfold ByteAccepts
  exact Sealean.Newuidmap.parseRef_ok_iff (s := bytesToChars s) hhi

theorem parseRowsBytes_sound {is : List ByteRowInputs}
    {rs : List Sealean.Newuidmap.ParsedRow}
    (h : parseRowsBytes is = some rs) :
    ∀ r ∈ rs, r.upper ≤ Sealean.Newuidmap.rowUpperMax ∧
      r.lower ≤ Sealean.Newuidmap.rowUpperMax ∧ 1 ≤ r.count ∧
      r.lower + r.count ≤ Sealean.Newuidmap.convU32Max ∧
      r.upper + r.count ≤ Sealean.Newuidmap.convU32Max := by
  unfold parseRowsBytes at h
  exact Sealean.Newuidmap.parseRows_sound h

theorem parseRowsBytes_accepts {is : List ByteRowInputs}
    {rs : List Sealean.Newuidmap.ParsedRow}
    (h : parseRowsBytes is = some rs) :
    Sealean.Newuidmap.RowsAccept (is.map ByteRowInputs.toChars) rs := by
  unfold parseRowsBytes at h
  exact Sealean.Newuidmap.parseRows_spec h

theorem a2iRefBytes_eq_zero_iff (s : List UInt8) (lo hi : Nat) :
    Sealean.Newuidmap.a2iRef (bytesToChars s) lo hi = 0 ↔
      (Sealean.Newuidmap.parseRef (bytesToChars s) lo hi).status =
        Sealean.Newuidmap.ConvStatus.ok := by
  exact Sealean.Newuidmap.a2iRef_eq_zero_iff (s := bytesToChars s)

theorem a2iRefBytes_eq_neg_one_iff (s : List UInt8) (lo hi : Nat) :
    Sealean.Newuidmap.a2iRef (bytesToChars s) lo hi = -1 ↔
      (Sealean.Newuidmap.parseRef (bytesToChars s) lo hi).status ≠
        Sealean.Newuidmap.ConvStatus.ok := by
  exact Sealean.Newuidmap.a2iRef_eq_neg_one_iff (s := bytesToChars s)

theorem a2iErrnoBytes_eq_range_iff (s : List UInt8) (lo hi : Nat) :
    Sealean.Newuidmap.a2iErrno (bytesToChars s) lo hi =
        some Sealean.Newuidmap.ConvErr.range ↔
      (Sealean.Newuidmap.parseRef (bytesToChars s) lo hi).status =
        Sealean.Newuidmap.ConvStatus.range := by
  exact Sealean.Newuidmap.a2iErrno_eq_range_iff (s := bytesToChars s)

theorem strtoumaxBase0_hex_witness :
    Base0Pre (base0FixtureWorld [48, 120, 49, 48])
        [.ptr 1 0, .ptr 2 0, .int 0] = true ∧
      ∃ w', StrtoumaxBase0Post (base0FixtureWorld [48, 120, 49, 48])
        [.ptr 1 0, .ptr 2 0, .int 0] w' (.int 16) := by
  constructor
  · decide
  · let m' : Mem :=
      { base0FixtureMem [48, 120, 49, 48] with
        blocks := fun x =>
          if x = 2 then
            some ((Alloc.fresh 8).writeRange 0 (Chunk.encode .ptr (.ptr 1 4)))
          else (base0FixtureMem [48, 120, 49, 48]).blocks x }
    refine ⟨{ base0FixtureWorld [48, 120, 49, 48] with mem := m', errno := none }, ?_⟩
    have hC : Sealean.Extern.CStringAt (base0FixtureMem [48, 120, 49, 48]) 1 0 [48, 120, 49, 48] := by
      apply Sealean.Extern.cstringAt_stringBlock
      simp [base0FixtureMem]
    have hscan : Sealean.Newuidmap.scanSignedNum (bytesToChars [48, 120, 49, 48]) =
        some ⟨Sealean.Newuidmap.Sign.none, 16, []⟩ := by decide
    have hval : strtoumaxBase0Value Sealean.Newuidmap.Sign.none 16 = ((16 : Int), false) := by decide
    unfold StrtoumaxBase0Post
    refine ⟨1, 2, 0, 0, [48, 120, 49, 48], rfl, hC, Or.inr ?_⟩
    refine ⟨Sealean.Newuidmap.Sign.none, 16, 4, ⟨[], hscan, by decide⟩, ?_, ?_⟩
    · rw [hval]
    · rw [hval]; simp only [Bool.false_eq_true, ite_false]
      unfold Base0End
      refine ⟨m', rfl, rfl⟩

theorem strtoumaxBase0_octal_witness :
    Base0Pre (base0FixtureWorld [48, 49, 48])
        [.ptr 1 0, .ptr 2 0, .int 0] = true ∧
      ∃ w', StrtoumaxBase0Post (base0FixtureWorld [48, 49, 48])
        [.ptr 1 0, .ptr 2 0, .int 0] w' (.int 8) := by
  constructor
  · decide
  · let m' : Mem :=
      { base0FixtureMem [48, 49, 48] with
        blocks := fun x =>
          if x = 2 then
            some ((Alloc.fresh 8).writeRange 0 (Chunk.encode .ptr (.ptr 1 3)))
          else (base0FixtureMem [48, 49, 48]).blocks x }
    refine ⟨{ base0FixtureWorld [48, 49, 48] with mem := m', errno := none }, ?_⟩
    have hC : Sealean.Extern.CStringAt (base0FixtureMem [48, 49, 48]) 1 0 [48, 49, 48] := by
      apply Sealean.Extern.cstringAt_stringBlock
      simp [base0FixtureMem]
    have hscan : Sealean.Newuidmap.scanSignedNum (bytesToChars [48, 49, 48]) =
        some ⟨Sealean.Newuidmap.Sign.none, 8, []⟩ := by decide
    have hval : strtoumaxBase0Value Sealean.Newuidmap.Sign.none 8 = ((8 : Int), false) := by decide
    unfold StrtoumaxBase0Post
    refine ⟨1, 2, 0, 0, [48, 49, 48], rfl, hC, Or.inr ?_⟩
    refine ⟨Sealean.Newuidmap.Sign.none, 8, 3, ⟨[], hscan, by decide⟩, ?_, ?_⟩
    · rw [hval]
    · rw [hval]; simp only [Bool.false_eq_true, ite_false]
      unfold Base0End
      refine ⟨m', rfl, rfl⟩

theorem strtoumaxBase0_negative_witness :
    Base0Pre (base0FixtureWorld [45, 49])
        [.ptr 1 0, .ptr 2 0, .int 0] = true ∧
      ∃ w', StrtoumaxBase0Post (base0FixtureWorld [45, 49])
        [.ptr 1 0, .ptr 2 0, .int 0] w'
        (.int (Sealean.Newuidmap.convU64Max : Int)) := by
  constructor
  · decide
  · let m' : Mem :=
      { base0FixtureMem [45, 49] with
        blocks := fun x =>
          if x = 2 then
            some ((Alloc.fresh 8).writeRange 0 (Chunk.encode .ptr (.ptr 1 2)))
          else (base0FixtureMem [45, 49]).blocks x }
    refine ⟨{ base0FixtureWorld [45, 49] with mem := m', errno := none }, ?_⟩
    have hC : Sealean.Extern.CStringAt (base0FixtureMem [45, 49]) 1 0 [45, 49] := by
      apply Sealean.Extern.cstringAt_stringBlock
      simp [base0FixtureMem]
    have hscan : Sealean.Newuidmap.scanSignedNum (bytesToChars [45, 49]) =
        some ⟨Sealean.Newuidmap.Sign.minus, 1, []⟩ := by decide
    have hval : strtoumaxBase0Value Sealean.Newuidmap.Sign.minus 1 =
        ((Sealean.Newuidmap.convU64Max : Int), false) := by decide
    unfold StrtoumaxBase0Post
    refine ⟨1, 2, 0, 0, [45, 49], rfl, hC, Or.inr ?_⟩
    refine ⟨Sealean.Newuidmap.Sign.minus, 1, 2, ⟨[], hscan, by decide⟩, ?_, ?_⟩
    · rw [hval]
    · rw [hval]; simp only [Bool.false_eq_true, ite_false]
      unfold Base0End
      refine ⟨m', rfl, rfl⟩

theorem strtoumaxBase0_overflow_witness :
    Base0Pre (base0FixtureWorld (List.replicate 20 57))
        [.ptr 1 0, .ptr 2 0, .int 0] = true ∧
      ∃ w', StrtoumaxBase0Post (base0FixtureWorld (List.replicate 20 57))
        [.ptr 1 0, .ptr 2 0, .int 0] w'
        (.int (Sealean.Newuidmap.convU64Max : Int)) ∧
        w'.errno = some Sealean.Extern.Errno.erange := by
  constructor
  · decide
  · let m' : Mem :=
      { base0FixtureMem (List.replicate 20 57) with
        blocks := fun x =>
          if x = 2 then
            some ((Alloc.fresh 8).writeRange 0 (Chunk.encode .ptr (.ptr 1 20)))
          else (base0FixtureMem (List.replicate 20 57)).blocks x }
    refine ⟨{ base0FixtureWorld (List.replicate 20 57) with
      mem := m', errno := some Sealean.Extern.Errno.erange }, ?_, rfl⟩
    have hC : Sealean.Extern.CStringAt (base0FixtureMem (List.replicate 20 57)) 1 0
        (List.replicate 20 57) := by
      apply Sealean.Extern.cstringAt_stringBlock
      simp [base0FixtureMem]
    have hscan : Sealean.Newuidmap.scanSignedNum
        (bytesToChars (List.replicate 20 57)) =
        some ⟨Sealean.Newuidmap.Sign.none, 99999999999999999999, []⟩ := by decide
    have hval : strtoumaxBase0Value Sealean.Newuidmap.Sign.none 99999999999999999999 =
        ((Sealean.Newuidmap.convU64Max : Int), true) := by decide
    unfold StrtoumaxBase0Post
    refine ⟨1, 2, 0, 0, List.replicate 20 57, rfl, hC, Or.inr ?_⟩
    refine ⟨Sealean.Newuidmap.Sign.none, 99999999999999999999, 20,
      ⟨[], hscan, by decide⟩, ?_, ?_⟩
    · rw [hval]
    · rw [hval]; simp only [ite_true]
      unfold Base0End
      refine ⟨m', rfl, rfl⟩

theorem strtoimaxBase0_min_witness :
    Base0Pre (base0FixtureWorld
        [45, 57, 50, 50, 51, 51, 55, 50, 48, 51, 54, 56, 53, 52, 55, 55, 53, 56, 48, 56])
        [.ptr 1 0, .ptr 2 0, .int 0] = true ∧
      ∃ w', StrtoimaxBase0Post (base0FixtureWorld
        [45, 57, 50, 50, 51, 51, 55, 50, 48, 51, 54, 56, 53, 52, 55, 55, 53, 56, 48, 56])
        [.ptr 1 0, .ptr 2 0, .int 0] w' (.int (-((2 ^ 63 : Nat) : Int))) := by
  constructor
  · decide
  · let s : List UInt8 :=
      [45, 57, 50, 50, 51, 51, 55, 50, 48, 51, 54, 56, 53, 52, 55, 55, 53, 56, 48, 56]
    let m' : Mem :=
      { base0FixtureMem s with
        blocks := fun x =>
          if x = 2 then
            some ((Alloc.fresh 8).writeRange 0 (Chunk.encode .ptr (.ptr 1 20)))
          else (base0FixtureMem s).blocks x }
    refine ⟨{ base0FixtureWorld s with mem := m', errno := none }, ?_⟩
    have hC : Sealean.Extern.CStringAt (base0FixtureMem s) 1 0 s := by
      apply Sealean.Extern.cstringAt_stringBlock
      simp [base0FixtureMem]
    have hscan : Sealean.Newuidmap.scanSignedNum (bytesToChars s) =
        some ⟨Sealean.Newuidmap.Sign.minus, 9223372036854775808, []⟩ := by decide
    have hval : strtoimaxBase0Value Sealean.Newuidmap.Sign.minus 9223372036854775808 =
        ((-((2 ^ 63 : Nat) : Int)), false) := by decide
    unfold StrtoimaxBase0Post
    refine ⟨1, 2, 0, 0, s, rfl, hC, Or.inr ?_⟩
    refine ⟨Sealean.Newuidmap.Sign.minus, 9223372036854775808, 20,
      ⟨[], hscan, by decide⟩, ?_, ?_⟩
    · rw [hval]
    · rw [hval]; simp only [Bool.false_eq_true, ite_false]
      unfold Base0End
      refine ⟨m', rfl, rfl⟩

theorem strtoimaxBase0_overflow_witness :
    Base0Pre (base0FixtureWorld
        [57, 50, 50, 51, 51, 55, 50, 48, 51, 54, 56, 53, 52, 55, 55, 53, 56, 48, 56])
        [.ptr 1 0, .ptr 2 0, .int 0] = true ∧
      ∃ w', StrtoimaxBase0Post (base0FixtureWorld
        [57, 50, 50, 51, 51, 55, 50, 48, 51, 54, 56, 53, 52, 55, 55, 53, 56, 48, 56])
        [.ptr 1 0, .ptr 2 0, .int 0] w'
        (.int (Sealean.Extern.imaxValue : Int)) ∧
        w'.errno = some Sealean.Extern.Errno.erange := by
  constructor
  · decide
  · let s : List UInt8 :=
      [57, 50, 50, 51, 51, 55, 50, 48, 51, 54, 56, 53, 52, 55, 55, 53, 56, 48, 56]
    let m' : Mem :=
      { base0FixtureMem s with
        blocks := fun x =>
          if x = 2 then
            some ((Alloc.fresh 8).writeRange 0 (Chunk.encode .ptr (.ptr 1 19)))
          else (base0FixtureMem s).blocks x }
    refine ⟨{ base0FixtureWorld s with
      mem := m', errno := some Sealean.Extern.Errno.erange }, ?_, rfl⟩
    have hC : Sealean.Extern.CStringAt (base0FixtureMem s) 1 0 s := by
      apply Sealean.Extern.cstringAt_stringBlock
      simp [base0FixtureMem]
    have hscan : Sealean.Newuidmap.scanSignedNum (bytesToChars s) =
        some ⟨Sealean.Newuidmap.Sign.none, 9223372036854775808, []⟩ := by decide
    have hval : strtoimaxBase0Value Sealean.Newuidmap.Sign.none 9223372036854775808 =
        ((Sealean.Extern.imaxValue : Int), true) := by decide
    unfold StrtoimaxBase0Post
    refine ⟨1, 2, 0, 0, s, rfl, hC, Or.inr ?_⟩
    refine ⟨Sealean.Newuidmap.Sign.none, 9223372036854775808, 19,
      ⟨[], hscan, by decide⟩, ?_, ?_⟩
    · rw [hval]
    · rw [hval]; simp only [ite_true]
      unfold Base0End
      refine ⟨m', rfl, rfl⟩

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
      Sealean.C.Source.Admission.readErrno st'.obj.mem = .ok w'.errno := by
  unfold Sealean.C.Source.Admission.externStep at h
  rw [hsig] at h
  dsimp only at h
  rw [hadapt] at h
  dsimp only at h
  rw [hrow] at h
  dsimp only at h
  rw [he0] at h
  dsimp only at h
  cases hans : o { st.world with mem := st.obj.mem, errno := e0 } name
      (Sealean.C.Source.adaptArgs name vs') with
  | none =>
      rw [hans] at h
      cases h
  | some p =>
      obtain ⟨w', v'⟩ := p
      rw [hans] at h
      dsimp only at h
      cases hw : writeErrno { st.obj with mem := w'.mem } w'.errno with
      | error f =>
          rw [hw] at h
          cases h
      | ok obj' =>
          rw [hw] at h
          dsimp only at h
          injection h with hpair
          injection hpair with hst hv
          have hpost := hcontract name
            { st.world with mem := st.obj.mem, errno := e0 }
            (Sealean.C.Source.adaptArgs name vs') w' v' hname hpre hans
          refine ⟨w', by simpa [hv] using hans, by simpa [hv] using hpost, ?_, ?_⟩
          · rw [← hst]
            rfl
          · rw [← hst]
            exact readErrno_writeErrno hw

set_option maxHeartbeats 0 in
theorem witnessOracle_base0_witnessArgs {name : String} {args : List Val}
    {w' : Sealean.Extern.World} {v : Val}
    (hname : name = "strtoumax" ∨ name = "strtoimax")
    (hargs : args = [.ptr witnessArgUpperBlock 0, .ptr witnessSelfmapRangeBlock 0, .int 0] ∨
      args = [.ptr witnessArgLowerBlock 0, .ptr witnessSelfmapRangeBlock 0, .int 0] ∨
      args = [.ptr witnessArgCountBlock 0, .ptr witnessSelfmapRangeBlock 0, .int 0])
    (hans : witnessOracle witnessState.world name args = some (w', v)) :
    Base0Post name witnessState.world args w' v := by
  have hreal := witnessOracle_realizes
  unfold WitnessOracleContract at hreal
  rcases hreal with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hI, hU, _⟩
  have hbase : WitnessBase0Post witnessState.world args w' v := by
    rcases hname with rfl | rfl
    · exact hU witnessState.world args w' v hans
    · exact hI witnessState.world args w' v hans
  have hposts : StrtoumaxBase0Post witnessState.world args w' v ∧
      StrtoimaxBase0Post witnessState.world args w' v := by
    rcases hargs with rfl | rfl | rfl
    · exact base0Posts_of_witness_exact (b := witnessArgUpperBlock)
        (target := [49, 48, 48, 48]) (N := 1000) (K := 4)
        rfl
        (by
          unfold Sealean.Extern.CStringAt Sealean.Extern.CStringAtB
          decide)
        witnessState_cell_upper
        (by
          intro i hi
          have hi' : i < 4 := by simpa using hi
          have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
          rcases hcases with rfl | rfl | rfl | rfl <;> decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        hbase
    · exact base0Posts_of_witness_exact (b := witnessArgLowerBlock)
        (target := [49, 48, 48, 48, 48, 48]) (N := 100000) (K := 6)
        rfl
        (by
          unfold Sealean.Extern.CStringAt Sealean.Extern.CStringAtB
          decide)
        witnessState_cell_lower
        (by
          intro i hi
          have hi' : i < 6 := by simpa using hi
          have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        hbase
    · exact base0Posts_of_witness_exact (b := witnessArgCountBlock)
        (target := [49]) (N := 1) (K := 1)
        rfl
        (by
          unfold Sealean.Extern.CStringAt Sealean.Extern.CStringAtB
          decide)
        witnessState_cell_count
        (by
          intro i hi
          have hi' : i < 1 := by simpa using hi
          have hcases : i = 0 := by omega
          rcases hcases with rfl
          decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        hbase
  rcases hname with rfl | rfl
  · exact Or.inl ⟨rfl, hposts.1⟩
  · exact Or.inr ⟨rfl, hposts.2⟩

set_option maxHeartbeats 0 in
theorem pinned_conversion_externStep :
    ∃ (st' : WState) (v : Val),
      Sealean.C.Source.Admission.externStep witnessOracle witnessState "strtoumax"
          [.ptr witnessArgUpperBlock 0, .ptr witnessSelfmapRangeBlock 0, .int 0]
        = .ok (st', v) ∧
      v = .int (witnessRowUpper : Int) ∧
      Sealean.C.Source.Admission.readErrno st'.obj.mem = .ok none := by
  have hs : (witnessOracle witnessState.world "strtoumax"
      [.ptr witnessArgUpperBlock 0, .ptr witnessSelfmapRangeBlock 0, .int 0]).isSome = true := by
    decide
  cases hans : witnessOracle witnessState.world "strtoumax"
      [.ptr witnessArgUpperBlock 0, .ptr witnessSelfmapRangeBlock 0, .int 0] with
  | none =>
      rw [hans] at hs
      cases hs
  | some p =>
      obtain ⟨w', v⟩ := p
      have hreal := witnessOracle_realizes
      unfold WitnessOracleContract at hreal
      rcases hreal with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hI, hU, _⟩
      have hbase := hU witnessState.world
        [.ptr witnessArgUpperBlock 0, .ptr witnessSelfmapRangeBlock 0, .int 0] w' v hans
      obtain ⟨b, eb, o, eo, s, val, cnt, m', hargs, hCs, hscanW, hv2, hstore, hw'⟩ := hbase
      rw [List.cons.injEq] at hargs
      obtain ⟨hptr1, htail1⟩ := hargs
      simp only [Val.ptr.injEq] at hptr1
      obtain ⟨hb, ho⟩ := hptr1
      rw [List.cons.injEq] at htail1
      obtain ⟨hptr2, htail2⟩ := htail1
      simp only [Val.ptr.injEq] at hptr2
      obtain ⟨heb, heo⟩ := hptr2
      have hb2 : b = witnessArgUpperBlock := hb.symm
      have ho2 : o = 0 := ho.symm
      have heb2 : eb = witnessSelfmapRangeBlock := heb.symm
      have heo2 : eo = 0 := heo.symm
      subst b; subst o; subst eb; subst eo
      have hsb : s = [49, 48, 48, 48] :=
        cstringAt_eq_target hCs witnessState_cell_upper
          (by
            intro i hi
            have hi' : i < 4 := by simpa using hi
            have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
            rcases hcases with rfl | rfl | rfl | rfl <;> decide)
      rw [hsb] at hscanW
      have hscanEq : witnessBase0Scan [49, 48, 48, 48] = some (1000, 4) := by decide
      rw [hscanEq] at hscanW
      simp only [Option.some.injEq, Prod.mk.injEq] at hscanW
      obtain ⟨hvalEq, _⟩ := hscanW
      have hvalN : val = 1000 := by omega
      have hv : v = .int 1000 := by simpa [hvalN] using hv2
      have hmem : w'.mem = m' := by rw [hw']
      have herr : w'.errno = none := by rw [hw']; rfl
      have herrBlocks : m'.blocks errnoCellBlock =
          some ({ size := 4, data := fun i => (List.replicate 4 (MemVal.byte (0 : UInt8))).getD i (MemVal.byte 0), writable := fun _ => true } : Alloc) := by
        rw [mem_store_blocks_other hstore (x := errnoCellBlock)
          (by decide : errnoCellBlock ≠ witnessSelfmapRangeBlock)]
        exact witnessErrnoAlloc_blocks
      obtain ⟨obj', hw0⟩ :=
        writeErrno_ok_witness (m := m') (eff := witnessState.obj.eff) herrBlocks
      have hw : writeErrno { witnessState.obj with mem := w'.mem } w'.errno = .ok obj' := by
        rw [hmem, herr]
        simpa using hw0
      let st' : WState :=
        { (witnessState.setObj obj') with world := { w' with mem := obj'.mem } }
      have hsig : Sealean.C.Source.libSig "strtoumax" =
          some ([.objPtr, .objPtr, .size], .u64) := by decide
      have hadapt : Sealean.C.Source.Admission.adaptLibVals
          [.ptr witnessArgUpperBlock 0, .ptr witnessSelfmapRangeBlock 0, .int 0]
          [.objPtr, .objPtr, .size] =
          .ok [.ptr witnessArgUpperBlock 0, .ptr witnessSelfmapRangeBlock 0, .int 0] := by rfl
      have hrowSome : (Sealean.C.Source.rowOf? "strtoumax").isSome = true := by decide
      have he0 : Sealean.C.Source.Admission.readErrno witnessState.obj.mem = .ok none := by
        unfold Sealean.C.Source.Admission.readErrno
        rfl
      have hext : Sealean.C.Source.Admission.externStep witnessOracle witnessState "strtoumax"
          [.ptr witnessArgUpperBlock 0, .ptr witnessSelfmapRangeBlock 0, .int 0]
          = .ok (st', v) := by
        unfold Sealean.C.Source.Admission.externStep
        rw [hsig]
        dsimp only
        rw [hadapt]
        dsimp only
        cases hr : Sealean.C.Source.rowOf? "strtoumax" with
        | none =>
            rw [hr] at hrowSome
            cases hrowSome
        | some rrow =>
            dsimp only
            rw [he0]
            dsimp only
            have hw0 : ({ witnessState.world with
                mem := witnessState.obj.mem, errno := none } : Sealean.Extern.World) =
                witnessState.world := rfl
            rw [show Sealean.C.Source.adaptArgs "strtoumax"
                [.ptr witnessArgUpperBlock 0, .ptr witnessSelfmapRangeBlock 0, .int 0] =
                [.ptr witnessArgUpperBlock 0, .ptr witnessSelfmapRangeBlock 0, .int 0] from rfl]
            rw [hw0, hans]
            dsimp only
            rw [hw]
      refine ⟨st', v, hext, ?_, ?_⟩
      · simpa [witnessRowUpper] using hv
      · have hread := readErrno_writeErrno hw
        rw [herr] at hread
        dsimp only [st']
        dsimp only [Sealean.C.Source.Admission.WState.setObj]
        exact hread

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
        = .ok (st', v) ∧ v = .int (witnessRowUpper : Int)) := by
  refine ⟨witnessOracle_realizes, ?_⟩
  obtain ⟨stMap, stVerify, stWrite, mapsPtr, mapsBlk, hrun1, hmaps, h0, h8, h16, hverify, hwrite, hfiles⟩ :=
    witness_stages
  refine ⟨⟨stMap, stVerify, stWrite, mapsPtr, mapsBlk, hrun1, hmaps, h0, h8, h16, hverify, hwrite, hfiles⟩, ?_⟩
  obtain ⟨st', v, hext, hv, _⟩ := pinned_conversion_externStep
  exact ⟨st', v, hext, hv⟩

end Sealean.Newuidmap.Bridge
