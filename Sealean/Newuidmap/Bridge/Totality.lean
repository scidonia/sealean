import Sealean.Newuidmap.Bridge.WriteRequest
import Sealean.Newuidmap.Bridge.Serialization
import Sealean.Newuidmap.Bridge.Authorization
import Sealean.Newuidmap.Bridge.Environment
import Sealean.Newuidmap.Bridge.Conversion
import Sealean.Newuidmap.Bridge.Pinned
import Sealean.Newuidmap.Bridge.Write
import Sealean.Newuidmap.Alloc
import Sealean.Newuidmap.Extern
import Sealean.Newuidmap.Policy
import Sealean.Newuidmap.Env
import Sealean.Newuidmap.Verify
import Sealean.C.Source.Admission.Init
import Sealean.C.Source.Admission.Exec
import Sealean.C.Source.Admission.Reconcile
import Sealean.Semantics.ExternFd
import Sealean.Semantics.ExternString
import Sealean.Semantics.ExternProcess

namespace Sealean.Newuidmap.Bridge

open Sealean Sealean.Newuidmap Sealean.C.Obj Sealean.C.Source
open Sealean.C.Source.Admission Sealean.Extern

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-! ## S1 — fuel bounds, allocation budgets and terminal outcomes -/

def pinnedProfileFuel (ranges : Nat) : Nat := 512 * (ranges + 1)
def getMapRangesFuel (ranges : Nat) : Nat := 1024 * (ranges + 1)
def verifyRangesFuel (ranges : Nat) : Nat := 1024 * (ranges + 1)
def writeMappingFuel (ranges : Nat) : Nat := 1024 * (ranges + 1)

def GetMapRangesOutcome (v : Val) : Prop :=
  ∃ (b : Block) (o : Offset), v = .ptr b o

def VerifyRangesOutcome (v : Val) : Prop :=
  v = .undef ∨ v = exitBoundaryVal 1

def WriteMappingOutcome (v : Val) : Prop :=
  v = .undef ∨ v = exitBoundaryVal 1 ∨ v = exitBoundaryVal 13

theorem pinned_fuel_bounds :
    pinnedProfileFuel 1 = 1024 ∧
    getMapRangesFuel 1 = 2048 ∧
    verifyRangesFuel 1 = 2048 ∧
    writeMappingFuel 1 = 2048 := by
  decide

/-! ## S2 — reduced structural state/profile invariant -/

/-- Heap/profile discipline with no allocation budget: `next` is strictly above
the exit sentinel tag, so fresh allocations at `m.next` can never collide with
the sentinel or any reserved tag. The errno cell is live, writable and
initialized; all live blocks sit below `next`; the exit-boundary block is dead. -/
def PinnedMemProfile (m : Mem) : Prop :=
  m.blocks 0 = none ∧
  0 < m.next ∧
  m.next ≠ Sealean.Extern.errnoBlock ∧
  exitBoundaryBlock < m.next ∧
  m.blocks exitBoundaryBlock = none ∧
  (∀ b : Block, m.next ≤ b → m.blocks b = none) ∧
  ∃ blk : Alloc,
    m.blocks Sealean.Extern.errnoBlock = some blk ∧
    4 ≤ blk.size ∧ blk.canWrite 0 4 = true ∧
    ∀ i : Offset, i < 4 →
      ∃ u : UInt8, m.cell? Sealean.Extern.errnoBlock i = some (.byte u)

/-- Optional pointer globals read directly by selected bodies load as pointers
(not `.undef`) and are separated from the reserved errno cell. -/
def PinnedPointerGlobal (st : WState) (unit name : String) : Prop :=
  ∀ g : Global, st.globalOf? unit name = some g →
    g.block ≠ Sealean.Extern.errnoBlock ∧
    ∃ (b : Block) (o : Offset),
      loadScalar st.obj { block := g.block, off := g.off } (.ptr .void) = .ok (.ptr b o)

def PinnedOptionalPointerGlobals (st : WState) : Prop :=
  PinnedPointerGlobal st "shadowlog" "shadow_logfd" ∧
  PinnedPointerGlobal st "shadowlog" "shadow_progname" ∧
  PinnedPointerGlobal st "newuidmap" "Prog" ∧
  PinnedPointerGlobal st "newuidmap" "stderr"

/-- The named db/nss profile for the verifier input: nss flags nonzero and
writable, null NSS handle, live open `subordinate_uid_db` with initialized
filename/head/cursor/isopen fields (no chain-length recursion). -/
def PinnedDbNssProfile (st : WState) : Prop :=
  (∃ (g : Global) (blk : Alloc) (u : UInt8),
    st.globalOf? "nss" "nss_init_started" = some g ∧
    g.block ≠ Sealean.Extern.errnoBlock ∧
    st.obj.mem.blocks g.block = some blk ∧ g.off < blk.size ∧
    blk.canWrite g.off 1 = true ∧ u ≠ 0 ∧
    st.obj.mem.cell? g.block g.off = some (.byte u)) ∧
  (∃ (g : Global) (blk : Alloc) (u : UInt8),
    st.globalOf? "nss" "nss_init_completed" = some g ∧
    g.block ≠ Sealean.Extern.errnoBlock ∧
    st.obj.mem.blocks g.block = some blk ∧ g.off < blk.size ∧
    blk.canWrite g.off 1 = true ∧ u ≠ 0 ∧
    st.obj.mem.cell? g.block g.off = some (.byte u)) ∧
  (∃ g : Global,
    st.globalOf? "nss" "subid_nss" = some g ∧
    g.block ≠ Sealean.Extern.errnoBlock ∧
    loadScalar st.obj { block := g.block, off := g.off } (.ptr .void) = .ok (.ptr 0 0)) ∧
  ∃ (g : Global) (dbBlk : Block) (dbOff : Offset) (filename : List UInt8)
    (db : Alloc) (head : Val),
    st.globalOf? "subordinateio" "subordinate_uid_db" = some g ∧
    g.block = dbBlk ∧ g.off = dbOff ∧ dbBlk ≠ Sealean.Extern.errnoBlock ∧ dbOff % 8 = 0 ∧
    st.obj.mem.blocks dbBlk = some db ∧ dbOff + 1088 ≤ db.size ∧
    db.canWrite (dbOff + 1072) 8 = true ∧
    CStringAt st.obj.mem dbBlk dbOff filename ∧ filename.length < 1024 ∧
    loadScalar st.obj { block := dbBlk, off := dbOff + 1056 } (.ptr .void) = .ok head ∧
    loadBit st.obj dbBlk (dbOff + 1080) 1 1 = .ok 1

def PinnedLiteralReady (st : WState) (bytes : List Nat) : Prop :=
  ∃ b : Block, st.stringBlock? bytes = some b ∧
    b ≠ Sealean.Extern.errnoBlock ∧
    CStringAt st.obj.mem b 0 (bytes.map (fun n => UInt8.ofNat n))

def PinnedStringsProfile (ctx : ExecCtx) (st : WState) : Prop :=
  (∀ u ∈ ctx.units, ∀ bytes ∈ u.strings, PinnedLiteralReady st bytes) ∧
  (∀ u ∈ pinnedCtx.units,
    (u.unit = "idmapping" ∨ u.unit = "newuidmap") →
    ∀ bytes ∈ u.strings, PinnedLiteralReady st bytes)

def PinnedFrameInvariant (st : WState) : Prop :=
  ∀ f ∈ st.frames,
    ∃ blk : Alloc, st.obj.mem.blocks f.block = some blk ∧
      blk.canWrite 0 blk.size = true ∧ f.cursor ≤ blk.size ∧
      f.retSlot + 8 ≤ blk.size ∧
      (∀ p ∈ f.locals, p.2.off + p.2.ty.sizeOf ≤ blk.size) ∧
      (∀ s ∈ f.scopes, ∀ p ∈ s.1, p.2.off + p.2.ty.sizeOf ≤ blk.size)

def PinnedStateProfile (ctx : ExecCtx) (st : WState) : Prop :=
  PinnedMemProfile st.obj.mem ∧
  st.world.mem = st.obj.mem ∧
  st.world.wellFormedB = true ∧
  PinnedOptionalPointerGlobals st ∧
  PinnedStringsProfile ctx st ∧
  PinnedFrameInvariant st

def PinnedRuntimeInvariant (ctx : ExecCtx) (st : WState) : Prop :=
  PinnedStateProfile ctx st

/-! ## S3 — admission predicates and argument shapes -/

def ArgvStringsAt (st : WState) (argvBlk : Block)
    (strings : List (List UInt8)) : Prop :=
  argvBlk ≠ 0 ∧ argvBlk ≠ Sealean.Extern.errnoBlock ∧
  ∃ blk : Alloc, st.obj.mem.blocks argvBlk = some blk ∧
    8 * strings.length ≤ blk.size ∧
    ∀ i : Nat, i < strings.length →
      ∃ (b : Block) (o : Offset),
        loadScalar st.obj { block := argvBlk, off := 8 * i } (.ptr .void) =
          .ok (.ptr b o) ∧
        b ≠ Sealean.Extern.errnoBlock ∧
        CStringAt st.obj.mem b o (strings.getD i [])

def MappingArrayProfile (st : WState) (mapsBlk : Block) (mapsOff : Offset)
    (ranges : Nat) : Prop :=
  mapsBlk ≠ Sealean.Extern.errnoBlock ∧
  mapsOff % 8 = 0 ∧
  ∃ blk : Alloc, st.obj.mem.blocks mapsBlk = some blk ∧
    mapsOff + 24 * ranges ≤ blk.size ∧
    ∀ j : Nat, j < ranges →
      ∃ (u l c : Nat),
        loadScalar st.obj { block := mapsBlk, off := mapsOff + 24 * j } .u64 =
          .ok (.int (u : Int)) ∧
        loadScalar st.obj { block := mapsBlk, off := mapsOff + 24 * j + 8 } .u64 =
          .ok (.int (l : Int)) ∧
        loadScalar st.obj { block := mapsBlk, off := mapsOff + 24 * j + 16 } .u64 =
          .ok (.int (c : Int))

def PinnedPasswdProfile (st : WState) (pw : Val)
    (entry : Sealean.Newuidmap.PasswdEntry) : Prop :=
  ∃ (b : Block) (o : Offset), pw = .ptr b o ∧ b ≠ Sealean.Extern.errnoBlock ∧
    o % 8 = 0 ∧
    (∃ (nb : Block) (no : Offset),
      loadScalar st.obj { block := b, off := o } (.ptr .void) = .ok (.ptr nb no) ∧
      nb ≠ Sealean.Extern.errnoBlock ∧
      CStringAt st.obj.mem nb no entry.nameBytes) ∧
    loadScalar st.obj { block := b, off := o + 16 } .u32 =
      .ok (.int (entry.uid : Int)) ∧
    loadScalar st.obj { block := b, off := o + 20 } .u32 =
      .ok (.int (entry.gid : Int))

def PinnedBufferSpare (st : WState) (size : Nat) : Prop :=
  ∃ (b : Block) (blk : Alloc),
    b ≠ 0 ∧ b ≠ Sealean.Extern.errnoBlock ∧
    st.obj.mem.blocks b = some blk ∧
    size ≤ blk.size ∧ blk.canWrite 0 size = true

def PinnedAdmissionState (ctx : ExecCtx) (st : WState) : Prop :=
  PinnedRuntimeInvariant ctx st ∧ st.frames = [] ∧ st.unit = none

def GetMapRangesAdmission (ctx : ExecCtx) (st : WState)
    (rangesArg argcArg : Int) (argvBlk : Block)
    (argStrings : List (List UInt8)) : Prop :=
  PinnedAdmissionState ctx st ∧
  -2 ^ 31 ≤ rangesArg ∧ rangesArg < 2 ^ 31 ∧
  -2 ^ 31 ≤ argcArg ∧ argcArg < 2 ^ 31 ∧
  (0 ≤ rangesArg → 3 * rangesArg ≤ 2 ^ 31 - 1) ∧
  ((0 ≤ rangesArg ∧ 3 * rangesArg = argcArg) →
    argStrings.length = 3 * rangesArg.toNat ∧
    ArgvStringsAt st argvBlk argStrings)

def VerifyRangesAdmission (ctx : ExecCtx) (st : WState)
    (rangesArg : Int) (pw : Val) (entry : Sealean.Newuidmap.PasswdEntry)
    (mapsBlk : Block) (mapsOff : Offset) : Prop :=
  PinnedAdmissionState ctx st ∧
  -2 ^ 31 ≤ rangesArg ∧ rangesArg < 2 ^ 31 ∧
  (0 < rangesArg →
    rangesArg ≤ 2 ^ 31 - 1 ∧
    PinnedPasswdProfile st pw entry ∧
    MappingArrayProfile st mapsBlk mapsOff rangesArg.toNat ∧
    PinnedDbNssProfile st)

def WriteMappingAdmission (ctx : ExecCtx) (st : WState)
    (rangesArg : Int) (procDirFd : Int) (mapsBlk : Block) (mapsOff : Offset)
    (mapFile : Val) (mapFilePath : List UInt8) (ruid : Nat) : Prop :=
  PinnedAdmissionState ctx st ∧
  0 ≤ rangesArg ∧ rangesArg ≤ 2 ^ 31 - 1 ∧
  MappingArrayProfile st mapsBlk mapsOff rangesArg.toNat ∧
  (∃ (fb : Block) (fo : Offset), mapFile = .ptr fb fo ∧
    CStringAt st.obj.mem fb fo mapFilePath) ∧
  PinnedBufferSpare st (Sealean.Newuidmap.bufSize rangesArg.toNat) ∧
  ruid < 2 ^ 32

/-! ## S4 — named extern contract schema and simple constructible posts -/

def OracleTotalPost (o : ExternOracle) (name : String)
    (pre : Sealean.Extern.World → List Val → Prop)
    (post : Sealean.Extern.World → List Val → Sealean.Extern.World → Val → Prop) :
    Prop :=
  ∀ (w : Sealean.Extern.World) (args : List Val),
    w.wellFormedB = true → pre w args →
      ∃ (w' : Sealean.Extern.World) (v : Val),
        o w name args = some (w', v) ∧ post w args w' v

def PinnedWorldFrame (w w' : Sealean.Extern.World) : Prop :=
  w'.stats = w.stats ∧ w'.passwd = w.passwd ∧ w'.group = w.group ∧
  w'.creds = w.creds ∧ w'.pid = w.pid ∧ w'.dlHandles = w.dlHandles ∧
  w'.log = w.log ∧ w'.lock = w.lock ∧ w'.exitHandlers = w.exitHandlers

def PinnedWorldFrameNoCreds (w w' : Sealean.Extern.World) : Prop :=
  w'.stats = w.stats ∧ w'.passwd = w.passwd ∧ w'.group = w.group ∧
  w'.pid = w.pid ∧ w'.dlHandles = w.dlHandles ∧
  w'.log = w.log ∧ w'.lock = w.lock ∧ w'.exitHandlers = w.exitHandlers

def FramedPost (frame : Sealean.Extern.World → Sealean.Extern.World → Prop)
    (post : Sealean.Extern.World → List Val → Sealean.Extern.World → Val → Prop) :
    Sealean.Extern.World → List Val → Sealean.Extern.World → Val → Prop :=
  fun w args w' v => post w args w' v ∧ frame w w'

def PinnedErrorReportPre (name : String) (w : Sealean.Extern.World)
    (args : List Val) : Prop :=
  name = "fprintf" ∧
    ∃ (hb : Block) (ho : Offset) (fb : Block) (fo : Offset) (rest : List Val)
      (blk : Alloc),
      args = .ptr hb ho :: .ptr fb fo :: rest ∧
      w.mem.blocks fb = some blk ∧ fo < blk.size

def PinnedExitPre (_w : Sealean.Extern.World) (args : List Val) : Prop :=
  ∃ code : Nat, args = [.int (code : Int)]

def PinnedCallocPre (_w : Sealean.Extern.World) (args : List Val) : Prop :=
  ∃ n s : Nat, args = [.int (n : Int), .int (s : Int)] ∧ 0 ≤ n ∧ 0 ≤ s

def PinnedCallocPost (w : Sealean.Extern.World) (args : List Val)
    (w' : Sealean.Extern.World) (v : Val) : Prop :=
  ∃ n s : Nat, args = [.int (n : Int), .int (s : Int)] ∧ 0 ≤ n ∧ 0 ≤ s ∧
    ((v = .ptr 0 0 ∧ w'.mem = w.mem ∧ w'.fds = w.fds ∧
      w'.files = w.files ∧ w'.errno = some Sealean.Extern.Errno.enomem) ∨
     (Sealean.Extern.memNextFresh w.mem = true ∧
      Sealean.Newuidmap.FreshRegion w.mem (n * s) (.byte 0) v w'.mem ∧
      w'.fds = w.fds ∧ w'.files = w.files ∧ w'.errno = w.errno))

def PinnedStrcmpPre (w : Sealean.Extern.World) (args : List Val) : Prop :=
  ∃ (b1 b2 : Block) (o1 o2 : Offset) (s1 s2 : List UInt8),
    args = [.ptr b1 o1, .ptr b2 o2] ∧
    CStringAt w.mem b1 o1 s1 ∧ CStringAt w.mem b2 o2 s2

/-- Any integer comparison result is admitted for fault freedom; exact compare
semantics stays with the frozen row/D3a. -/
def PinnedStrcmpPost (w : Sealean.Extern.World) (args : List Val)
    (w' : Sealean.Extern.World) (v : Val) : Prop :=
  ∃ (b1 b2 : Block) (o1 o2 : Offset) (s1 s2 : List UInt8) (z : Int),
    args = [.ptr b1 o1, .ptr b2 o2] ∧
    CStringAt w.mem b1 o1 s1 ∧ CStringAt w.mem b2 o2 s2 ∧
    v = .int z ∧ w' = w

def PinnedSeteuidPre (_w : Sealean.Extern.World) (args : List Val) : Prop :=
  ∃ uid : Nat, args = [.int (uid : Int)]

def PinnedClosePre (_w : Sealean.Extern.World) (args : List Val) : Prop :=
  ∃ fd : Nat, args = [.int (fd : Int)]

/-! ## S5 — named extern contract conjunction -/

/-- Exactly the eleven externs called directly by the three selected bodies. -/
def PinnedExternContract (o : ExternOracle) : Prop :=
  OracleTotalPost o "fprintf" (PinnedErrorReportPre "fprintf")
    (FramedPost PinnedWorldFrame (ErrorReportPost "fprintf")) ∧
  OracleTotalPost o "exit" PinnedExitPre (FramedPost PinnedWorldFrame ExitBoundaryPost) ∧
  OracleTotalPost o "__errno_location" (fun _ args => args = [])
    (FramedPost PinnedWorldFrame Sealean.Extern.errnoLocationPost) ∧
  OracleTotalPost o "calloc" PinnedCallocPre
    (FramedPost PinnedWorldFrame PinnedCallocPost) ∧
  OracleTotalPost o "free" (fun w args => Sealean.Extern.freePreW w args = true)
    (FramedPost PinnedWorldFrame Sealean.Extern.freePostW) ∧
  OracleTotalPost o "strcmp" PinnedStrcmpPre
    (FramedPost PinnedWorldFrame PinnedStrcmpPost) ∧
  OracleTotalPost o "geteuid" (fun _ args => args = [])
    (FramedPost PinnedWorldFrame Sealean.Extern.geteuidPost) ∧
  OracleTotalPost o "prctl" (fun w args => Sealean.Extern.prctlPre w args = true)
    (FramedPost PinnedWorldFrame Sealean.Extern.prctlPost) ∧
  OracleTotalPost o "seteuid" PinnedSeteuidPre
    (FramedPost PinnedWorldFrameNoCreds Sealean.Extern.seteuidPost) ∧
  OracleTotalPost o "bzero" (fun w args => Sealean.Extern.bzeroPre w args = true)
    (FramedPost PinnedWorldFrame Sealean.Extern.bzeroPost) ∧
  OracleTotalPost o "close" PinnedClosePre
    (FramedPost PinnedWorldFrame Sealean.Extern.closePost)

def pinnedTrivialTotalOracle (w : Sealean.Extern.World) (name : String)
    (args : List Val) : Option (Sealean.Extern.World × Val) :=
  match name, args with
  | "fprintf", .ptr _ _ :: .ptr _ _ :: _ => some (w, .int (-1))
  | "exit", [.int z] =>
      if 0 ≤ z then some (w, exitBoundaryVal z.toNat) else none
  | "__errno_location", [] => some (w, Sealean.Extern.errnoPointer)
  | "calloc", [.int _, .int _] =>
      some ({ w with errno := some Sealean.Extern.Errno.enomem }, .ptr 0 0)
  | "free", [.ptr b 0] =>
      if b ≠ 0 then some ({ w with mem := w.mem.free b }, .undef) else none
  | "strcmp", [.ptr _ _, .ptr _ _] => some (w, .int 0)
  | "geteuid", [] => some (w, .int (w.creds.euid : Int))
  | "prctl", .int _ :: _ => some (w, .int 0)
  | "seteuid", [.int z] =>
      if 0 ≤ z then
        some ({ w with creds := { w.creds with euid := z.toNat } }, .int 0)
      else none
  | "bzero", [.ptr b o, .int z] =>
      if 0 ≤ z then
        some ({ w with mem := (Sealean.Extern.memWriteBytes w.mem b o
          (List.replicate z.toNat (0 : UInt8))) }, .undef)
      else none
  | "close", [.int z] =>
      if 0 ≤ z then some ({ w with fds := w.fds.erase z.toNat }, .int 0)
      else none
  | _, _ => none

private theorem int_toNat_eq_of_nonneg {z : Int} (hz : 0 ≤ z) :
    ((z.toNat : Int) = z) := Int.toNat_of_nonneg hz

theorem pinned_total_oracle_witness :
    ∃ o : ExternOracle, PinnedExternContract o := by
  refine ⟨pinnedTrivialTotalOracle, ?_⟩
  unfold PinnedExternContract
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w args hwf hpre
    unfold PinnedErrorReportPre at hpre
    rcases hpre with ⟨_, hb, ho, fb, fo, rest, blk, hargs, hblk, hfo⟩
    refine ⟨w, .int (-1), ?_, ?_⟩
    · rw [hargs]; rfl
    · unfold FramedPost
      refine ⟨?_, by simp [PinnedWorldFrame]⟩
      unfold ErrorReportPost
      refine ⟨rfl, Or.inl ⟨rfl, hb, ho, fb, fo, rest, blk, hargs, hblk, hfo, Or.inl rfl⟩⟩
  · intro w args hwf hpre
    unfold PinnedExitPre at hpre
    rcases hpre with ⟨code, rfl⟩
    have hz : 0 ≤ (code : Int) := Int.natCast_nonneg code
    refine ⟨w, exitBoundaryVal code, ?_, ?_⟩
    · simpa [pinnedTrivialTotalOracle, if_pos hz, Int.toNat_natCast]
    · unfold FramedPost
      refine ⟨?_, by simp [PinnedWorldFrame]⟩
      unfold ExitBoundaryPost
      exact ⟨code, rfl, rfl, rfl⟩
  · intro w args hwf hpre
    cases hpre
    refine ⟨w, Sealean.Extern.errnoPointer, ?_, ?_⟩
    · rfl
    · unfold FramedPost
      refine ⟨?_, by simp [PinnedWorldFrame]⟩
      unfold Sealean.Extern.errnoLocationPost
      exact ⟨rfl, rfl, rfl⟩
  · intro w args hwf hpre
    unfold PinnedCallocPre at hpre
    rcases hpre with ⟨n, s, hargs, hn, hs⟩
    refine ⟨{ w with errno := some Sealean.Extern.Errno.enomem }, .ptr 0 0, ?_, ?_⟩
    · rw [hargs]; rfl
    · unfold FramedPost
      refine ⟨?_, by simp [PinnedWorldFrame]⟩
      unfold PinnedCallocPost
      exact ⟨n, s, hargs, hn, hs, Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
  · intro w args hwf hpre
    unfold Sealean.Extern.freePreW at hpre
    simp only [Bool.and_eq_true] at hpre
    obtain ⟨_, hfree⟩ := hpre
    simp only [freePre] at hfree
    cases args with
    | nil => simp at hfree
    | cons a rest =>
        cases rest with
        | cons _ _ => simp at hfree
        | nil =>
            cases a with
            | undef => simp [freeTarget] at hfree
            | int _ => simp [freeTarget] at hfree
            | ptr blk off =>
                by_cases hb0 : blk = 0
                · subst hb0; simp [freeTarget] at hfree
                · cases off with
                  | succ _ => simp [freeTarget, hb0] at hfree
                  | zero =>
                      simp [freeTarget, hb0] at hfree
                      have hb : blk ≠ 0 := hb0
                      cases hblk : w.mem.blocks blk with
                      | none => simp [hblk] at hfree
                      | some blkAlloc =>
                          refine ⟨{ w with mem := w.mem.free blk }, .undef, ?_, ?_⟩
                          · simpa [pinnedTrivialTotalOracle, if_pos hb]
                          · unfold FramedPost
                            refine ⟨?_, by simp [PinnedWorldFrame]⟩
                            unfold Sealean.Extern.freePostW
                            refine ⟨?_, rfl, rfl, rfl⟩
                            unfold freePost
                            refine ⟨blk, blkAlloc, ?_, hblk, rfl, ?_, ?_, ?_⟩
                            · simp [freeTarget, hb]
                            · simp [Mem.free]
                            · intro x hx; simp [Mem.free, hx]
                            · rfl
  · intro w args hwf hpre
    unfold PinnedStrcmpPre at hpre
    rcases hpre with ⟨b1, b2, o1, o2, s1, s2, hargs, h1, h2⟩
    refine ⟨w, .int 0, ?_, ?_⟩
    · rw [hargs]; rfl
    · unfold FramedPost
      refine ⟨?_, by simp [PinnedWorldFrame]⟩
      unfold PinnedStrcmpPost
      exact ⟨b1, b2, o1, o2, s1, s2, 0, hargs, h1, h2, rfl, rfl⟩
  · intro w args hwf hpre
    subst hpre
    refine ⟨w, .int (w.creds.euid : Int), ?_, ?_⟩
    · rfl
    · unfold FramedPost
      refine ⟨?_, by simp [PinnedWorldFrame]⟩
      unfold Sealean.Extern.geteuidPost
      exact ⟨rfl, rfl, rfl⟩
  · intro w args hwf hpre
    unfold Sealean.Extern.prctlPre at hpre
    simp only [Bool.and_eq_true] at hpre
    obtain ⟨_, hmatch⟩ := hpre
    cases args with
    | nil => simp at hmatch
    | cons a rest =>
        cases a with
        | undef => simp at hmatch
        | ptr _ _ => simp at hmatch
        | int z =>
            refine ⟨w, .int 0, ?_, ?_⟩
            · rfl
            · unfold FramedPost
              refine ⟨?_, by simp [PinnedWorldFrame]⟩
              unfold Sealean.Extern.prctlPost
              exact Or.inl ⟨by simp, rfl, rfl⟩
  · intro w args hwf hpre
    unfold PinnedSeteuidPre at hpre
    rcases hpre with ⟨uid, rfl⟩
    have hu : 0 ≤ (uid : Int) := Int.natCast_nonneg uid
    refine ⟨{ w with creds := { w.creds with euid := uid } }, .int 0, ?_, ?_⟩
    · simpa [pinnedTrivialTotalOracle, if_pos hu, Int.toNat_natCast]
    · unfold FramedPost
      refine ⟨?_, by simp [PinnedWorldFrameNoCreds]⟩
      unfold Sealean.Extern.seteuidPost
      exact Or.inl ⟨uid, rfl, rfl, rfl⟩
  · intro w args hwf hpre
    unfold Sealean.Extern.bzeroPre at hpre
    simp only [Bool.and_eq_true] at hpre
    obtain ⟨_, hmatch⟩ := hpre
    cases args with
    | nil => simp at hmatch
    | cons a rest =>
        cases rest with
        | nil => simp at hmatch
        | cons bArg rest2 =>
            cases rest2 with
            | cons _ _ => simp at hmatch
            | nil =>
                cases a with
                | undef => simp at hmatch
                | int _ => simp at hmatch
                | ptr b o =>
                    cases bArg with
                    | undef => simp at hmatch
                    | ptr _ _ => simp at hmatch
                    | int z =>
                        have hz : 0 ≤ z := by
                          have hm := hmatch
                          dsimp only at hm
                          simp_all [Sealean.Extern.bzeroPre]
                        refine ⟨{ w with mem := (Sealean.Extern.memWriteBytes w.mem b o
                          (List.replicate z.toNat (0 : UInt8))) }, .undef, ?_, ?_⟩
                        · simpa [pinnedTrivialTotalOracle, if_pos hz]
                        · unfold FramedPost
                          refine ⟨?_, by simp [PinnedWorldFrame]⟩
                          unfold Sealean.Extern.bzeroPost
                          refine ⟨b, o, z.toNat, ?_, rfl, rfl, rfl, rfl, rfl⟩
                          rw [int_toNat_eq_of_nonneg hz]
  · intro w args hwf hpre
    unfold PinnedClosePre at hpre
    rcases hpre with ⟨fd, rfl⟩
    have hz : 0 ≤ (fd : Int) := Int.natCast_nonneg fd
    refine ⟨{ w with fds := w.fds.erase fd }, .int 0, ?_, ?_⟩
    · simpa [pinnedTrivialTotalOracle, if_pos hz, Int.toNat_natCast]
    · unfold FramedPost
      refine ⟨?_, by simp [PinnedWorldFrame]⟩
      unfold Sealean.Extern.closePost
      exact Or.inl ⟨fd, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## S6 — selected-body pinning and helper profile contract premise -/

def PinnedEntry (ctx : ExecCtx) (unit entry : String) : Option FuncRef :=
  ctx.funcTable.find? (fun f => f.name = entry && f.unit = unit)

def SelectedStringsPinned (ctx : ExecCtx) : Prop :=
  (∀ idx : Nat, ctx.stringBytes? (some "idmapping") idx =
    pinnedCtx.stringBytes? (some "idmapping") idx) ∧
  (∀ idx : Nat, ctx.stringBytes? (some "newuidmap") idx =
    pinnedCtx.stringBytes? (some "newuidmap") idx)

def ResolvesTo (ctx : ExecCtx) (callerUnit entry declaringUnit : String) : Prop :=
  ∃ f : FuncRef, ctx.funcOf? callerUnit entry = some f ∧
    f.name = entry ∧ f.unit = declaringUnit

def SelectedHelperResolutionPinned (ctx : ExecCtx) : Prop :=
  ResolvesTo ctx "idmapping" "log_get_logfd" "shadowlog" ∧
  ResolvesTo ctx "idmapping" "log_get_progname" "shadowlog" ∧
  ResolvesTo ctx "idmapping" "strtou_noneg" "idmapping" ∧
  ResolvesTo ctx "idmapping" "maps_lower_root" "idmapping" ∧
  ResolvesTo ctx "idmapping" "my_capset" "idmapping" ∧
  ResolvesTo ctx "idmapping" "mallocarray" "idmapping" ∧
  ResolvesTo ctx "idmapping" "exit_if_null_" "idmapping" ∧
  ResolvesTo ctx "idmapping" "seprintf" "idmapping" ∧
  ResolvesTo ctx "idmapping" "samedev_openat" "open" ∧
  ResolvesTo ctx "idmapping" "write_full" "write_full" ∧
  ResolvesTo ctx "idmapping" "fprintec" "fprintf" ∧
  ResolvesTo ctx "newuidmap" "verify_range" "newuidmap"

/-- The three selected entries are byte-identical to `pinnedCtx`'s entries in
both static-linkage lookup and direct `runUnit` lookup. -/
def SelectedBodiesPinned (ctx : ExecCtx) : Prop :=
  ctx.funcOf? "idmapping" "get_map_ranges" =
      pinnedCtx.funcOf? "idmapping" "get_map_ranges" ∧
  ctx.funcOf? "newuidmap" "verify_ranges" =
      pinnedCtx.funcOf? "newuidmap" "verify_ranges" ∧
  ctx.funcOf? "idmapping" "write_mapping" =
      pinnedCtx.funcOf? "idmapping" "write_mapping" ∧
  PinnedEntry ctx "idmapping" "get_map_ranges" =
      PinnedEntry pinnedCtx "idmapping" "get_map_ranges" ∧
  PinnedEntry ctx "newuidmap" "verify_ranges" =
      PinnedEntry pinnedCtx "newuidmap" "verify_ranges" ∧
  PinnedEntry ctx "idmapping" "write_mapping" =
      PinnedEntry pinnedCtx "idmapping" "write_mapping" ∧
  SelectedStringsPinned ctx ∧ SelectedHelperResolutionPinned ctx

/-- The status cell `strtou_noneg` writes lies in a current frame block, distinct
from errno, every pointer global and every interned string block. -/
def StatusCellSafe (st : WState) (sb : Block) (so : Offset) : Prop :=
  sb ≠ Sealean.Extern.errnoBlock ∧
  (∃ f ∈ st.frames, f.block = sb) ∧
  (∀ g ∈ st.globals, g.block ≠ sb) ∧
  (∀ p ∈ st.strings, p.2 ≠ sb)

/-- Exact helper-call preconditions (direct non-selected calls only). -/
def PinnedHelperPre (unit entry : String) (st : WState) (args : List Val) : Prop :=
  match unit, entry with
  | "shadowlog", "log_get_logfd" => args = []
  | "shadowlog", "log_get_progname" => args = []
  | "idmapping", "strtou_noneg" =>
      ∃ (s : Val) (base lo hi : Int) (sb : Block) (so : Offset) (blk : Alloc)
        (b : Block) (p : Offset) (sbytes : List UInt8),
        args = [s, .ptr 0 0, .int base, .int lo, .int hi, .ptr sb so] ∧
        s = .ptr b p ∧ CStringAt st.obj.mem b p sbytes ∧
        st.obj.mem.blocks sb = some blk ∧ so + 4 ≤ blk.size ∧ so % 4 = 0 ∧
        blk.canWrite so 4 = true ∧ StatusCellSafe st sb so
  | "idmapping", "maps_lower_root" =>
      ∃ (cap ranges : Int) (maps : Val),
        args = [.int cap, .int ranges, maps]
  | "idmapping", "my_capset" =>
      ∃ (h d : Val), args = [h, d]
  | "idmapping", "mallocarray" =>
      ∃ (n s : Nat), args = [.int (n : Int), .int (s : Int)] ∧
        n < 2 ^ 64 ∧ s < 2 ^ 64
  | "idmapping", "exit_if_null_" =>
      ∃ p : Val, args = [p] ∧
        (p = .ptr 0 0 ∨ ∃ b o, p = .ptr b o)
  | "idmapping", "seprintf" =>
      ∃ (dst dstEnd fmt : Val) (rest : List Val),
        args = dst :: dstEnd :: fmt :: rest ∧
        (dst = .ptr 0 0 ∨ ∃ b o, dst = .ptr b o)
  | "newuidmap", "verify_range" => ∃ (pw range : Val), args = [pw, range]
  | "open", "samedev_openat" =>
      ∃ (dirfd flags : Int) (path : Val),
        args = [.int dirfd, path, .int flags]
  | "write_full", "write_full" =>
      ∃ (fd count : Int) (buf : Val), args = [.int fd, buf, .int count]
  | "fprintf", "fprintec" =>
      ∃ (stream : Val) (e : Int) (fmt : Val) (rest : List Val),
        args = stream :: .int e :: fmt :: rest
  | _, _ => False

/-- Exact helper-call postconditions sufficient for selected-body fault freedom
and invariant continuation. -/
def PinnedHelperPost (unit entry : String) (_ranges : Nat) (st : WState)
    (args : List Val) (st' : WState) (v : Val) : Prop :=
  match unit, entry with
  | "shadowlog", "log_get_logfd" => ∃ b o, v = .ptr b o
  | "shadowlog", "log_get_progname" => ∃ b o, v = .ptr b o
  | "idmapping", "strtou_noneg" =>
      ∃ (z zs : Int) (sb : Block) (so : Offset) (s : Val) (base lo hi : Int),
        args = [s, .ptr 0 0, .int base, .int lo, .int hi, .ptr sb so] ∧
        v = .int z ∧
        loadScalar st'.obj { block := sb, off := so } .i32 = .ok (.int zs)
  | "idmapping", "maps_lower_root" => ∃ z : Int, v = .int z
  | "idmapping", "my_capset" => ∃ z : Int, v = .int z
  | "idmapping", "mallocarray" =>
      ∃ n s : Nat, args = [.int (n : Int), .int (s : Int)] ∧
        n < 2 ^ 64 ∧ s < 2 ^ 64 ∧
        (v = .ptr 0 0 ∨ ∃ (b : Block) (blk : Alloc),
          b ≠ Sealean.Extern.errnoBlock ∧
          v = .ptr b 0 ∧ st'.obj.mem.blocks b = some blk ∧
          n * s ≤ blk.size ∧ blk.canWrite 0 (n * s) = true)
  | "idmapping", "exit_if_null_" =>
      ∃ p : Val, args = [p] ∧
        ((p = .ptr 0 0 ∧ v = exitBoundaryVal 13) ∨
         (p ≠ .ptr 0 0 ∧ v = .undef))
  | "idmapping", "seprintf" =>
      ∃ (dst dstEnd fmt : Val) (rest : List Val),
        args = dst :: dstEnd :: fmt :: rest ∧ (v = .ptr 0 0 ∨ v = dst)
  | "newuidmap", "verify_range" => v = .int 0 ∨ v = .int 1
  | "open", "samedev_openat" => ∃ z : Int, v = .int z
  | "write_full", "write_full" => v = .int 0 ∨ v = .int (-1)
  | "fprintf", "fprintec" => ∃ z : Int, v = .int z
  | _, _ => False

/-- The only old-block content change allowed by a helper call beyond fresh
blocks at/above old `next` and the errno cell: `strtou_noneg` writes its 4-byte
status cell. -/
def StatusCellOnlyChange (blk blk' : Alloc) (so : Offset) : Prop :=
  blk'.size = blk.size ∧ blk'.writable = blk.writable ∧
  ∀ j : Nat, (j < so ∨ so + 4 ≤ j) → blk'.data j = blk.data j

/-- Helper preservation: frames/unit/globals/strings/eff and world non-mem/errno
fields are unchanged; next is nondecreasing; old blocks are unchanged except
the reserved errno cell (which extern steps may write), or the 4-byte status
cell for `strtou_noneg`; fresh blocks at/above old `next` are unconstrained. -/
def PinnedHelperPreserves (unit entry : String) (args : List Val)
    (st st' : WState) : Prop :=
  st'.frames = st.frames ∧
  st'.unit = st.unit ∧
  st'.globals = st.globals ∧
  st'.strings = st.strings ∧
  st'.world = { st.world with mem := st'.world.mem, errno := st'.world.errno } ∧
  st.obj.mem.next ≤ st'.obj.mem.next ∧
  (∀ b : Block, b < st.obj.mem.next →
    (unit = "idmapping" ∧ entry = "strtou_noneg" ∧
      ∃ (sb : Block) (so : Offset) (s : Val) (base lo hi : Int)
        (blk blk' : Alloc),
        b = sb ∧ args = [s, .ptr 0 0, .int base, .int lo, .int hi, .ptr sb so] ∧
        st.obj.mem.blocks sb = some blk ∧ st'.obj.mem.blocks sb = some blk' ∧
        StatusCellOnlyChange blk blk' so) ∨
    b = Sealean.Extern.errnoBlock ∨
    st'.obj.mem.blocks b = st.obj.mem.blocks b)

/-- Every direct helper call in the selected bodies terminates at the
`callWith` level within the profile fuel bound, returns `.normal` or an exit
`.ret` boundary, preserves the runtime invariant and helper preservation, and
satisfies its exact pre/post shape. It is quantified over an actual current
unit with a resolving lookup, arbitrary `ret`, tower `depth` (with `2 ≤ depth`),
and `fuel`; no selected-body result is mentioned and no runUnit-to-callWith fuel
simulation is needed. -/
def PinnedHelperContract (ctx : ExecCtx) (o : ExternOracle) (ranges : Nat)
    (unit entry : String) : Prop :=
  ∀ (currentUnit : String) (ret : CTy) (depth fuel : Nat) (st : WState)
    (args : List Val),
    st.currentUnit = some currentUnit →
    (∃ f : FuncRef,
      ctx.funcOf? currentUnit entry = some f ∧ f.name = entry ∧ f.unit = unit) →
    PinnedRuntimeInvariant ctx st →
    2 ≤ depth →
    fuel ≥ pinnedProfileFuel ranges →
    PinnedHelperPre unit entry st args →
      ∃ (st' : WState),
        ((∃ v : Val,
            callWith ctx o (machineAt ctx o depth) (fuel + 1)
              (.direct entry false) args ret st =
              .ok (st', .normal, some v) ∧
            PinnedRuntimeInvariant ctx st' ∧
            PinnedHelperPreserves unit entry args st st' ∧
            PinnedHelperPost unit entry ranges st args st' v) ∨
         (∃ code : Nat,
            callWith ctx o (machineAt ctx o depth) (fuel + 1)
              (.direct entry false) args ret st =
              .ok (st', .ret (some (exitBoundaryVal code)), none) ∧
            PinnedRuntimeInvariant ctx st' ∧
            PinnedHelperPreserves unit entry args st st' ∧
            PinnedHelperPost unit entry ranges st args st'
              (exitBoundaryVal code)))

def PinnedProfileContract (ctx : ExecCtx) (o : ExternOracle) (ranges : Nat) : Prop :=
  PinnedHelperContract ctx o ranges "shadowlog" "log_get_logfd" ∧
  PinnedHelperContract ctx o ranges "shadowlog" "log_get_progname" ∧
  PinnedHelperContract ctx o ranges "idmapping" "strtou_noneg" ∧
  PinnedHelperContract ctx o ranges "idmapping" "maps_lower_root" ∧
  PinnedHelperContract ctx o ranges "idmapping" "my_capset" ∧
  PinnedHelperContract ctx o ranges "idmapping" "mallocarray" ∧
  PinnedHelperContract ctx o ranges "idmapping" "exit_if_null_" ∧
  PinnedHelperContract ctx o ranges "idmapping" "seprintf" ∧
  PinnedHelperContract ctx o ranges "newuidmap" "verify_range" ∧
  PinnedHelperContract ctx o ranges "open" "samedev_openat" ∧
  PinnedHelperContract ctx o ranges "write_full" "write_full" ∧
  PinnedHelperContract ctx o ranges "fprintf" "fprintec"

namespace VerifyLemmas

private abbrev aEvalExpr := Sealean.C.Source.Admission.evalExpr
private abbrev aEvalLValue := Sealean.C.Source.Admission.evalLValue
private abbrev aEvalArgs := Sealean.C.Source.Admission.evalArgs

theorem evalExpr_ident_local (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (name : String) (ty : CTy) :
    aEvalExpr ctx h (fuel + 1) (.ident name .local ty) =
      (do
        let st ← EvalM.get
        match st.frames.head? with
        | none => EvalM.fail .unboundVariable
        | some f =>
            match f.local? name with
            | none => EvalM.fail .unboundVariable
            | some lv => readRef { block := f.block, off := lv.off } ty : EvalM Val)
:= rfl

theorem evalExpr_ident_global (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (name : String) (ty : CTy) :
    aEvalExpr ctx h (fuel + 1) (.ident name .global ty) =
      (do
        let st ← EvalM.get
        match st.currentUnit with
        | none => EvalM.fail .undefinedValue
        | some u =>
            match st.globalOf? u name with
            | some g => readRef { block := g.block, off := g.off } ty
            | none => EvalM.pure (.ptr libObjectBlockBase 0) : EvalM Val)
:= rfl

theorem evalExpr_intConst (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (v : Int) (ty : CTy) :
    aEvalExpr ctx h (fuel + 1) (.intConst v ty) =
      (convertM ty (.int v) : EvalM Val) := rfl

theorem evalExpr_strLit (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (idx : Nat) (ty : CTy) :
    aEvalExpr ctx h (fuel + 1) (.strLit idx ty) =
      (do
        let st ← EvalM.get
        match ctx.stringBytes? st.currentUnit idx with
        | none => EvalM.fail .undefinedValue
        | some bytes =>
            match st.stringBlock? bytes with
            | some b => EvalM.pure (.ptr b 0)
            | none => EvalM.fail .undefinedValue : EvalM Val)
:= rfl

theorem evalExpr_call_direct (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (name : String) (kind : IdentKind) (calleeTy : CTy)
    (args : List TExpr) (ty : CTy) :
    aEvalExpr ctx h (fuel + 1) (.call (.ident name kind calleeTy) args .direct ty) =
      (do
        let vs ← aEvalArgs ctx h fuel args
        h.call fuel (.direct name (kind == .libFunc)) vs ty : EvalM Val)
:= rfl

theorem evalExpr_call_indirect (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (callee : TExpr) (args : List TExpr) (ty : CTy) :
    aEvalExpr ctx h (fuel + 1) (.call callee args .indirect ty) =
      (do
        let cv ← aEvalExpr ctx h fuel callee
        let vs ← aEvalArgs ctx h fuel args
        h.call fuel (.indirect cv) vs ty : EvalM Val)
:= rfl

theorem evalExpr_memberPtr_none (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (base : TExpr) (record field : String) (offset : Nat) (ty : CTy) :
    aEvalExpr ctx h (fuel + 1)
        (.memberPtr base record field offset none none ty) =
      (do
        let lv ← aEvalLValue ctx h fuel
          (.memberPtr base record field offset none none ty)
        readLValue lv : EvalM Val)
:= rfl

theorem evalExpr_member_none (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (base : TExpr) (record field : String) (offset : Nat) (ty : CTy) :
    aEvalExpr ctx h (fuel + 1)
        (.member base record field offset none none ty) =
      (do
        let lv ← aEvalLValue ctx h fuel
          (.member base record field offset none none ty)
        readLValue lv : EvalM Val)
:= rfl

theorem evalExpr_postIncr (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (e : TExpr) (ty : CTy) :
    aEvalExpr ctx h (fuel + 1) (.postIncr e ty) =
      (do
        let lv ← aEvalLValue ctx h fuel e
        let old ← readLValue lv
        let st ← EvalM.get
        match stepValue st lv.ty old 1 with
        | .error f => EvalM.fail f
        | .ok new => do
            writeLValue lv new
            convertM ty old : EvalM Val)
:= rfl

theorem evalExpr_unary_not (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (e : TExpr) (ty : CTy) :
    aEvalExpr ctx h (fuel + 1) (.unary .not e ty) =
      (do
        let v ← aEvalExpr ctx h fuel e
        let b ← truthyM v
        convertM ty (.int (if b then 0 else 1)) : EvalM Val)
:= rfl

theorem evalExpr_unary_indirection (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (e : TExpr) (ty : CTy) :
    aEvalExpr ctx h (fuel + 1) (.unary .indirection e ty) =
      (do
        let p ← aEvalExpr ctx h fuel e
        match p with
        | .ptr b o => readRef { block := b, off := o } ty
        | _ => EvalM.fail .undefinedValue : EvalM Val)
:= rfl

theorem evalExpr_binary (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (op : TBOp) (lhs rhs : TExpr) (ty : CTy) :
    aEvalExpr ctx h (fuel + 1) (.binary op lhs rhs ty) =
      (do
        let a ← aEvalExpr ctx h fuel lhs
        match op with
        | .and => do
            let a' ← truthyM a
            if a' then do
              let b ← aEvalExpr ctx h fuel rhs
              let b' ← truthyM b
              convertM ty (.int (if b' then 1 else 0))
            else convertM ty (.int 0)
        | .or => do
            let a' ← truthyM a
            if a' then convertM ty (.int 1)
            else do
              let b ← aEvalExpr ctx h fuel rhs
              let b' ← truthyM b
              convertM ty (.int (if b' then 1 else 0))
        | _ => do
            let b ← aEvalExpr ctx h fuel rhs
            let st ← EvalM.get
            match applyBin st.obj op ty lhs.ty rhs.ty a b with
            | .error f => EvalM.fail f
            | .ok v => EvalM.pure v : EvalM Val)
:= rfl

theorem evalExpr_assign (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (op : TAssignOp) (lhs rhs : TExpr) (ty : CTy) :
    aEvalExpr ctx h (fuel + 1) (.assign op lhs rhs ty) =
      (do
        let lv ← aEvalLValue ctx h fuel lhs
        if op = .assign then do
          let v ← aEvalExpr ctx h fuel rhs
          let v' ← convertM lv.ty v
          writeLValue lv v'
          convertM ty v'
        else do
          let old ← readLValue lv
          let v ← aEvalExpr ctx h fuel rhs
          let st ← EvalM.get
          match applyBin st.obj (compoundBinOp op) lv.ty lv.ty rhs.ty old v with
          | .error f => EvalM.fail f
          | .ok new => do
              let new' ← convertM lv.ty new
              writeLValue lv new'
              convertM ty new' : EvalM Val)
:= rfl

theorem evalExpr_comma (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (lhs rhs : TExpr) (ty : CTy) :
    aEvalExpr ctx h (fuel + 1) (.comma lhs rhs ty) =
      (do
        let _ ← aEvalExpr ctx h fuel lhs
        let v ← aEvalExpr ctx h fuel rhs
        convertM ty v : EvalM Val)
:= rfl

theorem evalExpr_stmtExpr (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (body : List TStmt) (value : Option TExpr) (ty : CTy) :
    aEvalExpr ctx h (fuel + 1) (.stmtExpr body value ty) =
      (do
        let last ← h.block fuel body
        match value with
        | some _ =>
            match last with
            | some v => convertM ty v
            | none => EvalM.fail .undefinedValue
        | none => EvalM.pure .undef : EvalM Val)
:= rfl

theorem evalExpr_compound (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (ty : CTy) (inits : List TInit) :
    aEvalExpr ctx h (fuel + 1) (.compound ty inits) =
      (do
        let st ← EvalM.get
        let extent := match ty with
          | .array elem 0 => max 1 (inits.length * elem.sizeOf)
          | _ => max 1 ty.sizeOf
        let r := Mem.alloc st.obj.mem extent
        EvalM.set (st.setObj { st.obj with mem := r.1 })
        initInto ctx h fuel { block := r.2, off := 0 } ty (.list inits)
        if ty.isScalar then
          readRef { block := r.2, off := 0 } ty
        else
          EvalM.pure (.ptr r.2 0) : EvalM Val)
:= rfl

theorem evalLValue_ident_local (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (name : String) (ty : CTy) :
    aEvalLValue ctx h (fuel + 1) (.ident name .local ty) =
      (do
        let st ← EvalM.get
        match st.frames.head? with
        | none => EvalM.fail .unboundVariable
        | some f =>
            match f.local? name with
            | none => EvalM.fail .unboundVariable
            | some lv =>
                EvalM.pure { ref := { block := f.block, off := lv.off }, ty := ty, bit := none } : EvalM Sealean.C.Source.Admission.LValue)
:= rfl

theorem evalLValue_memberPtr_none (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (base : TExpr) (record field : String) (offset : Nat) (ty : CTy) :
    aEvalLValue ctx h (fuel + 1)
        (.memberPtr base record field offset none none ty) =
      (do
        let p ← aEvalExpr ctx h fuel base
        match p, (none : Option Nat), (none : Option Nat) with
        | .ptr b o, some bit, some w =>
            EvalM.pure ({ ref := { block := b, off := o + offset + bit / 8 }, ty := ty, bit := some (bit % 8, w) } : Sealean.C.Source.Admission.LValue)
        | .ptr b o, _, _ =>
            EvalM.pure { ref := { block := b, off := o + offset }, ty := ty, bit := none }
        | _, _, _ => EvalM.fail .undefinedValue : EvalM Sealean.C.Source.Admission.LValue)
:= rfl

theorem evalArgs_nil (ctx : ExecCtx) (h : Hooks) (fuel : Nat) :
    aEvalArgs ctx h (fuel + 1) [] = EvalM.pure [] := rfl

theorem evalArgs_cons (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (a : TExpr) (rest : List TExpr) :
    aEvalArgs ctx h (fuel + 1) (a :: rest) =
      (do
        let v ← aEvalExpr ctx h fuel a
        let vs ← aEvalArgs ctx h fuel rest
        EvalM.pure (v :: vs) : EvalM (List Val))
:= rfl

theorem runInstrsWith_nop (ctx : ExecCtx) (o : ExternOracle) (m : Machine)
    (fuel : Nat) (code : List Instr) (pc : Nat) (last : Option Val)
    (h : code[pc]? = some .nop) :
    Sealean.C.Source.Admission.runInstrsWith ctx o m (Nat.succ fuel) code pc last =
      Sealean.C.Source.Admission.runInstrsWith ctx o m fuel code (pc + 1) last := by
  unfold Sealean.C.Source.Admission.runInstrsWith
  dsimp only
  rw [h]
  try rfl

theorem runInstrsWith_enterScope (ctx : ExecCtx) (o : ExternOracle) (m : Machine)
    (fuel : Nat) (code : List Instr) (pc : Nat) (last : Option Val)
    (h : code[pc]? = some .enterScope) :
    Sealean.C.Source.Admission.runInstrsWith ctx o m (Nat.succ fuel) code pc last =
      (do
        EvalM.modify (fun st => updateTop st (fun f =>
          { f with scopes := (f.locals, f.cursor) :: f.scopes }))
        Sealean.C.Source.Admission.runInstrsWith ctx o m fuel code (pc + 1) last : EvalM (Option Val)) := by
  unfold Sealean.C.Source.Admission.runInstrsWith
  dsimp only
  rw [h]
  try rfl

theorem runInstrsWith_exitScope (ctx : ExecCtx) (o : ExternOracle) (m : Machine)
    (fuel : Nat) (code : List Instr) (pc : Nat) (last : Option Val)
    (h : code[pc]? = some .exitScope) :
    Sealean.C.Source.Admission.runInstrsWith ctx o m (Nat.succ fuel) code pc last =
      (do
        EvalM.modify (fun st => updateTop st (fun f =>
          match f.scopes with
          | [] => f
          | (ls, cur) :: rest => { f with scopes := rest, locals := ls, cursor := cur }))
        Sealean.C.Source.Admission.runInstrsWith ctx o m fuel code (pc + 1) last : EvalM (Option Val)) := by
  unfold Sealean.C.Source.Admission.runInstrsWith
  dsimp only
  rw [h]
  try rfl

theorem runInstrsWith_goto (ctx : ExecCtx) (o : ExternOracle) (m : Machine)
    (fuel : Nat) (code : List Instr) (pc : Nat) (last : Option Val)
    (d pc' : Nat) (h : code[pc]? = some (.goto d pc')) :
    Sealean.C.Source.Admission.runInstrsWith ctx o m (Nat.succ fuel) code pc last =
      (do
        EvalM.modify (fun st => updateTop st (fun f => setScopeTo f d))
        Sealean.C.Source.Admission.runInstrsWith ctx o m fuel code pc' last : EvalM (Option Val)) := by
  unfold Sealean.C.Source.Admission.runInstrsWith
  dsimp only
  rw [h]
  try rfl

theorem runInstrsWith_eval (ctx : ExecCtx) (o : ExternOracle) (m : Machine)
    (fuel : Nat) (code : List Instr) (pc : Nat) (last : Option Val)
    (e : TExpr) (h : code[pc]? = some (.eval e)) :
    Sealean.C.Source.Admission.runInstrsWith ctx o m (Nat.succ fuel) code pc last =
      (do
        let v ← Sealean.C.Source.Admission.evalExpr ctx (machineHooks m) fuel e
        Sealean.C.Source.Admission.runInstrsWith ctx o m fuel code (pc + 1) (some v) : EvalM (Option Val)) := by
  unfold Sealean.C.Source.Admission.runInstrsWith
  dsimp only
  rw [h]
  try rfl

theorem runInstrsWith_jumpIfFalse (ctx : ExecCtx) (o : ExternOracle) (m : Machine)
    (fuel : Nat) (code : List Instr) (pc : Nat) (last : Option Val)
    (e : TExpr) (pc' : Nat) (h : code[pc]? = some (.jumpIfFalse e pc')) :
    Sealean.C.Source.Admission.runInstrsWith ctx o m (Nat.succ fuel) code pc last =
      (do
        let v ← Sealean.C.Source.Admission.evalExpr ctx (machineHooks m) fuel e
        let b ← Sealean.C.Source.Admission.truthyM v
        Sealean.C.Source.Admission.runInstrsWith ctx o m fuel code (if b then pc + 1 else pc') last : EvalM (Option Val)) := by
  unfold Sealean.C.Source.Admission.runInstrsWith
  dsimp only
  rw [h]
  try rfl

theorem runInstrsWith_jumpIfTrue (ctx : ExecCtx) (o : ExternOracle) (m : Machine)
    (fuel : Nat) (code : List Instr) (pc : Nat) (last : Option Val)
    (e : TExpr) (pc' : Nat) (h : code[pc]? = some (.jumpIfTrue e pc')) :
    Sealean.C.Source.Admission.runInstrsWith ctx o m (Nat.succ fuel) code pc last =
      (do
        let v ← Sealean.C.Source.Admission.evalExpr ctx (machineHooks m) fuel e
        let b ← Sealean.C.Source.Admission.truthyM v
        Sealean.C.Source.Admission.runInstrsWith ctx o m fuel code (if b then pc' else pc + 1) last : EvalM (Option Val)) := by
  unfold Sealean.C.Source.Admission.runInstrsWith
  dsimp only
  rw [h]
  try rfl

theorem runInstrsWith_ret_none (ctx : ExecCtx) (o : ExternOracle) (m : Machine)
    (fuel : Nat) (code : List Instr) (pc : Nat) (last : Option Val)
    (h : code[pc]? = some (.ret none)) :
    Sealean.C.Source.Admission.runInstrsWith ctx o m (Nat.succ fuel) code pc last =
      (EvalM.ret none : EvalM (Option Val)) := by
  unfold Sealean.C.Source.Admission.runInstrsWith
  dsimp only
  rw [h]
  try rfl

theorem runInstrsWith_ret_some (ctx : ExecCtx) (o : ExternOracle) (m : Machine)
    (fuel : Nat) (code : List Instr) (pc : Nat) (last : Option Val)
    (e : TExpr) (h : code[pc]? = some (.ret (some e))) :
    Sealean.C.Source.Admission.runInstrsWith ctx o m (Nat.succ fuel) code pc last =
      (do
        let v ← Sealean.C.Source.Admission.evalExpr ctx (machineHooks m) fuel e
        (EvalM.ret (some v) : EvalM (Option Val))) := by
  unfold Sealean.C.Source.Admission.runInstrsWith
  dsimp only
  rw [h]
  try rfl

theorem runInstrsWith_decl (ctx : ExecCtx) (o : ExternOracle) (m : Machine)
    (fuel : Nat) (code : List Instr) (pc : Nat) (last : Option Val)
    (name : String) (ty : CTy) (init : Option TInit)
    (h : code[pc]? = some (.decl name ty init)) :
    Sealean.C.Source.Admission.runInstrsWith ctx o m (Nat.succ fuel) code pc last =
      (do
        let st ← EvalM.get
        match st.frames.head? with
        | none => EvalM.fail .undefinedValue
        | some f =>
            let off := alignTo f.cursor ty.alignOf
            let extent := ctx.initExtent st.currentUnit ty init
            match st.obj.mem.block? f.block with
            | none => EvalM.fail .invalidPointer
            | some blk =>
                if off + extent > blk.size then EvalM.fail .outOfBounds
                else do
                  EvalM.set (st.setTop
                    { f with cursor := off + extent,
                             locals := (name, { off := off, ty := ty }) :: f.locals })
                  match init with
                  | none => EvalM.pure ()
                  | some i =>
                      Sealean.C.Source.Admission.initInto ctx (machineHooks m) fuel
                        { block := f.block, off := off } ty i
        Sealean.C.Source.Admission.runInstrsWith ctx o m fuel code (pc + 1) last : EvalM (Option Val)) := by
  unfold Sealean.C.Source.Admission.runInstrsWith
  dsimp only
  rw [h]
  try rfl

theorem evalLValue_unary_indirection (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (e : TExpr) (ty : CTy) :
    aEvalLValue ctx h (fuel + 1) (.unary .indirection e ty) =
      (do
        let p ← aEvalExpr ctx h fuel e
        match p with
        | .ptr b o =>
            EvalM.pure
              ({ ref := { block := b, off := o }, ty := ty, bit := none } :
                Sealean.C.Source.Admission.LValue)
        | _ => EvalM.fail .undefinedValue :
          EvalM Sealean.C.Source.Admission.LValue) := rfl

theorem evalExpr_ident_func (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (name : String) (ty : CTy) :
    aEvalExpr ctx h (fuel + 1) (.ident name .func ty) =
      (do
        let st ← EvalM.get
        match st.currentUnit with
        | none => EvalM.fail .undefinedValue
        | some u =>
            match ctx.funcOf? u name with
            | some f => EvalM.pure f.addr
            | none => EvalM.fail .invalidPointer : EvalM Val) := rfl

theorem evalExpr_cond (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (c a b : TExpr) (ty : CTy) :
    aEvalExpr ctx h (fuel + 1) (.cond c a b ty) =
      (do
        let cv ← aEvalExpr ctx h fuel c
        let t ← truthyM cv
        let v ← if t then aEvalExpr ctx h fuel a else aEvalExpr ctx h fuel b
        convertM ty v : EvalM Val) := rfl

end VerifyLemmas

/-! ## C8 — reusable stub-call, allocation and state-shape lemmas -/

theorem totality_evalExpr_intConst (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (v : Int) (ty : CTy) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.intConst v ty) =
      (convertM ty (.int v) : EvalM Val) := rfl

theorem totality_runInstrsWith_ret_some (ctx : ExecCtx) (o : ExternOracle) (m : Machine)
    (fuel : Nat) (code : List Instr) (pc : Nat) (last : Option Val)
    (e : TExpr) (h : code[pc]? = some (.ret (some e))) :
    runInstrsWith ctx o m (Nat.succ fuel) code pc last =
      (do
        let v ← Sealean.C.Source.Admission.evalExpr ctx (machineHooks m) fuel e
        (EvalM.ret (some v) : EvalM (Option Val))) := by
  unfold runInstrsWith
  dsimp only
  rw [h]

theorem totality_evalM_get_bind {α : Type} (f : WState → EvalM α) (st : WState) :
    (EvalM.get >>= f) st = f st st := by
  change (EvalM.bind EvalM.get f) st = f st st
  unfold EvalM.bind EvalM.get
  rfl

theorem totality_canonical_i32_zero : Canonical .i32 (.int 0) := by
  unfold Canonical Encodable encoded
  simp only [chunkOf?, Chunk.encode, Chunk.encodeInt, Chunk.decode]
  constructor
  · constructor
    · intro h; cases h
    · intro cell h
      simp only [List.mem_map, List.mem_range] at h
      rcases h with ⟨i, hi, rfl⟩
      intro hne; cases hne
  · decide

theorem totality_canonical_u8_zero : Canonical .u8 (.int 0) := by
  unfold Canonical Encodable encoded
  simp only [chunkOf?, Chunk.encode, Chunk.encodeInt, Chunk.decode]
  constructor
  · constructor
    · intro h; cases h
    · intro cell h
      simp only [List.mem_map, List.mem_range] at h
      rcases h with ⟨i, hi, rfl⟩
      intro hne; cases hne
  · decide

theorem totality_canonical_u64_zero : Canonical .u64 (.int 0) := by
  unfold Canonical Encodable encoded
  simp only [chunkOf?, Chunk.encode, Chunk.encodeInt, Chunk.decode]
  constructor
  · constructor
    · intro h; cases h
    · intro cell h
      simp only [List.mem_map, List.mem_range] at h
      rcases h with ⟨i, hi, rfl⟩
      intro hne; cases hne
  · decide

theorem totality_canonical_ptr (u : OTy) (b : Block) (o : Offset) :
    Canonical (.ptr u) (.ptr b o) := by
  unfold Canonical Encodable encoded
  simp only [chunkOf?, Chunk.encode, Chunk.decode]
  constructor
  · constructor
    · intro h; cases h
    · intro cell h
      simp only [List.mem_map, List.mem_range] at h
      rcases h with ⟨i, hi, rfl⟩
      intro hne; cases hne
  · have hr : List.range 8 = [0,1,2,3,4,5,6,7] := rfl
    simp [hr]

theorem totality_mem_store_shape {m m' : Mem} {c : Chunk} {b : Block} {o : Offset} {v : Val}
    (h : m.store c b o v = .ok m') :
    ∃ blk, m.blocks b = some blk ∧ o + c.size ≤ blk.size ∧ o % c.align = 0 ∧
      blk.canWrite o c.size = true ∧
      m' = { m with blocks := fun x =>
        if x = b then some (blk.writeRange o (c.encode v)) else m.blocks x } := by
  unfold Mem.store at h
  cases hblk : m.blocks b with
  | none => simp [hblk] at h
  | some blk =>
      simp only [hblk] at h
      by_cases hgt : o + c.size > blk.size
      · simp [hgt] at h
      · have hle : o + c.size ≤ blk.size := Nat.le_of_not_gt hgt
        by_cases hmod : o % c.align ≠ 0
        · simp [hgt, hmod] at h
        · have hmod0 : o % c.align = 0 := by
            by_cases hz : o % c.align = 0
            · exact hz
            · exact absurd hz hmod
          cases hcw : blk.canWrite o c.size with
          | false =>
              simp [hgt, hmod, hcw] at h
          | true =>
              simp only [hgt, hmod, hcw] at h
              simp only [Bool.not_true, Bool.false_eq_true, ite_false,
                Except.ok.injEq] at h
              exact ⟨blk, rfl, hle, hmod0, hcw, h.symm⟩

theorem totality_storeScalar_shape {m : ObjMem} {r : Ref} {t : OTy} {v : Val} {m' : ObjMem}
    (h : storeScalar m r t v = .ok m') :
    ∃ c, chunkOf? t = some c ∧
      ∃ blk, m.mem.blocks r.block = some blk ∧ r.off + c.size ≤ blk.size ∧
        r.off % c.align = 0 ∧ blk.canWrite r.off c.size = true ∧
        m'.mem = { m.mem with
          blocks := (fun x =>
            if x = r.block then some (blk.writeRange r.off (c.encode v))
            else m.mem.blocks x) } := by
  unfold storeScalar at h
  cases hc : chunkOf? t with
  | none => simp [hc] at h
  | some c =>
      simp only [hc] at h
      cases hst : m.mem.store c r.block r.off v with
      | error f => simp [hst] at h
      | ok mem' =>
          simp only [hst, Except.ok.injEq] at h
          obtain ⟨blk, hblk, hbound, halign, hw, hmem⟩ :=
            totality_mem_store_shape hst
          refine ⟨c, rfl, blk, hblk, hbound, halign, hw, ?_⟩
          subst h
          simp [hmem]

theorem totality_storeScalar_ok_of {m : ObjMem} {r : Ref} {t : OTy} {v : Val} {c : Chunk}
    (hc : chunkOf? t = some c) {blk : Alloc}
    (hblk : m.mem.blocks r.block = some blk)
    (hbound : r.off + c.size ≤ blk.size)
    (halign : r.off % c.align = 0)
    (hw : blk.canWrite r.off c.size = true) :
    ∃ m', storeScalar m r t v = .ok m' ∧
      (∀ b, b ≠ r.block → m'.mem.blocks b = m.mem.blocks b) ∧
      m'.mem.next = m.mem.next := by
  unfold storeScalar
  rw [hc]
  unfold Mem.store
  simp only [hblk]
  have hnot : ¬ r.off + c.size > blk.size := Nat.not_lt.mpr hbound
  simp only [hnot, ite_false]
  rw [ite_eq_right (by simp [halign])]
  simp only [hw, Bool.not_true, ite_false]
  refine ⟨_, rfl, ?_, rfl⟩
  intro b hb
  simp [hb]

theorem totality_fresh_canWrite (size off len : Nat) :
    (Alloc.fresh size).canWrite off len = true := by
  simp [Alloc.canWrite, Alloc.fresh]

theorem totality_finishReturn_scalar_ret
    (frame : Frame) (st : WState) (retTy : CTy) (v : Val) (t : OTy) (blk : Alloc) (c : Chunk)
    (hret : frame.retTy = retTy) (hslot : frame.retSlot = 0)
    (hscalar : retTy.isScalar = true) (hnotvoid : retTy.isVoid = false)
    (hcty : ctyToOTy? retTy = some t) (hc : chunkOf? t = some c) (hcs : c.size ≤ 8)
    (hconv : CTy.convert retTy v = .ok v) (hcanon : Canonical t v)
    (hblk : st.obj.mem.blocks frame.block = some blk)
    (hblkSize : blk.size = 8)
    (hblkW : blk.writable = fun _ => true) :
    ∃ obj' : ObjMem,
      finishReturn frame st (.ret (some v)) = .ok (st.setObj obj', v) ∧
      obj'.mem.next = st.obj.mem.next ∧
      (∀ b, b ≠ frame.block → obj'.mem.blocks b = st.obj.mem.blocks b) := by
  have hbound : frame.retSlot + c.size ≤ blk.size := by
    rw [hslot, hblkSize]
    simpa using hcs
  have halign : frame.retSlot % c.align = 0 := by rw [hslot]; simp
  have hw : blk.canWrite frame.retSlot c.size = true := by
    rw [hslot]
    simp [Alloc.canWrite, hblkW]
  obtain ⟨obj', hstoreOk, hblocksOther, hnextObj⟩ :=
    totality_storeScalar_ok_of (m := st.obj)
      (r := { block := frame.block, off := frame.retSlot })
      (t := t) (v := v) hc hblk hbound halign hw
  have hload : loadScalar obj' { block := frame.block, off := frame.retSlot } t = .ok v := by
    exact storeScalar_load_canonical hstoreOk hcanon
  simp only [finishReturn, hret, hnotvoid, Bool.false_eq_true, ite_false,
    hconv, hscalar, ite_true, hcty]
  simp only [hstoreOk, hload]
  exact ⟨obj', rfl, hnextObj, by intro b hb; exact hblocksOther b hb⟩

def TotalityShape (st st' : WState) : Prop :=
  st'.frames = st.frames ∧ st'.unit = st.unit ∧ st'.globals = st.globals ∧
  st'.strings = st.strings ∧
  st'.world = { st.world with mem := st'.obj.mem } ∧
  st'.obj.mem.next = st.obj.mem.next + 1 ∧
  (∀ b, b < st.obj.mem.next → st'.obj.mem.blocks b = st.obj.mem.blocks b) ∧
  (∀ b, st'.obj.mem.next ≤ b → st'.obj.mem.blocks b = st.obj.mem.blocks b)

private theorem totality_not_add_one_le (a : Nat) : ¬ (a + 1 ≤ a) := by omega

theorem totality_openFrame_zeroStub
    (ctx : ExecCtx) (f : FuncRef) (args : List Val) (st : WState)
    (hparams : f.params = [])
    (hbody : f.body = .return (some (.intConst 0 f.ret)))
    (hsize : f.ret.sizeOf ≤ 8) :
    openFrame ctx f args st =
      .ok (st.setObj { st.obj with mem := (Mem.alloc st.obj.mem 8).1 },
           { func := f.name, unit := f.unit, block := st.obj.mem.next,
             retSlot := 0, retTy := f.ret, locals := [], variadic := args,
             scopes := [], cursor := 8 }) := by
  unfold openFrame
  simp only [hparams, slotLayout, retReserve]
  have hmax : max 8 f.ret.sizeOf = 8 := by omega
  simp only [hmax]
  have hfs : frameSizeWith (fun ty init => ctx.initExtent (some f.unit) ty init) 8 f.body = 8 := by
    rw [hbody]
    unfold frameSizeWith frameMaxWith layoutFuel
    simp only [stmtWeight, exprWeight, stmtLayoutWith, exprLayoutWith]
    simp
  simp only [hfs, Mem.alloc, Sealean.C.Source.Admission.bindParams, List.length_nil,
    List.drop_zero]

theorem totality_runFunction_zeroStub
    (ctx : ExecCtx) (o : ExternOracle) (d k : Nat) (f : FuncRef)
    (args : List Val) (st : WState) (v : Val) (t : OTy) (c : Chunk)
    (hparams : f.params = [])
    (hbody : f.body = .return (some (.intConst 0 f.ret)))
    (hsize : f.ret.sizeOf ≤ 8)
    (hscalar : f.ret.isScalar = true)
    (hnotvoid : f.ret.isVoid = false)
    (hcty : ctyToOTy? f.ret = some t)
    (hc : chunkOf? t = some c) (hcs : c.size ≤ 8)
    (hconv : CTy.convert f.ret (.int 0) = .ok v)
    (hconvV : CTy.convert f.ret v = .ok v)
    (hcanon : Canonical t v)
    (hnotExit : isExitBoundaryVal v = none) :
    ∃ st', runFunctionWith ctx o (machineAt ctx o (d + 1)) (k + 10) f args st =
        .ok (st', .normal, some v) ∧ TotalityShape st st' := by
  let st1 : WState := st.setObj { st.obj with mem := (Mem.alloc st.obj.mem 8).1 }
  let frame : Frame :=
    { func := f.name, unit := f.unit, block := st.obj.mem.next,
      retSlot := 0, retTy := f.ret, locals := [], variadic := args,
      scopes := [], cursor := 8 }
  have hof : openFrame ctx f args st = .ok (st1, frame) :=
    totality_openFrame_zeroStub ctx f args st hparams hbody hsize
  have hcomp : compileBody [f.body] = .ok [Instr.ret (some (.intConst 0 f.ret))] := by
    rw [hbody]; rfl
  have hframeState : { st1 with frames := frame :: st.frames } =
      { obj := st1.obj, world := st1.world, globals := st1.globals,
        frames := frame :: st.frames, strings := st1.strings, unit := st1.unit } := by
    simp [st1, WState.setObj]
  have hevalFun : Sealean.C.Source.Admission.evalExpr ctx
      (machineHooks (machineAt ctx o d)) (k + 8)
      (.intConst 0 f.ret) = EvalM.pure v := by
    rw [show k + 8 = (k + 7) + 1 by omega, totality_evalExpr_intConst]
    simp [convertM, hconv]
  have hrunGen : ∀ (s : WState),
      runInstrsWith ctx o (machineAt ctx o d) (k + 9)
        [Instr.ret (some (.intConst 0 f.ret))] 0 none s =
        .ok (s, .ret (some v), none) := by
    intro s
    rw [show k + 9 = (k + 8) + 1 by omega,
      totality_runInstrsWith_ret_some ctx o (machineAt ctx o d) (k + 8)
        [Instr.ret (some (.intConst 0 f.ret))] 0 none (.intConst 0 f.ret) rfl]
    simp only [hevalFun]
    change (EvalM.bind (EvalM.pure v) (fun v => EvalM.ret (some v))) s =
      .ok (s, .ret (some v), none)
    rfl
  have hmemAlloc : (Mem.alloc st.obj.mem 8).1.next = st.obj.mem.next + 1 := rfl
  have hblkAt : (Mem.alloc st.obj.mem 8).1.blocks st.obj.mem.next =
      some (Alloc.fresh 8) := by simp [Mem.alloc]
  have hblkOld : ∀ b, b < st.obj.mem.next →
      (Mem.alloc st.obj.mem 8).1.blocks b = st.obj.mem.blocks b := by
    intro b hb
    have hbne : b ≠ st.obj.mem.next := Nat.ne_of_lt hb
    simp [Mem.alloc, hbne]
  have hst3 : (match ({ st1 with frames := frame :: st.frames } : WState).frames with
      | _ :: rest => { ({ st1 with frames := frame :: st.frames } : WState) with frames := rest }
      | [] => { st1 with frames := frame :: st.frames }) = st1 := by
    simp [st1, WState.setObj]
  have hst1Blk : st1.obj.mem.blocks frame.block = some (Alloc.fresh 8) := by
    simp [st1, frame, WState.setObj, hblkAt]
  have hst1Next : st1.obj.mem.next = st.obj.mem.next + 1 := by
    simp [st1, WState.setObj, Mem.alloc]
  obtain ⟨obj', hfin, hnextObj, hblocksOther⟩ :=
    totality_finishReturn_scalar_ret frame st1 f.ret v t (Alloc.fresh 8) c
      rfl rfl hscalar hnotvoid hcty hc hcs hconvV hcanon hst1Blk rfl rfl
  refine ⟨st1.setObj obj', ?_, ?_⟩
  · rw [show k + 10 = (k + 9) + 1 by omega]
    simp only [runFunctionWith, hof, hcomp, machineAt, hrunGen]
    simp only [hst3, hnotExit]
    rw [hfin]
  · have hnext' : (st1.setObj obj').obj.mem.next = st.obj.mem.next + 1 := by
      simp [WState.setObj, hnextObj, hst1Next]
    have hold : ∀ b, b < st.obj.mem.next →
        (st1.setObj obj').obj.mem.blocks b = st.obj.mem.blocks b := by
      intro b hb
      have hbne : b ≠ frame.block := by
        intro hbeq
        have hblt : b < frame.block := hb
        rw [hbeq] at hblt
        exact Nat.lt_irrefl _ hblt
      simp only [WState.setObj]
      rw [hblocksOther b hbne]
      simp only [st1, WState.setObj]
      exact hblkOld b hb
    have hhigh : ∀ b, (st1.setObj obj').obj.mem.next ≤ b →
        (st1.setObj obj').obj.mem.blocks b = st.obj.mem.blocks b := by
      intro b hb
      have hbne : b ≠ frame.block := by
        intro hbeq
        have : b = st.obj.mem.next := by simpa [frame] using hbeq
        have hble : st.obj.mem.next + 1 ≤ st.obj.mem.next := by
          rw [this] at hb
          simpa [hnext', hst1Next] using hb
        exact absurd hble (totality_not_add_one_le _)
      simp only [WState.setObj]
      rw [hblocksOther b hbne]
      simp only [st1, WState.setObj]
      have hbneOld : b ≠ st.obj.mem.next := by
        intro hEq
        have hble : st.obj.mem.next + 1 ≤ st.obj.mem.next := by
          rw [hEq] at hb
          simpa [hnext', hst1Next] using hb
        exact absurd hble (totality_not_add_one_le _)
      simp [Mem.alloc, hbneOld]
    refine ⟨?_, ?_, ?_, ?_, ?_, hnext', hold, hhigh⟩
    · simp [WState.setObj, st1, WState.setObj]
    · simp [WState.setObj, st1, WState.setObj]
    · simp [WState.setObj, st1, WState.setObj]
    · simp [WState.setObj, st1, WState.setObj]
    · simp [WState.setObj, st1, WState.setObj]

theorem totality_zeroStub_callWith
    (ctx : ExecCtx) (o : ExternOracle) (d k : Nat)
    (curUnit entry : String) (f : FuncRef) (args : List Val) (ret : CTy)
    (st : WState) (v : Val) (t : OTy) (c : Chunk)
    (hcurrent : st.currentUnit = some curUnit)
    (hres : ctx.funcOf? curUnit entry = some f)
    (hparams : f.params = [])
    (hbody : f.body = .return (some (.intConst 0 f.ret)))
    (hsize : f.ret.sizeOf ≤ 8)
    (hscalar : f.ret.isScalar = true)
    (hnotvoid : f.ret.isVoid = false)
    (hcty : ctyToOTy? f.ret = some t)
    (hc : chunkOf? t = some c) (hcs : c.size ≤ 8)
    (hconv : CTy.convert f.ret (.int 0) = .ok v)
    (hconvV : CTy.convert f.ret v = .ok v)
    (hcanon : Canonical t v)
    (hnotExit : isExitBoundaryVal v = none) :
    ∃ st', callWith ctx o (machineAt ctx o (d + 2)) (k + 11)
        (.direct entry false) args ret st = .ok (st', .normal, some v) ∧
      TotalityShape st st' := by
  obtain ⟨st', hrun, hshape⟩ :=
    totality_runFunction_zeroStub ctx o d k f args st v t c hparams hbody hsize
      hscalar hnotvoid hcty hc hcs hconv hconvV hcanon hnotExit
  refine ⟨st', ?_, hshape⟩
  rw [show k + 11 = (k + 10) + 1 by omega]
  simp only [callWith, totality_evalM_get_bind, hcurrent, hres,
    Bool.false_eq_true, ite_false, machineAt]
  exact hrun

/-! ## S7 — model context, profile nonvacuity, and main all-input theorems -/

theorem pinned_model_context_witness :
    ∃ (ctx : ExecCtx) (o : ExternOracle),
      SelectedBodiesPinned ctx ∧ PinnedExternContract o ∧
      PinnedProfileContract ctx o 1 := by
  sorry

theorem pinned_get_map_ranges_total
    {ctx : ExecCtx} {o : ExternOracle} {st : WState}
    {rangesArg argcArg : Int} {argvBlk : Block}
    {argStrings : List (List UInt8)}
    (hsel : SelectedBodiesPinned ctx)
    (hadm : GetMapRangesAdmission ctx st rangesArg argcArg argvBlk argStrings)
    (hext : PinnedExternContract o)
    (hprof : PinnedProfileContract ctx o
      (if 0 ≤ rangesArg then rangesArg.toNat else 0)) :
    ∃ (st' : WState) (v : Val),
      runUnit ctx o "idmapping" "get_map_ranges"
        (getMapRangesFuel (if 0 ≤ rangesArg then rangesArg.toNat else 0)) st
        [.int rangesArg, .int argcArg, .ptr argvBlk 0] = .ok (st', v) ∧
      GetMapRangesOutcome v := by
  sorry

theorem pinned_verify_ranges_total
    {ctx : ExecCtx} {o : ExternOracle} {st : WState}
    {rangesArg : Int} {pw : Val} {entry : Sealean.Newuidmap.PasswdEntry}
    {mapsBlk : Block} {mapsOff : Offset}
    (hsel : SelectedBodiesPinned ctx)
    (hadm : VerifyRangesAdmission ctx st rangesArg pw entry mapsBlk mapsOff)
    (hext : PinnedExternContract o)
    (hprof : PinnedProfileContract ctx o
      (if 0 ≤ rangesArg then rangesArg.toNat else 0)) :
    ∃ (st' : WState) (v : Val),
      runUnit ctx o "newuidmap" "verify_ranges"
        (verifyRangesFuel (if 0 ≤ rangesArg then rangesArg.toNat else 0)) st
        [pw, .int rangesArg, .ptr mapsBlk mapsOff] = .ok (st', v) ∧
      VerifyRangesOutcome v := by
  sorry

theorem pinned_write_mapping_total
    {ctx : ExecCtx} {o : ExternOracle} {st : WState}
    {rangesArg : Int} {procDirFd : Int} {mapsBlk : Block} {mapsOff : Offset}
    {mapFile : Val} {mapFilePath : List UInt8} {ruid : Nat}
    (hsel : SelectedBodiesPinned ctx)
    (hadm : WriteMappingAdmission ctx st rangesArg procDirFd mapsBlk mapsOff
      mapFile mapFilePath ruid)
    (hext : PinnedExternContract o)
    (hprof : PinnedProfileContract ctx o rangesArg.toNat) :
    ∃ (st' : WState) (v : Val),
      runUnit ctx o "idmapping" "write_mapping"
        (writeMappingFuel rangesArg.toNat) st
        [.int procDirFd, .int rangesArg, .ptr mapsBlk mapsOff,
         mapFile, .int (ruid : Int)] = .ok (st', v) ∧
      WriteMappingOutcome v := by
  sorry

theorem pinned_selected_bodies_total
    {ctx : ExecCtx} {o : ExternOracle}
    (hsel : SelectedBodiesPinned ctx)
    (hext : PinnedExternContract o) :
    (∀ (st : WState) (rangesArg argcArg : Int) (argvBlk : Block)
      (argStrings : List (List UInt8)),
      GetMapRangesAdmission ctx st rangesArg argcArg argvBlk argStrings →
      PinnedProfileContract ctx o
        (if 0 ≤ rangesArg then rangesArg.toNat else 0) →
      ∃ st' v,
        runUnit ctx o "idmapping" "get_map_ranges"
          (getMapRangesFuel (if 0 ≤ rangesArg then rangesArg.toNat else 0)) st
          [.int rangesArg, .int argcArg, .ptr argvBlk 0] = .ok (st', v) ∧
        GetMapRangesOutcome v) ∧
    (∀ (st : WState) (rangesArg : Int) (pw : Val)
      (entry : Sealean.Newuidmap.PasswdEntry) (mapsBlk : Block)
      (mapsOff : Offset),
      VerifyRangesAdmission ctx st rangesArg pw entry mapsBlk mapsOff →
      PinnedProfileContract ctx o
        (if 0 ≤ rangesArg then rangesArg.toNat else 0) →
      ∃ st' v,
        runUnit ctx o "newuidmap" "verify_ranges"
          (verifyRangesFuel (if 0 ≤ rangesArg then rangesArg.toNat else 0)) st
          [pw, .int rangesArg, .ptr mapsBlk mapsOff] = .ok (st', v) ∧
        VerifyRangesOutcome v) ∧
    (∀ (st : WState) (rangesArg : Int) (procDirFd : Int) (mapsBlk : Block)
      (mapsOff : Offset) (mapFile : Val) (mapFilePath : List UInt8)
      (ruid : Nat),
      WriteMappingAdmission ctx st rangesArg procDirFd mapsBlk mapsOff
        mapFile mapFilePath ruid →
      PinnedProfileContract ctx o rangesArg.toNat →
      ∃ st' v,
        runUnit ctx o "idmapping" "write_mapping"
          (writeMappingFuel rangesArg.toNat) st
          [.int procDirFd, .int rangesArg, .ptr mapsBlk mapsOff,
           mapFile, .int (ruid : Int)] = .ok (st', v) ∧
        WriteMappingOutcome v) := by
  sorry

/-! ## S8 — closed path witnesses against `totalityModelCtx` -/

def totalityArgStrings : List (List UInt8) :=
  [[49,48,48,48], [49,48,48,48,48,48], [49]]

theorem pinned_totality_success_witness :
    (∃ (ctx : ExecCtx) (o : ExternOracle) (st st' : WState) (v : Val),
      SelectedBodiesPinned ctx ∧ PinnedExternContract o ∧
      PinnedProfileContract ctx o 1 ∧
      GetMapRangesAdmission ctx st 1 3 witnessArgvBlock totalityArgStrings ∧
      runUnit ctx o "idmapping" "get_map_ranges" (getMapRangesFuel 1) st
        [.int 1, .int 3, .ptr witnessArgvBlock 0] = .ok (st', v) ∧
      GetMapRangesOutcome v) ∧
    (∃ (ctx : ExecCtx) (o : ExternOracle) (st st' : WState) (v : Val)
      (pw : Val) (entry : Sealean.Newuidmap.PasswdEntry)
      (mapsBlk : Block) (mapsOff : Offset),
      SelectedBodiesPinned ctx ∧ PinnedExternContract o ∧
      PinnedProfileContract ctx o 1 ∧
      VerifyRangesAdmission ctx st 1 pw entry mapsBlk mapsOff ∧
      runUnit ctx o "newuidmap" "verify_ranges" (verifyRangesFuel 1) st
        [pw, .int 1, .ptr mapsBlk mapsOff] = .ok (st', v) ∧
      VerifyRangesOutcome v ∧ v = .undef) ∧
    (∃ (ctx : ExecCtx) (o : ExternOracle) (st st' : WState) (v : Val)
      (procDirFd : Int) (mapsBlk : Block) (mapsOff : Offset)
      (mapFile : Val) (mapFilePath : List UInt8) (ruid : Nat),
      SelectedBodiesPinned ctx ∧ PinnedExternContract o ∧
      PinnedProfileContract ctx o 1 ∧
      WriteMappingAdmission ctx st 1 procDirFd mapsBlk mapsOff
        mapFile mapFilePath ruid ∧
      runUnit ctx o "idmapping" "write_mapping" (writeMappingFuel 1) st
        [.int procDirFd, .int 1, .ptr mapsBlk mapsOff, mapFile, .int (ruid : Int)] =
        .ok (st', v) ∧
      WriteMappingOutcome v ∧ v = .undef) := by
  sorry

theorem pinned_totality_malformed_witness :
    ∃ (ctx : ExecCtx) (o : ExternOracle) (st st' : WState) (v : Val),
      SelectedBodiesPinned ctx ∧ PinnedExternContract o ∧
      PinnedProfileContract ctx o 1 ∧
      GetMapRangesAdmission ctx st 1 3 malformedArgvBlock
        [[120], [49,48,48,48], [49]] ∧
      runUnit ctx o "idmapping" "get_map_ranges" (getMapRangesFuel 1) st
        [.int 1, .int 3, .ptr malformedArgvBlock 0] = .ok (st', v) ∧
      v = .ptr 0 0 := by
  sorry

theorem pinned_totality_refusal_witness :
    ∃ (ctx : ExecCtx) (o : ExternOracle) (st st' : WState) (v : Val)
      (pw : Val) (entry : Sealean.Newuidmap.PasswdEntry)
      (mapsBlk : Block) (mapsOff : Offset),
      SelectedBodiesPinned ctx ∧ PinnedExternContract o ∧
      PinnedProfileContract ctx o 1 ∧
      VerifyRangesAdmission ctx st 1 pw entry mapsBlk mapsOff ∧
      runUnit ctx o "newuidmap" "verify_ranges" (verifyRangesFuel 1) st
        [pw, .int 1, .ptr mapsBlk mapsOff] = .ok (st', v) ∧
      v = exitBoundaryVal 1 := by
  sorry

theorem pinned_totality_allocation_witness :
    (∃ (ctx : ExecCtx) (o : ExternOracle) (st st' : WState) (v : Val),
      SelectedBodiesPinned ctx ∧ PinnedExternContract o ∧
      PinnedProfileContract ctx o 1 ∧
      GetMapRangesAdmission ctx st 1 3 witnessArgvBlock totalityArgStrings ∧
      runUnit ctx o "idmapping" "get_map_ranges" (getMapRangesFuel 1) st
        [.int 1, .int 3, .ptr witnessArgvBlock 0] = .ok (st', v) ∧
      v = .ptr 0 0) ∧
    (∃ (ctx : ExecCtx) (o : ExternOracle) (st st' : WState) (v : Val)
      (procDirFd : Int) (mapsBlk : Block) (mapsOff : Offset)
      (mapFile : Val) (mapFilePath : List UInt8) (ruid : Nat),
      SelectedBodiesPinned ctx ∧ PinnedExternContract o ∧
      PinnedProfileContract ctx o 1 ∧
      WriteMappingAdmission ctx st 1 procDirFd mapsBlk mapsOff
        mapFile mapFilePath ruid ∧
      runUnit ctx o "idmapping" "write_mapping" (writeMappingFuel 1) st
        [.int procDirFd, .int 1, .ptr mapsBlk mapsOff, mapFile, .int (ruid : Int)] =
        .ok (st', v) ∧
      v = exitBoundaryVal 13) := by
  sorry

theorem pinned_totality_write_failure_witness :
    ∃ (ctx : ExecCtx) (o : ExternOracle) (st st' : WState) (v : Val)
      (procDirFd : Int) (mapsBlk : Block) (mapsOff : Offset)
      (mapFile : Val) (mapFilePath : List UInt8) (ruid : Nat),
      SelectedBodiesPinned ctx ∧ PinnedExternContract o ∧
      PinnedProfileContract ctx o 1 ∧
      WriteMappingAdmission ctx st 1 procDirFd mapsBlk mapsOff
        mapFile mapFilePath ruid ∧
      runUnit ctx o "idmapping" "write_mapping" (writeMappingFuel 1) st
        [.int procDirFd, .int 1, .ptr mapsBlk mapsOff, mapFile, .int (ruid : Int)] =
        .ok (st', v) ∧
      v = exitBoundaryVal 1 := by
  sorry

end Sealean.Newuidmap.Bridge
