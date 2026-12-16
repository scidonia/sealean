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
  PinnedFrameInvariant st ∧
  (∀ p ∈ st.strings, p.2 < st.obj.mem.next) ∧
  (∀ g ∈ st.globals, g.block < st.obj.mem.next)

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
  (∃ (b : Block) (o : Offset), pw = .ptr b o ∧
    b ≠ Sealean.Extern.errnoBlock) ∧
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

theorem pinned_trivial_total_oracle_contract :
    PinnedExternContract pinnedTrivialTotalOracle := by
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

theorem pinned_total_oracle_witness :
    ∃ o : ExternOracle, PinnedExternContract o :=
  ⟨pinnedTrivialTotalOracle, pinned_trivial_total_oracle_contract⟩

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
        (dst = .ptr 0 0 ∨ ∃ b o, b ≠ exitBoundaryBlock ∧ dst = .ptr b o)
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
  | "shadowlog", "log_get_logfd" => ∃ b o, b ≠ exitBoundaryBlock ∧ v = .ptr b o
  | "shadowlog", "log_get_progname" => ∃ b o, b ≠ exitBoundaryBlock ∧ v = .ptr b o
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
          b ≠ Sealean.Extern.errnoBlock ∧ b ≠ exitBoundaryBlock ∧
          v = .ptr b 0 ∧ st'.obj.mem.blocks b = some blk ∧
          n * s ≤ blk.size ∧ blk.canWrite 0 (n * s) = true)
  | "idmapping", "exit_if_null_" =>
      ∃ p : Val, args = [p] ∧
        ((p = .ptr 0 0 ∧ v = exitBoundaryVal 13) ∨
         (p ≠ .ptr 0 0 ∧ v = .undef))
  | "idmapping", "seprintf" =>
      ∃ (dst dstEnd fmt : Val) (rest : List Val),
        args = dst :: dstEnd :: fmt :: rest ∧
        (v = .ptr 0 0 ∨ (v = dst ∧ ¬ ExitBoundaryResult v))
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
            ¬ ExitBoundaryResult v ∧
            PinnedRuntimeInvariant ctx st' ∧
            PinnedHelperPreserves unit entry args st st' ∧
            PinnedHelperPost unit entry ranges st args st' v) ∨
         (unit = "idmapping" ∧ entry = "exit_if_null_" ∧
            callWith ctx o (machineAt ctx o depth) (fuel + 1)
              (.direct entry false) args ret st =
              .ok (st', .ret (some (exitBoundaryVal 13)), none) ∧
            PinnedRuntimeInvariant ctx st' ∧
            PinnedHelperPreserves unit entry args st st' ∧
            PinnedHelperPost unit entry ranges st args st'
              (exitBoundaryVal 13)))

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

theorem totality_evalExpr_ident_local (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (name : String) (ty : CTy) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.ident name .local ty) =
      (do
        let st ← EvalM.get
        match st.frames.head? with
        | none => EvalM.fail .unboundVariable
        | some f =>
            match f.local? name with
            | none => EvalM.fail .unboundVariable
            | some lv => readRef { block := f.block, off := lv.off } ty : EvalM Val) := rfl

theorem totality_evalExpr_ident_global (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (name : String) (ty : CTy) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.ident name .global ty) =
      (do
        let st ← EvalM.get
        match st.currentUnit with
        | none => EvalM.fail .undefinedValue
        | some u =>
            match st.globalOf? u name with
            | some g => readRef { block := g.block, off := g.off } ty
            | none => EvalM.pure (.ptr libObjectBlockBase 0) : EvalM Val) := rfl

theorem totality_evalLValue_unary_indirection (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (e : TExpr) (ty : CTy) :
    Sealean.C.Source.Admission.evalLValue ctx h (fuel + 1) (.unary .indirection e ty) =
      (do
        let p ← Sealean.C.Source.Admission.evalExpr ctx h fuel e
        match p with
        | .ptr b o =>
            EvalM.pure
              ({ ref := { block := b, off := o }, ty := ty, bit := none } :
                Sealean.C.Source.Admission.LValue)
        | _ => EvalM.fail .undefinedValue :
          EvalM Sealean.C.Source.Admission.LValue) := rfl

theorem totality_evalExpr_assign (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (op : TAssignOp) (lhs rhs : TExpr) (ty : CTy) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.assign op lhs rhs ty) =
      (do
        let lv ← Sealean.C.Source.Admission.evalLValue ctx h fuel lhs
        if op = .assign then do
          let v ← Sealean.C.Source.Admission.evalExpr ctx h fuel rhs
          let v' ← convertM lv.ty v
          writeLValue lv v'
          convertM ty v'
        else do
          let old ← readLValue lv
          let v ← Sealean.C.Source.Admission.evalExpr ctx h fuel rhs
          let st ← EvalM.get
          match applyBin st.obj (compoundBinOp op) lv.ty lv.ty rhs.ty old v with
          | .error f => EvalM.fail f
          | .ok new => do
              let new' ← convertM lv.ty new
              writeLValue lv new'
              convertM ty new' : EvalM Val) := rfl

theorem totality_evalExpr_ident_func (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (name : String) (ty : CTy) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.ident name .func ty) =
      (do
        let st ← EvalM.get
        match st.currentUnit with
        | none => EvalM.fail .undefinedValue
        | some u =>
            match ctx.funcOf? u name with
            | some f => EvalM.pure f.addr
            | none => EvalM.fail .invalidPointer : EvalM Val) := rfl

theorem totality_evalExpr_cond (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (c a b : TExpr) (ty : CTy) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.cond c a b ty) =
      (do
        let cv ← Sealean.C.Source.Admission.evalExpr ctx h fuel c
        let t ← truthyM cv
        let v ← if t then Sealean.C.Source.Admission.evalExpr ctx h fuel a
          else Sealean.C.Source.Admission.evalExpr ctx h fuel b
        convertM ty v : EvalM Val) := rfl

theorem totality_evalExpr_binary (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (op : TBOp) (lhs rhs : TExpr) (ty : CTy) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.binary op lhs rhs ty) =
      (do
        let a ← Sealean.C.Source.Admission.evalExpr ctx h fuel lhs
        match op with
        | .and => do
            let a' ← truthyM a
            if a' then do
              let b ← Sealean.C.Source.Admission.evalExpr ctx h fuel rhs
              let b' ← truthyM b
              convertM ty (.int (if b' then 1 else 0))
            else convertM ty (.int 0)
        | .or => do
            let a' ← truthyM a
            if a' then convertM ty (.int 1)
            else do
              let b ← Sealean.C.Source.Admission.evalExpr ctx h fuel rhs
              let b' ← truthyM b
              convertM ty (.int (if b' then 1 else 0))
        | _ => do
            let b ← Sealean.C.Source.Admission.evalExpr ctx h fuel rhs
            let st ← EvalM.get
            match applyBin st.obj op ty lhs.ty rhs.ty a b with
            | .error f => EvalM.fail f
            | .ok v => EvalM.pure v : EvalM Val) := rfl

theorem totality_bindParams_step (blk : Block) (st : WState)
    (name : String) (lv : LocalVal) (rest : List (String × LocalVal))
    (v : Val) (vs : List Val) (v' : Val) (obj' : ObjMem) (res : WState)
    (hconv : CTy.convert lv.ty v = .ok v')
    (hstore : storeAtObj st.obj { block := blk, off := lv.off } lv.ty v' = .ok obj')
    (hrest : Sealean.C.Source.Admission.bindParams blk rest vs (st.setObj obj') = .ok res) :
    Sealean.C.Source.Admission.bindParams blk ((name, lv) :: rest) (v :: vs) st = .ok res := by
  unfold Sealean.C.Source.Admission.bindParams
  simp only [hconv, hstore]
  exact hrest

theorem totality_statusCellOnlyChange_writeRange (blk : Alloc) (vals : List MemVal)
    (so : Offset) (hlen : vals.length = 4) :
    StatusCellOnlyChange blk (blk.writeRange so vals) so := by
  refine ⟨rfl, rfl, ?_⟩
  intro j hj
  unfold Alloc.writeRange
  have hnot : ¬ (so ≤ j ∧ j < so + vals.length) := by
    intro hc
    rw [hlen] at hc
    rcases hj with hlt | hge
    · exact absurd hc.1 (Nat.not_le.mpr hlt)
    · exact absurd hc.2 (Nat.not_lt.mpr hge)
  simp [hnot]

theorem totality_statusCellOnlyChange_writeRange4 (blk : Alloc) (vals : List MemVal)
    (so : Offset) (hlen : vals.length = 4) :
    StatusCellOnlyChange blk (blk.writeRange so vals) so :=
  totality_statusCellOnlyChange_writeRange blk vals so hlen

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

theorem totality_evalM_bind_apply {α β : Type} (x : EvalM α) (f : α → EvalM β)
    (st : WState) : (x >>= f) st = EvalM.bind x f st := rfl

theorem totality_evalM_pure_apply {α : Type} (a : α) (st : WState) :
    EvalM.pure a st = .ok (st, .normal, some a) := rfl

theorem totality_evalM_set_apply (st0 st : WState) :
    EvalM.set st0 st = .ok (st0, .normal, some ()) := rfl

theorem totality_evalM_get_apply (st : WState) :
    EvalM.get st = .ok (st, .normal, some st) := rfl

theorem totality_evalM_ret_apply {α : Type} (v : Option Val) (st : WState) :
    (EvalM.ret v : EvalM α) st = .ok (st, .ret v, none) := rfl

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

theorem totality_storeScalar_block_shape {m : ObjMem} {r : Ref} {t : OTy} {v : Val}
    {m' : ObjMem} (h : storeScalar m r t v = .ok m') :
    ∃ (blk : Alloc) (c : Chunk), m.mem.blocks r.block = some blk ∧
      ∃ blk' : Alloc, m'.mem.blocks r.block = some blk' ∧
        blk'.size = blk.size ∧ blk'.writable = blk.writable := by
  obtain ⟨c, hc, blk, hblk, hbound, halign, hw, hmem⟩ := totality_storeScalar_shape h
  refine ⟨blk, c, hblk, blk.writeRange r.off (c.encode v), ?_, ?_, ?_⟩
  · simp only [hmem]
    simp
  · exact Alloc.writeRange_size blk r.off (c.encode v)
  · rfl

theorem totality_storeAtObj_scalar_succeeds {obj : ObjMem} {r : Ref} {ty : CTy}
    {v : Val} {t : OTy} {c : Chunk} {blk : Alloc}
    (hscalar : ty.isScalar = true) (hcty : ctyToOTy? ty = some t)
    (hc : chunkOf? t = some c)
    (hblk : obj.mem.blocks r.block = some blk)
    (hwr : blk.writable = fun _ => true)
    (hbound : r.off + c.size ≤ blk.size)
    (halign : r.off % c.align = 0) :
    ∃ obj', storeAtObj obj r ty v = .ok obj' ∧
      ∃ blk', obj'.mem.blocks r.block = some blk' ∧
        blk'.size = blk.size ∧ blk'.writable = blk.writable ∧
        (∀ b, b ≠ r.block → obj'.mem.blocks b = obj.mem.blocks b) ∧
        obj'.mem.next = obj.mem.next := by
  have hw : blk.canWrite r.off c.size = true := by
    simp [Alloc.canWrite, hwr]
  obtain ⟨obj', hst, hblocksOther, hnext⟩ :=
    totality_storeScalar_ok_of (m := obj) (r := r) (t := t) (v := v) hc hblk hbound halign hw
  have hstoreAt : storeAtObj obj r ty v = .ok obj' := by
    unfold storeAtObj
    simp [hscalar, hcty, hst]
  obtain ⟨blk0, c0, hblk0, blk1, hblk1, hsize1, hwr1⟩ :=
    totality_storeScalar_block_shape hst
  have hblk0Eq : blk0 = blk := by
    rw [hblk] at hblk0
    exact (Option.some.inj hblk0).symm
  subst hblk0Eq
  exact ⟨obj', hstoreAt, blk1, hblk1, hsize1, hwr1, hblocksOther, hnext⟩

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

private theorem totality_n_zero_lt_add_one {a : Nat} (h : 0 < a) : 0 < a + 1 := by omega
private theorem totality_n_lt_add_one {a b : Nat} (h : a < b) : a < b + 1 := by omega
private theorem totality_n_add_one_ne_of_lt {a b : Nat} (h : a < b) : b + 1 ≠ a := by omega
private theorem totality_n_le_of_add_one_le {a b : Nat} (h : a + 1 ≤ b) : a ≤ b := by omega
private theorem totality_n_ne_add_one (a : Nat) : a ≠ a + 1 := by omega
private theorem totality_n_ne_of_add_one_le {a b : Nat} (h : a + 1 ≤ b) : b ≠ a := by omega

private theorem errnoBlock_lt_exitBoundary :
    Sealean.Extern.errnoBlock < exitBoundaryBlock := by decide

theorem totality_loadScalar_ok_blocks_ne {obj : ObjMem} {r : Ref} {t : OTy} {v : Val}
    (h : loadScalar obj r t = .ok v) : obj.mem.blocks r.block ≠ none := by
  unfold loadScalar at h
  cases hc : chunkOf? t with
  | none => simp [hc] at h
  | some c =>
      simp only [hc] at h
      intro hnone
      simp [Mem.load, hnone] at h

theorem totality_loadScalar_congr_blocks {obj obj' : ObjMem} {r : Ref} {t : OTy}
    (h : obj.mem.blocks r.block = obj'.mem.blocks r.block) :
    loadScalar obj r t = loadScalar obj' r t := by
  unfold loadScalar
  cases hc : chunkOf? t with
  | none => rfl
  | some c =>
      simp only [hc]
      unfold Mem.load
      simp [h]

theorem totality_cstringAt_blocks_ne {m : Mem} {b : Block} {o : Offset} {s : List UInt8}
    (h : CStringAt m b o s) : m.blocks b ≠ none := by
  unfold CStringAt CStringAtB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, hcell⟩ := h
  intro hnone
  unfold Mem.cell? at hcell
  rw [hnone] at hcell
  simp at hcell

theorem totality_cstringAt_congr_blocks {m m' : Mem} {b : Block} {o : Offset}
    {s : List UInt8} (h : m.blocks b = m'.blocks b) :
    CStringAt m b o s = CStringAt m' b o s := by
  unfold CStringAt CStringAtB memBytesEqB
  have hcell : ∀ x, m.cell? b x = m'.cell? b x := by
    intro x; unfold Mem.cell?; simp [h]
  simp [hcell]

private theorem totality_blocks_ne_none_lt_of_high {m : Mem} {next b : Block}
    (hhigh : ∀ x, next ≤ x → m.blocks x = none) (hne : m.blocks b ≠ none) : b < next := by
  by_cases hb : b < next
  · exact hb
  · have hle : next ≤ b := Nat.le_of_not_gt hb
    exact absurd (hhigh b hle) hne

theorem totality_mem_of_find?_some {α : Type} {p : α → Bool} {l : List α} {a : α}
    (h : l.find? p = some a) : a ∈ l := by
  induction l with
  | nil => simp [List.find?] at h
  | cons x xs ih =>
      simp only [List.find?_cons] at h
      cases hp : p x with
      | true =>
          simp [hp] at h
          subst h
          exact List.mem_cons_self
      | false =>
          simp [hp] at h
          exact List.mem_cons_of_mem _ (ih h)

theorem totality_globalOf?_mem {st : WState} {unit name : String} {g : Global}
    (h : st.globalOf? unit name = some g) : g ∈ st.globals := by
  unfold WState.globalOf? at h
  cases h1 : st.globals.find? (fun g => g.name = name && g.unit = unit) with
  | some x =>
      simp only [h1] at h
      injection h with hxg
      subst hxg
      exact totality_mem_of_find?_some h1
  | none =>
      simp only [h1] at h
      exact totality_mem_of_find?_some h

theorem totality_stringBlock?_mem {st : WState} {bytes : List Nat} {b : Block}
    (h : st.stringBlock? bytes = some b) :
    ∃ p ∈ st.strings, p.2 = b := by
  unfold WState.stringBlock? at h
  cases hp : st.strings.find? (fun p => p.1 = bytes) with
  | none => simp [hp] at h
  | some p =>
      simp only [hp, Option.map_some] at h
      refine ⟨p, totality_mem_of_find?_some hp, ?_⟩
      cases h
      rfl

theorem totality_wellFormedB_update_mem {w : Sealean.Extern.World} {m' : Mem}
    (hwf : w.wellFormedB = true)
    (hpos : 0 < m'.next)
    (hfresh : m'.blocks m'.next = none) :
    ({ w with mem := m' } : Sealean.Extern.World).wellFormedB = true := by
  unfold Sealean.Extern.World.wellFormedB at *
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hwf ⊢
  rcases hwf with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, _h4⟩, _h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hpos⟩, hfresh⟩, h6⟩, h7⟩, h8⟩, h9⟩

theorem TotalityShape.preserves {st st' : WState} (h : TotalityShape st st')
    (unit entry : String) (args : List Val) :
    PinnedHelperPreserves unit entry args st st' := by
  rcases h with ⟨hframes, hunit, hglobals, hstrings, hworld, hnext, hold, hhigh⟩
  refine ⟨hframes, hunit, hglobals, hstrings, ?_, ?_, ?_⟩
  · simp [hworld]
  · rw [hnext]; exact Nat.le_add_right _ 1
  · intro b hb
    exact Or.inr (Or.inr (hold b hb))

theorem TotalityShape.runtimeInvariant {ctx : ExecCtx} {st st' : WState}
    (h : TotalityShape st st') (hr : PinnedRuntimeInvariant ctx st) :
    PinnedRuntimeInvariant ctx st' := by
  rcases h with ⟨hframes, hunit, hglobals, hstrings, hworld, hnext, hold, hhigh⟩
  rcases hr with ⟨hmem, hwmem, hwf, hptr, hstr, hframe, hstrlt, hgloblt⟩
  rcases hmem with ⟨h0, hpos, hneq, hexitlt, hexitnone, hhighold, blkE, herr⟩
  have herrOld : Sealean.Extern.errnoBlock < st.obj.mem.next :=
    Nat.lt_trans errnoBlock_lt_exitBoundary hexitlt
  have hnewmem : PinnedMemProfile st'.obj.mem := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, blkE, ?_⟩
    · rw [hold 0 hpos]; exact h0
    · rw [hnext]; exact totality_n_zero_lt_add_one hpos
    · rw [hnext]; exact totality_n_add_one_ne_of_lt herrOld
    · rw [hnext]; exact totality_n_lt_add_one hexitlt
    · rw [hold exitBoundaryBlock hexitlt]; exact hexitnone
    · intro b hb
      rw [hhigh b hb]
      exact hhighold b (totality_n_le_of_add_one_le (by rw [← hnext]; exact hb))
    · have hbe := hold Sealean.Extern.errnoBlock herrOld
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hbe]; exact herr.1
      · exact herr.2.1
      · exact herr.2.2.1
      · intro i hi
        obtain ⟨u, hu⟩ := herr.2.2.2 i hi
        refine ⟨u, ?_⟩
        unfold Mem.cell?
        rw [hbe]
        exact hu
  have hworldmem : st'.world.mem = st'.obj.mem := by rw [hworld]
  have hwf' : st'.world.wellFormedB = true := by
    rw [hworld]
    apply totality_wellFormedB_update_mem hwf
    · rw [hnext]; exact totality_n_zero_lt_add_one hpos
    · have hle : st'.obj.mem.next ≤ st'.obj.mem.next := Nat.le_refl _
      rw [hhigh _ hle]
      apply hhighold
      rw [hnext]
      exact Nat.le_add_right _ 1
  have liftGlobal : ∀ (unit name : String),
      PinnedPointerGlobal st unit name → PinnedPointerGlobal st' unit name := by
    intro unit name hG g hg
    have hg0 : st.globalOf? unit name = some g := by
      simpa [WState.globalOf?, hglobals] using hg
    obtain ⟨hne, b, o, hload⟩ := hG g hg0
    refine ⟨hne, b, o, ?_⟩
    have hlt : g.block < st.obj.mem.next :=
      totality_blocks_ne_none_lt_of_high hhighold (totality_loadScalar_ok_blocks_ne hload)
    have hbeq := hold g.block hlt
    rw [totality_loadScalar_congr_blocks hbeq]
    exact hload
  have hptr' : PinnedOptionalPointerGlobals st' := by
    rcases hptr with ⟨hA, hB, hC, hD⟩
    exact ⟨liftGlobal _ _ hA, liftGlobal _ _ hB, liftGlobal _ _ hC, liftGlobal _ _ hD⟩
  have liftString : ∀ (bytes : List Nat),
      PinnedLiteralReady st bytes → PinnedLiteralReady st' bytes := by
    intro bytes hready
    obtain ⟨b, hsome, hne, hcs⟩ := hready
    refine ⟨b, by simpa [WState.stringBlock?, hstrings] using hsome, hne, ?_⟩
    have hblk : st.obj.mem.blocks b ≠ none := totality_cstringAt_blocks_ne hcs
    have hb_lt := totality_blocks_ne_none_lt_of_high hhighold hblk
    have hbeq := hold b hb_lt
    rw [totality_cstringAt_congr_blocks hbeq]
    exact hcs
  have hstr' : PinnedStringsProfile ctx st' := by
    rcases hstr with ⟨h1, h2⟩
    exact ⟨fun u hu bytes hb => liftString bytes (h1 u hu bytes hb),
      fun u hu hc bytes hb => liftString bytes (h2 u hu hc bytes hb)⟩
  have hframe' : PinnedFrameInvariant st' := by
    intro f hf
    have hf0 : f ∈ st.frames := by simpa [hframes] using hf
    obtain ⟨blk, hblk, hw, hcur, hret, hloc, hsc⟩ := hframe f hf0
    have hlive : st.obj.mem.blocks f.block ≠ none := by rw [hblk]; simp
    have hlt := totality_blocks_ne_none_lt_of_high hhighold hlive
    have hbeq := hold f.block hlt
    refine ⟨blk, by rw [hbeq]; exact hblk, hw, hcur, hret, hloc, hsc⟩
  refine ⟨hnewmem, hworldmem, hwf', hptr', hstr', hframe', ?_, ?_⟩
  · intro p hp
    rw [hstrings] at hp
    rw [hnext]
    exact totality_n_lt_add_one (hstrlt p hp)
  · intro g hg
    rw [hglobals] at hg
    rw [hnext]
    exact totality_n_lt_add_one (hgloblt g hg)

def TotalityStatusShape (st st' : WState) (sb : Block) (so : Offset) : Prop :=
  st'.frames = st.frames ∧ st'.unit = st.unit ∧ st'.globals = st.globals ∧
  st'.strings = st.strings ∧
  st'.world = { st.world with mem := st'.obj.mem } ∧
  st'.obj.mem.next = st.obj.mem.next + 1 ∧
  (∀ b, b < st.obj.mem.next → b ≠ sb → st'.obj.mem.blocks b = st.obj.mem.blocks b) ∧
  (∀ b, st'.obj.mem.next ≤ b → st'.obj.mem.blocks b = st.obj.mem.blocks b) ∧
  ∃ blk blk', st.obj.mem.blocks sb = some blk ∧
    st'.obj.mem.blocks sb = some blk' ∧ StatusCellOnlyChange blk blk' so

theorem totality_statusCellOnlyChange_canWrite {blk blk' : Alloc} {so off len : Nat}
    (h : StatusCellOnlyChange blk blk' so) :
    blk'.canWrite off len = blk.canWrite off len := by
  rcases h with ⟨hsize, hwr, _⟩
  unfold Alloc.canWrite
  simp [hwr]

theorem TotalityStatusShape.runtimeInvariant {ctx : ExecCtx} {st st' : WState}
    {sb : Block} {so : Offset}
    (h : TotalityStatusShape st st' sb so)
    (hr : PinnedRuntimeInvariant ctx st)
    (hsafe : StatusCellSafe st sb so) :
    PinnedRuntimeInvariant ctx st' := by
  rcases h with ⟨hframes, hunit, hglobals, hstrings, hworld, hnext, hold, hhigh,
    blk, blk', hblkOld, hblkNew, hchange⟩
  rcases hr with ⟨hmem, hwmem, hwf, hptr, hstr, hframe, hstrlt, hgloblt⟩
  rcases hmem with ⟨h0, hpos, hneq, hexitlt, hexitnone, hhighold, blkE, herr⟩
  have hsb_lt : sb < st.obj.mem.next :=
    totality_blocks_ne_none_lt_of_high hhighold (by rw [hblkOld]; simp)
  have hsb0 : sb ≠ 0 := by
    intro hEq
    rw [hEq, h0] at hblkOld
    simp at hblkOld
  have hsberr : sb ≠ Sealean.Extern.errnoBlock := hsafe.1
  have hsbexit : sb ≠ exitBoundaryBlock := by
    intro hEq
    rw [hEq, hexitnone] at hblkOld
    simp at hblkOld
  have herrOld : Sealean.Extern.errnoBlock < st.obj.mem.next :=
    Nat.lt_trans errnoBlock_lt_exitBoundary hexitlt
  have hnewmem : PinnedMemProfile st'.obj.mem := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, blkE, ?_⟩
    · rw [hold 0 hpos (fun h => hsb0 h.symm)]; exact h0
    · rw [hnext]; exact totality_n_zero_lt_add_one hpos
    · rw [hnext]; exact totality_n_add_one_ne_of_lt herrOld
    · rw [hnext]; exact totality_n_lt_add_one hexitlt
    · rw [hold exitBoundaryBlock hexitlt (fun h => hsbexit h.symm)]; exact hexitnone
    · intro b hb
      rw [hhigh b hb]
      exact hhighold b (totality_n_le_of_add_one_le (by rw [← hnext]; exact hb))
    · have hbe := hold Sealean.Extern.errnoBlock herrOld (fun h => hsberr h.symm)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hbe]; exact herr.1
      · exact herr.2.1
      · exact herr.2.2.1
      · intro i hi
        obtain ⟨u, hu⟩ := herr.2.2.2 i hi
        refine ⟨u, ?_⟩
        unfold Mem.cell?
        rw [hbe]
        exact hu
  have hworldmem : st'.world.mem = st'.obj.mem := by rw [hworld]
  have hwf' : st'.world.wellFormedB = true := by
    rw [hworld]
    apply totality_wellFormedB_update_mem hwf
    · rw [hnext]; exact totality_n_zero_lt_add_one hpos
    · have hle : st'.obj.mem.next ≤ st'.obj.mem.next := Nat.le_refl _
      rw [hhigh _ hle]
      apply hhighold
      rw [hnext]
      exact Nat.le_add_right _ 1
  have liftGlobal : ∀ (unit name : String),
      PinnedPointerGlobal st unit name → PinnedPointerGlobal st' unit name := by
    intro unit name hG g hg
    have hg0 : st.globalOf? unit name = some g := by
      simpa [WState.globalOf?, hglobals] using hg
    obtain ⟨hne, b, o, hload⟩ := hG g hg0
    refine ⟨hne, b, o, ?_⟩
    have hlt : g.block < st.obj.mem.next :=
      totality_blocks_ne_none_lt_of_high hhighold (totality_loadScalar_ok_blocks_ne hload)
    have hgmem : g ∈ st.globals := totality_globalOf?_mem hg0
    have hgb : g.block ≠ sb := hsafe.2.2.1 g hgmem
    have hbeq := hold g.block hlt hgb
    rw [totality_loadScalar_congr_blocks hbeq]
    exact hload
  have hptr' : PinnedOptionalPointerGlobals st' := by
    rcases hptr with ⟨hA, hB, hC, hD⟩
    exact ⟨liftGlobal _ _ hA, liftGlobal _ _ hB, liftGlobal _ _ hC, liftGlobal _ _ hD⟩
  have liftString : ∀ (bytes : List Nat),
      PinnedLiteralReady st bytes → PinnedLiteralReady st' bytes := by
    intro bytes hready
    obtain ⟨b, hsome, hne, hcs⟩ := hready
    refine ⟨b, by simpa [WState.stringBlock?, hstrings] using hsome, hne, ?_⟩
    have hblk : st.obj.mem.blocks b ≠ none := totality_cstringAt_blocks_ne hcs
    have hb_lt := totality_blocks_ne_none_lt_of_high hhighold hblk
    obtain ⟨p, hp, hpb⟩ := totality_stringBlock?_mem hsome
    have hpsafe : p.2 ≠ sb := hsafe.2.2.2 p hp
    have hbne : b ≠ sb := by intro h; exact hpsafe (hpb.trans h)
    have hbeq := hold b hb_lt hbne
    rw [totality_cstringAt_congr_blocks hbeq]
    exact hcs
  have hstr' : PinnedStringsProfile ctx st' := by
    rcases hstr with ⟨h1, h2⟩
    exact ⟨fun u hu bytes hb => liftString bytes (h1 u hu bytes hb),
      fun u hu hc bytes hb => liftString bytes (h2 u hu hc bytes hb)⟩
  have hframe' : PinnedFrameInvariant st' := by
    intro f hf
    have hf0 : f ∈ st.frames := by simpa [hframes] using hf
    obtain ⟨blkF, hblkF, hwF, hcurF, hretF, hlocF, hscF⟩ := hframe f hf0
    by_cases hfsb : f.block = sb
    · subst hfsb
      have hblkEq : blk = blkF := by
        rw [hblkOld] at hblkF
        exact Option.some.inj hblkF
      subst hblkEq
      refine ⟨blk', hblkNew, ?_, ?_, ?_, ?_, ?_⟩
      · have hsz := hchange.1
        have hcw := totality_statusCellOnlyChange_canWrite (blk := blk) (blk' := blk')
          (so := so) (off := 0) (len := blk'.size) hchange
        rw [hcw, hsz]
        exact hwF
      · have hsz := hchange.1
        rw [hsz]; exact hcurF
      · have hsz := hchange.1
        rw [hsz]; exact hretF
      · intro p hp
        have hsz := hchange.1
        rw [hsz]; exact hlocF p hp
      · intro sc hsc
        have hsz := hchange.1
        rw [hsz]; exact hscF sc hsc
    · have hlive : st.obj.mem.blocks f.block ≠ none := by rw [hblkF]; simp
      have hlt := totality_blocks_ne_none_lt_of_high hhighold hlive
      have hbeq := hold f.block hlt hfsb
      refine ⟨blkF, by rw [hbeq]; exact hblkF, hwF, hcurF, hretF, hlocF, hscF⟩
  refine ⟨hnewmem, hworldmem, hwf', hptr', hstr', hframe', ?_, ?_⟩
  · intro p hp
    rw [hstrings] at hp
    rw [hnext]
    exact totality_n_lt_add_one (hstrlt p hp)
  · intro g hg
    rw [hglobals] at hg
    rw [hnext]
    exact totality_n_lt_add_one (hgloblt g hg)

theorem TotalityStatusShape.preserves_strtou {st st' : WState} {sb : Block} {so : Offset}
    {args : List Val} (h : TotalityStatusShape st st' sb so)
    (hargs : ∃ (s : Val) (base lo hi : Int) (b : Block) (p : Offset),
      args = [s, .ptr 0 0, .int base, .int lo, .int hi, .ptr sb so]) :
    PinnedHelperPreserves "idmapping" "strtou_noneg" args st st' := by
  rcases h with ⟨hframes, hunit, hglobals, hstrings, hworld, hnext, hold, hhigh,
    blk, blk', hblkOld, hblkNew, hchange⟩
  rcases hargs with ⟨s, base, lo, hi, b, p, hargs⟩
  refine ⟨hframes, hunit, hglobals, hstrings, ?_, ?_, ?_⟩
  · simp [hworld]
  · rw [hnext]; exact Nat.le_add_right _ 1
  · intro b0 hb0
    by_cases hbeq : b0 = sb
    · rw [hbeq]
      exact Or.inl ⟨rfl, rfl, sb, so, s, base, lo, hi, blk, blk', rfl,
        hargs, hblkOld, hblkNew, hchange⟩
    · exact Or.inr (Or.inr (hold b0 hb0 hbeq))

/-! ## S7 — model context, profile nonvacuity, and main all-input theorems -/

def totalityHelperNames : List String :=
  ["log_get_logfd", "log_get_progname", "strtou_noneg", "maps_lower_root",
   "my_capset", "mallocarray", "exit_if_null_", "seprintf",
   "samedev_openat", "write_full", "fprintec", "verify_range"]

def totalityIsHelperName (name : String) : Bool :=
  totalityHelperNames.contains name

def totalityLogGetLogfd : FuncRef where
  name := "log_get_logfd"
  unit := "shadowlog"
  ret := .ptr (.opaque "_IO_FILE")
  params := []
  variadic := false
  body := .return (some (.intConst 0 (.ptr (.opaque "_IO_FILE"))))
  static := false
  addr := .ptr 0 0

def totalityLogGetProgname : FuncRef where
  name := "log_get_progname"
  unit := "shadowlog"
  ret := .ptr .i8
  params := []
  variadic := false
  body := .return (some (.intConst 0 (.ptr .i8)))
  static := false
  addr := .ptr 0 0

def totalityStrtouNoneg : FuncRef where
  name := "strtou_noneg"
  unit := "idmapping"
  ret := .u64
  params := [("s", .ptr .i8), ("endp", .ptr (.ptr .i8)), ("base", .i32),
    ("min", .u64), ("max", .u64), ("status", .ptr .i32)]
  variadic := false
  body := .return (some (.assign .assign
    (.unary .indirection (.ident "status" .local (.ptr .i32)) (.i32))
    (.intConst 0 .i32) (.i32)))
  static := false
  addr := .ptr 0 0

def totalityMapsLowerRoot : FuncRef where
  name := "maps_lower_root"
  unit := "idmapping"
  ret := .u8
  params := []
  variadic := false
  body := .return (some (.intConst 0 .u8))
  static := false
  addr := .ptr 0 0

def totalityMyCapset : FuncRef where
  name := "my_capset"
  unit := "idmapping"
  ret := .i32
  params := []
  variadic := false
  body := .return (some (.intConst 0 .i32))
  static := false
  addr := .ptr 0 0

def totalityMallocarray : FuncRef where
  name := "mallocarray"
  unit := "idmapping"
  ret := .ptr .void
  params := []
  variadic := false
  body := .return (some (.intConst 0 (.ptr .void)))
  static := false
  addr := .ptr 0 0

def totalityExitIfNull : FuncRef where
  name := "exit_if_null_"
  unit := "idmapping"
  ret := .void
  params := [("p", .ptr .void)]
  variadic := false
  body := .return (some (.cond
    (.binary .eq (.ident "p" .local (.ptr .void)) (.intConst 0 .i32) (.i32))
    (.ident "exit_if_null_" .func (.ptr .void))
    (.intConst 0 (.ptr .void))
    (.ptr .void)))
  static := false
  addr := exitBoundaryVal 13

def totalitySprintf : FuncRef where
  name := "seprintf"
  unit := "idmapping"
  ret := .ptr .i8
  params := []
  variadic := true
  body := .return (some (.intConst 0 (.ptr .i8)))
  static := false
  addr := .ptr 0 0

def totalitySamedevOpenat : FuncRef where
  name := "samedev_openat"
  unit := "open"
  ret := .i32
  params := []
  variadic := false
  body := .return (some (.intConst 0 .i32))
  static := false
  addr := .ptr 0 0

def totalityWriteFull : FuncRef where
  name := "write_full"
  unit := "write_full"
  ret := .i32
  params := []
  variadic := false
  body := .return (some (.intConst 0 .i32))
  static := false
  addr := .ptr 0 0

def totalityFprintec : FuncRef where
  name := "fprintec"
  unit := "fprintf"
  ret := .i32
  params := []
  variadic := true
  body := .return (some (.intConst 0 .i32))
  static := false
  addr := .ptr 0 0

def totalityVerifyRange : FuncRef where
  name := "verify_range"
  unit := "newuidmap"
  ret := .u8
  params := []
  variadic := false
  body := .return (some (.intConst 0 .u8))
  static := false
  addr := .ptr 0 0

def totalityStrtouSlots : List (String × LocalVal) :=
  [("s", { off := 8, ty := .ptr .i8 }),
   ("endp", { off := 16, ty := .ptr (.ptr .i8) }),
   ("base", { off := 24, ty := .i32 }),
   ("min", { off := 32, ty := .u64 }),
   ("max", { off := 40, ty := .u64 }),
   ("status", { off := 48, ty := .ptr .i32 })]

theorem totality_slotLayout_strtou :
    slotLayout 8 totalityStrtouNoneg.params = (totalityStrtouSlots, 56) := by
  rfl

def totalityStrtouFrame (b : Block) (args : List Val) : Frame :=
  { func := "strtou_noneg", unit := "idmapping", block := b, retSlot := 0,
    retTy := .u64, locals := totalityStrtouSlots, variadic := args.drop 6,
    scopes := [], cursor := 56 }

theorem totality_strtou_frameSize (ctx : ExecCtx) :
    frameSizeWith (fun ty init => ctx.initExtent (some "idmapping") ty init) 56
      totalityStrtouNoneg.body = 56 := by
  unfold frameSizeWith frameMaxWith layoutFuel totalityStrtouNoneg
  simp only [stmtWeight, exprWeight, exprListWeight, stmtLayoutWith, exprLayoutWith]
  simp

theorem totality_strtou_local_status (b : Block) (args : List Val) :
    (totalityStrtouFrame b args).local? "status" = some { off := 48, ty := .ptr .i32 } := by
  rfl

theorem totality_storeScalar_blocks_other {m : ObjMem} {r : Ref} {t : OTy} {v : Val}
    {m' : ObjMem} (h : storeScalar m r t v = .ok m') {b : Block} (hb : b ≠ r.block) :
    m'.mem.blocks b = m.mem.blocks b := by
  obtain ⟨c, hc, blk, hblk, hbound, halign, hw, hmem⟩ := totality_storeScalar_shape h
  rw [hmem]
  simp [hb]

theorem totality_storeScalar_next {m : ObjMem} {r : Ref} {t : OTy} {v : Val}
    {m' : ObjMem} (h : storeScalar m r t v = .ok m') :
    m'.mem.next = m.mem.next := by
  obtain ⟨c, hc, blk, hblk, hbound, halign, hw, hmem⟩ := totality_storeScalar_shape h
  rw [hmem]

theorem totality_finishReturn_u64_fresh
    (frame : Frame) (st : WState) (blkF : Alloc)
    (hret : frame.retTy = .u64) (hslot : frame.retSlot = 0)
    (hblk : st.obj.mem.blocks frame.block = some blkF)
    (hsize : blkF.size = 56) (hwr : blkF.writable = fun _ => true) :
    ∃ obj', finishReturn frame st (.ret (some (.int 0))) = .ok (st.setObj obj', .int 0) ∧
      obj'.mem.next = st.obj.mem.next ∧
      (∀ b, b ≠ frame.block → obj'.mem.blocks b = st.obj.mem.blocks b) := by
  have hconv : CTy.convert .u64 (.int 0) = .ok (.int 0) := by
    simp [CTy.convert, CTy.intWidth?, CTy.isUnsigned, Val.normalize]
  have hbound : frame.retSlot + Chunk.u64.size ≤ blkF.size := by
    rw [hslot, hsize]; simp [Chunk.size]
  have halign : frame.retSlot % Chunk.u64.align = 0 := by rw [hslot]; simp
  have hw : blkF.canWrite frame.retSlot Chunk.u64.size = true := by
    rw [hslot]; simp [Alloc.canWrite, hwr]
  obtain ⟨obj', hstore, hother, hnext⟩ :=
    totality_storeScalar_ok_of (m := st.obj)
      (r := { block := frame.block, off := frame.retSlot })
      (t := .u64) (v := .int 0) (c := .u64) rfl hblk hbound halign hw
  have hload : loadScalar obj' { block := frame.block, off := frame.retSlot } .u64 =
      .ok (.int 0) :=
    storeScalar_load_canonical hstore totality_canonical_u64_zero
  have hstore' : storeScalar st.obj { block := frame.block, off := frame.retSlot } .u64 (.int 0) =
      .ok obj' := hstore
  have hstore0 : storeScalar st.obj { block := frame.block, off := 0 } .u64 (.int 0) =
      .ok obj' := by simpa [hslot] using hstore'
  have hload0 : loadScalar obj' { block := frame.block, off := 0 } .u64 =
      .ok (.int 0) := by simpa [hslot] using hload
  have hfin : finishReturn frame st (.ret (some (.int 0))) =
      .ok (st.setObj obj', .int 0) := by
    simp [finishReturn, hret, hslot, hconv, hstore0, hload0, CTy.isVoid, CTy.isScalar,
      CTy.isInteger, CTy.isPointer, ctyToOTy?]
  exact ⟨obj', hfin, hnext, hother⟩

theorem totality_eval_strtou_assign
    (ctx : ExecCtx) (h : Hooks) (k : Nat)
    (frame : Frame) (st : WState) (sb : Block) (so : Offset) (blk : Alloc)
    (hhead : st.frames.head? = some frame)
    (hstatusLocal : frame.local? "status" = some { off := 48, ty := .ptr .i32 })
    (hload : loadScalar st.obj { block := frame.block, off := 48 } (.ptr .i32) =
      .ok (.ptr sb so))
    (hblk : st.obj.mem.blocks sb = some blk)
    (hbound : so + 4 ≤ blk.size)
    (halign : so % 4 = 0)
    (hwrite : blk.canWrite so 4 = true) :
    ∃ obj' : ObjMem,
      storeScalar st.obj { block := sb, off := so } .i32 (.int 0) = .ok obj' ∧
      Sealean.C.Source.Admission.evalExpr ctx h (k + 8)
        (.assign .assign
          (.unary .indirection
            (.ident "status" .local (.ptr .i32)) (.i32))
          (.intConst 0 .i32) (.i32)) st =
        .ok (st.setObj obj', .normal, some (.int 0)) ∧
      loadScalar obj' { block := sb, off := so } .i32 = .ok (.int 0) := by
  obtain ⟨obj', hstore, _hother, _hnext⟩ :=
    totality_storeScalar_ok_of (m := st.obj) (r := { block := sb, off := so })
      (t := .i32) (v := .int 0) (c := .i32) rfl hblk
      (by simpa [Chunk.size] using hbound)
      (by simpa [Chunk.align] using halign)
      (by simpa [Chunk.size] using hwrite)
  refine ⟨obj', hstore, ?_, storeScalar_load_canonical hstore totality_canonical_i32_zero⟩
  have hident : Sealean.C.Source.Admission.evalExpr ctx h (k + 6)
      (.ident "status" .local (.ptr .i32)) st =
      .ok (st, .normal, some (.ptr sb so)) := by
    rw [show k + 6 = (k + 5) + 1 by omega, totality_evalExpr_ident_local]
    simp [totality_evalM_bind_apply, EvalM.bind, hhead, hstatusLocal,
      readRef, readLValue, totality_evalM_get_apply, CTy.isScalar, CTy.isInteger,
      CTy.isPointer, ctyToOTy?, hload, totality_evalM_pure_apply]
  have hlv : Sealean.C.Source.Admission.evalLValue ctx h (k + 7)
      (.unary .indirection (.ident "status" .local (.ptr .i32)) (.i32)) st =
      .ok (st, .normal, some
        ({ ref := { block := sb, off := so }, ty := .i32, bit := none } :
          Sealean.C.Source.Admission.LValue)) := by
    rw [show k + 7 = (k + 6) + 1 by omega,
      totality_evalLValue_unary_indirection]
    simp only [totality_evalM_bind_apply, EvalM.bind, hident,
      totality_evalM_pure_apply]
  have hrhs : Sealean.C.Source.Admission.evalExpr ctx h (k + 7)
      (.intConst 0 .i32) st = .ok (st, .normal, some (.int 0)) := by
    rw [show k + 7 = (k + 6) + 1 by omega, totality_evalExpr_intConst]
    simp [convertM, CTy.convert, CTy.intWidth?, CTy.isUnsigned, Val.normalize,
      totality_evalM_pure_apply]
  have hwriteEval : writeLValue
      ({ ref := { block := sb, off := so }, ty := .i32, bit := none } :
        Sealean.C.Source.Admission.LValue) (.int 0) st =
      .ok (st.setObj obj', .normal, some ()) := by
    unfold writeLValue
    simp [totality_evalM_bind_apply, EvalM.bind, totality_evalM_get_apply,
      CTy.isScalar, CTy.isInteger, CTy.isPointer, ctyToOTy?, hstore,
      totality_evalM_set_apply]
  rw [show k + 8 = (k + 7) + 1 by omega, totality_evalExpr_assign]
  simp [totality_evalM_bind_apply, EvalM.bind, hlv, hrhs, hwriteEval, convertM,
    CTy.convert, CTy.intWidth?, CTy.isUnsigned, Val.normalize,
    totality_evalM_pure_apply]

theorem totality_storeAtObj_scalar_load_canonical {obj obj' : ObjMem} {r : Ref}
    {ty : CTy} {t : OTy} {v : Val}
    (hscalar : ty.isScalar = true) (hcty : ctyToOTy? ty = some t)
    (hcanon : Canonical t v) (h : storeAtObj obj r ty v = .ok obj') :
    loadScalar obj' r t = .ok v := by
  have hst : storeScalar obj r t v = .ok obj' := by
    simpa [storeAtObj, hscalar, hcty] using h
  exact storeScalar_load_canonical hst hcanon

theorem totality_openFrame_strtou
    (ctx : ExecCtx) (st : WState) (args : List Val)
    (s : Val) (base lo hi : Int) (sb : Block) (so : Offset)
    (hs : ∃ b p, s = .ptr b p)
    (hargs : args = [s, .ptr 0 0, .int base, .int lo, .int hi, .ptr sb so]) :
    ∃ st',
      openFrame ctx totalityStrtouNoneg args st =
        .ok (st', totalityStrtouFrame st.obj.mem.next args) ∧
      TotalityShape st st' ∧
      (∃ blk, st'.obj.mem.blocks st.obj.mem.next = some blk ∧
        blk.size = 56 ∧ blk.writable = fun _ => true) ∧
      loadScalar st'.obj { block := st.obj.mem.next, off := 48 } (.ptr .i32) =
        .ok (.ptr sb so) := by
  rcases hs with ⟨b0, p0, hsEq⟩
  subst hsEq
  let b : Block := st.obj.mem.next
  let st0 : WState := st.setObj { st.obj with mem := (Mem.alloc st.obj.mem 56).1 }
  have hblk0 : st0.obj.mem.blocks b = some (Alloc.fresh 56) := by
    simp [st0, b, WState.setObj, Mem.alloc]
  obtain ⟨obj1, hstore1, blk1, hblk1, hsize1, hwr1, hother1, hnext1⟩ :=
    totality_storeAtObj_scalar_succeeds (obj := st0.obj)
      (r := { block := b, off := 8 }) (ty := .ptr .i8) (v := .ptr b0 p0)
      (t := .ptr .i8) (c := .ptr) (blk := Alloc.fresh 56)
      rfl rfl rfl hblk0 rfl
      (by change (8 : Nat) + 8 ≤ 56; decide)
      (by change (8 : Nat) % 8 = 0; decide)
  have hsize1' : blk1.size = 56 := by simpa [Alloc.fresh] using hsize1
  have hwr1' : blk1.writable = fun _ => true := by simpa [Alloc.fresh] using hwr1
  let st1 : WState := st0.setObj obj1
  obtain ⟨obj2, hstore2, blk2, hblk2, hsize2, hwr2, hother2, hnext2⟩ :=
    totality_storeAtObj_scalar_succeeds (obj := st1.obj)
      (r := { block := b, off := 16 }) (ty := .ptr (.ptr .i8)) (v := .ptr 0 0)
      (t := .ptr (.ptr .i8)) (c := .ptr) (blk := blk1)
      rfl rfl rfl hblk1 hwr1'
      (by rw [hsize1']; change (16 : Nat) + 8 ≤ 56; decide)
      (by change (16 : Nat) % 8 = 0; decide)
  have hsize2' : blk2.size = 56 := by rw [hsize2]; exact hsize1'
  have hwr2' : blk2.writable = fun _ => true := by rw [hwr2]; exact hwr1'
  let st2 : WState := st1.setObj obj2
  obtain ⟨obj3, hstore3, blk3, hblk3, hsize3, hwr3, hother3, hnext3⟩ :=
    totality_storeAtObj_scalar_succeeds (obj := st2.obj)
      (r := { block := b, off := 24 }) (ty := .i32)
      (v := .int (Val.normalize 32 base))
      (t := .i32) (c := .i32) (blk := blk2)
      rfl rfl rfl hblk2 hwr2'
      (by rw [hsize2']; change (24 : Nat) + 4 ≤ 56; decide)
      (by change (24 : Nat) % 4 = 0; decide)
  have hsize3' : blk3.size = 56 := by rw [hsize3]; exact hsize2'
  have hwr3' : blk3.writable = fun _ => true := by rw [hwr3]; exact hwr2'
  let st3 : WState := st2.setObj obj3
  obtain ⟨obj4, hstore4, blk4, hblk4, hsize4, hwr4, hother4, hnext4⟩ :=
    totality_storeAtObj_scalar_succeeds (obj := st3.obj)
      (r := { block := b, off := 32 }) (ty := .u64)
      (v := .int (Val.normalize 64 lo))
      (t := .u64) (c := .u64) (blk := blk3)
      rfl rfl rfl hblk3 hwr3'
      (by rw [hsize3']; change (32 : Nat) + 8 ≤ 56; decide)
      (by change (32 : Nat) % 8 = 0; decide)
  have hsize4' : blk4.size = 56 := by rw [hsize4]; exact hsize3'
  have hwr4' : blk4.writable = fun _ => true := by rw [hwr4]; exact hwr3'
  let st4 : WState := st3.setObj obj4
  obtain ⟨obj5, hstore5, blk5, hblk5, hsize5, hwr5, hother5, hnext5⟩ :=
    totality_storeAtObj_scalar_succeeds (obj := st4.obj)
      (r := { block := b, off := 40 }) (ty := .u64)
      (v := .int (Val.normalize 64 hi))
      (t := .u64) (c := .u64) (blk := blk4)
      rfl rfl rfl hblk4 hwr4'
      (by rw [hsize4']; change (40 : Nat) + 8 ≤ 56; decide)
      (by change (40 : Nat) % 8 = 0; decide)
  have hsize5' : blk5.size = 56 := by rw [hsize5]; exact hsize4'
  have hwr5' : blk5.writable = fun _ => true := by rw [hwr5]; exact hwr4'
  let st5 : WState := st4.setObj obj5
  obtain ⟨obj6, hstore6, blk6, hblk6, hsize6, hwr6, hother6, hnext6⟩ :=
    totality_storeAtObj_scalar_succeeds (obj := st5.obj)
      (r := { block := b, off := 48 }) (ty := .ptr .i32) (v := .ptr sb so)
      (t := .ptr .i32) (c := .ptr) (blk := blk5)
      rfl rfl rfl hblk5 hwr5'
      (by rw [hsize5']; change (48 : Nat) + 8 ≤ 56; decide)
      (by change (48 : Nat) % 8 = 0; decide)
  have hsize6' : blk6.size = 56 := by rw [hsize6]; exact hsize5'
  have hwr6' : blk6.writable = fun _ => true := by rw [hwr6]; exact hwr5'
  let st6 : WState := st5.setObj obj6
  have hloadStatus : loadScalar st6.obj { block := b, off := 48 } (.ptr .i32) =
      .ok (.ptr sb so) := by
    exact totality_storeAtObj_scalar_load_canonical (obj := st5.obj) (obj' := obj6)
      (r := { block := b, off := 48 }) (ty := .ptr .i32) (t := .ptr .i32)
      (v := .ptr sb so) rfl rfl (totality_canonical_ptr .i32 sb so) hstore6
  have hbind6 : Sealean.C.Source.Admission.bindParams b [] [] st6 = .ok st6 := rfl
  have hbind5 : Sealean.C.Source.Admission.bindParams b
      [("status", { off := 48, ty := .ptr .i32 })] [.ptr sb so] st5 = .ok st6 :=
    totality_bindParams_step b st5 "status" { off := 48, ty := .ptr .i32 } []
      (.ptr sb so) [] (.ptr sb so) obj6 st6 rfl hstore6 hbind6
  have hbind4 : Sealean.C.Source.Admission.bindParams b
      [("max", { off := 40, ty := .u64 }),
       ("status", { off := 48, ty := .ptr .i32 })]
      [.int hi, .ptr sb so] st4 = .ok st6 :=
    totality_bindParams_step b st4 "max" { off := 40, ty := .u64 }
      [("status", { off := 48, ty := .ptr .i32 })]
      (.int hi) [.ptr sb so] (.int (Val.normalize 64 hi)) obj5 st6 rfl hstore5 hbind5
  have hbind3 : Sealean.C.Source.Admission.bindParams b
      [("min", { off := 32, ty := .u64 }),
       ("max", { off := 40, ty := .u64 }),
       ("status", { off := 48, ty := .ptr .i32 })]
      [.int lo, .int hi, .ptr sb so] st3 = .ok st6 :=
    totality_bindParams_step b st3 "min" { off := 32, ty := .u64 }
      [("max", { off := 40, ty := .u64 }),
       ("status", { off := 48, ty := .ptr .i32 })]
      (.int lo) [.int hi, .ptr sb so] (.int (Val.normalize 64 lo)) obj4 st6 rfl hstore4 hbind4
  have hbind2 : Sealean.C.Source.Admission.bindParams b
      [("base", { off := 24, ty := .i32 }),
       ("min", { off := 32, ty := .u64 }),
       ("max", { off := 40, ty := .u64 }),
       ("status", { off := 48, ty := .ptr .i32 })]
      [.int base, .int lo, .int hi, .ptr sb so] st2 = .ok st6 :=
    totality_bindParams_step b st2 "base" { off := 24, ty := .i32 }
      [("min", { off := 32, ty := .u64 }),
       ("max", { off := 40, ty := .u64 }),
       ("status", { off := 48, ty := .ptr .i32 })]
      (.int base) [.int lo, .int hi, .ptr sb so]
      (.int (Val.normalize 32 base)) obj3 st6 rfl hstore3 hbind3
  have hbind1 : Sealean.C.Source.Admission.bindParams b
      [("endp", { off := 16, ty := .ptr (.ptr .i8) }),
       ("base", { off := 24, ty := .i32 }),
       ("min", { off := 32, ty := .u64 }),
       ("max", { off := 40, ty := .u64 }),
       ("status", { off := 48, ty := .ptr .i32 })]
      [.ptr 0 0, .int base, .int lo, .int hi, .ptr sb so] st1 = .ok st6 :=
    totality_bindParams_step b st1 "endp" { off := 16, ty := .ptr (.ptr .i8) }
      [("base", { off := 24, ty := .i32 }),
       ("min", { off := 32, ty := .u64 }),
       ("max", { off := 40, ty := .u64 }),
       ("status", { off := 48, ty := .ptr .i32 })]
      (.ptr 0 0) [.int base, .int lo, .int hi, .ptr sb so]
      (.ptr 0 0) obj2 st6 rfl hstore2 hbind2
  have hbind0 : Sealean.C.Source.Admission.bindParams b
      [("s", { off := 8, ty := .ptr .i8 }),
       ("endp", { off := 16, ty := .ptr (.ptr .i8) }),
       ("base", { off := 24, ty := .i32 }),
       ("min", { off := 32, ty := .u64 }),
       ("max", { off := 40, ty := .u64 }),
       ("status", { off := 48, ty := .ptr .i32 })]
      [.ptr b0 p0, .ptr 0 0, .int base, .int lo, .int hi, .ptr sb so] st0 = .ok st6 :=
    totality_bindParams_step b st0 "s" { off := 8, ty := .ptr .i8 }
      [("endp", { off := 16, ty := .ptr (.ptr .i8) }),
       ("base", { off := 24, ty := .i32 }),
       ("min", { off := 32, ty := .u64 }),
       ("max", { off := 40, ty := .u64 }),
       ("status", { off := 48, ty := .ptr .i32 })]
      (.ptr b0 p0) [.ptr 0 0, .int base, .int lo, .int hi, .ptr sb so]
      (.ptr b0 p0) obj1 st6 rfl hstore1 hbind1
  have hbindArgs : Sealean.C.Source.Admission.bindParams b totalityStrtouSlots args st0 =
      .ok st6 := by
    rw [hargs]
    simpa [totalityStrtouSlots] using hbind0
  have hbindArgs' : Sealean.C.Source.Admission.bindParams st.obj.mem.next
      totalityStrtouSlots args
      (st.setObj { st.obj with mem := (Mem.alloc st.obj.mem 56).1 }) = .ok st6 := by
    simpa [b, st0] using hbindArgs
  have hbindArgs'' : Sealean.C.Source.Admission.bindParams
      (st.obj.mem.alloc 56).snd totalityStrtouSlots args
      (st.setObj { mem := (st.obj.mem.alloc 56).fst, eff := st.obj.eff }) = .ok st6 := by
    simpa [b, st0, Mem.alloc, WState.setObj] using hbindArgs
  have hopen : openFrame ctx totalityStrtouNoneg args st =
      .ok (st6, totalityStrtouFrame st.obj.mem.next args) := by
    unfold openFrame
    rw [show retReserve totalityStrtouNoneg.ret = 8 by
      simp [retReserve, CTy.sizeOf, totalityStrtouNoneg]]
    rw [totality_slotLayout_strtou]
    dsimp only
    rw [show totalityStrtouNoneg.unit = "idmapping" from rfl]
    rw [totality_strtou_frameSize ctx]
    rw [hbindArgs'']
    simp only [totalityStrtouNoneg, totalityStrtouFrame]
    rfl
  refine ⟨st6, hopen, ?_, ?_, ?_⟩
  · have hnextAll : st6.obj.mem.next = st.obj.mem.next + 1 := by
      simp only [st6, st5, st4, st3, st2, st1, st0, WState.setObj, b,
        hnext6, hnext5, hnext4, hnext3, hnext2, hnext1]
      simp [Mem.alloc]
    have hotherAll : ∀ x, x ≠ b → st6.obj.mem.blocks x = st0.obj.mem.blocks x := by
      intro x hx
      calc st6.obj.mem.blocks x = st5.obj.mem.blocks x := hother6 x hx
        _ = st4.obj.mem.blocks x := hother5 x hx
        _ = st3.obj.mem.blocks x := hother4 x hx
        _ = st2.obj.mem.blocks x := hother3 x hx
        _ = st1.obj.mem.blocks x := hother2 x hx
        _ = st0.obj.mem.blocks x := hother1 x hx
    refine ⟨?_, ?_, ?_, ?_, ?_, hnextAll, ?_, ?_⟩
    · simp only [st6, st5, st4, st3, st2, st1, st0, WState.setObj]
    · simp only [st6, st5, st4, st3, st2, st1, st0, WState.setObj]
    · simp only [st6, st5, st4, st3, st2, st1, st0, WState.setObj]
    · simp only [st6, st5, st4, st3, st2, st1, st0, WState.setObj]
    · simp only [st6, st5, st4, st3, st2, st1, st0, WState.setObj]
    · intro x hx
      have hxb : x ≠ b := by
        intro hEq
        rw [hEq] at hx
        exact Nat.lt_irrefl _ hx
      rw [hotherAll x hxb]
      simp [st0, WState.setObj, b, Mem.alloc, hxb]
    · intro x hx
      have hxb : x ≠ b := by
        intro hEq
        have hle : st.obj.mem.next + 1 ≤ st.obj.mem.next := by
          rw [hEq] at hx
          simpa [hnextAll, b] using hx
        exact absurd hle (totality_not_add_one_le _)
      rw [hotherAll x hxb]
      simp [st0, WState.setObj, b, Mem.alloc, hxb]
  · refine ⟨blk6, ?_, hsize6', hwr6'⟩
    exact hblk6
  · exact hloadStatus

theorem totality_finishReturn_void (frame : Frame) (st : WState) (v : Val)
    (hret : frame.retTy = .void) :
    finishReturn frame st (.ret (some v)) = .ok (st, .undef) := by
  simp [finishReturn, hret, CTy.isVoid]

def totalityExitFrame (b : Block) : Frame :=
  { func := "exit_if_null_", unit := "idmapping", block := b,
    retSlot := 0, retTy := .void,
    locals := [("p", { off := 8, ty := .ptr .void })],
    variadic := [], scopes := [], cursor := 16 }

theorem totality_slotLayout_exitIfNull :
    slotLayout 8 totalityExitIfNull.params =
      ([("p", { off := 8, ty := .ptr .void })], 16) := by rfl

theorem totality_exit_frameSize (ctx : ExecCtx) :
    frameSizeWith (fun ty init => ctx.initExtent (some "idmapping") ty init) 16
      totalityExitIfNull.body = 16 := by
  unfold frameSizeWith frameMaxWith layoutFuel totalityExitIfNull
  simp only [stmtWeight, exprWeight, exprListWeight, stmtLayoutWith, exprLayoutWith]
  simp

theorem totality_openFrame_exitIfNull
    (ctx : ExecCtx) (st : WState) (args : List Val) (p : Val)
    (b0 : Block) (o0 : Offset)
    (hargs : args = [p]) (hp : p = .ptr b0 o0) :
    ∃ st',
      openFrame ctx totalityExitIfNull args st =
        .ok (st', totalityExitFrame st.obj.mem.next) ∧
      TotalityShape st st' ∧
      (∃ blk, st'.obj.mem.blocks st.obj.mem.next = some blk ∧
        blk.size = 16 ∧ blk.writable = fun _ => true) ∧
      loadScalar st'.obj { block := st.obj.mem.next, off := 8 } (.ptr .void) =
        .ok p := by
  subst hargs
  subst hp
  let b : Block := st.obj.mem.next
  let st0 : WState := st.setObj { st.obj with mem := (Mem.alloc st.obj.mem 16).1 }
  have hblk0 : st0.obj.mem.blocks b = some (Alloc.fresh 16) := by
    simp [st0, b, WState.setObj, Mem.alloc]
  obtain ⟨obj1, hstore, blk1, hblk1, hsize1, hwr1, hother1, hnext1⟩ :=
    totality_storeAtObj_scalar_succeeds (obj := st0.obj)
      (r := { block := b, off := 8 }) (ty := .ptr .void) (v := .ptr b0 o0)
      (t := .ptr .void) (c := .ptr) (blk := Alloc.fresh 16)
      rfl rfl rfl hblk0 rfl
      (by change (8 : Nat) + 8 ≤ 16; decide)
      (by change (8 : Nat) % 8 = 0; decide)
  have hsize1' : blk1.size = 16 := by simpa [Alloc.fresh] using hsize1
  have hwr1' : blk1.writable = fun _ => true := by simpa [Alloc.fresh] using hwr1
  let st1 : WState := st0.setObj obj1
  have hconv : CTy.convert (.ptr .void) (.ptr b0 o0) = .ok (.ptr b0 o0) := rfl
  have hbind0 : Sealean.C.Source.Admission.bindParams b
      [("p", { off := 8, ty := .ptr .void })] [.ptr b0 o0] st0 = .ok st1 :=
    totality_bindParams_step b st0 "p" { off := 8, ty := .ptr .void } []
      (.ptr b0 o0) [] (.ptr b0 o0) obj1 st1 hconv hstore rfl
  have hbindArgs'' : Sealean.C.Source.Admission.bindParams
      (st.obj.mem.alloc 16).snd
      [("p", { off := 8, ty := .ptr .void })] [.ptr b0 o0]
      (st.setObj { st.obj with mem := (st.obj.mem.alloc 16).fst }) = .ok st1 := by
    simpa [b, st0, Mem.alloc, WState.setObj] using hbind0
  have hopen : openFrame ctx totalityExitIfNull [.ptr b0 o0] st =
      .ok (st1, totalityExitFrame st.obj.mem.next) := by
    unfold openFrame
    rw [show retReserve totalityExitIfNull.ret = 8 by rfl]
    rw [totality_slotLayout_exitIfNull]
    dsimp only
    rw [show totalityExitIfNull.unit = "idmapping" from rfl]
    rw [totality_exit_frameSize ctx]
    rw [hbindArgs'']
    simp only [totalityExitIfNull, totalityExitFrame]
    rfl
  have hnextAll : st1.obj.mem.next = st.obj.mem.next + 1 := by
    simp only [st1, st0, WState.setObj, hnext1]
    simp [Mem.alloc]
  have hotherAll : ∀ x, x ≠ b → st1.obj.mem.blocks x = st0.obj.mem.blocks x := by
    intro x hx
    exact hother1 x hx
  refine ⟨st1, hopen, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, hnextAll, ?_, ?_⟩
    · simp only [st1, st0, WState.setObj]
    · simp only [st1, st0, WState.setObj]
    · simp only [st1, st0, WState.setObj]
    · simp only [st1, st0, WState.setObj]
    · simp only [st1, st0, WState.setObj]
    · intro x hx
      have hxb : x ≠ b := by
        intro hEq
        rw [hEq] at hx
        exact Nat.lt_irrefl _ hx
      rw [hotherAll x hxb]
      simp [st0, WState.setObj, b, Mem.alloc, hxb]
    · intro x hx
      have hxb : x ≠ b := by
        intro hEq
        have hle : st.obj.mem.next + 1 ≤ st.obj.mem.next := by
          rw [hEq] at hx
          simpa [hnextAll, b] using hx
        exact absurd hle (totality_not_add_one_le _)
      rw [hotherAll x hxb]
      simp [st0, WState.setObj, b, Mem.alloc, hxb]
  · refine ⟨blk1, ?_, hsize1', hwr1'⟩
    simpa [st1, st0, WState.setObj, b] using hblk1
  · have hload' : loadScalar obj1 { block := b, off := 8 } (.ptr .void) =
        .ok (.ptr b0 o0) :=
      totality_storeAtObj_scalar_load_canonical (obj := st0.obj) (obj' := obj1)
        (r := { block := b, off := 8 }) (ty := .ptr .void) (t := .ptr .void)
        (v := .ptr b0 o0) rfl rfl (totality_canonical_ptr .void b0 o0) hstore
    simpa [st1, b, WState.setObj] using hload'

private theorem totality_exitIfNull_openFrame_state
    (ctx : ExecCtx) (st : WState) (args : List Val) (p : Val)
    (hargs : args = [p]) (hp : p = .ptr 0 0 ∨ ∃ b o, p = .ptr b o) :
    ∃ (st1 : WState) (frame : Frame),
      openFrame ctx totalityExitIfNull args st = .ok (st1, frame) ∧
      frame = totalityExitFrame st.obj.mem.next ∧
      TotalityShape st st1 ∧
      (∃ blk, st1.obj.mem.blocks st.obj.mem.next = some blk ∧
        blk.size = 16 ∧ blk.writable = fun _ => true) ∧
      loadScalar st1.obj { block := st.obj.mem.next, off := 8 } (.ptr .void) =
        .ok p := by
  rcases hp with rfl | ⟨b0, o0, rfl⟩
  · obtain ⟨st1, hopen, hshape, hblk, hload⟩ :=
      totality_openFrame_exitIfNull ctx st args (.ptr 0 0) 0 0 hargs rfl
    exact ⟨st1, _, hopen, rfl, hshape, hblk, hload⟩
  · obtain ⟨st1, hopen, hshape, hblk, hload⟩ :=
      totality_openFrame_exitIfNull ctx st args (.ptr b0 o0) b0 o0 hargs rfl
    exact ⟨st1, _, hopen, rfl, hshape, hblk, hload⟩

theorem totality_eval_exit_cond_null
    (ctx : ExecCtx) (h : Hooks) (k : Nat) (st : WState)
    (p : Val) (frame : Frame)
    (hhead : st.frames.head? = some frame)
    (hslot : frame.local? "p" = some { off := 8, ty := .ptr .void })
    (hload : loadScalar st.obj { block := frame.block, off := 8 } (.ptr .void) = .ok p)
    (hp : p = .ptr 0 0)
    (hfunit : frame.unit = "idmapping")
    (f : FuncRef) (hfunc : ctx.funcOf? "idmapping" "exit_if_null_" = some f)
    (haddr : f.addr = exitBoundaryVal 13) :
    Sealean.C.Source.Admission.evalExpr ctx h (k + 8)
      (.cond (.binary .eq
          (.ident "p" .local (.ptr .void))
          (.intConst 0 .i32) (.i32))
        (.ident "exit_if_null_" .func (.ptr .void))
        (.intConst 0 (.ptr .void))
        (.ptr .void)) st =
      .ok (st, .normal, some (exitBoundaryVal 13)) := by
  have hident : Sealean.C.Source.Admission.evalExpr ctx h (k + 6)
      (.ident "p" .local (.ptr .void)) st =
      .ok (st, .normal, some p) := by
    rw [show k + 6 = (k + 5) + 1 by omega, totality_evalExpr_ident_local]
    simp [totality_evalM_bind_apply, EvalM.bind, hhead, hslot, readRef, readLValue,
      totality_evalM_get_apply, CTy.isScalar, CTy.isInteger, CTy.isPointer, ctyToOTy?,
      hload, totality_evalM_pure_apply]
  have hrhs : Sealean.C.Source.Admission.evalExpr ctx h (k + 6)
      (.intConst 0 .i32) st = .ok (st, .normal, some (.int 0)) := by
    rw [show k + 6 = (k + 5) + 1 by omega, totality_evalExpr_intConst]
    simp [convertM, CTy.convert, CTy.intWidth?, CTy.isUnsigned, Val.normalize,
      totality_evalM_pure_apply]
  have hbinval : applyBin st.obj .eq .i32 (.ptr .void) .i32 p (.int 0) =
      .ok (.int 1) := by
    simp [hp, applyBin, ptrCompare, CTy.isPointer]
  have hbinval' : applyBin st.obj .eq .i32
      (TExpr.ident "p" .local (.ptr .void)).ty
      (TExpr.intConst 0 .i32).ty p (.int 0) = .ok (.int 1) := hbinval
  have hbin : Sealean.C.Source.Admission.evalExpr ctx h (k + 7)
      (.binary .eq (.ident "p" .local (.ptr .void)) (.intConst 0 .i32) (.i32)) st =
      .ok (st, .normal, some (.int 1)) := by
    rw [show k + 7 = (k + 6) + 1 by omega, totality_evalExpr_binary]
    simp only [totality_evalM_bind_apply, EvalM.bind, hident, hrhs,
      totality_evalM_get_apply]
    simp only [hbinval', totality_evalM_pure_apply]
  have hcur : st.currentUnit = some "idmapping" := by
    unfold WState.currentUnit
    cases hfr : st.frames with
    | nil => simp [hfr] at hhead
    | cons fr rest =>
        have hfrEq : fr = frame := by
          have hh := hhead
          simp only [hfr, List.head?_cons] at hh
          exact Option.some.inj hh
        subst hfrEq
        simp [hfunit]
  have htrue : Sealean.C.Source.Admission.evalExpr ctx h (k + 7)
      (.ident "exit_if_null_" .func (.ptr .void)) st =
      .ok (st, .normal, some (exitBoundaryVal 13)) := by
    rw [show k + 7 = (k + 6) + 1 by omega, totality_evalExpr_ident_func]
    simp [totality_evalM_bind_apply, EvalM.bind, hcur,
      totality_evalM_get_apply, hfunc, haddr, totality_evalM_pure_apply]
  have htruthy : truthyM (.int 1) st = .ok (st, .normal, some true) := rfl
  have hconv : convertM (.ptr .void) (exitBoundaryVal 13) st =
      .ok (st, .normal, some (exitBoundaryVal 13)) := rfl
  rw [show k + 8 = (k + 7) + 1 by omega, totality_evalExpr_cond]
  simp [totality_evalM_bind_apply, EvalM.bind, hbin, htruthy, htrue, hconv,
    totality_evalM_pure_apply]

theorem totality_eval_exit_cond_nonnull
    (ctx : ExecCtx) (h : Hooks) (k : Nat) (st : WState)
    (p : Val) (frame : Frame)
    (hhead : st.frames.head? = some frame)
    (hslot : frame.local? "p" = some { off := 8, ty := .ptr .void })
    (hload : loadScalar st.obj { block := frame.block, off := 8 } (.ptr .void) = .ok p)
    (hp : ∃ b o, p = .ptr b o)
    (hpne : p ≠ .ptr 0 0) :
    Sealean.C.Source.Admission.evalExpr ctx h (k + 8)
      (.cond (.binary .eq
          (.ident "p" .local (.ptr .void))
          (.intConst 0 .i32) (.i32))
        (.ident "exit_if_null_" .func (.ptr .void))
        (.intConst 0 (.ptr .void))
        (.ptr .void)) st =
      .ok (st, .normal, some (.ptr 0 0)) := by
  rcases hp with ⟨b0, o0, rfl⟩
  have hident : Sealean.C.Source.Admission.evalExpr ctx h (k + 6)
      (.ident "p" .local (.ptr .void)) st =
      .ok (st, .normal, some (.ptr b0 o0)) := by
    rw [show k + 6 = (k + 5) + 1 by omega, totality_evalExpr_ident_local]
    simp [totality_evalM_bind_apply, EvalM.bind, hhead, hslot, readRef, readLValue,
      totality_evalM_get_apply, CTy.isScalar, CTy.isInteger, CTy.isPointer, ctyToOTy?,
      hload, totality_evalM_pure_apply]
  have hrhs : Sealean.C.Source.Admission.evalExpr ctx h (k + 6)
      (.intConst 0 .i32) st = .ok (st, .normal, some (.int 0)) := by
    rw [show k + 6 = (k + 5) + 1 by omega, totality_evalExpr_intConst]
    simp [convertM, CTy.convert, CTy.intWidth?, CTy.isUnsigned, Val.normalize,
      totality_evalM_pure_apply]
  have hzero : ¬ (b0 = 0 ∧ o0 = 0) := by
    intro hc
    apply hpne
    rcases hc with ⟨rfl, rfl⟩
    rfl
  have hfalse : (b0 = 0 && o0 = 0) = false := by
    by_cases hbit : (b0 = 0 && o0 = 0) = true
    · exfalso
      apply hzero
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using hbit
    · exact Bool.eq_false_iff.mpr hbit
  have hbinval : applyBin st.obj .eq .i32 (.ptr .void) .i32 (.ptr b0 o0) (.int 0) =
      .ok (.int 0) := by
    simp [applyBin, ptrCompare, CTy.isPointer, hfalse]
  have hbinval' : applyBin st.obj .eq .i32
      (TExpr.ident "p" .local (.ptr .void)).ty
      (TExpr.intConst 0 .i32).ty (.ptr b0 o0) (.int 0) = .ok (.int 0) := hbinval
  have hbin : Sealean.C.Source.Admission.evalExpr ctx h (k + 7)
      (.binary .eq (.ident "p" .local (.ptr .void)) (.intConst 0 .i32) (.i32)) st =
      .ok (st, .normal, some (.int 0)) := by
    rw [show k + 7 = (k + 6) + 1 by omega, totality_evalExpr_binary]
    simp only [totality_evalM_bind_apply, EvalM.bind, hident, hrhs,
      totality_evalM_get_apply]
    simp only [hbinval', totality_evalM_pure_apply]
  have hfalseBranch : Sealean.C.Source.Admission.evalExpr ctx h (k + 7)
      (.intConst 0 (.ptr .void)) st = .ok (st, .normal, some (.ptr 0 0)) := by
    rw [show k + 7 = (k + 6) + 1 by omega, totality_evalExpr_intConst]
    have hconv : CTy.convert (.ptr .void) (.int 0) = .ok (.ptr 0 0) := rfl
    simp [convertM, hconv, totality_evalM_pure_apply]
  have htruthy : truthyM (.int 0) st = .ok (st, .normal, some false) := rfl
  have hconv : convertM (.ptr .void) (.ptr 0 0) st =
      .ok (st, .normal, some (.ptr 0 0)) := rfl
  rw [show k + 8 = (k + 7) + 1 by omega, totality_evalExpr_cond]
  simp [totality_evalM_bind_apply, EvalM.bind, hbin, htruthy, hfalseBranch,
    hconv, totality_evalM_pure_apply]

theorem totality_runFunction_strtou
    (ctx : ExecCtx) (o : ExternOracle) (d k : Nat) (st : WState)
    (args : List Val) (s : Val) (base lo hi : Int)
    (sb : Block) (so : Offset) (blk : Alloc) (b0 : Block) (p0 : Offset)
    (sbytes : List UInt8)
    (hr : PinnedRuntimeInvariant ctx st)
    (hargs : args = [s, .ptr 0 0, .int base, .int lo, .int hi, .ptr sb so])
    (hs : s = .ptr b0 p0)
    (hblk : st.obj.mem.blocks sb = some blk)
    (hbound : so + 4 ≤ blk.size)
    (halign : so % 4 = 0)
    (hwrite : blk.canWrite so 4 = true) :
    ∃ st',
      runFunctionWith ctx o (machineAt ctx o (d + 1)) (k + 10)
        totalityStrtouNoneg args st = .ok (st', .normal, some (.int 0)) ∧
      TotalityStatusShape st st' sb so ∧
      PinnedHelperPost "idmapping" "strtou_noneg" 1 st args st' (.int 0) := by
  obtain ⟨st6, hopen, hshapeOpen, ⟨blk6, hblk6, hsize6, hwr6⟩, hloadStatus⟩ :=
    totality_openFrame_strtou ctx st args s base lo hi sb so ⟨b0, p0, hs⟩ hargs
  rcases hshapeOpen with ⟨hO_frames, hO_unit, hO_globals, hO_strings, hO_world,
    hO_next, hO_hold, hO_high⟩
  let frame : Frame := totalityStrtouFrame st.obj.mem.next args
  let st1' : WState := { st6 with frames := frame :: st6.frames }
  have hopen' : openFrame ctx totalityStrtouNoneg args st = .ok (st6, frame) := hopen
  have hhead : st1'.frames.head? = some frame := rfl
  have hslot : frame.local? "status" = some { off := 48, ty := .ptr .i32 } :=
    totality_strtou_local_status st.obj.mem.next args
  have hload : loadScalar st1'.obj { block := frame.block, off := 48 } (.ptr .i32) =
      .ok (.ptr sb so) := by
    simpa [st1', frame, totalityStrtouFrame] using hloadStatus
  have hhigh := hr.1.2.2.2.2.2.1
  have hsbLt : sb < st.obj.mem.next := by
    by_cases h : sb < st.obj.mem.next
    · exact h
    · exfalso
      have hle : st.obj.mem.next ≤ sb := Nat.le_of_not_gt h
      have hnone := hhigh sb hle
      rw [hblk] at hnone
      simp at hnone
  have hblkSt1 : st1'.obj.mem.blocks sb = some blk := by
    have h1 : st1'.obj.mem.blocks sb = st6.obj.mem.blocks sb := rfl
    rw [h1, hO_hold sb hsbLt, hblk]
  obtain ⟨obj', hstoreStatus, heval, hloadStatusObj⟩ :=
    totality_eval_strtou_assign ctx (machineHooks (machineAt ctx o d)) k frame st1'
      sb so blk hhead hslot hload hblkSt1 hbound halign hwrite
  have hrun : runInstrsWith ctx o (machineAt ctx o d) (k + 9)
      [Instr.ret (some (.assign .assign
        (.unary .indirection (.ident "status" .local (.ptr .i32)) (.i32))
        (.intConst 0 .i32) (.i32)))] 0 none st1' =
      .ok (st1'.setObj obj', .ret (some (.int 0)), none) := by
    rw [show k + 9 = (k + 8) + 1 by omega,
      totality_runInstrsWith_ret_some ctx o (machineAt ctx o d) (k + 8)
        [Instr.ret (some (.assign .assign
          (.unary .indirection (.ident "status" .local (.ptr .i32)) (.i32))
          (.intConst 0 .i32) (.i32)))] 0 none
        (.assign .assign
          (.unary .indirection (.ident "status" .local (.ptr .i32)) (.i32))
          (.intConst 0 .i32) (.i32)) rfl]
    simp [totality_evalM_bind_apply, EvalM.bind, EvalM.ret, heval]
  have hcomp : compileBody [totalityStrtouNoneg.body] =
      .ok [Instr.ret (some (.assign .assign
        (.unary .indirection (.ident "status" .local (.ptr .i32)) (.i32))
        (.intConst 0 .i32) (.i32)))] := by rfl
  have hsbFrame : sb ≠ frame.block := by
    intro h
    have hblock : frame.block = st.obj.mem.next := rfl
    rw [hblock] at h
    exact (Nat.ne_of_lt hsbLt) h
  let st3 : WState := st6.setObj obj'
  have hst3 : (match (st1'.setObj obj').frames with
      | _ :: rest => { st1'.setObj obj' with frames := rest }
      | [] => st1'.setObj obj') = st3 := by
    simp [st1', st3, frame, WState.setObj]
  have hblk6' : st3.obj.mem.blocks st.obj.mem.next = some blk6 := by
    have hother := totality_storeScalar_blocks_other hstoreStatus
      (b := st.obj.mem.next) (Nat.ne_of_lt hsbLt).symm
    have h1 : obj'.mem.blocks st.obj.mem.next = st1'.obj.mem.blocks st.obj.mem.next :=
      hother
    rw [show st3.obj.mem.blocks st.obj.mem.next = obj'.mem.blocks st.obj.mem.next from rfl,
      h1, show st1'.obj.mem.blocks st.obj.mem.next = st6.obj.mem.blocks st.obj.mem.next from rfl,
      hblk6]
  obtain ⟨obj'2, hfin, hnext2, hblocks2⟩ :=
    totality_finishReturn_u64_fresh frame st3 blk6 rfl rfl hblk6' hsize6 hwr6
  let st' : WState := st3.setObj obj'2
  have hnotExit : isExitBoundaryVal (.int 0) = none := rfl
  have hrunFun : runFunctionWith ctx o (machineAt ctx o (d + 1)) (k + 10)
      totalityStrtouNoneg args st =
      .ok (st', .normal, some (.int 0)) := by
    rw [show k + 10 = (k + 9) + 1 by omega]
    simp only [st3, WState.setObj] at hfin
    simp [runFunctionWith, hopen', hcomp, machineAt, hrun, st1', st3, st',
      WState.setObj, hnotExit, hfin]
  refine ⟨st', hrunFun, ?_, ?_⟩
  · have hnextObj' : obj'.mem.next = st6.obj.mem.next := by
      have h := totality_storeScalar_next hstoreStatus
      simpa [st1'] using h
    have hnextSt' : st'.obj.mem.next = st.obj.mem.next + 1 := by
      simp only [st', st3, WState.setObj]
      rw [hnext2]
      simp only [st3, WState.setObj]
      rw [hnextObj', hO_next]
    have hframesSt' : st'.frames = st.frames := by
      simp only [st', st3, WState.setObj]
      rw [hO_frames]
    have hunitSt' : st'.unit = st.unit := by
      simp only [st', st3, WState.setObj]
      rw [hO_unit]
    have hglobalsSt' : st'.globals = st.globals := by
      simp only [st', st3, WState.setObj]
      rw [hO_globals]
    have hstringsSt' : st'.strings = st.strings := by
      simp only [st', st3, WState.setObj]
      rw [hO_strings]
    have hworldSt' : st'.world = { st.world with mem := st'.obj.mem } := by
      simp only [st', st3, WState.setObj, hO_world]
    have hholdSt' : ∀ b, b < st.obj.mem.next → b ≠ sb →
        st'.obj.mem.blocks b = st.obj.mem.blocks b := by
      intro b hb hbne
      have hbFrame : b ≠ frame.block := by
        intro h
        have hblock : frame.block = st.obj.mem.next := rfl
        rw [hblock] at h
        exact (Nat.ne_of_lt hb) h
      have h1 : st'.obj.mem.blocks b = obj'2.mem.blocks b := rfl
      rw [h1, hblocks2 b hbFrame]
      have h2 : st3.obj.mem.blocks b = obj'.mem.blocks b := rfl
      rw [h2]
      have h3 : obj'.mem.blocks b = st1'.obj.mem.blocks b :=
        totality_storeScalar_blocks_other hstoreStatus (b := b) hbne
      rw [h3]
      have h4 : st1'.obj.mem.blocks b = st6.obj.mem.blocks b := rfl
      rw [h4, hO_hold b hb]
    have hhighSt' : ∀ b, st'.obj.mem.next ≤ b →
        st'.obj.mem.blocks b = st.obj.mem.blocks b := by
      intro b hb
      have hbStep : st.obj.mem.next + 1 ≤ b := by
        rw [← hnextSt']
        exact hb
      have hbOldNext : st.obj.mem.next ≤ b :=
        Nat.le_trans (Nat.le_succ _) hbStep
      have hbFrame : b ≠ frame.block := by
        intro h
        have hblock : frame.block = st.obj.mem.next := rfl
        rw [hblock] at h
        have hle : st.obj.mem.next + 1 ≤ st.obj.mem.next := by
          rw [h] at hbStep
          exact hbStep
        exact absurd hle (totality_not_add_one_le _)
      have hbne : b ≠ sb := by
        intro h
        rw [h] at hbOldNext
        exact absurd hbOldNext (Nat.not_le.mpr hsbLt)
      have h1 : st'.obj.mem.blocks b = obj'2.mem.blocks b := rfl
      rw [h1, hblocks2 b hbFrame]
      have h2 : st3.obj.mem.blocks b = obj'.mem.blocks b := rfl
      rw [h2]
      have h3 : obj'.mem.blocks b = st1'.obj.mem.blocks b :=
        totality_storeScalar_blocks_other hstoreStatus (b := b) hbne
      rw [h3]
      have h4 : st1'.obj.mem.blocks b = st6.obj.mem.blocks b := rfl
      have hbSt6 : st6.obj.mem.next ≤ b := by
        rw [hO_next]
        exact hbStep
      rw [h4, hO_high b hbSt6]
    obtain ⟨c, hc, blk0, hblk0, hbound0, halign0, hwrite0, hmem0⟩ :=
      totality_storeScalar_shape hstoreStatus
    have hblk0Eq : blk0 = blk := by
      have h1 : st1'.obj.mem.blocks sb = st6.obj.mem.blocks sb := rfl
      rw [h1, hO_hold sb hsbLt, hblk] at hblk0
      exact (Option.some.inj hblk0).symm
    have hcEq : c = .i32 := by
      have h0 : chunkOf? .i32 = some .i32 := rfl
      rw [h0] at hc
      exact (Option.some.inj hc).symm
    have hblkSbObj : obj'.mem.blocks sb =
        some (blk.writeRange so (Chunk.i32.encode (.int 0))) := by
      rw [hmem0, hblk0Eq, hcEq]
      simp
    have hblkSbSt' : st'.obj.mem.blocks sb =
        some (blk.writeRange so (Chunk.i32.encode (.int 0))) := by
      have h1 : st'.obj.mem.blocks sb = obj'2.mem.blocks sb := rfl
      rw [h1, hblocks2 sb hsbFrame]
      have h2 : st3.obj.mem.blocks sb = obj'.mem.blocks sb := rfl
      rw [h2, hblkSbObj]
    have hlen : (Chunk.i32.encode (.int 0)).length = 4 := by
      simp [Chunk.encode, Chunk.encodeInt, Chunk.size]
    have hchange : StatusCellOnlyChange blk
        (blk.writeRange so (Chunk.i32.encode (.int 0))) so :=
      totality_statusCellOnlyChange_writeRange blk (Chunk.i32.encode (.int 0)) so hlen
    refine ⟨hframesSt', hunitSt', hglobalsSt', hstringsSt', hworldSt', hnextSt',
      hholdSt', hhighSt', blk, blk.writeRange so (Chunk.i32.encode (.int 0)),
      hblk, hblkSbSt', hchange⟩
  · unfold PinnedHelperPost
    refine ⟨0, 0, sb, so, s, base, lo, hi, hargs, rfl, ?_⟩
    have hblocksSb : st'.obj.mem.blocks sb = obj'.mem.blocks sb := by
      have h1 : st'.obj.mem.blocks sb = obj'2.mem.blocks sb := rfl
      rw [h1, hblocks2 sb hsbFrame]
      rfl
    have hloadEq := totality_loadScalar_congr_blocks (obj := st'.obj) (obj' := obj')
      (r := { block := sb, off := so }) (t := .i32) hblocksSb
    rw [hloadEq]
    exact hloadStatusObj

theorem totality_runFunction_exitIfNull_null
    (ctx : ExecCtx) (o : ExternOracle) (d k : Nat) (st : WState)
    (args : List Val)
    (hargs : args = [.ptr 0 0])
    (f : FuncRef) (hfunc : ctx.funcOf? "idmapping" "exit_if_null_" = some f)
    (haddr : f.addr = exitBoundaryVal 13) :
    ∃ st',
      runFunctionWith ctx o (machineAt ctx o (d + 1)) (k + 10)
        totalityExitIfNull args st =
        .ok (st', .ret (some (exitBoundaryVal 13)), none) ∧
      TotalityShape st st' ∧
      PinnedHelperPost "idmapping" "exit_if_null_" 1 st args st'
        (exitBoundaryVal 13) := by
  obtain ⟨st1, frame, hopen, hframeEq, hshape, ⟨blk, hblk, hsize, hwr⟩, hload⟩ :=
    totality_exitIfNull_openFrame_state ctx st args (.ptr 0 0) hargs (Or.inl rfl)
  have hunit : frame.unit = "idmapping" := by rw [hframeEq]; rfl
  have hslot : frame.local? "p" = some { off := 8, ty := .ptr .void } := by
    rw [hframeEq]; rfl
  have hload' : loadScalar st1.obj { block := frame.block, off := 8 } (.ptr .void) =
      .ok (.ptr 0 0) := by
    rw [hframeEq]; exact hload
  have hopen' : openFrame ctx totalityExitIfNull args st = .ok (st1, frame) := hopen
  let st1' : WState := { st1 with frames := frame :: st1.frames }
  have heval : Sealean.C.Source.Admission.evalExpr ctx
      (machineHooks (machineAt ctx o d)) (k + 8)
      (.cond (.binary .eq
          (.ident "p" .local (.ptr .void))
          (.intConst 0 .i32) (.i32))
        (.ident "exit_if_null_" .func (.ptr .void))
        (.intConst 0 (.ptr .void))
        (.ptr .void)) st1' =
      .ok (st1', .normal, some (exitBoundaryVal 13)) :=
    totality_eval_exit_cond_null ctx (machineHooks (machineAt ctx o d)) k st1'
      (.ptr 0 0) frame rfl hslot hload' rfl hunit f hfunc haddr
  have hcomp : compileBody [totalityExitIfNull.body] =
      .ok [Instr.ret (some (.cond (.binary .eq
          (.ident "p" .local (.ptr .void))
          (.intConst 0 .i32) (.i32))
        (.ident "exit_if_null_" .func (.ptr .void))
        (.intConst 0 (.ptr .void))
        (.ptr .void)))] := by rfl
  have hrun : runInstrsWith ctx o (machineAt ctx o d) (k + 9)
      [Instr.ret (some (.cond (.binary .eq
          (.ident "p" .local (.ptr .void))
          (.intConst 0 .i32) (.i32))
        (.ident "exit_if_null_" .func (.ptr .void))
        (.intConst 0 (.ptr .void))
        (.ptr .void)))] 0 none st1' =
      .ok (st1', .ret (some (exitBoundaryVal 13)), none) := by
    rw [show k + 9 = (k + 8) + 1 by omega,
      totality_runInstrsWith_ret_some ctx o (machineAt ctx o d) (k + 8)
        [Instr.ret (some (.cond (.binary .eq
            (.ident "p" .local (.ptr .void))
            (.intConst 0 .i32) (.i32))
          (.ident "exit_if_null_" .func (.ptr .void))
          (.intConst 0 (.ptr .void))
          (.ptr .void)))] 0 none
        (.cond (.binary .eq
            (.ident "p" .local (.ptr .void))
            (.intConst 0 .i32) (.i32))
          (.ident "exit_if_null_" .func (.ptr .void))
          (.intConst 0 (.ptr .void))
          (.ptr .void)) rfl]
    simp [totality_evalM_bind_apply, EvalM.bind, EvalM.ret, heval]
  have hst3 : (match st1'.frames with
      | _ :: rest => { st1' with frames := rest }
      | [] => st1') = st1 := by
    simp [st1']
  have hexit : isExitBoundaryVal (exitBoundaryVal 13) = some 13 := by decide
  have hrunFun : runFunctionWith ctx o (machineAt ctx o (d + 1)) (k + 10)
      totalityExitIfNull args st =
      .ok (st1, .ret (some (exitBoundaryVal 13)), none) := by
    rw [show k + 10 = (k + 9) + 1 by omega]
    simp only [runFunctionWith, hopen', hcomp, machineAt]
    dsimp only [st1'] at hrun hst3 ⊢
    simp only [hrun]
    simp only [hst3]
    simp only [hexit]
    rfl
  refine ⟨st1, hrunFun, hshape, ?_⟩
  unfold PinnedHelperPost
  exact ⟨.ptr 0 0, hargs, Or.inl ⟨rfl, rfl⟩⟩

theorem totality_runFunction_exitIfNull_nonnull
    (ctx : ExecCtx) (o : ExternOracle) (d k : Nat) (st : WState)
    (args : List Val) (p : Val)
    (hargs : args = [p])
    (hp : ∃ b o, p = .ptr b o)
    (hpne : p ≠ .ptr 0 0) :
    ∃ st',
      runFunctionWith ctx o (machineAt ctx o (d + 1)) (k + 10)
        totalityExitIfNull args st =
        .ok (st', .normal, some .undef) ∧
      TotalityShape st st' ∧
      PinnedHelperPost "idmapping" "exit_if_null_" 1 st args st' .undef := by
  obtain ⟨st1, frame, hopen, hframeEq, hshape, ⟨blk, hblk, hsize, hwr⟩, hload⟩ :=
    totality_exitIfNull_openFrame_state ctx st args p hargs (Or.inr hp)
  have hunit : frame.unit = "idmapping" := by rw [hframeEq]; rfl
  have hslot : frame.local? "p" = some { off := 8, ty := .ptr .void } := by
    rw [hframeEq]; rfl
  have hload' : loadScalar st1.obj { block := frame.block, off := 8 } (.ptr .void) =
      .ok p := by
    rw [hframeEq]; exact hload
  have hopen' : openFrame ctx totalityExitIfNull args st = .ok (st1, frame) := hopen
  let st1' : WState := { st1 with frames := frame :: st1.frames }
  have heval : Sealean.C.Source.Admission.evalExpr ctx
      (machineHooks (machineAt ctx o d)) (k + 8)
      (.cond (.binary .eq
          (.ident "p" .local (.ptr .void))
          (.intConst 0 .i32) (.i32))
        (.ident "exit_if_null_" .func (.ptr .void))
        (.intConst 0 (.ptr .void))
        (.ptr .void)) st1' =
      .ok (st1', .normal, some (.ptr 0 0)) :=
    totality_eval_exit_cond_nonnull ctx (machineHooks (machineAt ctx o d)) k st1'
      p frame rfl hslot hload' hp hpne
  have hcomp : compileBody [totalityExitIfNull.body] =
      .ok [Instr.ret (some (.cond (.binary .eq
          (.ident "p" .local (.ptr .void))
          (.intConst 0 .i32) (.i32))
        (.ident "exit_if_null_" .func (.ptr .void))
        (.intConst 0 (.ptr .void))
        (.ptr .void)))] := by rfl
  have hrun : runInstrsWith ctx o (machineAt ctx o d) (k + 9)
      [Instr.ret (some (.cond (.binary .eq
          (.ident "p" .local (.ptr .void))
          (.intConst 0 .i32) (.i32))
        (.ident "exit_if_null_" .func (.ptr .void))
        (.intConst 0 (.ptr .void))
        (.ptr .void)))] 0 none st1' =
      .ok (st1', .ret (some (.ptr 0 0)), none) := by
    rw [show k + 9 = (k + 8) + 1 by omega,
      totality_runInstrsWith_ret_some ctx o (machineAt ctx o d) (k + 8)
        [Instr.ret (some (.cond (.binary .eq
            (.ident "p" .local (.ptr .void))
            (.intConst 0 .i32) (.i32))
          (.ident "exit_if_null_" .func (.ptr .void))
          (.intConst 0 (.ptr .void))
          (.ptr .void)))] 0 none
        (.cond (.binary .eq
            (.ident "p" .local (.ptr .void))
            (.intConst 0 .i32) (.i32))
          (.ident "exit_if_null_" .func (.ptr .void))
          (.intConst 0 (.ptr .void))
          (.ptr .void)) rfl]
    simp [totality_evalM_bind_apply, EvalM.bind, EvalM.ret, heval]
  have hst3 : (match st1'.frames with
      | _ :: rest => { st1' with frames := rest }
      | [] => st1') = st1 := by
    simp [st1']
  have hexitNone : isExitBoundaryVal (.ptr 0 0) = none := by decide
  have hfin : finishReturn frame st1 (.ret (some (.ptr 0 0))) = .ok (st1, .undef) := by
    apply totality_finishReturn_void frame st1 (.ptr 0 0)
    rw [hframeEq]
    rfl
  have hrunFun : runFunctionWith ctx o (machineAt ctx o (d + 1)) (k + 10)
      totalityExitIfNull args st =
      .ok (st1, .normal, some .undef) := by
    rw [show k + 10 = (k + 9) + 1 by omega]
    simp only [runFunctionWith, hopen', hcomp, machineAt]
    dsimp only [st1'] at hrun hst3 ⊢
    simp only [hrun]
    simp only [hst3]
    simp only [hexitNone, hfin]
  refine ⟨st1, hrunFun, hshape, ?_⟩
  unfold PinnedHelperPost
  exact ⟨p, hargs, Or.inr ⟨hpne, rfl⟩⟩

def totalityModelRefs : List FuncRef :=
  [totalityLogGetLogfd, totalityLogGetProgname, totalityStrtouNoneg,
   totalityMapsLowerRoot, totalityMyCapset, totalityMallocarray,
   totalityExitIfNull, totalitySprintf, totalitySamedevOpenat,
   totalityWriteFull, totalityFprintec, totalityVerifyRange]

noncomputable def totalityModelCtx : ExecCtx :=
  { pinnedCtx with funcTable :=
      pinnedCtx.funcTable.filter (fun f => !totalityIsHelperName f.name) ++
        totalityModelRefs }

def totalityModelOracle : ExternOracle := pinnedTrivialTotalOracle

theorem totality_find?_filter_eq {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ a, q a = true → p a = true) :
    (l.filter p).find? q = l.find? q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      simp only [List.filter_cons, List.find?_cons]
      by_cases hq : q a = true
      · have hp := h a hq
        simp [hp, hq, ih]
      · have hq' : q a = false := Bool.eq_false_iff.mpr hq
        cases hpa : p a <;> simp [hpa, hq', ih]

theorem totality_find?_none_of_false {α : Type} (q : α → Bool) (l : List α)
    (h : ∀ a ∈ l, q a = false) : l.find? q = none := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      have ha : q a = false := h a (by simp)
      have ht : ∀ b ∈ t, q b = false := fun b hb => h b (by simp [hb])
      simp [List.find?_cons, ha, ih ht]

theorem totality_find?_append_none {α : Type} (q : α → Bool) {l1 l2 : List α}
    (h : l1.find? q = none) : (l1 ++ l2).find? q = l2.find? q := by
  rw [List.find?_append, h]
  rfl

theorem totality_find?_some_of_mem {α : Type} (q : α → Bool) {l : List α} {a : α}
    (ha : a ∈ l) (hq : q a = true) :
    ∃ b, l.find? q = some b ∧ q b = true := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
      simp only [List.find?_cons]
      by_cases hx : q x = true
      · exact ⟨x, by simp [hx], hx⟩
      · have hx' : q x = false := Bool.eq_false_iff.mpr hx
        have ha' : a ∈ xs := by
          simp only [List.mem_cons] at ha
          rcases ha with hEq | hRest
          · subst hEq; exact absurd hq hx
          · exact hRest
        obtain ⟨b, hb, hqb⟩ := ih ha'
        exact ⟨b, by simp [hx', hb], hqb⟩

theorem totality_find?_some_sound {α : Type} (q : α → Bool) {l : List α} {b : α}
    (h : l.find? q = some b) : q b = true := by
  induction l with
  | nil => simp [List.find?] at h
  | cons x xs ih =>
      simp only [List.find?_cons] at h
      cases hx : q x with
      | true =>
          simp [hx] at h
          subst h
          exact hx
      | false =>
          simp [hx] at h
          exact ih h

theorem totality_eq_of_mem_filter_singleton {α : Type} {p : α → Bool} {l : List α}
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hpa : p a = true) (hpb : p b = true)
    (h1 : (l.filter p).length = 1) : a = b := by
  have ham : a ∈ l.filter p := List.mem_filter.mpr ⟨ha, hpa⟩
  have hbm : b ∈ l.filter p := List.mem_filter.mpr ⟨hb, hpb⟩
  cases hfl : l.filter p with
  | nil => simp [hfl] at ham
  | cons x xs =>
      have hxs : xs = [] := by
        have hlen : (x :: xs).length = 1 := by rwa [← hfl]
        simpa using hlen
      subst hxs
      have hax : a = x := by simpa [hfl] using ham
      have hbx : b = x := by simpa [hfl] using hbm
      exact hax.trans hbx.symm

private theorem totality_filter_find_none (s : FuncRef)
    (q : FuncRef → Bool) (hq : ∀ a, q a = true → a.name = s.name)
    (hhelper : totalityIsHelperName s.name = true) :
    (pinnedCtx.funcTable.filter (fun f => !totalityIsHelperName f.name)).find? q = none := by
  apply totality_find?_none_of_false
  intro a ha
  have hp : (!totalityIsHelperName a.name) = true := (List.mem_filter.mp ha).2
  have hhf : totalityIsHelperName a.name = false := by simpa using hp
  by_cases hqa : q a = true
  · have hname := hq a hqa
    rw [hname] at hhf
    simp [hhelper] at hhf
  · exact Bool.eq_false_iff.mpr hqa

theorem totality_funcOf?_of_stub (caller : String) (s : FuncRef)
    (hmem : s ∈ totalityModelRefs)
    (hlen : (totalityModelRefs.filter (fun f => decide (f.name = s.name))).length = 1)
    (hstatic : s.static = false)
    (hhelper : totalityIsHelperName s.name = true) :
    totalityModelCtx.funcOf? caller s.name = some s := by
  let p : FuncRef → Bool := fun x => decide (x.name = s.name)
  have huniq : ∀ f ∈ totalityModelRefs, f.name = s.name → f = s := by
    intro f hf hfn
    have hps : p s = true := by simp [p]
    have hpf : p f = true := by simp [p, hfn]
    exact totality_eq_of_mem_filter_singleton hf hmem hpf hps hlen
  have htab : totalityModelCtx.funcTable =
      pinnedCtx.funcTable.filter (fun f => !totalityIsHelperName f.name) ++
        totalityModelRefs := rfl
  unfold ExecCtx.funcOf?
  rw [htab]
  let q1 : FuncRef → Bool := fun f => f.name = s.name && f.unit = caller
  let q2 : FuncRef → Bool := fun f => f.name = s.name && !f.static
  have hq1name : ∀ a, q1 a = true → a.name = s.name := by
    intro a ha
    simp only [q1, Bool.and_eq_true, decide_eq_true_eq] at ha
    exact ha.1
  have hq2name : ∀ a, q2 a = true → a.name = s.name := by
    intro a ha
    simp only [q2, Bool.and_eq_true, decide_eq_true_eq] at ha
    exact ha.1
  have hnone1 := totality_filter_find_none s q1 hq1name hhelper
  have hnone2 := totality_filter_find_none s q2 hq2name hhelper
  have hfindRefs2 : totalityModelRefs.find? q2 = some s := by
    have hqs : q2 s = true := by simp [q2, hstatic]
    obtain ⟨b, hbfind, hqb⟩ := totality_find?_some_of_mem q2 hmem hqs
    have hbn : b.name = s.name := hq2name b hqb
    have hbmem : b ∈ totalityModelRefs := totality_mem_of_find?_some hbfind
    have hbeq := huniq b hbmem hbn
    subst hbeq
    exact hbfind
  have hwhole2 : (pinnedCtx.funcTable.filter
      (fun f => !totalityIsHelperName f.name) ++ totalityModelRefs).find? q2 = some s := by
    rw [totality_find?_append_none q2 hnone2]
    exact hfindRefs2
  by_cases hcaller : caller = s.unit
  · subst hcaller
    have hfindRefs1 : totalityModelRefs.find? q1 = some s := by
      have hqs : q1 s = true := by simp [q1]
      obtain ⟨b, hbfind, hqb⟩ := totality_find?_some_of_mem q1 hmem hqs
      have hbn : b.name = s.name := hq1name b hqb
      have hbmem : b ∈ totalityModelRefs := totality_mem_of_find?_some hbfind
      have hbeq := huniq b hbmem hbn
      subst hbeq
      exact hbfind
    have hwhole1 : (pinnedCtx.funcTable.filter
        (fun f => !totalityIsHelperName f.name) ++ totalityModelRefs).find? q1 = some s := by
      rw [totality_find?_append_none q1 hnone1]
      exact hfindRefs1
    simp only [q1] at hwhole1
    rw [hwhole1]
  · have hfindRefs1none : totalityModelRefs.find? q1 = none := by
      apply totality_find?_none_of_false
      intro a ha
      by_cases hqa : q1 a = true
      · simp only [q1, Bool.and_eq_true, decide_eq_true_eq] at hqa
        have hbn : a.name = s.name := hqa.1
        have hua : a.unit = caller := hqa.2
        have haeq := huniq a ha hbn
        subst haeq
        exact absurd hua.symm hcaller
      · exact Bool.eq_false_iff.mpr hqa
    have hwhole1 : (pinnedCtx.funcTable.filter
        (fun f => !totalityIsHelperName f.name) ++ totalityModelRefs).find? q1 = none := by
      rw [totality_find?_append_none q1 hnone1]
      exact hfindRefs1none
    simp only [q1] at hwhole1
    simp only [q2] at hwhole2
    rw [hwhole1]
    rw [hwhole2]

theorem totality_resolve_log_get_logfd (caller : String) :
    totalityModelCtx.funcOf? caller "log_get_logfd" = some totalityLogGetLogfd := by
  apply totality_funcOf?_of_stub caller totalityLogGetLogfd
  · exact List.mem_cons_self
  · decide
  · rfl
  · decide

theorem totality_resolve_log_get_progname (caller : String) :
    totalityModelCtx.funcOf? caller "log_get_progname" = some totalityLogGetProgname := by
  apply totality_funcOf?_of_stub caller totalityLogGetProgname
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · decide
  · rfl
  · decide

theorem totality_resolve_strtou_noneg (caller : String) :
    totalityModelCtx.funcOf? caller "strtou_noneg" = some totalityStrtouNoneg := by
  apply totality_funcOf?_of_stub caller totalityStrtouNoneg
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · decide
  · rfl
  · decide

theorem totality_resolve_maps_lower_root (caller : String) :
    totalityModelCtx.funcOf? caller "maps_lower_root" = some totalityMapsLowerRoot := by
  apply totality_funcOf?_of_stub caller totalityMapsLowerRoot
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))
  · decide
  · rfl
  · decide

theorem totality_resolve_my_capset (caller : String) :
    totalityModelCtx.funcOf? caller "my_capset" = some totalityMyCapset := by
  apply totality_funcOf?_of_stub caller totalityMyCapset
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  · decide
  · rfl
  · decide

theorem totality_resolve_mallocarray (caller : String) :
    totalityModelCtx.funcOf? caller "mallocarray" = some totalityMallocarray := by
  apply totality_funcOf?_of_stub caller totalityMallocarray
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  · decide
  · rfl
  · decide

theorem totality_resolve_exit_if_null (caller : String) :
    totalityModelCtx.funcOf? caller "exit_if_null_" = some totalityExitIfNull := by
  apply totality_funcOf?_of_stub caller totalityExitIfNull
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))))
  · decide
  · rfl
  · decide

theorem totality_resolve_seprintf (caller : String) :
    totalityModelCtx.funcOf? caller "seprintf" = some totalitySprintf := by
  apply totality_funcOf?_of_stub caller totalitySprintf
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self))))))
  · decide
  · rfl
  · decide

theorem totality_resolve_samedev_openat (caller : String) :
    totalityModelCtx.funcOf? caller "samedev_openat" = some totalitySamedevOpenat := by
  apply totality_funcOf?_of_stub caller totalitySamedevOpenat
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
  · decide
  · rfl
  · decide

theorem totality_resolve_write_full (caller : String) :
    totalityModelCtx.funcOf? caller "write_full" = some totalityWriteFull := by
  apply totality_funcOf?_of_stub caller totalityWriteFull
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))))))
  · decide
  · rfl
  · decide

theorem totality_resolve_fprintec (caller : String) :
    totalityModelCtx.funcOf? caller "fprintec" = some totalityFprintec := by
  apply totality_funcOf?_of_stub caller totalityFprintec
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
  · decide
  · rfl
  · decide

theorem totality_resolve_verify_range (caller : String) :
    totalityModelCtx.funcOf? caller "verify_range" = some totalityVerifyRange := by
  apply totality_funcOf?_of_stub caller totalityVerifyRange
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
  · decide
  · rfl
  · decide

private theorem totality_not_exitBoundaryResult_of_isExit_none {v : Val}
    (h : isExitBoundaryVal v = none) : ¬ ExitBoundaryResult v := by
  rintro ⟨code, rfl⟩
  have hsome : isExitBoundaryVal (exitBoundaryVal code) = some code :=
    isExitBoundaryVal_eq_some_iff.mpr rfl
  rw [hsome] at h
  cases h

theorem totality_zeroStub_contract
    (o : ExternOracle) (ranges : Nat)
    (unit entry : String) (s : FuncRef) (v : Val) (t : OTy) (c : Chunk)
    (hunit : s.unit = unit) (hentry : s.name = entry)
    (hresolve : ∀ cu, totalityModelCtx.funcOf? cu s.name = some s)
    (hparams : s.params = [])
    (hbody : s.body = .return (some (.intConst 0 s.ret)))
    (hsize : s.ret.sizeOf ≤ 8) (hscalar : s.ret.isScalar = true)
    (hnotvoid : s.ret.isVoid = false) (hcty : ctyToOTy? s.ret = some t)
    (hc : chunkOf? t = some c) (hcs : c.size ≤ 8)
    (hconv : CTy.convert s.ret (.int 0) = .ok v)
    (hconvV : CTy.convert s.ret v = .ok v)
    (hcanon : Canonical t v) (hnotExit : isExitBoundaryVal v = none)
    (hpost : ∀ (st st' : WState) (args : List Val),
      PinnedHelperPre unit entry st args →
      PinnedHelperPost unit entry ranges st args st' v) :
    PinnedHelperContract totalityModelCtx o ranges unit entry := by
  intro cur ret depth fuel st args hcur hres hr hdepth hfuel hpre
  have hpf : 512 ≤ pinnedProfileFuel ranges := by
    unfold pinnedProfileFuel
    have h1 : 1 ≤ ranges + 1 := Nat.succ_le_succ (Nat.zero_le ranges)
    have h2 := Nat.mul_le_mul_left 512 h1
    simpa using h2
  have hfuel10 : 10 ≤ fuel := by omega
  obtain ⟨d, hd⟩ : ∃ d, depth = d + 2 := ⟨depth - 2, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, fuel = k + 10 := ⟨fuel - 10, by omega⟩
  subst depth
  subst fuel
  have hres' : totalityModelCtx.funcOf? cur entry = some s := by
    rw [← hentry]
    exact hresolve cur
  obtain ⟨st', hcall, hshape⟩ :=
    totality_zeroStub_callWith totalityModelCtx o d k cur entry s args ret st v t c
      hcur hres' hparams hbody hsize hscalar hnotvoid hcty hc hcs hconv hconvV
      hcanon hnotExit
  refine ⟨st', Or.inl ⟨v, hcall, ?_, ?_, ?_, ?_⟩⟩
  · exact totality_not_exitBoundaryResult_of_isExit_none hnotExit
  · exact hshape.runtimeInvariant hr
  · exact hshape.preserves unit entry args
  · exact hpost st st' args hpre

theorem totality_helper_log_get_logfd (o : ExternOracle) (ranges : Nat) :
    PinnedHelperContract totalityModelCtx o ranges "shadowlog" "log_get_logfd" := by
  refine totality_zeroStub_contract o ranges "shadowlog" "log_get_logfd"
    totalityLogGetLogfd (.ptr 0 0) (.ptr .void) .ptr rfl rfl
    (fun cu => totality_resolve_log_get_logfd cu) rfl rfl
    (by decide) (by decide) (by decide) (by rfl) (by rfl) (by decide)
    (by rfl) (by rfl) (totality_canonical_ptr .void 0 0) (by decide) ?_
  intro st st' args _hpre
  unfold PinnedHelperPost
  exact ⟨0, 0, by decide, rfl⟩

theorem totality_helper_log_get_progname (o : ExternOracle) (ranges : Nat) :
    PinnedHelperContract totalityModelCtx o ranges "shadowlog" "log_get_progname" := by
  refine totality_zeroStub_contract o ranges "shadowlog" "log_get_progname"
    totalityLogGetProgname (.ptr 0 0) (.ptr .i8) .ptr rfl rfl
    (fun cu => totality_resolve_log_get_progname cu) rfl rfl
    (by decide) (by decide) (by decide) (by rfl) (by rfl) (by decide)
    (by rfl) (by rfl) (totality_canonical_ptr .i8 0 0) (by decide) ?_
  intro st st' args _hpre
  unfold PinnedHelperPost
  exact ⟨0, 0, by decide, rfl⟩

theorem totality_helper_maps_lower_root (o : ExternOracle) (ranges : Nat) :
    PinnedHelperContract totalityModelCtx o ranges "idmapping" "maps_lower_root" := by
  refine totality_zeroStub_contract o ranges "idmapping" "maps_lower_root"
    totalityMapsLowerRoot (.int 0) .u8 .u8 rfl rfl
    (fun cu => totality_resolve_maps_lower_root cu) rfl rfl
    (by decide) (by decide) (by decide) (by rfl) (by rfl) (by decide)
    (by decide) (by decide) totality_canonical_u8_zero (by decide) ?_
  intro st st' args _hpre
  unfold PinnedHelperPost
  exact ⟨0, rfl⟩

theorem totality_helper_my_capset (o : ExternOracle) (ranges : Nat) :
    PinnedHelperContract totalityModelCtx o ranges "idmapping" "my_capset" := by
  refine totality_zeroStub_contract o ranges "idmapping" "my_capset"
    totalityMyCapset (.int 0) .i32 .i32 rfl rfl
    (fun cu => totality_resolve_my_capset cu) rfl rfl
    (by decide) (by decide) (by decide) (by rfl) (by rfl) (by decide)
    (by decide) (by decide) totality_canonical_i32_zero (by decide) ?_
  intro st st' args _hpre
  unfold PinnedHelperPost
  exact ⟨0, rfl⟩

theorem totality_helper_mallocarray (o : ExternOracle) (ranges : Nat) :
    PinnedHelperContract totalityModelCtx o ranges "idmapping" "mallocarray" := by
  refine totality_zeroStub_contract o ranges "idmapping" "mallocarray"
    totalityMallocarray (.ptr 0 0) (.ptr .void) .ptr rfl rfl
    (fun cu => totality_resolve_mallocarray cu) rfl rfl
    (by decide) (by decide) (by decide) (by rfl) (by rfl) (by decide)
    (by rfl) (by rfl) (totality_canonical_ptr .void 0 0) (by decide) ?_
  intro st st' args hpre
  unfold PinnedHelperPre at hpre
  rcases hpre with ⟨n, s, hargs, hn, hs⟩
  unfold PinnedHelperPost
  exact ⟨n, s, hargs, hn, hs, Or.inl rfl⟩

theorem totality_helper_seprintf (o : ExternOracle) (ranges : Nat) :
    PinnedHelperContract totalityModelCtx o ranges "idmapping" "seprintf" := by
  refine totality_zeroStub_contract o ranges "idmapping" "seprintf"
    totalitySprintf (.ptr 0 0) (.ptr .i8) .ptr rfl rfl
    (fun cu => totality_resolve_seprintf cu) rfl rfl
    (by decide) (by decide) (by decide) (by rfl) (by rfl) (by decide)
    (by rfl) (by rfl) (totality_canonical_ptr .i8 0 0) (by decide) ?_
  intro st st' args hpre
  unfold PinnedHelperPre at hpre
  rcases hpre with ⟨dst, dstEnd, fmt, rest, hargs, _hdst⟩
  unfold PinnedHelperPost
  exact ⟨dst, dstEnd, fmt, rest, hargs, Or.inl rfl⟩

theorem totality_helper_samedev_openat (o : ExternOracle) (ranges : Nat) :
    PinnedHelperContract totalityModelCtx o ranges "open" "samedev_openat" := by
  refine totality_zeroStub_contract o ranges "open" "samedev_openat"
    totalitySamedevOpenat (.int 0) .i32 .i32 rfl rfl
    (fun cu => totality_resolve_samedev_openat cu) rfl rfl
    (by decide) (by decide) (by decide) (by rfl) (by rfl) (by decide)
    (by decide) (by decide) totality_canonical_i32_zero (by decide) ?_
  intro st st' args _hpre
  unfold PinnedHelperPost
  exact ⟨0, rfl⟩

theorem totality_helper_write_full (o : ExternOracle) (ranges : Nat) :
    PinnedHelperContract totalityModelCtx o ranges "write_full" "write_full" := by
  refine totality_zeroStub_contract o ranges "write_full" "write_full"
    totalityWriteFull (.int 0) .i32 .i32 rfl rfl
    (fun cu => totality_resolve_write_full cu) rfl rfl
    (by decide) (by decide) (by decide) (by rfl) (by rfl) (by decide)
    (by decide) (by decide) totality_canonical_i32_zero (by decide) ?_
  intro st st' args _hpre
  unfold PinnedHelperPost
  exact Or.inl rfl

theorem totality_helper_fprintec (o : ExternOracle) (ranges : Nat) :
    PinnedHelperContract totalityModelCtx o ranges "fprintf" "fprintec" := by
  refine totality_zeroStub_contract o ranges "fprintf" "fprintec"
    totalityFprintec (.int 0) .i32 .i32 rfl rfl
    (fun cu => totality_resolve_fprintec cu) rfl rfl
    (by decide) (by decide) (by decide) (by rfl) (by rfl) (by decide)
    (by decide) (by decide) totality_canonical_i32_zero (by decide) ?_
  intro st st' args _hpre
  unfold PinnedHelperPost
  exact ⟨0, rfl⟩

theorem totality_helper_verify_range (o : ExternOracle) (ranges : Nat) :
    PinnedHelperContract totalityModelCtx o ranges "newuidmap" "verify_range" := by
  refine totality_zeroStub_contract o ranges "newuidmap" "verify_range"
    totalityVerifyRange (.int 0) .u8 .u8 rfl rfl
    (fun cu => totality_resolve_verify_range cu) rfl rfl
    (by decide) (by decide) (by decide) (by rfl) (by rfl) (by decide)
    (by decide) (by decide) totality_canonical_u8_zero (by decide) ?_
  intro st st' args _hpre
  unfold PinnedHelperPost
  exact Or.inl rfl

theorem totality_helper_strtou_noneg (o : ExternOracle) (ranges : Nat) :
    PinnedHelperContract totalityModelCtx o ranges "idmapping" "strtou_noneg" := by
  intro cur ret depth fuel st args hcur hres hr hdepth hfuel hpre
  have hpf : 512 ≤ pinnedProfileFuel ranges := by
    unfold pinnedProfileFuel
    have h1 : 1 ≤ ranges + 1 := Nat.succ_le_succ (Nat.zero_le ranges)
    have h2 := Nat.mul_le_mul_left 512 h1
    simpa using h2
  have hfuel10 : 10 ≤ fuel := by omega
  obtain ⟨d, hd⟩ : ∃ d, depth = d + 2 := ⟨depth - 2, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, fuel = k + 10 := ⟨fuel - 10, by omega⟩
  subst depth
  subst fuel
  rcases hpre with ⟨s, base, lo, hi, sb, so, blk, b0, p0, sbytes,
    hargs, hs, hcs, hblk, hbound, halign, hwrite, hsafe⟩
  obtain ⟨st', hrun, hshape, hpost⟩ :=
    totality_runFunction_strtou totalityModelCtx o d k st args s base lo hi
      sb so blk b0 p0 sbytes hr hargs hs hblk hbound halign hwrite
  have hres' : totalityModelCtx.funcOf? cur "strtou_noneg" =
      some totalityStrtouNoneg :=
    totality_resolve_strtou_noneg cur
  have hcall : callWith totalityModelCtx o
      (machineAt totalityModelCtx o (d + 2)) (k + 11)
      (.direct "strtou_noneg" false) args ret st =
      .ok (st', .normal, some (.int 0)) := by
    rw [show k + 11 = (k + 10) + 1 by omega]
    simp only [callWith, totality_evalM_get_bind, hcur, hres', Bool.false_eq_true,
      ite_false, machineAt]
    exact hrun
  have hnotExit0 : ¬ ExitBoundaryResult (.int 0) :=
    totality_not_exitBoundaryResult_of_isExit_none rfl
  refine ⟨st', Or.inl ⟨.int 0, hcall, hnotExit0, ?_, ?_, ?_⟩⟩
  · exact hshape.runtimeInvariant hr hsafe
  · exact hshape.preserves_strtou ⟨s, base, lo, hi, b0, p0, hargs⟩
  · exact hpost

theorem totality_helper_exit_if_null_ (o : ExternOracle) (ranges : Nat) :
    PinnedHelperContract totalityModelCtx o ranges "idmapping" "exit_if_null_" := by
  intro cur ret depth fuel st args hcur hres hr hdepth hfuel hpre
  have hpf : 512 ≤ pinnedProfileFuel ranges := by
    unfold pinnedProfileFuel
    have h1 : 1 ≤ ranges + 1 := Nat.succ_le_succ (Nat.zero_le ranges)
    have h2 := Nat.mul_le_mul_left 512 h1
    simpa using h2
  have hfuel10 : 10 ≤ fuel := by omega
  obtain ⟨d, hd⟩ : ∃ d, depth = d + 2 := ⟨depth - 2, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, fuel = k + 10 := ⟨fuel - 10, by omega⟩
  subst depth
  subst fuel
  rcases hpre with ⟨p, hargs, hp⟩
  have hres' : totalityModelCtx.funcOf? cur "exit_if_null_" =
      some totalityExitIfNull :=
    totality_resolve_exit_if_null cur
  by_cases hpnull : p = .ptr 0 0
  · have hargs0 : args = [.ptr 0 0] := by simpa [hpnull] using hargs
    obtain ⟨st', hrun, hshape, hpost⟩ :=
      totality_runFunction_exitIfNull_null totalityModelCtx o d k st args hargs0
        totalityExitIfNull (totality_resolve_exit_if_null "idmapping") rfl
    have hcall : callWith totalityModelCtx o
        (machineAt totalityModelCtx o (d + 2)) (k + 11)
        (.direct "exit_if_null_" false) args ret st =
        .ok (st', .ret (some (exitBoundaryVal 13)), none) := by
      rw [show k + 11 = (k + 10) + 1 by omega]
      simp only [callWith, totality_evalM_get_bind, hcur, hres', Bool.false_eq_true,
        ite_false, machineAt]
      exact hrun
    refine ⟨st', Or.inr ⟨rfl, rfl, hcall, ?_, ?_, ?_⟩⟩
    · exact hshape.runtimeInvariant hr
    · exact hshape.preserves "idmapping" "exit_if_null_" args
    · exact hpost
  · have hpPtr : ∃ b o, p = .ptr b o := by
      rcases hp with h0 | hPtr
      · exact absurd h0 hpnull
      · exact hPtr
    obtain ⟨st', hrun, hshape, hpost⟩ :=
      totality_runFunction_exitIfNull_nonnull totalityModelCtx o d k st args p
        hargs hpPtr hpnull
    have hcall : callWith totalityModelCtx o
        (machineAt totalityModelCtx o (d + 2)) (k + 11)
        (.direct "exit_if_null_" false) args ret st =
        .ok (st', .normal, some .undef) := by
      rw [show k + 11 = (k + 10) + 1 by omega]
      simp only [callWith, totality_evalM_get_bind, hcur, hres', Bool.false_eq_true,
        ite_false, machineAt]
      exact hrun
    have hnotExitU : ¬ ExitBoundaryResult (.undef : Val) :=
      totality_not_exitBoundaryResult_of_isExit_none rfl
    refine ⟨st', Or.inl ⟨.undef, hcall, hnotExitU, ?_, ?_, ?_⟩⟩
    · exact hshape.runtimeInvariant hr
    · exact hshape.preserves "idmapping" "exit_if_null_" args
    · exact hpost

private theorem totality_refs_helper (s : FuncRef) (hs : s ∈ totalityModelRefs) :
    totalityIsHelperName s.name = true := by
  simp only [totalityModelRefs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  <;> decide

private theorem totality_find?_modelCtx_of_name
    (q : FuncRef → Bool) (e : String)
    (hq : ∀ a, q a = true → a.name = e)
    (hnot : totalityIsHelperName e = false) :
    totalityModelCtx.funcTable.find? q = pinnedCtx.funcTable.find? q := by
  have hp : ∀ a, q a = true → (!totalityIsHelperName a.name) = true := by
    intro a ha
    rw [hq a ha]
    simp [hnot]
  have hfilter := totality_find?_filter_eq
    (p := fun f : FuncRef => !totalityIsHelperName f.name) q pinnedCtx.funcTable hp
  have hnone : totalityModelRefs.find? q = none := by
    apply totality_find?_none_of_false
    intro a ha
    by_cases hqa : q a = true
    · have hn := hq a hqa
      have hh := totality_refs_helper a ha
      rw [hn] at hh
      simp [hnot] at hh
    · exact Bool.eq_false_iff.mpr hqa
  have htab : totalityModelCtx.funcTable =
      pinnedCtx.funcTable.filter (fun f : FuncRef => !totalityIsHelperName f.name) ++
        totalityModelRefs := rfl
  rw [htab, List.find?_append, hfilter]
  cases hpin : pinnedCtx.funcTable.find? q with
  | some a => simp [hpin]
  | none => simpa [hpin] using hnone

private theorem totality_funcOf?_modelCtx_selected (u e : String)
    (hnot : totalityIsHelperName e = false) :
    totalityModelCtx.funcOf? u e = pinnedCtx.funcOf? u e := by
  unfold ExecCtx.funcOf?
  let q1 : FuncRef → Bool := fun f => f.name = e && f.unit = u
  let q2 : FuncRef → Bool := fun f => f.name = e && !f.static
  have hq1 : ∀ a, q1 a = true → a.name = e := by
    intro a ha
    simp only [q1, Bool.and_eq_true, decide_eq_true_eq] at ha
    exact ha.1
  have hq2 : ∀ a, q2 a = true → a.name = e := by
    intro a ha
    simp only [q2, Bool.and_eq_true, decide_eq_true_eq] at ha
    exact ha.1
  have hfind1 : totalityModelCtx.funcTable.find? q1 =
      pinnedCtx.funcTable.find? q1 :=
    totality_find?_modelCtx_of_name q1 e hq1 hnot
  have hfind2 : totalityModelCtx.funcTable.find? q2 =
      pinnedCtx.funcTable.find? q2 :=
    totality_find?_modelCtx_of_name q2 e hq2 hnot
  change (match totalityModelCtx.funcTable.find? q1 with
      | some f => some f
      | none => totalityModelCtx.funcTable.find? q2) =
    (match pinnedCtx.funcTable.find? q1 with
      | some f => some f
      | none => pinnedCtx.funcTable.find? q2)
  rw [hfind1, hfind2]

private theorem totality_PinnedEntry_modelCtx_selected (u e : String)
    (hnot : totalityIsHelperName e = false) :
    PinnedEntry totalityModelCtx u e = PinnedEntry pinnedCtx u e := by
  unfold PinnedEntry
  exact totality_find?_modelCtx_of_name
    (fun f : FuncRef => f.name = e && f.unit = u) e
    (by
      intro a ha
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
      exact ha.1) hnot

theorem pinned_model_context_witness :
    ∃ (ctx : ExecCtx) (o : ExternOracle),
      SelectedBodiesPinned ctx ∧ PinnedExternContract o ∧
      PinnedProfileContract ctx o 1 := by
  refine ⟨totalityModelCtx, totalityModelOracle, ?_, ?_, ?_⟩
  · unfold SelectedBodiesPinned
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact totality_funcOf?_modelCtx_selected "idmapping" "get_map_ranges" (by decide)
    · exact totality_funcOf?_modelCtx_selected "newuidmap" "verify_ranges" (by decide)
    · exact totality_funcOf?_modelCtx_selected "idmapping" "write_mapping" (by decide)
    · exact totality_PinnedEntry_modelCtx_selected "idmapping" "get_map_ranges" (by decide)
    · exact totality_PinnedEntry_modelCtx_selected "newuidmap" "verify_ranges" (by decide)
    · exact totality_PinnedEntry_modelCtx_selected "idmapping" "write_mapping" (by decide)
    · unfold SelectedStringsPinned
      constructor <;> (intro idx; rfl)
    · unfold SelectedHelperResolutionPinned
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨totalityLogGetLogfd, totality_resolve_log_get_logfd "idmapping", rfl, rfl⟩
      · exact ⟨totalityLogGetProgname, totality_resolve_log_get_progname "idmapping", rfl, rfl⟩
      · exact ⟨totalityStrtouNoneg, totality_resolve_strtou_noneg "idmapping", rfl, rfl⟩
      · exact ⟨totalityMapsLowerRoot, totality_resolve_maps_lower_root "idmapping", rfl, rfl⟩
      · exact ⟨totalityMyCapset, totality_resolve_my_capset "idmapping", rfl, rfl⟩
      · exact ⟨totalityMallocarray, totality_resolve_mallocarray "idmapping", rfl, rfl⟩
      · exact ⟨totalityExitIfNull, totality_resolve_exit_if_null "idmapping", rfl, rfl⟩
      · exact ⟨totalitySprintf, totality_resolve_seprintf "idmapping", rfl, rfl⟩
      · exact ⟨totalitySamedevOpenat, totality_resolve_samedev_openat "idmapping", rfl, rfl⟩
      · exact ⟨totalityWriteFull, totality_resolve_write_full "idmapping", rfl, rfl⟩
      · exact ⟨totalityFprintec, totality_resolve_fprintec "idmapping", rfl, rfl⟩
      · exact ⟨totalityVerifyRange, totality_resolve_verify_range "newuidmap", rfl, rfl⟩
  · exact pinned_trivial_total_oracle_contract
  · unfold PinnedProfileContract
    exact ⟨totality_helper_log_get_logfd totalityModelOracle 1,
      totality_helper_log_get_progname totalityModelOracle 1,
      totality_helper_strtou_noneg totalityModelOracle 1,
      totality_helper_maps_lower_root totalityModelOracle 1,
      totality_helper_my_capset totalityModelOracle 1,
      totality_helper_mallocarray totalityModelOracle 1,
      totality_helper_exit_if_null_ totalityModelOracle 1,
      totality_helper_seprintf totalityModelOracle 1,
      totality_helper_verify_range totalityModelOracle 1,
      totality_helper_samedev_openat totalityModelOracle 1,
      totality_helper_write_full totalityModelOracle 1,
      totality_helper_fprintec totalityModelOracle 1⟩

private def gmrBody : TStmt :=
(.block [(.decl [("mappings", (.ptr (.record "map_range" 24 8)), (none : Option TInit))]), (.decl [("m", (.ptr (.record "map_range" 24 8)), (none : Option TInit))]), (.ifThen (.binary .or (.binary .lt (.ident "ranges" .local .i32) (.intConst (0) .i32) .i32) (.binary .lt (.ident "argc" .local .i32) (.intConst (0) .i32) .i32) .i32) (.block [(.expr (.call (.ident "fprintf" .libFunc (.func .i32 [(.ptr .void), (.ptr .void)] true)) [(.call (.ident "log_get_logfd" .func (.func (.ptr (.opaque "_IO_FILE")) [] false)) [] .direct (.ptr (.opaque "_IO_FILE"))), (.strLit 4 (.array .i8 43)), (.call (.ident "log_get_progname" .func (.func (.ptr .i8) [] false)) [] .direct (.ptr .i8))] .direct .i32)), (.return (some (.cast (.ptr .void) (.intConst (0) .i32))))]) (none : Option TStmt)), (.ifThen (.binary .ne (.binary .mul (.ident "ranges" .local .i32) (.intConst (3) .i32) .i32) (.ident "argc" .local .i32) .i32) (.block [(.expr (.call (.ident "fprintf" .libFunc (.func .i32 [(.ptr .void), (.ptr .void)] true)) [(.call (.ident "log_get_logfd" .func (.func (.ptr (.opaque "_IO_FILE")) [] false)) [] .direct (.ptr (.opaque "_IO_FILE"))), (.strLit 5 (.array .i8 38)), (.call (.ident "log_get_progname" .func (.func (.ptr .i8) [] false)) [] .direct (.ptr .i8)), (.ident "ranges" .local .i32), (.ident "argc" .local .i32)] .direct .i32)), (.return (some (.cast (.ptr .void) (.intConst (0) .i32))))]) (none : Option TStmt)), (.expr (.assign .assign (.ident "mappings" .local (.ptr (.record "map_range" 24 8))) (.stmtExpr [(.expr (.compound (.ptr (.record "map_range" 24 8)) [(.expr (.call (.ident "calloc" .libFunc (.func (.ptr .void) [.u64, .u64] false)) [(.ident "ranges" .local .i32), (.sizeofType (.record "map_range" 24 8))] .direct (.ptr .void)))]))] (some (.compound (.ptr (.record "map_range" 24 8)) [(.expr (.call (.ident "calloc" .libFunc (.func (.ptr .void) [.u64, .u64] false)) [(.ident "ranges" .local .i32), (.sizeofType (.record "map_range" 24 8))] .direct (.ptr .void)))])) (.ptr (.record "map_range" 24 8))) (.ptr (.record "map_range" 24 8)))), (.ifThen (.unary .not (.ident "mappings" .local (.ptr (.record "map_range" 24 8))) .i32) (.block [(.expr (.call (.ident "fprintf" .libFunc (.func .i32 [(.ptr .void), (.ptr .void)] true)) [(.call (.ident "log_get_logfd" .func (.func (.ptr (.opaque "_IO_FILE")) [] false)) [] .direct (.ptr (.opaque "_IO_FILE"))), (.strLit 6 (.array .i8 31)), (.call (.ident "log_get_progname" .func (.func (.ptr .i8) [] false)) [] .direct (.ptr .i8))] .direct .i32)), (.return (some (.cast (.ptr .void) (.intConst (0) .i32))))]) (none : Option TStmt)), (.expr (.assign .assign (.ident "m" .local (.ptr (.record "map_range" 24 8))) (.ident "mappings" .local (.ptr (.record "map_range" 24 8))) (.ptr (.record "map_range" 24 8)))), (.forLoop (some (.decl [("i", .i32, (some (.expr (.intConst (0) .i32))))])) (some (.binary .lt (.ident "i" .local .i32) (.binary .mul (.ident "ranges" .local .i32) (.intConst (3) .i32) .i32) .i32)) (some (.comma (.assign .add (.ident "i" .local .i32) (.intConst (3) .i32) .i32) (.postIncr (.ident "m" .local (.ptr (.record "map_range" 24 8))) (.ptr (.record "map_range" 24 8))) (.ptr (.record "map_range" 24 8)))) (.block [(.ifThen (.binary .eq (.stmtExpr [(.decl [("n_", (.ptr .u64), (some (.expr (.unary .address (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8))) "map_range" "upper" 0 none none .u64) (.ptr .u64)))))]), (.decl [("endp_", (.ptr (.ptr .i8)), (some (.expr (.cast (.ptr .void) (.intConst (0) .i32)))))]), (.decl [("min_", .u64, (some (.expr (.intConst (0) .i32))))]), (.decl [("max_", .u64, (some (.expr (.binary .sub (.binary .add (.binary .mul (.intConst (2147483647) .i32) (.intConst (2) .u32) .u32) (.intConst (1) .u32) .u32) (.intConst (1) .i32) .u32))))]), (.decl [("status", .i32, (none : Option TInit))]), (.expr (.assign .assign (.unary .indirection (.ident "n_" .local (.ptr .u64)) .u64) (.call (.ident "strtou_noneg" .func (.func .u64 [(.ptr .i8), (.ptr (.ptr .i8)), .i32, .u64, .u64, (.ptr .i32)] false)) [(.subscript (.ident "argv" .local (.ptr (.ptr .i8))) (.binary .add (.ident "i" .local .i32) (.intConst (0) .i32) .i32) (.ptr .i8)), (.cast (.ptr (.ptr .i8)) (.ident "endp_" .local (.ptr (.ptr .i8)))), (.intConst (0) .i32), (.ident "min_" .local .u64), (.ident "max_" .local .u64), (.unary .address (.ident "status" .local .i32) (.ptr .i32))] .direct .u64) .u64)), (.ifThen (.binary .ne (.ident "status" .local .i32) (.intConst (0) .i32) .i32) (.expr (.assign .assign (.unary .indirection (.call (.ident "__errno_location" .libFunc (.func (.ptr .i32) [] false)) [] .direct (.ptr .i32)) .i32) (.ident "status" .local .i32) .i32)) (none : Option TStmt)), (.expr (.unary .minus (.unary .not (.unary .not (.ident "status" .local .i32) .i32) .i32) .i32))] (some (.unary .minus (.unary .not (.unary .not (.ident "status" .local .i32) .i32) .i32) .i32)) .i32) (.unary .minus (.intConst (1) .i32) .i32) .i32) (.block [(.ifThen (.binary .eq (.unary .indirection (.call (.ident "__errno_location" .libFunc (.func (.ptr .i32) [] false)) [] .direct (.ptr .i32)) .i32) (.intConst (34) .i32) .i32) (.expr (.call (.ident "fprintf" .libFunc (.func .i32 [(.ptr .void), (.ptr .void)] true)) [(.call (.ident "log_get_logfd" .func (.func (.ptr (.opaque "_IO_FILE")) [] false)) [] .direct (.ptr (.opaque "_IO_FILE"))), (.strLit 7 (.array .i8 31)), (.call (.ident "log_get_progname" .func (.func (.ptr .i8) [] false)) [] .direct (.ptr .i8))] .direct .i32)) (none : Option TStmt)), (.expr (.call (.ident "free" .libFunc (.func .void [(.ptr .void)] false)) [(.ident "mappings" .local (.ptr (.record "map_range" 24 8)))] .direct .void)), (.return (some (.cast (.ptr .void) (.intConst (0) .i32))))]) (none : Option TStmt)), (.ifThen (.binary .eq (.stmtExpr [(.decl [("n_", (.ptr .u64), (some (.expr (.unary .address (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8))) "map_range" "lower" 8 none none .u64) (.ptr .u64)))))]), (.decl [("endp_", (.ptr (.ptr .i8)), (some (.expr (.cast (.ptr .void) (.intConst (0) .i32)))))]), (.decl [("min_", .u64, (some (.expr (.intConst (0) .i32))))]), (.decl [("max_", .u64, (some (.expr (.binary .sub (.binary .add (.binary .mul (.intConst (2147483647) .i32) (.intConst (2) .u32) .u32) (.intConst (1) .u32) .u32) (.intConst (1) .i32) .u32))))]), (.decl [("status", .i32, (none : Option TInit))]), (.expr (.assign .assign (.unary .indirection (.ident "n_" .local (.ptr .u64)) .u64) (.call (.ident "strtou_noneg" .func (.func .u64 [(.ptr .i8), (.ptr (.ptr .i8)), .i32, .u64, .u64, (.ptr .i32)] false)) [(.subscript (.ident "argv" .local (.ptr (.ptr .i8))) (.binary .add (.ident "i" .local .i32) (.intConst (1) .i32) .i32) (.ptr .i8)), (.cast (.ptr (.ptr .i8)) (.ident "endp_" .local (.ptr (.ptr .i8)))), (.intConst (0) .i32), (.ident "min_" .local .u64), (.ident "max_" .local .u64), (.unary .address (.ident "status" .local .i32) (.ptr .i32))] .direct .u64) .u64)), (.ifThen (.binary .ne (.ident "status" .local .i32) (.intConst (0) .i32) .i32) (.expr (.assign .assign (.unary .indirection (.call (.ident "__errno_location" .libFunc (.func (.ptr .i32) [] false)) [] .direct (.ptr .i32)) .i32) (.ident "status" .local .i32) .i32)) (none : Option TStmt)), (.expr (.unary .minus (.unary .not (.unary .not (.ident "status" .local .i32) .i32) .i32) .i32))] (some (.unary .minus (.unary .not (.unary .not (.ident "status" .local .i32) .i32) .i32) .i32)) .i32) (.unary .minus (.intConst (1) .i32) .i32) .i32) (.block [(.ifThen (.binary .eq (.unary .indirection (.call (.ident "__errno_location" .libFunc (.func (.ptr .i32) [] false)) [] .direct (.ptr .i32)) .i32) (.intConst (34) .i32) .i32) (.expr (.call (.ident "fprintf" .libFunc (.func .i32 [(.ptr .void), (.ptr .void)] true)) [(.call (.ident "log_get_logfd" .func (.func (.ptr (.opaque "_IO_FILE")) [] false)) [] .direct (.ptr (.opaque "_IO_FILE"))), (.strLit 7 (.array .i8 31)), (.call (.ident "log_get_progname" .func (.func (.ptr .i8) [] false)) [] .direct (.ptr .i8))] .direct .i32)) (none : Option TStmt)), (.expr (.call (.ident "free" .libFunc (.func .void [(.ptr .void)] false)) [(.ident "mappings" .local (.ptr (.record "map_range" 24 8)))] .direct .void)), (.return (some (.cast (.ptr .void) (.intConst (0) .i32))))]) (none : Option TStmt)), (.ifThen (.binary .eq (.stmtExpr [(.decl [("n_", (.ptr .u64), (some (.expr (.unary .address (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8))) "map_range" "count" 16 none none .u64) (.ptr .u64)))))]), (.decl [("endp_", (.ptr (.ptr .i8)), (some (.expr (.cast (.ptr .void) (.intConst (0) .i32)))))]), (.decl [("min_", .u64, (some (.expr (.intConst (1) .i32))))]), (.decl [("max_", .u64, (some (.expr (.binary .sub (.binary .add (.binary .mul (.intConst (2147483647) .i32) (.intConst (2) .u32) .u32) (.intConst (1) .u32) .u32) (.cond (.binary .gt (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8))) "map_range" "lower" 8 none none .u64) (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8))) "map_range" "upper" 0 none none .u64) .i32) (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8))) "map_range" "lower" 8 none none .u64) (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8))) "map_range" "upper" 0 none none .u64) .u64) .u64))))]), (.decl [("status", .i32, (none : Option TInit))]), (.expr (.assign .assign (.unary .indirection (.ident "n_" .local (.ptr .u64)) .u64) (.call (.ident "strtou_noneg" .func (.func .u64 [(.ptr .i8), (.ptr (.ptr .i8)), .i32, .u64, .u64, (.ptr .i32)] false)) [(.subscript (.ident "argv" .local (.ptr (.ptr .i8))) (.binary .add (.ident "i" .local .i32) (.intConst (2) .i32) .i32) (.ptr .i8)), (.cast (.ptr (.ptr .i8)) (.ident "endp_" .local (.ptr (.ptr .i8)))), (.intConst (0) .i32), (.ident "min_" .local .u64), (.ident "max_" .local .u64), (.unary .address (.ident "status" .local .i32) (.ptr .i32))] .direct .u64) .u64)), (.ifThen (.binary .ne (.ident "status" .local .i32) (.intConst (0) .i32) .i32) (.expr (.assign .assign (.unary .indirection (.call (.ident "__errno_location" .libFunc (.func (.ptr .i32) [] false)) [] .direct (.ptr .i32)) .i32) (.ident "status" .local .i32) .i32)) (none : Option TStmt)), (.expr (.unary .minus (.unary .not (.unary .not (.ident "status" .local .i32) .i32) .i32) .i32))] (some (.unary .minus (.unary .not (.unary .not (.ident "status" .local .i32) .i32) .i32) .i32)) .i32) (.unary .minus (.intConst (1) .i32) .i32) .i32) (.block [(.ifThen (.binary .eq (.unary .indirection (.call (.ident "__errno_location" .libFunc (.func (.ptr .i32) [] false)) [] .direct (.ptr .i32)) .i32) (.intConst (34) .i32) .i32) (.expr (.call (.ident "fprintf" .libFunc (.func .i32 [(.ptr .void), (.ptr .void)] true)) [(.call (.ident "log_get_logfd" .func (.func (.ptr (.opaque "_IO_FILE")) [] false)) [] .direct (.ptr (.opaque "_IO_FILE"))), (.strLit 7 (.array .i8 31)), (.call (.ident "log_get_progname" .func (.func (.ptr .i8) [] false)) [] .direct (.ptr .i8))] .direct .i32)) (none : Option TStmt)), (.expr (.call (.ident "free" .libFunc (.func .void [(.ptr .void)] false)) [(.ident "mappings" .local (.ptr (.record "map_range" 24 8)))] .direct .void)), (.return (some (.cast (.ptr .void) (.intConst (0) .i32))))]) (none : Option TStmt))])), (.return (some (.ident "mappings" .local (.ptr (.record "map_range" 24 8)))))])

private def gmrFunc : FuncRef where
  name := "get_map_ranges"
  unit := "idmapping"
  ret := .ptr (.record "map_range" 24 8)
  params := [("ranges", .i32), ("argc", .i32), ("argv", .ptr (.ptr .i8))]
  variadic := false
  body := gmrBody
  static := false
  addr := .ptr (funcBlockBase + 49) 0

private def gmrFrame (b : Block) : Frame where
  func := "get_map_ranges"
  unit := "idmapping"
  block := b
  retSlot := 0
  retTy := .ptr (.record "map_range" 24 8)
  locals := [("ranges", { off := 8, ty := .i32 }),
    ("argc", { off := 12, ty := .i32 }),
    ("argv", { off := 16, ty := .ptr (.ptr .i8) })]
  variadic := []
  scopes := []
  cursor := 24

private theorem gmr_pinned_lookup :
    pinnedCtx.funcOf? "idmapping" "get_map_ranges" = some gmrFunc := by rfl

private def gmrCode : List Instr :=
  match compileBody [gmrBody] with
  | .ok c => c
  | .error _ => []

private theorem gmr_compile : compileBody [gmrBody] = .ok gmrCode := by rfl
private theorem gmr_code_length : gmrCode.length = 63 := by rfl

private theorem gmr_slot_layout :
    slotLayout 8 gmrFunc.params =
      ([("ranges", { off := 8, ty := .i32 }),
        ("argc", { off := 12, ty := .i32 }),
        ("argv", { off := 16, ty := .ptr (.ptr .i8) })], 24) := by rfl

private theorem gmr_frame_size (ctx : ExecCtx) :
    frameSizeWith (fun ty init => ctx.initExtent (some "idmapping") ty init) 24
      gmrFunc.body = 84 := by
  simp [gmrFunc, gmrBody, frameSizeWith, frameMaxWith, layoutFuel, ExecCtx.initExtent,
    stmtWeight, blockWeight, declWeight, initWeight, exprWeight, initListWeight,
    exprListWeight, stmtLayoutWith, blockLayoutWith, declLayoutWith, exprLayoutWith,
    argsLayoutWith, initLayoutWith, initsLayoutWith, alignTo, alignUp, FrameLayout.at,
    CTy.alignOf, CTy.sizeOf]

private theorem gmr_signedValue_32 {x : Int}
    (hlo : -((2 : Int) ^ 31) ≤ x) (hhi : x < (2 : Int) ^ 31) :
    Val.signedValue 32 (Val.normalize 32 x) = x := by
  have hpow32 : (2 : Int) ^ 32 = 4294967296 := by decide
  have hpow31 : (2 : Int) ^ 31 = 2147483648 := by decide
  unfold Val.signedValue Val.normalize
  rw [hpow32, hpow31]
  have hidem : (x % 4294967296) % 4294967296 = x % 4294967296 := by
    apply Int.emod_eq_of_lt
    · exact Int.emod_nonneg x (by decide)
    · exact Int.emod_lt_of_pos x (by decide)
  rw [hidem]
  by_cases hx : 0 ≤ x
  · have hxmod : x % 4294967296 = x := by
      apply Int.emod_eq_of_lt hx
      omega
    rw [hxmod]
    have hhalf : x < 2147483648 := by omega
    simp [hhalf]
  · have hneg : x < 0 := by omega
    have hshift : 0 ≤ x + 4294967296 ∧ x + 4294967296 < 4294967296 := by omega
    have h1 : (x + 4294967296) % 4294967296 = x + 4294967296 :=
      Int.emod_eq_of_lt hshift.1 hshift.2
    have h2 : (x + 4294967296) % 4294967296 = x % 4294967296 := by
      rw [Int.add_emod]
      have h3 : (4294967296 : Int) % 4294967296 = 0 := Int.emod_self
      rw [h3]
      simp
    have hmod : x % 4294967296 = x + 4294967296 := by omega
    rw [hmod]
    have hnot : ¬ (x + 4294967296 < 2147483648) := by omega
    simp [hnot]

private theorem encodeInt_i32_eq (x : Int) :
    Chunk.encodeInt .i32 x =
      [MemVal.byte (UInt8.ofNat ((x / 1) % 256).toNat),
       MemVal.byte (UInt8.ofNat ((x / 256) % 256).toNat),
       MemVal.byte (UInt8.ofNat ((x / 65536) % 256).toNat),
       MemVal.byte (UInt8.ofNat ((x / 16777216) % 256).toNat)] := by
  simp only [Chunk.encodeInt, Chunk.size]
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  simp only [List.map_cons, List.map_nil,
    show (256 : Int) ^ 0 = 1 from rfl,
    show (256 : Int) ^ 1 = 256 from rfl,
    show (256 : Int) ^ 2 = 65536 from rfl,
    show (256 : Int) ^ 3 = 16777216 from rfl]

private theorem decodeBytes_byte4 (a b c d : UInt8) :
    Chunk.decodeBytes [MemVal.byte a, MemVal.byte b, MemVal.byte c, MemVal.byte d] =
      some ((a.toNat : Int) + 256 * ((b.toNat : Int) + 256 * ((c.toNat : Int) + 256 * (d.toNat : Int)))) := by
  simp [Chunk.decodeBytes]

private theorem decodeBytes_encodeInt_i32 {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 32) :
    Chunk.decodeBytes (Chunk.encodeInt .i32 x) = some x := by
  rw [encodeInt_i32_eq, decodeBytes_byte4, Option.some.injEq]
  have hbyte : ∀ n : Nat, (UInt8.ofNat n).toNat = n % 256 := fun n => rfl
  simp only [hbyte]
  have hm : ∀ d : Int, ((x / d) % 256).toNat % 256 = ((x / d) % 256).toNat := by
    intro d
    have hnon : 0 ≤ (x / d) % 256 := Int.emod_nonneg _ (by decide)
    have hnlt : ((x / d) % 256).toNat < 256 := by
      have hcast : ((((x / d) % 256).toNat : Nat) : Int) = (x / d) % 256 :=
        Int.toNat_of_nonneg hnon
      have hlt : (x / d) % 256 < 256 := Int.emod_lt_of_pos _ (by decide)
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

private theorem encoded_i32_normalized {x : Int}
    (hlo : -((2 : Int) ^ 31) ≤ x) (hhi : x < (2 : Int) ^ 31) :
    encoded .i32 (.int (Val.normalize 32 x)) = .int x := by
  have h0 : 0 ≤ Val.normalize 32 x := by
    unfold Val.normalize
    exact Int.emod_nonneg x (by decide)
  have h1 : Val.normalize 32 x < 2 ^ 32 := by
    unfold Val.normalize
    have hp : (2 : Int) ^ 32 = 4294967296 := by decide
    rw [hp]
    exact Int.emod_lt_of_pos x (by decide)
  unfold encoded
  simp only [chunkOf?]
  have hdec := decodeBytes_encodeInt_i32 h0 h1
  have hsigned : Val.signedValue 32 (Val.normalize 32 x) = x := gmr_signedValue_32 hlo hhi
  simp [Chunk.encode, Chunk.decode, Chunk.interpret, Chunk.signed, hdec, hsigned]

private theorem store_i32_load {m : ObjMem} {r : Ref} {x : Int} {m' : ObjMem}
    (hlo : -((2 : Int) ^ 31) ≤ x) (hhi : x < (2 : Int) ^ 31)
    (h : storeScalar m r .i32 (.int (Val.normalize 32 x)) = .ok m') :
    loadScalar m' r .i32 = .ok (.int x) := by
  have henc : Encodable .i32 (.int (Val.normalize 32 x)) := by
    unfold Encodable
    simp only [chunkOf?]
    refine ⟨by simp, ?_⟩
    intro cell hc
    simp only [Chunk.encode, Chunk.encodeInt, List.mem_map, List.mem_range] at hc
    rcases hc with ⟨i, -, rfl⟩
    simp
  have hload := storeScalar_load h henc
  simpa [encoded_i32_normalized hlo hhi] using hload

private theorem chunk_encode_length (c : Chunk) (v : Val) :
    (c.encode v).length = c.size := by
  cases c <;> cases v <;> simp [Chunk.encode, Chunk.encodeInt, Chunk.size]

private theorem loadScalar_store_disjoint {m : ObjMem} {r : Ref} {t : OTy} {v : Val}
    {m' : ObjMem} (h : storeScalar m r t v = .ok m')
    {r' : Ref} {t' : OTy} {c' c : Chunk}
    (hc' : chunkOf? t' = some c') (hc : chunkOf? t = some c)
    (hdisj : r'.block ≠ r.block ∨ r'.off + c'.size ≤ r.off ∨ r.off + c.size ≤ r'.off) :
    loadScalar m' r' t' = loadScalar m r' t' := by
  obtain ⟨c0, hc0, blk, hblk, hbound, halign, hw, hmem⟩ := totality_storeScalar_shape h
  have hc0eq : c0 = c := Option.some.inj (hc0.symm.trans hc)
  subst c0
  unfold loadScalar
  rw [hc']
  dsimp only
  unfold Mem.load
  rw [hmem]
  by_cases hsame : r'.block = r.block
  · have hoff : r'.off + c'.size ≤ r.off ∨ r.off + c.size ≤ r'.off := by
      rcases hdisj with h1 | h2 | h3
      · exact absurd hsame h1
      · exact Or.inl h2
      · exact Or.inr h3
    have hcell : ∀ i, i < c'.size →
        (blk.writeRange r.off (c.encode v)).data (r'.off + i) = blk.data (r'.off + i) := by
      intro i hi
      apply Alloc.writeRange_out
      have hlen : (c.encode v).length = c.size := chunk_encode_length c v
      rw [hlen]
      intro hc
      rcases hoff with hle | hle
      · have hlt : r'.off + i < r'.off + c'.size := Nat.add_lt_add_left hi r'.off
        have hlt2 : r'.off + i < r.off := Nat.lt_of_lt_of_le hlt hle
        exact Nat.not_le_of_lt hlt2 hc.1
      · have hge : r.off + c.size ≤ r'.off + i :=
          Nat.le_trans hle (Nat.le_add_right r'.off i)
        exact Nat.not_le_of_lt hc.2 hge
    have hcellsEq :
        (List.range c'.size).map
            (fun i => (blk.writeRange r.off (c.encode v)).data (r'.off + i)) =
          (List.range c'.size).map (fun i => blk.data (r'.off + i)) := by
      apply List.map_congr_left
      intro i hi
      exact hcell i (by simpa using hi)
    simp only [hsame, if_true, hblk, Alloc.writeRange_size]
    rw [hcellsEq]
  · simp [hsame]

private theorem storeAtObj_eq_storeScalar {obj : ObjMem} {r : Ref} {ty : CTy}
    {t : OTy} {v : Val} {obj' : ObjMem}
    (hscalar : ty.isScalar = true) (hcty : ctyToOTy? ty = some t)
    (h : storeAtObj obj r ty v = .ok obj') : storeScalar obj r t v = .ok obj' := by
  unfold storeAtObj at h
  simpa [hscalar, hcty] using h

private theorem storeAtObj_i32_load {obj : ObjMem} {r : Ref} {x : Int} {obj' : ObjMem}
    (hlo : -((2 : Int) ^ 31) ≤ x) (hhi : x < (2 : Int) ^ 31)
    (h : storeAtObj obj r .i32 (.int (Val.normalize 32 x)) = .ok obj') :
    loadScalar obj' r .i32 = .ok (.int x) := by
  have hs := storeAtObj_eq_storeScalar (ty := .i32) (t := .i32) rfl rfl h
  exact store_i32_load hlo hhi hs

private theorem storeAtObj_ptr_load {obj : ObjMem} {r : Ref} {rty : CTy}
    {u : OTy} {b : Block} {o : Offset} {obj' : ObjMem}
    (hscalar : rty.isScalar = true) (hcty : ctyToOTy? rty = some (.ptr u))
    (hc : chunkOf? (.ptr u) = some .ptr)
    (hcanon : Canonical (.ptr u) (.ptr b o))
    (h : storeAtObj obj r rty (.ptr b o) = .ok obj') :
    loadScalar obj' r (.ptr u) = .ok (.ptr b o) := by
  have hs := storeAtObj_eq_storeScalar hscalar hcty h
  exact storeScalar_load_canonical hs hcanon

private theorem gmr_openFrame
    (ctx : ExecCtx) (st : WState) (rangesArg argcArg : Int) (argvBlk : Block)
    (hloR : -((2 : Int) ^ 31) ≤ rangesArg) (hhiR : rangesArg < (2 : Int) ^ 31)
    (hloC : -((2 : Int) ^ 31) ≤ argcArg) (hhiC : argcArg < (2 : Int) ^ 31) :
    ∃ st',
      openFrame ctx gmrFunc [.int rangesArg, .int argcArg, .ptr argvBlk 0] st =
        .ok (st', gmrFrame st.obj.mem.next) ∧
      TotalityShape st st' ∧
      (∃ blk : Alloc, st'.obj.mem.blocks st.obj.mem.next = some blk ∧
        blk.size = 84 ∧ blk.writable = fun _ => true) ∧
      loadScalar st'.obj { block := st.obj.mem.next, off := 8 } .i32 =
        .ok (.int rangesArg) ∧
      loadScalar st'.obj { block := st.obj.mem.next, off := 12 } .i32 =
        .ok (.int argcArg) ∧
      loadScalar st'.obj { block := st.obj.mem.next, off := 16 } (.ptr (.ptr .i8)) =
        .ok (.ptr argvBlk 0) := by
  let b : Block := st.obj.mem.next
  let st0 : WState := st.setObj { st.obj with mem := (Mem.alloc st.obj.mem 84).1 }
  have hblk0 : st0.obj.mem.blocks b = some (Alloc.fresh 84) := by
    simp [st0, b, WState.setObj, Mem.alloc]
  obtain ⟨obj1, hstore1, blk1, hblk1, hsize1, hwr1, hother1, hnext1⟩ :=
    totality_storeAtObj_scalar_succeeds (obj := st0.obj)
      (r := { block := b, off := 8 }) (ty := .i32)
      (v := .int (Val.normalize 32 rangesArg))
      (t := .i32) (c := .i32) (blk := Alloc.fresh 84)
      rfl rfl rfl hblk0 rfl
      (by change (8 : Nat) + 4 ≤ 84; decide)
      (by change (8 : Nat) % 4 = 0; decide)
  have hsize1' : blk1.size = 84 := by simpa [Alloc.fresh] using hsize1
  have hwr1' : blk1.writable = fun _ => true := by simpa [Alloc.fresh] using hwr1
  let st1 : WState := st0.setObj obj1
  obtain ⟨obj2, hstore2, blk2, hblk2, hsize2, hwr2, hother2, hnext2⟩ :=
    totality_storeAtObj_scalar_succeeds (obj := st1.obj)
      (r := { block := b, off := 12 }) (ty := .i32)
      (v := .int (Val.normalize 32 argcArg))
      (t := .i32) (c := .i32) (blk := blk1)
      rfl rfl rfl hblk1 hwr1'
      (by rw [hsize1']; change (12 : Nat) + 4 ≤ 84; decide)
      (by change (12 : Nat) % 4 = 0; decide)
  have hsize2' : blk2.size = 84 := by rw [hsize2]; exact hsize1'
  have hwr2' : blk2.writable = fun _ => true := by rw [hwr2]; exact hwr1'
  let st2 : WState := st1.setObj obj2
  obtain ⟨obj3, hstore3, blk3, hblk3, hsize3, hwr3, hother3, hnext3⟩ :=
    totality_storeAtObj_scalar_succeeds (obj := st2.obj)
      (r := { block := b, off := 16 }) (ty := .ptr (.ptr .i8))
      (v := .ptr argvBlk 0)
      (t := .ptr (.ptr .i8)) (c := .ptr) (blk := blk2)
      rfl rfl rfl hblk2 hwr2'
      (by rw [hsize2']; change (16 : Nat) + 8 ≤ 84; decide)
      (by change (16 : Nat) % 8 = 0; decide)
  have hsize3' : blk3.size = 84 := by rw [hsize3]; exact hsize2'
  have hwr3' : blk3.writable = fun _ => true := by rw [hwr3]; exact hwr2'
  let st3 : WState := st2.setObj obj3
  have hbind3 : Sealean.C.Source.Admission.bindParams b
      [("argv", { off := 16, ty := .ptr (.ptr .i8) })]
      [.ptr argvBlk 0] st2 = .ok st3 :=
    totality_bindParams_step b st2 "argv" { off := 16, ty := .ptr (.ptr .i8) } []
      (.ptr argvBlk 0) [] (.ptr argvBlk 0) obj3 st3 rfl hstore3 rfl
  have hbind2 : Sealean.C.Source.Admission.bindParams b
      [("argc", { off := 12, ty := .i32 }),
       ("argv", { off := 16, ty := .ptr (.ptr .i8) })]
      [.int argcArg, .ptr argvBlk 0] st1 = .ok st3 :=
    totality_bindParams_step b st1 "argc" { off := 12, ty := .i32 }
      [("argv", { off := 16, ty := .ptr (.ptr .i8) })]
      (.int argcArg) [.ptr argvBlk 0] (.int (Val.normalize 32 argcArg)) obj2 st3 rfl
      hstore2 hbind3
  have hbind1 : Sealean.C.Source.Admission.bindParams b
      [("ranges", { off := 8, ty := .i32 }),
       ("argc", { off := 12, ty := .i32 }),
       ("argv", { off := 16, ty := .ptr (.ptr .i8) })]
      [.int rangesArg, .int argcArg, .ptr argvBlk 0] st0 = .ok st3 :=
    totality_bindParams_step b st0 "ranges" { off := 8, ty := .i32 }
      [("argc", { off := 12, ty := .i32 }),
       ("argv", { off := 16, ty := .ptr (.ptr .i8) })]
      (.int rangesArg) [.int argcArg, .ptr argvBlk 0]
      (.int (Val.normalize 32 rangesArg)) obj1 st3 rfl
      hstore1 hbind2
  have hopen : openFrame ctx gmrFunc [.int rangesArg, .int argcArg, .ptr argvBlk 0] st =
      .ok (st3, gmrFrame b) := by
    unfold openFrame
    rw [show retReserve gmrFunc.ret = 8 by rfl]
    rw [gmr_slot_layout]
    dsimp only
    rw [show gmrFunc.unit = "idmapping" from rfl]
    rw [gmr_frame_size ctx]
    have hbind1' : Sealean.C.Source.Admission.bindParams (st.obj.mem.alloc 84).snd
        [("ranges", { off := 8, ty := .i32 }),
         ("argc", { off := 12, ty := .i32 }),
         ("argv", { off := 16, ty := .ptr (.ptr .i8) })]
        [.int rangesArg, .int argcArg, .ptr argvBlk 0]
        (st.setObj { st.obj with mem := (st.obj.mem.alloc 84).fst }) = .ok st3 := by
      simpa [b, st0, Mem.alloc, WState.setObj] using hbind1
    rw [hbind1']
    simp only [gmrFunc, gmrFrame]
    have hblock : (st.obj.mem.alloc 84).snd = st.obj.mem.next := rfl
    have hvariadic : List.drop
        [("ranges", CTy.i32), ("argc", CTy.i32), ("argv", CTy.ptr (CTy.ptr CTy.i8))].length
        [Val.int rangesArg, Val.int argcArg, Val.ptr argvBlk 0] = [] := by
      rw [show [("ranges", CTy.i32), ("argc", CTy.i32), ("argv", CTy.ptr (CTy.ptr CTy.i8))].length = 3 from rfl]
      rfl
    rw [hblock, hvariadic]
  have hshape : TotalityShape st st3 := by
    have hnextAll : st3.obj.mem.next = st.obj.mem.next + 1 := by
      simp only [st3, st2, st1, st0, WState.setObj, b, hnext3, hnext2, hnext1]
      simp [Mem.alloc]
    have hotherAll : ∀ x, x ≠ b → st3.obj.mem.blocks x = st0.obj.mem.blocks x := by
      intro x hx
      calc st3.obj.mem.blocks x = st2.obj.mem.blocks x := hother3 x hx
        _ = st1.obj.mem.blocks x := hother2 x hx
        _ = st0.obj.mem.blocks x := hother1 x hx
    refine ⟨?_, ?_, ?_, ?_, ?_, hnextAll, ?_, ?_⟩
    · simp only [st3, st2, st1, st0, WState.setObj]
    · simp only [st3, st2, st1, st0, WState.setObj]
    · simp only [st3, st2, st1, st0, WState.setObj]
    · simp only [st3, st2, st1, st0, WState.setObj]
    · simp only [st3, st2, st1, st0, WState.setObj]
    · intro x hx
      have hxb : x ≠ b := by
        intro hEq
        rw [hEq] at hx
        exact Nat.lt_irrefl _ hx
      rw [hotherAll x hxb]
      simp [st0, WState.setObj, b, Mem.alloc, hxb]
    · intro x hx
      have hxb : x ≠ b := by
        intro hEq
        have hle : st.obj.mem.next + 1 ≤ st.obj.mem.next := by
          rw [hEq] at hx
          simpa [hnextAll, b] using hx
        exact (Nat.not_succ_le_self _) hle
      rw [hotherAll x hxb]
      simp [st0, WState.setObj, b, Mem.alloc, hxb]
  have hblkAt : st3.obj.mem.blocks b = some blk3 := by
    simpa [st3, st2, st1, WState.setObj, b] using hblk3
  have hblkFinal : ∃ blk : Alloc, st3.obj.mem.blocks b = some blk ∧
      blk.size = 84 ∧ blk.writable = fun _ => true :=
    ⟨blk3, hblkAt, hsize3', hwr3'⟩
  -- loads
  have hconvR : CTy.convert .i32 (.int rangesArg) = .ok (.int (Val.normalize 32 rangesArg)) := rfl
  have hstore1_sc : storeAtObj st0.obj { block := b, off := 8 } .i32
      (.int (Val.normalize 32 rangesArg)) = .ok obj1 := hstore1
  have hloadR1 : loadScalar obj1 { block := b, off := 8 } .i32 = .ok (.int rangesArg) :=
    storeAtObj_i32_load hloR hhiR hstore1
  have hloadA2 : loadScalar obj2 { block := b, off := 12 } .i32 = .ok (.int argcArg) :=
    storeAtObj_i32_load hloC hhiC hstore2
  have hdisj12 : ({ block := b, off := 12 } : Ref).block ≠ b ∨
      (12 : Nat) + 4 ≤ (8 : Nat) ∨ (8 : Nat) + 4 ≤ (12 : Nat) := Or.inr (Or.inr (by decide))
  have hstore2_sc : storeScalar obj1 { block := b, off := 12 } .i32
      (.int (Val.normalize 32 argcArg)) = .ok obj2 :=
    storeAtObj_eq_storeScalar (ty := .i32) (t := .i32) rfl rfl hstore2
  have hstore3_sc : storeScalar obj2 { block := b, off := 16 } (.ptr (.ptr .i8)) (.ptr argvBlk 0) =
      .ok obj3 :=
    storeAtObj_eq_storeScalar (ty := .ptr (.ptr .i8)) (t := .ptr (.ptr .i8)) rfl rfl hstore3
  have hloadR2 : loadScalar obj2 { block := b, off := 8 } .i32 =
      loadScalar obj1 { block := b, off := 8 } .i32 :=
    loadScalar_store_disjoint hstore2_sc
      (r' := { block := b, off := 8 }) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
  have hloadR3 : loadScalar obj3 { block := b, off := 8 } .i32 =
      loadScalar obj2 { block := b, off := 8 } .i32 :=
    loadScalar_store_disjoint hstore3_sc
      (r' := { block := b, off := 8 }) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
  have hloadA3 : loadScalar obj3 { block := b, off := 12 } .i32 =
      loadScalar obj2 { block := b, off := 12 } .i32 :=
    loadScalar_store_disjoint hstore3_sc
      (r' := { block := b, off := 12 }) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
  have hloadP3 : loadScalar obj3 { block := b, off := 16 } (.ptr (.ptr .i8)) = .ok (.ptr argvBlk 0) :=
    storeAtObj_ptr_load (rty := .ptr (.ptr .i8)) (u := .ptr .i8) (b := argvBlk) (o := 0)
      rfl rfl rfl (totality_canonical_ptr (.ptr .i8) argvBlk 0) hstore3
  refine ⟨st3, hopen, hshape, hblkFinal, ?_, ?_, ?_⟩
  · have h1 : loadScalar st3.obj { block := b, off := 8 } .i32 =
        loadScalar obj3 { block := b, off := 8 } .i32 := by rfl
    rw [h1, hloadR3, hloadR2, hloadR1]
  · have h1 : loadScalar st3.obj { block := b, off := 12 } .i32 =
        loadScalar obj3 { block := b, off := 12 } .i32 := by rfl
    rw [h1, hloadA3, hloadA2]
  · have h1 : loadScalar st3.obj { block := b, off := 16 } (.ptr (.ptr .i8)) =
        loadScalar obj3 { block := b, off := 16 } (.ptr (.ptr .i8)) := by rfl
    rw [h1, hloadP3]


/-! ## C9 — get_map_ranges evaluation infrastructure -/

private theorem ev_bind_normal {α β : Type} {f : EvalM α} {g : α → EvalM β}
    {st st' : WState} {a : α} (h : f st = .ok (st', .normal, some a)) :
    (f >>= g) st = g a st' := by
  change EvalM.bind f g st = g a st'
  unfold EvalM.bind
  rw [h]

private theorem ev_bind_ret {α β : Type} {f : EvalM α} {g : α → EvalM β}
    {st st' : WState} {v : Val} (h : f st = .ok (st', .ret (some v), none)) :
    (f >>= g) st = .ok (st', .ret (some v), none) := by
  change EvalM.bind f g st = _
  unfold EvalM.bind
  rw [h]

private theorem ev_bind_ret_none {α β : Type} {f : EvalM α} {g : α → EvalM β}
    {st st' : WState} {v : Option Val} (h : f st = .ok (st', .ret v, none)) :
    (f >>= g) st = .ok (st', .ret v, none) := by
  change EvalM.bind f g st = _
  unfold EvalM.bind
  rw [h]

private theorem ev_bind_fail {α β : Type} {f : EvalM α} {g : α → EvalM β}
    {st : WState} {e : Fault} (h : f st = .error e) :
    (f >>= g) st = .error e := by
  change EvalM.bind f g st = _
  unfold EvalM.bind
  rw [h]

private theorem ev_pure_val {α : Type} {a : α} {st : WState} :
    (EvalM.pure a : EvalM α) st = .ok (st, .normal, some a) := rfl

private theorem evalExpr_cast_rfl (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (to : CTy) (e : TExpr) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.cast to e) =
      (do
        let v ← Sealean.C.Source.Admission.evalExpr ctx h fuel e
        convertM to v : EvalM Val) := rfl

private theorem evalExpr_unary_address_rfl (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (e : TExpr) (ty : CTy) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.unary .address e ty) =
      (match e with
       | .ident name .func _ => do
           let st ← EvalM.get
           match st.currentUnit with
           | none => EvalM.fail .undefinedValue
           | some u =>
               match ctx.funcOf? u name with
               | some f => EvalM.pure f.addr
               | none => EvalM.fail .invalidPointer
       | .ident _ .libFunc _ => EvalM.pure (.ptr libFuncBlockBase 0)
       | _ => do
           let lv ← Sealean.C.Source.Admission.evalLValue ctx h fuel e
           match lv.bit with
           | some _ => EvalM.fail .badChunk
           | none => EvalM.pure (.ptr lv.ref.block lv.ref.off) : EvalM Val) := rfl

private theorem evalExpr_unary_minus_rfl (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (e : TExpr) (ty : CTy) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.unary .minus e ty) =
      (do
        let v ← Sealean.C.Source.Admission.evalExpr ctx h fuel e
        let v' ← convertM ty v
        match Val.unary ty.toTy .neg v' with
        | .error f => EvalM.fail f
        | .ok r => EvalM.pure r : EvalM Val) := rfl

private theorem evalExpr_sizeofType_rfl (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (operand : CTy) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.sizeofType operand) =
      EvalM.pure (.int (operand.sizeOf : Int)) := rfl

private theorem evalExpr_subscript_rfl (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (base idx : TExpr) (ty : CTy) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.subscript base idx ty) =
      (do
        let lv ← Sealean.C.Source.Admission.evalLValue ctx h fuel (.subscript base idx ty)
        readLValue lv : EvalM Val) := rfl

private theorem evalLValue_subscript_rfl (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (base idx : TExpr) (ty : CTy) :
    Sealean.C.Source.Admission.evalLValue ctx h (fuel + 1) (.subscript base idx ty) =
      (do
        let p ← Sealean.C.Source.Admission.evalExpr ctx h fuel base
        let k ← Sealean.C.Source.Admission.evalExpr ctx h fuel idx
        match p, k with
        | .ptr b o, .int i => do
            let st ← EvalM.get
            match Mem.ptrAdd st.obj.mem (.ptr b o) (i * (ty.sizeOf : Int)) with
            | .error f => EvalM.fail f
            | .ok (.ptr b' o') =>
                EvalM.pure { ref := { block := b', off := o' }, ty := ty, bit := none }
            | .ok _ => EvalM.fail .undefinedValue
        | _, _ => EvalM.fail .undefinedValue :
          EvalM Sealean.C.Source.Admission.LValue) := rfl

private theorem initInto_expr_rfl (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (r : Ref) (ty : CTy) (e : TExpr) :
    Sealean.C.Source.Admission.initInto ctx h (fuel + 1) r ty (.expr e) =
      (match ty, e with
       | .array .i8 _, .strLit idx _ => do
           let st ← EvalM.get
           let bytes := (ctx.stringBytes? st.currentUnit idx).getD []
           let extent := ctx.initExtent st.currentUnit ty (some (.expr e))
           let cells := bytes.map (fun b => MemVal.byte (UInt8.ofNat b)) ++ [MemVal.byte 0]
           match zeroRefObj st.obj r extent with
           | .error f => EvalM.fail f
           | .ok obj =>
               match storeBytes obj r (cells.take extent) with
               | .error f => EvalM.fail f
               | .ok obj' => EvalM.set (st.setObj obj')
       | _, _ => do
           let v ← Sealean.C.Source.Admission.evalExpr ctx h fuel e
           let v' ← convertM ty v
           writeLValue { ref := r, ty := ty, bit := none } v' : EvalM _root_.Unit) := rfl

private theorem readLValue_scalar (st : WState) (lv : Sealean.C.Source.Admission.LValue)
    (t : OTy) (v : Val)
    (hbit : lv.bit = none) (hscalar : lv.ty.isScalar = true)
    (hcty : ctyToOTy? lv.ty = some t)
    (hload : loadScalar st.obj lv.ref t = .ok v) :
    readLValue lv st = .ok (st, .normal, some v) := by
  unfold readLValue
  simp only [hbit, hscalar, hcty, hload, totality_evalM_get_bind]
  rfl

private theorem readRef_eq_readLValue (r : Ref) (ty : CTy) :
    readRef r ty = readLValue { ref := r, ty := ty, bit := none } := rfl

private theorem gmr_load_i32_byte_cells {m : Mem} {b : Block} {o : Offset}
    (hblk : m.blocks b = some blk)
    (hsize : o + 4 ≤ blk.size) (halign : o % 4 = 0)
    (hcells : ∀ i : Nat, i < 4 → ∃ u : UInt8, blk.data (o + i) = .byte u) :
    ∃ x : Int, m.load .i32 b o = .ok (.int x) := by
  unfold Mem.load
  rw [hblk]
  have hnot : ¬ o + Chunk.size .i32 > blk.size := by
    show ¬ o + 4 > blk.size
    exact Nat.not_lt.mpr hsize
  simp only [hnot, ite_false]
  have hal : o % Chunk.align .i32 = 0 := by
    show o % 4 = 0; exact halign
  simp only [hal, ite_false]
  have hrange : List.range (Chunk.size .i32) = [0, 1, 2, 3] := rfl
  have hcells' : (List.range (Chunk.size .i32)).map (fun i => blk.data (o + i)) =
      [blk.data o, blk.data (o + 1), blk.data (o + 2), blk.data (o + 3)] := by
    rw [hrange]
    simp only [List.map_cons, List.map_nil, Nat.add_zero]
  rw [hcells']
  obtain ⟨u0, h0⟩ := hcells 0 (by decide)
  obtain ⟨u1, h1⟩ := hcells 1 (by decide)
  obtain ⟨u2, h2⟩ := hcells 2 (by decide)
  obtain ⟨u3, h3⟩ := hcells 3 (by decide)
  have h0' : blk.data o = .byte u0 := by simpa using h0
  have h1' : blk.data (o + 1) = .byte u1 := h1
  have h2' : blk.data (o + 2) = .byte u2 := h2
  have h3' : blk.data (o + 3) = .byte u3 := h3
  rw [h0', h1', h2', h3']
  have hne : ∀ (a b c d : UInt8),
      ((List.any [MemVal.byte a, MemVal.byte b, MemVal.byte c, MemVal.byte d]
          (fun cell => cell == MemVal.undef)) = false) := by
    intro a b c d; rfl
  simp only [List.any, hne, Bool.false_eq_true, ite_false]
  let x : Int := (u0.toNat : Int) + 256 * ((u1.toNat : Int) + 256 * ((u2.toNat : Int) + 256 * (u3.toNat : Int)))
  refine ⟨Chunk.interpret .i32 x, ?_⟩
  have hdec : Chunk.decodeBytes [MemVal.byte u0, MemVal.byte u1, MemVal.byte u2, MemVal.byte u3] = some x := by
    rfl
  simp [Chunk.decode, hdec]

private theorem gmr_errno_load {m : Mem} (hm : PinnedMemProfile m) :
    ∃ x : Int, m.load .i32 Sealean.Extern.errnoBlock 0 = .ok (.int x) := by
  rcases hm with ⟨_, _, _, _, _, _, blk, hblk, hsize, _, hcells⟩
  exact gmr_load_i32_byte_cells hblk (by omega) (by decide)
    (fun i hi => by
      obtain ⟨u, hu⟩ := hcells i hi
      refine ⟨u, ?_⟩
      unfold Mem.cell? at hu
      rw [hblk] at hu
      have hlt : i < blk.size := by omega
      simp only [hlt, ite_true] at hu
      injection hu with h
      simpa using h)

private theorem probe_signedValue_32 {x : Int}
    (hlo : -((2 : Int) ^ 31) ≤ x) (hhi : x < (2 : Int) ^ 31) :
    Val.signedValue 32 (Val.normalize 32 x) = x := by
  have hpow32 : (2 : Int) ^ 32 = 4294967296 := by decide
  have hpow31 : (2 : Int) ^ 31 = 2147483648 := by decide
  unfold Val.signedValue Val.normalize
  rw [hpow32, hpow31]
  have hidem : (x % 4294967296) % 4294967296 = x % 4294967296 := by
    apply Int.emod_eq_of_lt
    · exact Int.emod_nonneg x (by decide)
    · exact Int.emod_lt_of_pos x (by decide)
  rw [hidem]
  by_cases hx : 0 ≤ x
  · have hxmod : x % 4294967296 = x := Int.emod_eq_of_lt hx (by omega)
    rw [hxmod]
    have hhalf : x < 2147483648 := by omega
    simp [hhalf]
  · have hneg : x < 0 := by omega
    have hshift : 0 ≤ x + 4294967296 ∧ x + 4294967296 < 4294967296 := by omega
    have h1 : (x + 4294967296) % 4294967296 = x + 4294967296 :=
      Int.emod_eq_of_lt hshift.1 hshift.2
    have h2 : (x + 4294967296) % 4294967296 = x % 4294967296 := by
      rw [Int.add_emod]
      have h3 : (4294967296 : Int) % 4294967296 = 0 := Int.emod_self
      rw [h3]; simp
    have hmod : x % 4294967296 = x + 4294967296 := by omega
    rw [hmod]
    have hnot : ¬ (x + 4294967296 < 2147483648) := by omega
    simp [hnot]

private theorem probe_signedValue_self {x : Int}
    (hlo : -((2 : Int) ^ 31) ≤ x) (hhi : x < (2 : Int) ^ 31) :
    Val.signedValue 32 x = x := by
  have h := probe_signedValue_32 hlo hhi
  -- signedValue unrolls normalize, so it suffices to relate the two unfoldings
  unfold Val.signedValue Val.normalize at h ⊢
  have hpow32 : (2 : Int) ^ 32 = 4294967296 := by decide
  have hpow31 : (2 : Int) ^ 31 = 2147483648 := by decide
  rw [hpow32, hpow31] at h ⊢
  have hidem : (x % 4294967296) % 4294967296 = x % 4294967296 := by
    apply Int.emod_eq_of_lt
    · exact Int.emod_nonneg x (by decide)
    · exact Int.emod_lt_of_pos x (by decide)
  simpa [hidem] using h


private theorem probe_ty_interpret_i32 (x : Int) :
    Ty.interpret Ty.i32 x = Val.signedValue 32 x := by
  simp [Ty.interpret, Ty.isSigned, Ty.bitWidth]

private theorem probe_val_normalize_i32_of_nonneg {x : Int}
    (h0 : 0 ≤ x) (h1 : x < (2 : Int) ^ 32) : Val.normalize 32 x = x := by
  unfold Val.normalize
  have hp : (2 : Int) ^ 32 = 4294967296 := by decide
  rw [hp]
  exact Int.emod_eq_of_lt h0 (by omega)

private theorem gmr_convertFrom_i32_i32 {a : Int}
    (hlo : -((2 : Int) ^ 31) ≤ a) (hhi : a < (2 : Int) ^ 31) :
    CTy.convertFrom .i32 .i32 (.int a) = .ok (.int (Val.normalize 32 a)) := by
  unfold CTy.convertFrom CTy.interpret CTy.intWidth?
  simp only [Option.some.injEq]
  simp [CTy.isUnsigned, probe_signedValue_self hlo hhi]

private theorem gmr_convertM_i32 {a : Int} :
    convertM .i32 (.int a) = EvalM.pure (.int (Val.normalize 32 a)) := by
  unfold convertM CTy.convert CTy.intWidth?
  rfl

private theorem gmr_truthy_int (a : Int) :
    truthyM (.int a) = EvalM.pure (decide (a ≠ 0)) := by
  unfold truthyM Val.truthy
  rfl

private theorem gmr_applyBin_lt_i32 (obj : ObjMem) (a b : Int)
    (hloa : -((2 : Int) ^ 31) ≤ a) (hhia : a < (2 : Int) ^ 31)
    (hlob : -((2 : Int) ^ 31) ≤ b) (hhib : b < (2 : Int) ^ 31) :
    applyBin obj .lt .i32 .i32 .i32 (.int a) (.int b) =
      .ok (.int (if a < b then 1 else 0)) := by
  have hcfA := gmr_convertFrom_i32_i32 hloa hhia
  have hcfB := gmr_convertFrom_i32_i32 hlob hhib
  have hsA : Val.signedValue 32 (Val.normalize 32 a) = a := probe_signedValue_32 hloa hhia
  have hsB : Val.signedValue 32 (Val.normalize 32 b) = b := probe_signedValue_32 hlob hhib
  have hca : CTy.commonArith .i32 .i32 = .i32 := by
    simp [CTy.commonArith, CTy.promote, CTy.rank, CTy.isInteger, CTy.isUnsigned, CTy.intLike]
  simp only [applyBin, CTy.isPointer, Bool.false_eq_true, false_or, or_self, ite_false,
    cmpOpOf, CTy.decay, hca, hcfA, hcfB]
  simp only [Val.compare, CTy.toTy, probe_ty_interpret_i32, hsA, hsB]
  have hif : (if decide (a < b) = true then (1 : Int) else 0) =
      (if a < b then (1 : Int) else 0) := by
    by_cases hab : a < b <;> simp [hab]
  simp only [hif]

private theorem gmr_eval_local_i32 (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (name : String)
    (st : WState) (f : Frame) (lv : LocalVal) (x : Int)
    (hframe : st.frames.head? = some f) (hloc : f.local? name = some lv)
    (hload : loadScalar st.obj { block := f.block, off := lv.off } .i32 = .ok (.int x)) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.ident name .local .i32) st =
      .ok (st, .normal, some (.int x)) := by
  rw [totality_evalExpr_ident_local]
  simp only [totality_evalM_get_bind, hframe, hloc]
  unfold readRef readLValue
  simp only [totality_evalM_get_bind]
  simp [CTy.isScalar, CTy.isInteger, CTy.isPointer, ctyToOTy?, hload]
  rfl

private theorem gmr_eval_intConst_i32 (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (v : Int) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.intConst v .i32) =
      EvalM.pure (.int (Val.normalize 32 v)) := by
  rw [totality_evalExpr_intConst]
  exact gmr_convertM_i32

private theorem encode_i32_getD_byte (x : Int) (i : Nat) (hi : i < 4) :
    ∃ u : UInt8, (Chunk.encode .i32 (.int x)).getD i .undef = .byte u := by
  have hdisj : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hdisj with rfl | rfl | rfl | rfl
  · exact ⟨UInt8.ofNat ((x / 1) % 256).toNat, by
      simp [Chunk.encode, Chunk.encodeInt, Chunk.size]⟩
  · exact ⟨UInt8.ofNat ((x / 256) % 256).toNat, by
      have h1 : (256 : Int) ^ 1 = 256 := by decide
      simp [Chunk.encode, Chunk.encodeInt, Chunk.size, h1]⟩
  · exact ⟨UInt8.ofNat ((x / 65536) % 256).toNat, by
      have h2 : (256 : Int) ^ 2 = 65536 := by decide
      simp [Chunk.encode, Chunk.encodeInt, Chunk.size, h2]⟩
  · exact ⟨UInt8.ofNat ((x / 16777216) % 256).toNat, by
      have h3 : (256 : Int) ^ 3 = 16777216 := by decide
      simp [Chunk.encode, Chunk.encodeInt, Chunk.size, h3]⟩

private theorem gmr_writeErrno_ok {obj : ObjMem} (hm : PinnedMemProfile obj.mem)
    (e : Option Sealean.Extern.Errno) :
    ∃ obj', writeErrno obj e = .ok obj' ∧
      PinnedMemProfile obj'.mem ∧
      obj'.mem.next = obj.mem.next ∧
      (∀ b, b ≠ Sealean.Extern.errnoBlock →
        obj'.mem.blocks b = obj.mem.blocks b) ∧
      (∃ blk blk', obj.mem.blocks Sealean.Extern.errnoBlock = some blk ∧
        obj'.mem.blocks Sealean.Extern.errnoBlock = some blk' ∧
        blk'.size = blk.size ∧ blk'.writable = blk.writable) := by
  rcases hm with ⟨h0, hpos, hneq, hlt, henone, hhigh, blk, hblk, hsize, hwr, hcells⟩
  have hchunk : chunkOf? .i32 = some .i32 := rfl
  have hbound : (0 : Offset) + Chunk.size .i32 ≤ blk.size := by
    simp [Chunk.size]; exact hsize
  have halign : (0 : Offset) % Chunk.align .i32 = 0 := by decide
  have hcanWrite : blk.canWrite 0 (Chunk.size .i32) = true := by
    simpa [Chunk.size] using hwr
  obtain ⟨obj', hstore, hblocksOther, hnext⟩ :=
    totality_storeScalar_ok_of (m := obj) (r := { block := Sealean.Extern.errnoBlock, off := 0 })
      (t := .i32) (v := .int (errnoCodeOf e)) hchunk hblk hbound halign hcanWrite
  have hwrite : writeErrno obj e = .ok obj' := by
    unfold writeErrno
    simpa [storeScalar, errnoCellBlock] using hstore
  obtain ⟨c0, hc0, blk0, hblk0, hbnd0, hal0, hw0, hmem0⟩ := totality_storeScalar_shape hstore
  have hc0eq : c0 = .i32 := Option.some.inj (hc0.symm.trans hchunk)
  have hblk0eq : blk0 = blk := Option.some.inj (hblk0.symm.trans hblk)
  subst hc0eq; subst hblk0eq
  have hblocksOther' : ∀ b, b ≠ Sealean.Extern.errnoBlock →
      obj'.mem.blocks b = obj.mem.blocks b := by
    intro b hb
    simpa using hblocksOther b hb
  let blk' : Alloc := Alloc.writeRange blk0 0 (Chunk.encode .i32 (.int (errnoCodeOf e)))
  have hmem0' : obj'.mem = { obj.mem with
      blocks := fun x => if x = Sealean.Extern.errnoBlock then some blk'
        else obj.mem.blocks x } := by
    have hbase : obj'.mem = { obj.mem with
        blocks := fun x => if x = Sealean.Extern.errnoBlock then
          some (Alloc.writeRange blk0 0 (Chunk.encode .i32 (.int (errnoCodeOf e))))
          else obj.mem.blocks x } := by
      simpa using hmem0
    simpa [blk'] using hbase
  have hblk' : obj'.mem.blocks Sealean.Extern.errnoBlock = some blk' := by
    rw [hmem0']; simp
  have herrBlock_lt_exit : Sealean.Extern.errnoBlock < exitBoundaryBlock := by decide
  have herr_lt_next : Sealean.Extern.errnoBlock < obj.mem.next :=
    Nat.lt_trans herrBlock_lt_exit hlt
  have hnewmem : PinnedMemProfile obj'.mem := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, blk', hblk', ?_, ?_, ?_⟩
    · rw [hblocksOther' 0 (by decide)]
      exact h0
    · rw [hnext]; exact hpos
    · rw [hnext]; exact hneq
    · rw [hnext]; exact hlt
    · rw [hblocksOther' exitBoundaryBlock (by decide)]
      exact henone
    · intro b hb
      rw [hnext] at hb
      have hbne : b ≠ Sealean.Extern.errnoBlock := by
        intro hEq
        rw [hEq] at hb
        exact Nat.not_le_of_gt herr_lt_next hb
      rw [hblocksOther' b hbne]
      exact hhigh b hb
    · change 4 ≤ (Alloc.writeRange blk0 0 (Chunk.encode .i32 (.int (errnoCodeOf e)))).size
      rw [Alloc.writeRange_size]; exact hsize
    · change blk'.canWrite 0 4 = true
      have hcan : blk'.canWrite 0 4 = blk0.canWrite 0 4 := rfl
      rw [hcan]
      exact hwr
    · intro i hi
      have hilt : i < blk'.size := by
        exact Nat.lt_of_lt_of_le hi hsize
      have hcell : obj'.mem.cell? Sealean.Extern.errnoBlock i = some (blk'.data i) := by
        unfold Mem.cell?
        rw [hblk']
        simp [hilt]
      have hlen : (Chunk.encode .i32 (.int (errnoCodeOf e))).length = 4 := by
        simp [Chunk.encode, Chunk.encodeInt, Chunk.size]
      have hdat : blk'.data i =
          (Chunk.encode .i32 (.int (errnoCodeOf e))).getD i .undef := by
        have hi' : i < (Chunk.encode .i32 (.int (errnoCodeOf e))).length := by
          rw [hlen]; exact hi
        have hw := Alloc.writeRange_at blk0 0 (Chunk.encode .i32 (.int (errnoCodeOf e))) hi'
        simpa [blk'] using hw
      obtain ⟨u, hu⟩ := encode_i32_getD_byte (errnoCodeOf e) i hi
      refine ⟨u, ?_⟩
      rw [hcell, hdat, hu]
  refine ⟨obj', hwrite, hnewmem, hnext, hblocksOther', ?_⟩
  exact ⟨blk0, blk', hblk, hblk', by change (Alloc.writeRange blk0 0 _).size = blk0.size; exact Alloc.writeRange_size _ _ _, rfl⟩



private theorem gmr_eval_strLit_rfl (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (idx : Nat) (ty : CTy) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.strLit idx ty) =
      (do
        let st ← EvalM.get
        match ctx.stringBytes? st.currentUnit idx with
        | none => EvalM.fail .undefinedValue
        | some bytes =>
            match st.stringBlock? bytes with
            | some b => EvalM.pure (.ptr b 0)
            | none => EvalM.fail .undefinedValue : EvalM Val) := rfl

private theorem gmr_eval_local_scalar (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (name : String) (ty : CTy) (st : WState) (f : Frame) (lv : LocalVal) (v : Val) (t : OTy)
    (hframe : st.frames.head? = some f) (hloc : f.local? name = some lv)
    (hscalar : ty.isScalar = true) (hcty : ctyToOTy? ty = some t)
    (hload : loadScalar st.obj { block := f.block, off := lv.off } t = .ok v) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.ident name .local ty) st =
      .ok (st, .normal, some v) := by
  rw [totality_evalExpr_ident_local]
  simp only [totality_evalM_get_bind, hframe, hloc]
  unfold readRef readLValue
  simp only [totality_evalM_get_bind]
  simp [hscalar, hcty, hload]
  rfl

private theorem gmr_evalLValue_local_rfl (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (name : String) (ty : CTy) :
    Sealean.C.Source.Admission.evalLValue ctx h (fuel + 1) (.ident name .local ty) =
      (do
        let st ← EvalM.get
        match st.frames.head? with
        | none => EvalM.fail .unboundVariable
        | some f =>
            match f.local? name with
            | none => EvalM.fail .unboundVariable
            | some lv =>
                EvalM.pure { ref := { block := f.block, off := lv.off }, ty := ty,
                             bit := none } : EvalM Sealean.C.Source.Admission.LValue) := rfl

private theorem gmr_evalLValue_local (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (name : String) (ty : CTy) (st : WState) (f : Frame) (lv : LocalVal)
    (hframe : st.frames.head? = some f) (hloc : f.local? name = some lv) :
    Sealean.C.Source.Admission.evalLValue ctx h (fuel + 1) (.ident name .local ty) st =
      .ok (st, .normal, some { ref := { block := f.block, off := lv.off }, ty := ty, bit := none }) := by
  rw [gmr_evalLValue_local_rfl]
  simp only [totality_evalM_get_bind, hframe, hloc]
  rfl

private theorem gmr_eval_strLit (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (idx : Nat) (ty : CTy) (st : WState) (bytes : List Nat) (b : Block)
    (hbytes : ctx.stringBytes? st.currentUnit idx = some bytes)
    (hblock : st.stringBlock? bytes = some b) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.strLit idx ty) st =
      .ok (st, .normal, some (.ptr b 0)) := by
  rw [gmr_eval_strLit_rfl]
  simp only [totality_evalM_get_bind, hbytes, hblock]
  rfl

private theorem gmr_eval_sizeofType (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (operand : CTy) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.sizeofType operand) =
      EvalM.pure (.int (operand.sizeOf : Int)) := by
  rfl

private theorem gmr_find?_some_pred {α : Type} {p : α → Bool} {l : List α} {a : α}
    (h : l.find? p = some a) : p a = true := by
  induction l with
  | nil => simp [List.find?] at h
  | cons x xs ih =>
      simp only [List.find?_cons] at h
      cases hp : p x with
      | true => simp [hp] at h; subst h; exact hp
      | false => simp [hp] at h; exact ih h

private theorem gmr_stringBytes_mem {ctx : ExecCtx} {u : String} {idx : Nat}
    {bytes : List Nat} (h : ctx.stringBytes? (some u) idx = some bytes) :
    ∃ tu ∈ ctx.units, tu.unit = u ∧ bytes ∈ tu.strings := by
  unfold ExecCtx.stringBytes? at h
  cases hf : ctx.units.find? (fun x => x.unit = u) with
  | none => simp [hf] at h
  | some tu =>
      simp only [hf] at h
      have hpred := gmr_find?_some_pred hf
      have htu : tu.unit = u := by simpa using hpred
      refine ⟨tu, totality_mem_of_find?_some hf, htu, ?_⟩
      exact List.mem_of_getElem? h

private theorem gmr_pinnedLiteral_of_stringBytes {ctx : ExecCtx} {st : WState}
    {u : String} {idx : Nat} {bytes : List Nat}
    (hprof : PinnedStringsProfile ctx st)
    (h : ctx.stringBytes? (some u) idx = some bytes) :
    PinnedLiteralReady st bytes := by
  obtain ⟨tu, hmem, -, hbytesmem⟩ := gmr_stringBytes_mem h
  exact hprof.1 tu hmem bytes hbytesmem

private theorem gmr_stringBytes_4 :
    pinnedCtx.stringBytes? (some "idmapping") 4 = some
      [37, 115, 58, 32, 101, 114, 114, 111, 114, 32, 99, 97, 108, 99, 117, 108, 97,
       116, 105, 110, 103, 32, 110, 117, 109, 98, 101, 114, 32, 111, 102, 32, 97, 114,
       103, 117, 109, 101, 110, 116, 115, 10] := by rfl

private theorem gmr_stringBytes_5 :
    pinnedCtx.stringBytes? (some "idmapping") 5 = some
      [37, 115, 58, 32, 114, 97, 110, 103, 101, 115, 58, 32, 37, 117, 32, 105, 115,
       32, 119, 114, 111, 110, 103, 32, 102, 111, 114, 32, 97, 114, 103, 99, 58, 32,
       37, 100, 10] := by rfl

private theorem gmr_stringBytes_6 :
    pinnedCtx.stringBytes? (some "idmapping") 6 = some
      [37, 115, 58, 32, 77, 101, 109, 111, 114, 121, 32, 97, 108, 108, 111, 99, 97,
       116, 105, 111, 110, 32, 102, 97, 105, 108, 117, 114, 101, 10] := by rfl

private theorem gmr_stringBytes_7 :
    pinnedCtx.stringBytes? (some "idmapping") 7 = some
      [37, 115, 58, 32, 115, 117, 98, 117, 105, 100, 32, 111, 118, 101, 114, 102, 108,
       111, 119, 32, 100, 101, 116, 101, 99, 116, 101, 100, 46, 10] := by rfl

private theorem gmr_selected_strings {ctx : ExecCtx} (hsel : SelectedBodiesPinned ctx) :
    SelectedStringsPinned ctx := by
  unfold SelectedBodiesPinned at hsel
  exact hsel.2.2.2.2.2.2.1

private theorem gmr_ctx_stringBytes {ctx : ExecCtx} (hsel : SelectedBodiesPinned ctx)
    (idx : Nat) :
    ctx.stringBytes? (some "idmapping") idx =
      pinnedCtx.stringBytes? (some "idmapping") idx :=
  (gmr_selected_strings hsel).1 idx

private theorem gmr_pinned_entry :
    PinnedEntry pinnedCtx "idmapping" "get_map_ranges" = some gmrFunc := by rfl

private theorem gmr_funcOf_selected {ctx : ExecCtx} (hsel : SelectedBodiesPinned ctx) :
    ctx.funcOf? "idmapping" "get_map_ranges" = some gmrFunc := by
  unfold SelectedBodiesPinned at hsel
  rw [hsel.1, gmr_pinned_lookup]

private theorem gmr_finishReturn_ptr (st : WState) (b : Block) (blk : Alloc)
    (p : Block) (q : Offset)
    (hblk : st.obj.mem.blocks b = some blk) (hsize : 8 ≤ blk.size)
    (hwr : blk.writable = fun _ => true) :
    ∃ obj' : ObjMem,
      finishReturn (gmrFrame b) st (.ret (some (.ptr p q))) =
        .ok (st.setObj obj', .ptr p q) ∧
      obj'.mem.next = st.obj.mem.next ∧
      (∀ x, x ≠ b → obj'.mem.blocks x = st.obj.mem.blocks x) ∧
      (∃ blk', obj'.mem.blocks b = some blk' ∧ blk'.size = blk.size ∧
        blk'.writable = blk.writable) := by
  have hc : chunkOf? (.ptr (.record "map_range" 24 8)) = some .ptr := rfl
  have hbound : (0 : Offset) + Chunk.size .ptr ≤ blk.size := by
    simp [Chunk.size]; exact hsize
  have halign : (0 : Offset) % Chunk.align .ptr = 0 := by decide
  have hcanWrite : blk.canWrite 0 (Chunk.size .ptr) = true := by
    simp [Alloc.canWrite, hwr]
  obtain ⟨obj', hstore, hblocksOther, hnext⟩ :=
    totality_storeScalar_ok_of (m := st.obj) (r := { block := b, off := 0 })
      (t := .ptr (.record "map_range" 24 8)) (v := .ptr p q) hc hblk hbound halign hcanWrite
  have hload : loadScalar obj' { block := b, off := 0 } (.ptr (.record "map_range" 24 8)) =
      .ok (.ptr p q) :=
    storeScalar_load_canonical hstore (totality_canonical_ptr (.record "map_range" 24 8) p q)
  refine ⟨obj', ?_, hnext, hblocksOther, ?_⟩
  · unfold finishReturn
    simp only [gmrFrame, CTy.isVoid, CTy.isScalar, CTy.isInteger, CTy.isPointer,
      CTy.convert, CTy.intWidth?, ctyToOTy?, chunkOf?, hstore, hload]
    rfl
  · obtain ⟨blk0, c0, hblk0, blk1, hblk1, hsize1, hwr1⟩ :=
      totality_storeScalar_block_shape hstore
    have hblk0eq : blk0 = blk := Option.some.inj (hblk0.symm.trans hblk)
    subst hblk0eq
    exact ⟨blk1, hblk1, by rw [hsize1], hwr1⟩

private theorem gmr_runDef_ret_ptr
    (ctx : ExecCtx) (o : ExternOracle) (fuel : Nat)
    (args : List Val) (st0 st1 : WState) (b : Block) (blk : Alloc)
    (st2 : WState) (top : Frame) (rest : List Frame) (p : Block) (q : Offset)
    (hopen : openFrame ctx gmrFunc args st0 = .ok (st1, gmrFrame b))
    (hrun : Sealean.C.Source.Admission.runInstrsWith ctx o (machineAt ctx o fuel) fuel
        gmrCode 0 none { st1 with frames := gmrFrame b :: st1.frames } =
        .ok (st2, .ret (some (.ptr p q)), none))
    (hframes : st2.frames = top :: rest)
    (hclean : rest = st1.frames)
    (hnotExit : p ≠ exitBoundaryBlock)
    (hblk : st2.obj.mem.blocks b = some blk)
    (hsize : 8 ≤ blk.size)
    (hwr : blk.writable = fun _ => true) :
    ∃ stFinal : WState,
      runDef ctx o (fuel + 1) gmrFunc args st0 = .ok (stFinal, .ptr p q) := by
  -- unfold the function return packaging
  have hcode : compileBody [gmrFunc.body] = .ok gmrCode := gmr_compile
  have hst3 : (match st2.frames with
      | _ :: r => { st2 with frames := r }
      | [] => st2) = { st2 with frames := rest } := by
    rw [hframes]
  have hst3Obj : ({ st2 with frames := rest } : WState).obj = st2.obj := rfl
  have hblk3 : ({ st2 with frames := rest } : WState).obj.mem.blocks b = some blk := hblk
  obtain ⟨obj', hfin, hnext, hblocksOther, hblkShape⟩ :=
    gmr_finishReturn_ptr { st2 with frames := rest } b blk p q hblk3 hsize hwr
  have hexit : isExitBoundaryVal (.ptr p q) = none := by
    unfold isExitBoundaryVal
    have : (p = exitBoundaryBlock) = false := by simp [hnotExit]
    simp [this]
  refine ⟨({ st2 with frames := rest }.setObj obj'), ?_⟩
  unfold runDef runFunctionWith
  have hmrun : (machineAt ctx o (fuel + 1)).run =
      Sealean.C.Source.Admission.runInstrsWith ctx o (machineAt ctx o fuel) := rfl
  dsimp only
  simp only [hmrun, hopen, hcode, hrun, hframes, hst3, hexit, hfin]

private theorem gmr_runUnit_eq_runDef
    {ctx : ExecCtx} {o : ExternOracle} {st : WState}
    {rangesArg argcArg : Int} {argvBlk : Block}
    (hsel : SelectedBodiesPinned ctx)
    (hframes0 : st.frames = []) :
    runUnit ctx o "idmapping" "get_map_ranges"
        (getMapRangesFuel (if 0 ≤ rangesArg then rangesArg.toNat else 0)) st
        [.int rangesArg, .int argcArg, .ptr argvBlk 0] =
      runDef ctx o (getMapRangesFuel (if 0 ≤ rangesArg then rangesArg.toNat else 0))
        gmrFunc [.int rangesArg, .int argcArg, .ptr argvBlk 0] st := by
  unfold runUnit
  have hentry : ctx.funcTable.find? (fun f => f.name = "get_map_ranges" && f.unit = "idmapping") =
      some gmrFunc := by
    unfold SelectedBodiesPinned at hsel
    have heq : PinnedEntry ctx "idmapping" "get_map_ranges" =
        PinnedEntry pinnedCtx "idmapping" "get_map_ranges" := hsel.2.2.2.1
    have h1 : PinnedEntry ctx "idmapping" "get_map_ranges" = some gmrFunc := by
      rw [heq, gmr_pinned_entry]
    simpa [PinnedEntry] using h1
  simp only [hentry]


private theorem gmr_readErrno_ok {m : Mem} (hm : PinnedMemProfile m) :
    ∃ e0 : Option Sealean.Extern.Errno, readErrno m = .ok e0 := by
  obtain ⟨x, hx⟩ := gmr_errno_load hm
  unfold readErrno errnoCellBlock
  rw [hx]
  exact ⟨errnoOfCode x, rfl⟩

private theorem gmr_isExit_int (z : Int) :
    isExitBoundaryVal (.int z) = none := rfl

private theorem gmr_isExit_undef :
    isExitBoundaryVal (.undef : Val) = none := rfl

private theorem gmr_isExit_ptr_ne {p : Block} {q : Offset} (hp : p ≠ exitBoundaryBlock) :
    isExitBoundaryVal (.ptr p q) = none := by
  unfold isExitBoundaryVal
  simp [hp]

private theorem gmr_externStep_post
    {o : ExternOracle} {st : WState} {name : String}
    {vs : List Val} {ps : List LibParam} {ret : STy} {vs' : List Val}
    {e0 : Option Sealean.Extern.Errno} {r : Sealean.Extern.SymbolSpec}
    {w' : Sealean.Extern.World} {v : Val}
    (hm' : PinnedMemProfile w'.mem)
    (hrow : Sealean.C.Source.rowOf? name = some r)
    (hsig : Sealean.C.Source.libSig name = some (ps, ret))
    (hadapt : adaptLibVals vs ps = .ok vs')
    (he0 : readErrno st.obj.mem = .ok e0)
    (hsome : o { st.world with mem := st.obj.mem, errno := e0 } name
      (Sealean.C.Source.adaptArgs name vs') = some (w', v)) :
    ∃ st' : WState,
      externStep o st name vs = .ok (st', v) ∧
      PinnedMemProfile st'.obj.mem ∧
      st'.world = { w' with mem := st'.obj.mem } ∧
      readErrno st'.obj.mem = .ok w'.errno ∧
      (∀ b : Block, b ≠ Sealean.Extern.errnoBlock →
        st'.obj.mem.blocks b = w'.mem.blocks b) ∧
      st'.obj.mem.next = w'.mem.next ∧
      st'.frames = st.frames ∧ st'.unit = st.unit ∧
      st'.globals = st.globals ∧ st'.strings = st.strings ∧
      (∃ blk blk', w'.mem.blocks Sealean.Extern.errnoBlock = some blk ∧
        st'.obj.mem.blocks Sealean.Extern.errnoBlock = some blk' ∧
        blk'.size = blk.size ∧ blk'.writable = blk.writable) := by
  have hwrite := gmr_writeErrno_ok (obj := { st.obj with mem := w'.mem }) hm' w'.errno
  obtain ⟨obj', hw, hmobj, hnextobj, hblocksobj, hshapeobj⟩ := hwrite
  refine ⟨{ (st.setObj obj') with world := { w' with mem := obj'.mem } }, ?_, hmobj, rfl,
    readErrno_writeErrno hw, ?_, hnextobj, ?_, ?_, ?_, ?_, ?_⟩
  · unfold externStep
    rw [hsig]
    dsimp only
    rw [hadapt]
    dsimp only
    rw [hrow]
    dsimp only
    rw [he0]
    dsimp only
    rw [hsome]
    dsimp only
    rw [hw]
  · intro b hb
    simpa [WState.setObj] using hblocksobj b hb
  · simp [WState.setObj]
  · simp [WState.setObj]
  · simp [WState.setObj]
  · simp [WState.setObj]
  · obtain ⟨blk, blk', hblk, hblk', hsz, hwr⟩ := hshapeobj
    exact ⟨blk, blk', by simpa using hblk,
      by simpa [WState.setObj] using hblk', hsz, hwr⟩

private theorem gmr_externCall_post
    {o : ExternOracle} {st st' : WState} {name : String} {vs : List Val}
    {ty : CTy} {v v' : Val}
    (hstep : externStep o st name vs = .ok (st', v))
    (hnotExit : isExitBoundaryVal v = none)
    (hconv : CTy.convert ty v = .ok v') :
    externCall o st name vs ty st = .ok (st', .normal, some v') := by
  unfold externCall convertM
  simp only [hstep, hnotExit, hconv]
  rfl

private theorem gmr_profile_log_get_logfd
    (ctx : ExecCtx) (o : ExternOracle) (ranges : Nat)
    (h : PinnedProfileContract ctx o ranges) :
    PinnedHelperContract ctx o ranges "shadowlog" "log_get_logfd" := by
  unfold PinnedProfileContract at h
  exact h.1

private theorem gmr_profile_log_get_progname
    (ctx : ExecCtx) (o : ExternOracle) (ranges : Nat)
    (h : PinnedProfileContract ctx o ranges) :
    PinnedHelperContract ctx o ranges "shadowlog" "log_get_progname" := by
  unfold PinnedProfileContract at h
  exact h.2.1

private theorem gmr_profile_strtou_noneg
    (ctx : ExecCtx) (o : ExternOracle) (ranges : Nat)
    (h : PinnedProfileContract ctx o ranges) :
    PinnedHelperContract ctx o ranges "idmapping" "strtou_noneg" := by
  unfold PinnedProfileContract at h
  exact h.2.2.1

private theorem gmr_profile_maps_lower_root
    (ctx : ExecCtx) (o : ExternOracle) (ranges : Nat)
    (h : PinnedProfileContract ctx o ranges) :
    PinnedHelperContract ctx o ranges "idmapping" "maps_lower_root" := by
  unfold PinnedProfileContract at h
  exact h.2.2.2.1

private theorem gmr_profile_my_capset
    (ctx : ExecCtx) (o : ExternOracle) (ranges : Nat)
    (h : PinnedProfileContract ctx o ranges) :
    PinnedHelperContract ctx o ranges "idmapping" "my_capset" := by
  unfold PinnedProfileContract at h
  exact h.2.2.2.2.1

private theorem gmr_profile_mallocarray
    (ctx : ExecCtx) (o : ExternOracle) (ranges : Nat)
    (h : PinnedProfileContract ctx o ranges) :
    PinnedHelperContract ctx o ranges "idmapping" "mallocarray" := by
  unfold PinnedProfileContract at h
  exact h.2.2.2.2.2.1

private theorem gmr_profile_exit_if_null
    (ctx : ExecCtx) (o : ExternOracle) (ranges : Nat)
    (h : PinnedProfileContract ctx o ranges) :
    PinnedHelperContract ctx o ranges "idmapping" "exit_if_null_" := by
  unfold PinnedProfileContract at h
  exact h.2.2.2.2.2.2.1

private theorem gmr_profile_seprintf
    (ctx : ExecCtx) (o : ExternOracle) (ranges : Nat)
    (h : PinnedProfileContract ctx o ranges) :
    PinnedHelperContract ctx o ranges "idmapping" "seprintf" := by
  unfold PinnedProfileContract at h
  exact h.2.2.2.2.2.2.2.1

private theorem gmr_profile_verify_range
    (ctx : ExecCtx) (o : ExternOracle) (ranges : Nat)
    (h : PinnedProfileContract ctx o ranges) :
    PinnedHelperContract ctx o ranges "newuidmap" "verify_range" := by
  unfold PinnedProfileContract at h
  exact h.2.2.2.2.2.2.2.2.1

private theorem gmr_profile_samedev_openat
    (ctx : ExecCtx) (o : ExternOracle) (ranges : Nat)
    (h : PinnedProfileContract ctx o ranges) :
    PinnedHelperContract ctx o ranges "open" "samedev_openat" := by
  unfold PinnedProfileContract at h
  exact h.2.2.2.2.2.2.2.2.2.1

private theorem gmr_profile_write_full
    (ctx : ExecCtx) (o : ExternOracle) (ranges : Nat)
    (h : PinnedProfileContract ctx o ranges) :
    PinnedHelperContract ctx o ranges "write_full" "write_full" := by
  unfold PinnedProfileContract at h
  exact h.2.2.2.2.2.2.2.2.2.2.1

private theorem gmr_profile_fprintec
    (ctx : ExecCtx) (o : ExternOracle) (ranges : Nat)
    (h : PinnedProfileContract ctx o ranges) :
    PinnedHelperContract ctx o ranges "fprintf" "fprintec" := by
  unfold PinnedProfileContract at h
  exact h.2.2.2.2.2.2.2.2.2.2.2

private theorem gmr_helper_call_normal
    {ctx : ExecCtx} {o : ExternOracle} {ranges : Nat}
    {unit entry : String}
    (hunit : ¬ (unit = "idmapping" ∧ entry = "exit_if_null_"))
    (hcontract : PinnedHelperContract ctx o ranges unit entry)
    {currentUnit : String} {ret : CTy} {depth fuel : Nat} {st : WState}
    {args : List Val}
    (hcur : st.currentUnit = some currentUnit)
    (hres : ∃ f : FuncRef,
      ctx.funcOf? currentUnit entry = some f ∧ f.name = entry ∧ f.unit = unit)
    (hrt : PinnedRuntimeInvariant ctx st)
    (hdepth : 2 ≤ depth)
    (hfuel : pinnedProfileFuel ranges ≤ fuel)
    (hpre : PinnedHelperPre unit entry st args) :
    ∃ (st' : WState) (v : Val),
      callWith ctx o (machineAt ctx o depth) (fuel + 1)
        (.direct entry false) args ret st = .ok (st', .normal, some v) ∧
      ¬ ExitBoundaryResult v ∧
      PinnedRuntimeInvariant ctx st' ∧
      PinnedHelperPreserves unit entry args st st' ∧
      PinnedHelperPost unit entry ranges st args st' v := by
  obtain ⟨st', hcase⟩ :=
    hcontract currentUnit ret depth fuel st args hcur hres hrt hdepth hfuel hpre
  rcases hcase with hnormal | ⟨hu, he, _⟩
  · rcases hnormal with ⟨v, hcall, hnotExit, hrt', hpres, hpost⟩
    exact ⟨st', v, hcall, hnotExit, hrt', hpres, hpost⟩
  · exact absurd ⟨hu, he⟩ hunit

private theorem gmr_helper_log_get_logfd
    {ctx : ExecCtx} {o : ExternOracle} {ranges : Nat}
    {currentUnit : String} {ret : CTy} {depth fuel : Nat} {st : WState}
    {args : List Val}
    (hprof : PinnedProfileContract ctx o ranges)
    (hcur : st.currentUnit = some currentUnit)
    (hres : ∃ f : FuncRef,
      ctx.funcOf? currentUnit "log_get_logfd" = some f ∧
        f.name = "log_get_logfd" ∧ f.unit = "shadowlog")
    (hrt : PinnedRuntimeInvariant ctx st)
    (hdepth : 2 ≤ depth)
    (hfuel : pinnedProfileFuel ranges ≤ fuel)
    (hpre : PinnedHelperPre "shadowlog" "log_get_logfd" st args) :
    ∃ (st' : WState) (v : Val),
      callWith ctx o (machineAt ctx o depth) (fuel + 1)
        (.direct "log_get_logfd" false) args ret st = .ok (st', .normal, some v) ∧
      ¬ ExitBoundaryResult v ∧
      PinnedRuntimeInvariant ctx st' ∧
      PinnedHelperPreserves "shadowlog" "log_get_logfd" args st st' ∧
      PinnedHelperPost "shadowlog" "log_get_logfd" ranges st args st' v :=
  gmr_helper_call_normal (by decide)
    (gmr_profile_log_get_logfd ctx o ranges hprof)
    hcur hres hrt hdepth hfuel hpre

private theorem gmr_helper_log_get_progname
    {ctx : ExecCtx} {o : ExternOracle} {ranges : Nat}
    {currentUnit : String} {ret : CTy} {depth fuel : Nat} {st : WState}
    {args : List Val}
    (hprof : PinnedProfileContract ctx o ranges)
    (hcur : st.currentUnit = some currentUnit)
    (hres : ∃ f : FuncRef,
      ctx.funcOf? currentUnit "log_get_progname" = some f ∧
        f.name = "log_get_progname" ∧ f.unit = "shadowlog")
    (hrt : PinnedRuntimeInvariant ctx st)
    (hdepth : 2 ≤ depth)
    (hfuel : pinnedProfileFuel ranges ≤ fuel)
    (hpre : PinnedHelperPre "shadowlog" "log_get_progname" st args) :
    ∃ (st' : WState) (v : Val),
      callWith ctx o (machineAt ctx o depth) (fuel + 1)
        (.direct "log_get_progname" false) args ret st = .ok (st', .normal, some v) ∧
      ¬ ExitBoundaryResult v ∧
      PinnedRuntimeInvariant ctx st' ∧
      PinnedHelperPreserves "shadowlog" "log_get_progname" args st st' ∧
      PinnedHelperPost "shadowlog" "log_get_progname" ranges st args st' v :=
  gmr_helper_call_normal (by decide)
    (gmr_profile_log_get_progname ctx o ranges hprof)
    hcur hres hrt hdepth hfuel hpre

private theorem gmr_helper_strtou_noneg
    {ctx : ExecCtx} {o : ExternOracle} {ranges : Nat}
    {currentUnit : String} {ret : CTy} {depth fuel : Nat} {st : WState}
    {args : List Val}
    (hprof : PinnedProfileContract ctx o ranges)
    (hcur : st.currentUnit = some currentUnit)
    (hres : ∃ f : FuncRef,
      ctx.funcOf? currentUnit "strtou_noneg" = some f ∧
        f.name = "strtou_noneg" ∧ f.unit = "idmapping")
    (hrt : PinnedRuntimeInvariant ctx st)
    (hdepth : 2 ≤ depth)
    (hfuel : pinnedProfileFuel ranges ≤ fuel)
    (hpre : PinnedHelperPre "idmapping" "strtou_noneg" st args) :
    ∃ (st' : WState) (v : Val),
      callWith ctx o (machineAt ctx o depth) (fuel + 1)
        (.direct "strtou_noneg" false) args ret st = .ok (st', .normal, some v) ∧
      ¬ ExitBoundaryResult v ∧
      PinnedRuntimeInvariant ctx st' ∧
      PinnedHelperPreserves "idmapping" "strtou_noneg" args st st' ∧
      PinnedHelperPost "idmapping" "strtou_noneg" ranges st args st' v :=
  gmr_helper_call_normal (by decide)
    (gmr_profile_strtou_noneg ctx o ranges hprof)
    hcur hres hrt hdepth hfuel hpre

private theorem gmr_exists_rowOf (name : String)
    (h : (Sealean.C.Source.rowOf? name).isSome = true) :
    ∃ r, Sealean.C.Source.rowOf? name = some r := by
  cases hr : Sealean.C.Source.rowOf? name with
  | none => simp [hr] at h
  | some r => exact ⟨r, rfl⟩

private theorem gmr_externCall_from_facts
    {o : ExternOracle} {st : WState} {name : String}
    {vs vs' : List Val} {ps : List LibParam} {ret : STy}
    {r : Sealean.Extern.SymbolSpec}
    {w' : Sealean.Extern.World} {v : Val} {ty : CTy} {v' : Val}
    {e0 : Option Sealean.Extern.Errno}
    (hm' : PinnedMemProfile w'.mem)
    (hrow : Sealean.C.Source.rowOf? name = some r)
    (hsig : Sealean.C.Source.libSig name = some (ps, ret))
    (hadapt : adaptLibVals vs ps = .ok vs')
    (he0 : readErrno st.obj.mem = .ok e0)
    (hsome : o { st.world with mem := st.obj.mem, errno := e0 } name
      (Sealean.C.Source.adaptArgs name vs') = some (w', v))
    (hnotExit : isExitBoundaryVal v = none)
    (hconv : CTy.convert ty v = .ok v') :
    ∃ st' : WState,
      externStep o st name vs = .ok (st', v) ∧
      externCall o st name vs ty st = .ok (st', .normal, some v') ∧
      PinnedMemProfile st'.obj.mem ∧
      st'.world = { w' with mem := st'.obj.mem } ∧
      readErrno st'.obj.mem = .ok w'.errno ∧
      (∀ b : Block, b ≠ Sealean.Extern.errnoBlock →
        st'.obj.mem.blocks b = w'.mem.blocks b) ∧
      st'.obj.mem.next = w'.mem.next ∧
      st'.frames = st.frames ∧ st'.unit = st.unit ∧
      st'.globals = st.globals ∧ st'.strings = st.strings ∧
      (∃ blk blk', w'.mem.blocks Sealean.Extern.errnoBlock = some blk ∧
        st'.obj.mem.blocks Sealean.Extern.errnoBlock = some blk' ∧
        blk'.size = blk.size ∧ blk'.writable = blk.writable) := by
  obtain ⟨st', hstep, hmst, hworld, hread, hblocks, hnext, hframes, hunit, hglobs,
    hstrs, hshape⟩ :=
    gmr_externStep_post hm' hrow hsig hadapt he0 hsome
  exact ⟨st', hstep, gmr_externCall_post hstep hnotExit hconv, hmst, hworld, hread,
    hblocks, hnext, hframes, hunit, hglobs, hstrs, hshape⟩

private theorem gmr_memProfile_fresh_region {m m' : Mem}
    (hm : PinnedMemProfile m) {size : Nat} {v : Val}
    (hreg : Sealean.Newuidmap.FreshRegion m size (.byte 0) v m') :
    PinnedMemProfile m' ∧
      ∃ b : Block, v = .ptr b 0 ∧ b ≠ exitBoundaryBlock ∧
        b ≠ Sealean.Extern.errnoBlock := by
  rcases hm with ⟨h0, hpos, hneqE, hlt, henone, hhigh, blk, herrBlk, herrSize,
    herrWrite, herrCells⟩
  rcases hreg with ⟨b, hb, hb0, hbnone, hv, hnext, hothers, blk', hblk', hsize',
    hcells', hncell, hwrite'⟩
  have herrLtExit : Sealean.Extern.errnoBlock < exitBoundaryBlock := by decide
  have hbnext : b = m.next := hb
  have hbneExit : b ≠ exitBoundaryBlock := by
    intro hbeq
    have hlt' : exitBoundaryBlock < b := by rw [hbnext]; exact hlt
    rw [hbeq] at hlt'
    exact Nat.lt_irrefl _ hlt'
  have hbneErrno : b ≠ Sealean.Extern.errnoBlock := by
    intro hbeq
    exact hneqE (hbnext.symm.trans hbeq)
  have herrLtB : Sealean.Extern.errnoBlock < b := by
    rw [hbnext]
    exact Nat.lt_trans herrLtExit hlt
  have herrBlocks : m'.blocks Sealean.Extern.errnoBlock = m.blocks Sealean.Extern.errnoBlock :=
    hothers Sealean.Extern.errnoBlock (Ne.symm hbneErrno)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, blk, ?_, ?_, ?_, ?_⟩, b, hv, hbneExit, hbneErrno⟩
  · by_cases hb0eq : b = 0
    · exact absurd hb0eq hb0
    · rw [hothers 0 (Ne.symm hb0eq)]; exact h0
  · rw [hnext]; exact Nat.succ_pos b
  · rw [hnext]
    intro hEq
    have hlt' : Sealean.Extern.errnoBlock < b + 1 :=
      Nat.lt_trans herrLtB (Nat.lt_succ_self b)
    rw [hEq] at hlt'
    exact Nat.lt_irrefl _ hlt'
  · rw [hnext, hbnext]
    exact Nat.lt_succ_of_lt hlt
  · by_cases hbe : b = exitBoundaryBlock
    · exact absurd hbe hbneExit
    · rw [hothers exitBoundaryBlock (Ne.symm hbe)]; exact henone
  · intro x hx
    have hxb : x ≠ b := by
      rw [hnext] at hx
      intro hEq
      rw [hEq] at hx
      exact Nat.not_succ_le_self b hx
    rw [hothers x hxb]
    apply hhigh
    rw [hnext] at hx
    rw [hbnext] at hx
    exact Nat.le_of_succ_le hx
  · rw [herrBlocks]
    exact herrBlk
  · exact herrSize
  · exact herrWrite
  · intro i hi
    obtain ⟨u, hu⟩ := herrCells i hi
    refine ⟨u, ?_⟩
    simpa [Mem.cell?, herrBlocks] using hu

private theorem gmr_memProfile_free {m m' : Mem}
    (hm : PinnedMemProfile m) {args : List Val} {v : Val}
    (hpost : freePost args m v m')
    (hnotErrno : ∀ (a : Val), args = [a] → ∀ b : Block,
      freeTarget a = some b → b ≠ Sealean.Extern.errnoBlock) :
    PinnedMemProfile m' := by
  rcases hm with ⟨h0, hpos, hneqE, hlt, henone, hhigh, blk, herrBlk, herrSize,
    herrWrite, herrCells⟩
  unfold freePost at hpost
  cases args with
  | nil => simp [freePost] at hpost
  | cons a rest =>
      cases rest with
      | cons _ _ => simp [freePost] at hpost
      | nil =>
          simp only at hpost
          rcases hpost with ⟨b, blk0, htarget, hblk, hv, hnone, hothers, hnextEq⟩
          have hbne : b ≠ Sealean.Extern.errnoBlock := hnotErrno a rfl b htarget
          have herrBlocks : m'.blocks Sealean.Extern.errnoBlock =
              m.blocks Sealean.Extern.errnoBlock :=
            hothers Sealean.Extern.errnoBlock (Ne.symm hbne)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, blk, ?_, ?_, ?_, ?_⟩
          · by_cases hb0 : b = 0
            · rw [hb0] at hnone; exact hnone
            · rw [hothers 0 (Ne.symm hb0)]; exact h0
          · rw [hnextEq]; exact hpos
          · rw [hnextEq]; exact hneqE
          · rw [hnextEq]; exact hlt
          · by_cases hbe : b = exitBoundaryBlock
            · rw [hbe] at hnone; exact hnone
            · rw [hothers exitBoundaryBlock (Ne.symm hbe)]; exact henone
          · intro x hx
            rw [hnextEq] at hx
            by_cases hxb : x = b
            · rw [hxb]; exact hnone
            · rw [hothers x hxb]
              exact hhigh x hx
          · rw [herrBlocks]; exact herrBlk
          · exact herrSize
          · exact herrWrite
          · intro i hi
            obtain ⟨u, hu⟩ := herrCells i hi
            refine ⟨u, ?_⟩
            simpa [Mem.cell?, herrBlocks] using hu

private theorem gmr_externCall_errno_location
    {ctx : ExecCtx} {o : ExternOracle} {st : WState} {vs : List Val}
    (hext : PinnedExternContract o)
    (hrt : PinnedRuntimeInvariant ctx st)
    (hvs : vs = []) :
    ∃ st' : WState,
      externCall o st "__errno_location" vs (.ptr .i32) st =
        .ok (st', .normal, some (.ptr Sealean.Extern.errnoBlock 0)) ∧
      PinnedMemProfile st'.obj.mem ∧
      st'.world.mem = st'.obj.mem ∧
      (∀ b : Block, b ≠ Sealean.Extern.errnoBlock →
        st'.obj.mem.blocks b = st.obj.mem.blocks b) ∧
      st'.obj.mem.next = st.obj.mem.next ∧
      st'.frames = st.frames ∧ st'.unit = st.unit ∧
      st'.globals = st.globals ∧ st'.strings = st.strings ∧
      st'.world.wellFormedB = true ∧
      (∃ blk blk', st.obj.mem.blocks Sealean.Extern.errnoBlock = some blk ∧
        st'.obj.mem.blocks Sealean.Extern.errnoBlock = some blk' ∧
        blk'.size = blk.size ∧ blk'.writable = blk.writable) := by
  subst vs
  have hm : PinnedMemProfile st.obj.mem := hrt.1
  have hwm : st.world.mem = st.obj.mem := hrt.2.1
  have hwf : st.world.wellFormedB = true := hrt.2.2.1
  obtain ⟨e0, he0⟩ := gmr_readErrno_ok hm
  let w0e : Sealean.Extern.World :=
    { st.world with mem := st.obj.mem, errno := e0 }
  have hwf0 : w0e.wellFormedB = true := by
    simpa [w0e, Sealean.Extern.World.wellFormedB, hwm] using hwf
  obtain ⟨w', v, hsome, hfr⟩ :=
    hext.2.2.1 w0e ([] : List Val) hwf0 rfl
  rcases hfr with ⟨hpost, hframe⟩
  unfold Sealean.Extern.errnoLocationPost at hpost
  rcases hpost with ⟨-, hv, hw'eq⟩
  subst v
  have hm' : PinnedMemProfile w'.mem := by
    rw [hw'eq]
    simpa [w0e] using hm
  have hrow : ∃ r, Sealean.C.Source.rowOf? "__errno_location" = some r :=
    gmr_exists_rowOf "__errno_location" (by decide)
  rcases hrow with ⟨r, hrow⟩
  have hsig : Sealean.C.Source.libSig "__errno_location" =
      some ([], .ptr .int) := by decide
  have hsome' : o w0e "__errno_location"
      (Sealean.C.Source.adaptArgs "__errno_location" []) = some (w', Sealean.Extern.errnoPointer) := by
    simpa [w0e, Sealean.C.Source.adaptArgs] using hsome
  have hnotExit : isExitBoundaryVal Sealean.Extern.errnoPointer = none :=
    gmr_isExit_ptr_ne (by decide : Sealean.Extern.errnoBlock ≠ exitBoundaryBlock)
  have hconv : CTy.convert (.ptr .i32) Sealean.Extern.errnoPointer =
      .ok (.ptr Sealean.Extern.errnoBlock 0) := rfl
  obtain ⟨st', -, hcall, hmst, hworld, -, hblocks, hnext, hframes, hunit, hglobs, hstrs,
    hshape⟩ :=
    gmr_externCall_from_facts hm' hrow hsig rfl he0
      (vs := ([] : List Val)) (vs' := []) hsome' hnotExit hconv
  have hmemEq : w'.mem = st.obj.mem := by rw [hw'eq]
  have hblocksSt : ∀ b : Block, b ≠ Sealean.Extern.errnoBlock →
      st'.obj.mem.blocks b = st.obj.mem.blocks b := by
    intro b hb
    rw [hblocks b hb, hmemEq]
  have hnextSt : st'.obj.mem.next = st.obj.mem.next := by
    rw [hnext, hmemEq]
  have hworldEq : st'.world =
      { st.world with mem := st'.obj.mem, errno := e0 } := by
    rw [hworld]
    subst hw'eq
    rfl
  have hposSt : 0 < st'.obj.mem.next := hmst.2.1
  have hfreshSt : st'.obj.mem.blocks st'.obj.mem.next = none :=
    hmst.2.2.2.2.2.1 st'.obj.mem.next (Nat.le_refl _)
  have hwfW := totality_wellFormedB_update_mem hwf hposSt hfreshSt
  have hwfSt : st'.world.wellFormedB = true := by
    rw [hworldEq]
    simpa [Sealean.Extern.World.wellFormedB] using hwfW
  obtain ⟨blk, blk', hblk, hblk', hsz, hwr⟩ := hshape
  have hshapeSt : ∃ blk blk', st.obj.mem.blocks Sealean.Extern.errnoBlock = some blk ∧
      st'.obj.mem.blocks Sealean.Extern.errnoBlock = some blk' ∧
      blk'.size = blk.size ∧ blk'.writable = blk.writable :=
    ⟨blk, blk', by rw [hmemEq] at hblk; exact hblk, hblk', hsz, hwr⟩
  refine ⟨st', ?_, hmst, ?_, hblocksSt, hnextSt, hframes, hunit, hglobs, hstrs,
    hwfSt, hshapeSt⟩
  · simpa [Sealean.Extern.errnoPointer] using hcall
  · rw [hworld]

private theorem gmr_externCall_fprintf
    {ctx : ExecCtx} {o : ExternOracle} {st : WState} {vs : List Val}
    (hext : PinnedExternContract o)
    (hrt : PinnedRuntimeInvariant ctx st)
    (hpre : PinnedErrorReportPre "fprintf" { st.world with mem := st.obj.mem } vs) :
    ∃ (st' : WState) (z : Int),
      externCall o st "fprintf" vs .i32 st =
        .ok (st', .normal, some (.int (Val.normalize 32 z))) ∧
      PinnedMemProfile st'.obj.mem ∧
      st'.world.wellFormedB = true ∧
      st'.world.mem = st'.obj.mem ∧
      st'.frames = st.frames ∧
      st'.unit = st.unit ∧
      st'.globals = st.globals ∧
      st'.strings = st.strings ∧
      (∀ b : Block, b ≠ Sealean.Extern.errnoBlock →
        st'.obj.mem.blocks b = st.obj.mem.blocks b) ∧
      st'.obj.mem.next = st.obj.mem.next ∧
      ∃ blk blk', st.obj.mem.blocks Sealean.Extern.errnoBlock = some blk ∧
        st'.obj.mem.blocks Sealean.Extern.errnoBlock = some blk' ∧
        blk'.size = blk.size ∧ blk'.writable = blk.writable := by
  have hm : PinnedMemProfile st.obj.mem := hrt.1
  have hwm : st.world.mem = st.obj.mem := hrt.2.1
  have hwf : st.world.wellFormedB = true := hrt.2.2.1
  obtain ⟨e0, he0⟩ := gmr_readErrno_ok hm
  let w0e : Sealean.Extern.World :=
    { st.world with mem := st.obj.mem, errno := e0 }
  have hwf0 : w0e.wellFormedB = true := by
    simpa [w0e, Sealean.Extern.World.wellFormedB, hwm] using hwf
  have hpre0 : PinnedErrorReportPre "fprintf" w0e vs := by
    unfold PinnedErrorReportPre at hpre ⊢
    simpa [w0e] using hpre
  have hshape : ∃ (hb : Block) (ho : Offset) (fb : Block) (fo : Offset)
      (rest : List Val), vs = .ptr hb ho :: .ptr fb fo :: rest := by
    unfold PinnedErrorReportPre at hpre0
    rcases hpre0 with ⟨-, hb, ho, fb, fo, rest, -, hargs, -, -⟩
    exact ⟨hb, ho, fb, fo, rest, hargs⟩
  obtain ⟨w', v, hsome, hfr⟩ := hext.1 w0e vs hwf0 hpre0
  rcases hfr with ⟨hpost, hframe⟩
  unfold ErrorReportPost at hpost
  rcases hpost with ⟨hw'eq, hbranch⟩
  have hvint : ∃ z : Int, v = .int z := by
    rcases hbranch with ⟨-, hb, ho, fb, fo, rest, blk, hargs, hblk, hfo, hvv⟩ | ⟨hvf, -⟩
    · rcases hvv with hv | ⟨n, -, hv⟩
      · exact ⟨-1, hv⟩
      · exact ⟨n, hv⟩
    · exact absurd hvf (by decide)
  rcases hvint with ⟨z, hv⟩
  subst v
  have hm' : PinnedMemProfile w'.mem := by
    rw [hw'eq]
    simpa [w0e] using hm
  rcases hshape with ⟨hb, ho, fb, fo, rest, hargs⟩
  have hadapt : adaptLibVals vs
      [.objPtr, .objPtr, .varargs] = .ok vs := by
    rw [hargs]
    cases rest <;> rfl
  have hrow : ∃ r, Sealean.C.Source.rowOf? "fprintf" = some r :=
    gmr_exists_rowOf "fprintf" (by decide)
  rcases hrow with ⟨r, hrow⟩
  have hsig : Sealean.C.Source.libSig "fprintf" =
      some ([.objPtr, .objPtr, .varargs], .int) := by decide
  have hsome' : o w0e "fprintf"
      (Sealean.C.Source.adaptArgs "fprintf" vs) = some (w', .int z) := by
    simpa [w0e, Sealean.C.Source.adaptArgs] using hsome
  have hnotExit : isExitBoundaryVal (.int z) = none := rfl
  have hconv : CTy.convert .i32 (.int z) =
      .ok (.int (Val.normalize 32 z)) := rfl
  obtain ⟨st', -, hcall, hmst, hworld, -, hblocks, hnext, hframes, hunit, hglobs,
    hstrs, hshape⟩ :=
    gmr_externCall_from_facts hm' hrow hsig hadapt he0 hsome' hnotExit hconv
  have hmemEq : w'.mem = st.obj.mem := by
    rw [hw'eq]
  have hblocksSt : ∀ b : Block, b ≠ Sealean.Extern.errnoBlock →
      st'.obj.mem.blocks b = st.obj.mem.blocks b := by
    intro b hb
    rw [hblocks b hb, hmemEq]
  have hnextSt : st'.obj.mem.next = st.obj.mem.next := by
    rw [hnext, hmemEq]
  have hshapeSt : ∃ blk blk', st.obj.mem.blocks Sealean.Extern.errnoBlock = some blk ∧
      st'.obj.mem.blocks Sealean.Extern.errnoBlock = some blk' ∧
      blk'.size = blk.size ∧ blk'.writable = blk.writable := by
    rcases hshape with ⟨blk, blk', hblk, hblk', hsz, hwr⟩
    exact ⟨blk, blk', by rw [← hmemEq]; exact hblk, hblk', hsz, hwr⟩
  have hwf' : st'.world.wellFormedB = true := by
    rw [hworld]
    have hwf0' : w'.wellFormedB = true := by
      rw [hw'eq]; exact hwf0
    rcases hmst with ⟨_, hpos, _, _, _, hhigh, _⟩
    exact totality_wellFormedB_update_mem hwf0' hpos
      (hhigh st'.obj.mem.next (Nat.le_refl _))
  have hwfm : st'.world.mem = st'.obj.mem := by
    rw [hworld]
  refine ⟨st', z, hcall, hmst, hwf', hwfm, hframes, hunit, hglobs, hstrs,
    hblocksSt, hnextSt, hshapeSt⟩

private theorem gmr_freePost_shape {args : List Val} {m m' : Mem} {v : Val}
    (h : freePost args m v m') :
    ∃ (b : Block) (blk : Alloc),
      args = [.ptr b 0] ∧ m.blocks b = some blk ∧ v = .undef ∧
        m'.blocks b = none ∧ (∀ x : Block, x ≠ b → m'.blocks x = m.blocks x) ∧
        m'.next = m.next := by
  unfold freePost at h
  cases args with
  | nil => simp [freePost] at h
  | cons a rest =>
      cases rest with
      | cons _ _ => simp [freePost] at h
      | nil =>
          simp only at h
          rcases h with ⟨b, blk, htarget, hblk, hv, hnone, hothers, hnext⟩
          cases a with
          | undef => simp [freeTarget] at htarget
          | int _ => simp [freeTarget] at htarget
          | ptr b1 o1 =>
              cases b1 with
              | zero => simp [freeTarget] at htarget
              | succ b2 =>
                  cases o1 with
                  | succ o2 => simp [freeTarget] at htarget
                  | zero =>
                      simp only [freeTarget, Option.some.injEq] at htarget
                      subst b
                      exact ⟨b2 + 1, blk, rfl, hblk, hv, hnone, hothers, hnext⟩

private theorem gmr_externCall_free
    {ctx : ExecCtx} {o : ExternOracle} {st : WState} {vs : List Val}
    (hext : PinnedExternContract o)
    (hrt : PinnedRuntimeInvariant ctx st)
    (hpre : Sealean.Extern.freePreW { st.world with mem := st.obj.mem } vs = true)
    (hnotErrno : ∀ (a : Val), vs = [a] → ∀ b : Block,
      freeTarget a = some b → b ≠ Sealean.Extern.errnoBlock) :
    ∃ st' : WState,
      externCall o st "free" vs .void st =
        .ok (st', .normal, some .undef) ∧
      PinnedMemProfile st'.obj.mem ∧
      st'.world.mem = st'.obj.mem ∧
      st'.frames = st.frames ∧
      (∀ (a : Val), vs = [a] → ∀ b : Block,
        freeTarget a = some b → ∀ x : Block, x ≠ b →
          x ≠ Sealean.Extern.errnoBlock →
          st'.obj.mem.blocks x = st.obj.mem.blocks x) := by
  have hm : PinnedMemProfile st.obj.mem := hrt.1
  have hwm : st.world.mem = st.obj.mem := hrt.2.1
  have hwf : st.world.wellFormedB = true := hrt.2.2.1
  obtain ⟨e0, he0⟩ := gmr_readErrno_ok hm
  let w0e : Sealean.Extern.World :=
    { st.world with mem := st.obj.mem, errno := e0 }
  have hwf0 : w0e.wellFormedB = true := by
    simpa [w0e, Sealean.Extern.World.wellFormedB, hwm] using hwf
  have hpre0 : Sealean.Extern.freePreW w0e vs = true := by
    simpa [w0e, Sealean.Extern.freePreW, Sealean.Extern.World.wellFormedB, hwm] using hpre
  obtain ⟨w', v, hsome, hfr⟩ := hext.2.2.2.2.1 w0e vs hwf0 hpre0
  rcases hfr with ⟨hpostW, hframe⟩
  have hfreePost : freePost vs w0e.mem v w'.mem := by
    unfold Sealean.Extern.freePostW at hpostW
    exact hpostW.1
  have hm0 : PinnedMemProfile w0e.mem := by simpa [w0e] using hm
  have hm' : PinnedMemProfile w'.mem :=
    gmr_memProfile_free hm0 hfreePost hnotErrno
  obtain ⟨b, blk, hargs, hblk, hv, hnone, hothers, hnextEq⟩ :=
    gmr_freePost_shape hfreePost
  have hvEq : v = .undef := hv
  subst v
  have hrow : ∃ r, Sealean.C.Source.rowOf? "free" = some r :=
    gmr_exists_rowOf "free" (by decide)
  rcases hrow with ⟨r, hrow⟩
  have hsig : Sealean.C.Source.libSig "free" =
      some ([.objPtr], .void) := by decide
  have hadapt : adaptLibVals vs [.objPtr] = .ok vs := by
    rw [hargs]; rfl
  have hsome' : o w0e "free"
      (Sealean.C.Source.adaptArgs "free" vs) = some (w', .undef) := by
    simpa [w0e, Sealean.C.Source.adaptArgs] using hsome
  have hnotExit : isExitBoundaryVal (.undef : Val) = none := rfl
  have hconv : CTy.convert .void (.undef : Val) = .ok .undef := rfl
  obtain ⟨st', -, hcall, hmst, hworld, -, hblocks, -, hframes, -, -, -, -⟩ :=
    gmr_externCall_from_facts hm' hrow hsig hadapt he0 hsome' hnotExit hconv
  refine ⟨st', hcall, hmst, by rw [hworld], hframes, ?_⟩
  intro a ha t ht x hxt hxe
  have haPtr : a = .ptr b 0 := by
    have h := ha.symm.trans hargs
    simpa using h
  subst a
  have htb : t = b := by
    by_cases hb0 : b = 0
    · subst b
      simp [freeTarget] at ht
    · have ht' : some b = some t := by
        simpa [freeTarget, hb0] using ht
      exact (Option.some.inj ht').symm
  subst t
  calc st'.obj.mem.blocks x
      = w'.mem.blocks x := hblocks x hxe
    _ = w0e.mem.blocks x := hothers x hxt
    _ = st.obj.mem.blocks x := rfl

private theorem gmr_canWrite_of_writable {blk : Alloc} {size : Nat}
    (h : ∀ o : Offset, o < size → blk.writable o = true) :
    blk.canWrite 0 size = true := by
  unfold Alloc.canWrite
  apply List.all_eq_true.mpr
  intro i hi
  have hi' : i < size := List.mem_range.mp hi
  simpa using h i hi'

private theorem gmr_externCall_calloc
    {ctx : ExecCtx} {o : ExternOracle} {st : WState} {vs vs' : List Val}
    (hext : PinnedExternContract o)
    (hrt : PinnedRuntimeInvariant ctx st)
    (hadapt : adaptLibVals vs [.size, .size] = .ok vs')
    (hpre : PinnedCallocPre { st.world with mem := st.obj.mem } vs') :
    ∃ (st' : WState) (n s : Nat) (v : Val),
      vs' = [.int (n : Int), .int (s : Int)] ∧ 0 ≤ n ∧ 0 ≤ s ∧
      externCall o st "calloc" vs (.ptr .void) st =
        .ok (st', .normal, some v) ∧
      PinnedMemProfile st'.obj.mem ∧
      st'.world.mem = st'.obj.mem ∧
      st'.world.wellFormedB = true ∧
      st'.frames = st.frames ∧ st'.unit = st.unit ∧
      st'.globals = st.globals ∧ st'.strings = st.strings ∧
      ((v = .ptr 0 0 ∧ st'.obj.mem.next = st.obj.mem.next) ∨
        ∃ (b : Block) (blk : Alloc),
          v = .ptr b 0 ∧ b = st.obj.mem.next ∧
          st'.obj.mem.next = st.obj.mem.next + 1 ∧
          b ≠ exitBoundaryBlock ∧
          b ≠ Sealean.Extern.errnoBlock ∧
          st'.obj.mem.blocks b = some blk ∧ blk.size = n * s ∧
          blk.canWrite 0 (n * s) = true ∧
          (∀ oo : Offset, oo < n * s →
            st'.obj.mem.cell? b oo = some (.byte 0))) ∧
      (∀ x : Block, x < st.obj.mem.next →
        x ≠ Sealean.Extern.errnoBlock →
        st'.obj.mem.blocks x = st.obj.mem.blocks x) := by
  have hm : PinnedMemProfile st.obj.mem := hrt.1
  have hwm : st.world.mem = st.obj.mem := hrt.2.1
  have hwf : st.world.wellFormedB = true := hrt.2.2.1
  obtain ⟨e0, he0⟩ := gmr_readErrno_ok hm
  let w0e : Sealean.Extern.World :=
    { st.world with mem := st.obj.mem, errno := e0 }
  have hwf0 : w0e.wellFormedB = true := by
    simpa [w0e, Sealean.Extern.World.wellFormedB, hwm] using hwf
  have hpre0 : PinnedCallocPre w0e vs' := by
    simpa [PinnedCallocPre, w0e] using hpre
  obtain ⟨w', v, hsome, hfr⟩ := hext.2.2.2.1 w0e vs' hwf0 hpre0
  rcases hfr with ⟨hpost, hframe⟩
  rcases hframe with ⟨hstats, hpasswd, hgroup, hcreds, hpid, hdl, hlog, hlock,
    hexit⟩
  unfold PinnedCallocPost at hpost
  rcases hpost with ⟨n, s, hargs, hn, hs, hcases⟩
  have hm0 : PinnedMemProfile w0e.mem := by simpa [w0e] using hm
  have hvdata :
      PinnedMemProfile w'.mem ∧
      ((v = .ptr 0 0 ∧ w'.mem.next = w0e.mem.next) ∨
        ∃ (b : Block) (blk : Alloc),
          v = .ptr b 0 ∧ b = w0e.mem.next ∧
          w'.mem.next = w0e.mem.next + 1 ∧
          b ≠ exitBoundaryBlock ∧
          b ≠ Sealean.Extern.errnoBlock ∧
          w'.mem.blocks b = some blk ∧ blk.size = n * s ∧
          blk.canWrite 0 (n * s) = true ∧
          (∀ oo : Offset, oo < n * s →
            w'.mem.cell? b oo = some (.byte 0))) ∧
      (∀ x : Block, x < w0e.mem.next →
        x ≠ Sealean.Extern.errnoBlock →
        w'.mem.blocks x = w0e.mem.blocks x) ∧
      w'.wellFormedB = true := by
    rcases hcases with ⟨hv0, hmem, hfds, hfiles, -⟩ |
      ⟨hfresh, hreg, hfds, hfiles, -⟩
    · have hwell : w'.wellFormedB = true := by
        have heq : w'.wellFormedB = w0e.wellFormedB := by
          unfold Sealean.Extern.World.wellFormedB
          simp only [hmem, hfds, hfiles, hpasswd, hgroup]
        rw [heq]; exact hwf0
      refine ⟨by simpa [hmem] using hm0, Or.inl ⟨hv0, by simp [hmem]⟩, ?_, hwell⟩
      intro x _ _
      simp [hmem]
    · obtain ⟨hm', b, hv, hbExit, hbErrno⟩ :=
        gmr_memProfile_fresh_region hm0 hreg
      rcases hreg with ⟨b0, hb0, -, -, hv0, hnext0, hothers0, blk0, hblk0, hsize0,
        hcells0, hncell0, hwrite0⟩
      have hbeq : b = b0 := by
        have h := hv.symm.trans hv0
        cases h
        rfl
      subst b
      have hcan : blk0.canWrite 0 (n * s) = true :=
        gmr_canWrite_of_writable (fun o ho => hwrite0 o ho)
      rcases hm0 with ⟨_, hpos0, _, _, _, hhigh0, _, _, _, _, _⟩
      have hpos' : 0 < w'.mem.next := by
        rw [hnext0]; exact Nat.succ_pos _
      have hfresh' : w'.mem.blocks w'.mem.next = none := by
        rw [hnext0]
        have hne : b0 + 1 ≠ b0 := Nat.succ_ne_self b0
        rw [hothers0 (b0 + 1) hne, hb0]
        exact hhigh0 _ (Nat.le_succ _)
      have hwfMem : ({ w0e with mem := w'.mem } : Sealean.Extern.World).wellFormedB =
          true := totality_wellFormedB_update_mem hwf0 hpos' hfresh'
      have hwell : w'.wellFormedB = true := by
        have heq : w'.wellFormedB =
            ({ w0e with mem := w'.mem } : Sealean.Extern.World).wellFormedB := by
          unfold Sealean.Extern.World.wellFormedB
          simp only [hfds, hfiles, hpasswd, hgroup]
        rw [heq]; exact hwfMem
      refine ⟨hm', Or.inr ⟨b0, blk0, hv0, hb0, ?_, hbExit, hbErrno, hblk0,
        hsize0, hcan, hcells0⟩, ?_, hwell⟩
      · rw [hnext0, hb0]
      intro x hx _
      have hxb : x ≠ b0 := by
        rw [← hb0] at hx
        exact Nat.ne_of_lt hx
      rw [hothers0 x hxb]
  obtain ⟨hm', hvcases, hwold, hwellW'⟩ := hvdata
  have hv1 := hvcases
  have hv2 := hvcases
  have hv3 := hvcases
  have hnotExit : isExitBoundaryVal v = none := by
    rcases hv1 with ⟨rfl, -⟩ |
      ⟨b, blk, rfl, -, -, hbExit, -, -, -, -, -⟩
    · exact gmr_isExit_ptr_ne (by decide : (0 : Block) ≠ exitBoundaryBlock)
    · exact gmr_isExit_ptr_ne hbExit
  have hconv : CTy.convert (.ptr .void) v = .ok v := by
    rcases hv2 with ⟨rfl, -⟩ |
      ⟨b, blk, rfl, -, -, -, -, -, -, -, -⟩ <;> rfl
  have hrow : ∃ r, Sealean.C.Source.rowOf? "calloc" = some r :=
    gmr_exists_rowOf "calloc" (by decide)
  rcases hrow with ⟨r, hrow⟩
  have hsig : Sealean.C.Source.libSig "calloc" =
      some ([.size, .size], .ptr .void) := by decide
  have hsome' : o w0e "calloc"
      (Sealean.C.Source.adaptArgs "calloc" vs') = some (w', v) := by
    simpa [w0e, Sealean.C.Source.adaptArgs] using hsome
  obtain ⟨st', -, hcall, hmst, hworld, -, hblocks, hnextSt, hframesSt, hunitSt,
    hglobalsSt, hstringsSt, -⟩ :=
    gmr_externCall_from_facts hm' hrow hsig hadapt he0 hsome' hnotExit hconv
  have hwfSt' : st'.world.wellFormedB = true := by
    rw [hworld]
    rcases hmst with ⟨_, hpos, _, _, _, hhigh, _, _, _, _, _⟩
    exact totality_wellFormedB_update_mem hwellW' hpos (hhigh _ (Nat.le_refl _))
  refine ⟨st', n, s, v, hargs, hn, hs, hcall, hmst, ?_, hwfSt', hframesSt,
    hunitSt, hglobalsSt, hstringsSt, ?_, ?_⟩
  · rw [hworld]
  · rcases hv3 with ⟨rfl, hnext0⟩ |
      ⟨b, blk, rfl, hbNext, hnext1, hbExit, hbErrno, hblk, hsize, hcan, hcellsW⟩
    · refine Or.inl ⟨rfl, ?_⟩
      exact hnextSt.trans hnext0
    · refine Or.inr ⟨b, blk, rfl, ?_, ?_, hbExit, hbErrno, ?_, hsize, hcan, ?_⟩
      · exact hbNext
      · exact hnextSt.trans hnext1
      · rw [hblocks b hbErrno]; exact hblk
      · intro oo hoo
        show st'.obj.mem.cell? b oo = some (.byte 0)
        have hblkEq : st'.obj.mem.blocks b = w'.mem.blocks b := hblocks b hbErrno
        rw [show st'.obj.mem.cell? b oo = w'.mem.cell? b oo from by
          simp [Mem.cell?, hblkEq]]
        exact hcellsW oo hoo
  · intro x hx hxe
    exact (hblocks x hxe).trans (hwold x hx hxe)

private def gmrEvalAt (pc : Nat) : TExpr :=
  match gmrCode[pc]? with
  | some (.eval e) => e
  | _ => .intConst 0 .i32

private def gmrJfCond (pc : Nat) : TExpr :=
  match gmrCode[pc]? with
  | some (.jumpIfFalse e _) => e
  | _ => .intConst 0 .i32

private def gmrJfNext (pc : Nat) : Nat :=
  match gmrCode[pc]? with
  | some (.jumpIfFalse _ p) => p
  | _ => 0

private theorem gmr_at_0 : gmrCode[0]? = some .enterScope := by rfl
private theorem gmr_at_1 :
    gmrCode[1]? = some (.decl "mappings" (.ptr (.record "map_range" 24 8)) none) := by rfl
private theorem gmr_at_2 :
    gmrCode[2]? = some (.decl "m" (.ptr (.record "map_range" 24 8)) none) := by rfl
private theorem gmr_at_3 :
    gmrCode[3]? = some (.jumpIfFalse (gmrJfCond 3) (gmrJfNext 3)) := by rfl
private theorem gmr_at_4 : gmrCode[4]? = some .enterScope := by rfl
private theorem gmr_at_5 :
    gmrCode[5]? = some (.eval (gmrEvalAt 5)) := by rfl
private theorem gmr_at_6 :
    gmrCode[6]? = some (.ret (some (.cast (.ptr .void) (.intConst 0 .i32)))) := by rfl
private theorem gmr_at_7 : gmrCode[7]? = some .exitScope := by rfl
private theorem gmr_at_8 : gmrCode[8]? = some .nop := by rfl
private theorem gmr_at_9 :
    gmrCode[9]? = some (.jumpIfFalse (gmrJfCond 9) (gmrJfNext 9)) := by rfl
private theorem gmr_at_10 : gmrCode[10]? = some .enterScope := by rfl
private theorem gmr_at_11 :
    gmrCode[11]? = some (.eval (gmrEvalAt 11)) := by rfl
private theorem gmr_at_12 :
    gmrCode[12]? = some (.ret (some (.cast (.ptr .void) (.intConst 0 .i32)))) := by rfl
private theorem gmr_at_13 : gmrCode[13]? = some .exitScope := by rfl
private theorem gmr_at_14 : gmrCode[14]? = some .nop := by rfl
private theorem gmr_at_15 :
    gmrCode[15]? = some (.eval (gmrEvalAt 15)) := by rfl
private theorem gmr_at_16 :
    gmrCode[16]? = some (.jumpIfFalse (gmrJfCond 16) (gmrJfNext 16)) := by rfl
private theorem gmr_at_17 : gmrCode[17]? = some .enterScope := by rfl
private theorem gmr_at_18 :
    gmrCode[18]? = some (.eval (gmrEvalAt 18)) := by rfl
private theorem gmr_at_19 :
    gmrCode[19]? = some (.ret (some (.cast (.ptr .void) (.intConst 0 .i32)))) := by rfl
private theorem gmr_at_20 : gmrCode[20]? = some .exitScope := by rfl
private theorem gmr_at_21 : gmrCode[21]? = some .nop := by rfl
private theorem gmr_at_22 :
    gmrCode[22]? = some (.eval (gmrEvalAt 22)) := by rfl
private theorem gmr_at_23 : gmrCode[23]? = some .enterScope := by rfl
private theorem gmr_at_24 :
    gmrCode[24]? = some (.decl "i" .i32 (some (.expr (.intConst 0 .i32)))) := by rfl
private theorem gmr_at_25 : gmrCode[25]? = some .nop := by rfl
private theorem gmr_at_26 :
    gmrCode[26]? = some (.jumpIfFalse (gmrJfCond 26) (gmrJfNext 26)) := by rfl
private theorem gmr_at_27 : gmrCode[27]? = some .enterScope := by rfl
private theorem gmr_at_28 :
    gmrCode[28]? = some (.jumpIfFalse (gmrJfCond 28) (gmrJfNext 28)) := by rfl
private theorem gmr_at_29 : gmrCode[29]? = some .enterScope := by rfl
private theorem gmr_at_30 :
    gmrCode[30]? = some (.jumpIfFalse (gmrJfCond 30) (gmrJfNext 30)) := by rfl
private theorem gmr_at_31 :
    gmrCode[31]? = some (.eval (gmrEvalAt 31)) := by rfl
private theorem gmr_at_32 : gmrCode[32]? = some .nop := by rfl
private theorem gmr_at_33 :
    gmrCode[33]? = some (.eval (gmrEvalAt 33)) := by rfl
private theorem gmr_at_34 :
    gmrCode[34]? = some (.ret (some (.cast (.ptr .void) (.intConst 0 .i32)))) := by rfl
private theorem gmr_at_35 : gmrCode[35]? = some .exitScope := by rfl
private theorem gmr_at_36 : gmrCode[36]? = some .nop := by rfl
private theorem gmr_at_37 :
    gmrCode[37]? = some (.jumpIfFalse (gmrJfCond 37) (gmrJfNext 37)) := by rfl
private theorem gmr_at_38 : gmrCode[38]? = some .enterScope := by rfl
private theorem gmr_at_39 :
    gmrCode[39]? = some (.jumpIfFalse (gmrJfCond 39) (gmrJfNext 39)) := by rfl
private theorem gmr_at_40 :
    gmrCode[40]? = some (.eval (gmrEvalAt 40)) := by rfl
private theorem gmr_at_41 : gmrCode[41]? = some .nop := by rfl
private theorem gmr_at_42 :
    gmrCode[42]? = some (.eval (gmrEvalAt 42)) := by rfl
private theorem gmr_at_43 :
    gmrCode[43]? = some (.ret (some (.cast (.ptr .void) (.intConst 0 .i32)))) := by rfl
private theorem gmr_at_44 : gmrCode[44]? = some .exitScope := by rfl
private theorem gmr_at_45 : gmrCode[45]? = some .nop := by rfl
private theorem gmr_at_46 :
    gmrCode[46]? = some (.jumpIfFalse (gmrJfCond 46) (gmrJfNext 46)) := by rfl
private theorem gmr_at_47 : gmrCode[47]? = some .enterScope := by rfl
private theorem gmr_at_48 :
    gmrCode[48]? = some (.jumpIfFalse (gmrJfCond 48) (gmrJfNext 48)) := by rfl
private theorem gmr_at_49 :
    gmrCode[49]? = some (.eval (gmrEvalAt 49)) := by rfl
private theorem gmr_at_50 : gmrCode[50]? = some .nop := by rfl
private theorem gmr_at_51 :
    gmrCode[51]? = some (.eval (gmrEvalAt 51)) := by rfl
private theorem gmr_at_52 :
    gmrCode[52]? = some (.ret (some (.cast (.ptr .void) (.intConst 0 .i32)))) := by rfl
private theorem gmr_at_53 : gmrCode[53]? = some .exitScope := by rfl
private theorem gmr_at_54 : gmrCode[54]? = some .nop := by rfl
private theorem gmr_at_55 : gmrCode[55]? = some .exitScope := by rfl
private theorem gmr_at_56 : gmrCode[56]? = some .nop := by rfl
private theorem gmr_at_57 :
    gmrCode[57]? = some (.eval (gmrEvalAt 57)) := by rfl
private theorem gmr_at_58 : gmrCode[58]? = some (.goto 2 25) := by rfl
private theorem gmr_at_59 : gmrCode[59]? = some .nop := by rfl
private theorem gmr_at_60 : gmrCode[60]? = some .exitScope := by rfl
private theorem gmr_at_61 :
    gmrCode[61]? = some (.ret (some (.ident "mappings" .local
      (.ptr (.record "map_range" 24 8))))) := by rfl
private theorem gmr_at_62 : gmrCode[62]? = some .exitScope := by rfl

/-! ### Expression shape extraction (definitional projections of concrete expressions) -/

private def tExprBinOp (e : TExpr) : TBOp :=
  match e with | .binary op _ _ _ => op | _ => .eq
private def tExprBinLhs (e : TExpr) : TExpr :=
  match e with | .binary _ l _ _ => l | _ => .intConst 0 .i32
private def tExprBinRhs (e : TExpr) : TExpr :=
  match e with | .binary _ _ r _ => r | _ => .intConst 0 .i32
private def tExprBinTy (e : TExpr) : CTy :=
  match e with | .binary _ _ _ ty => ty | _ => .i32

private def tExprUnOp (e : TExpr) : TUnOp :=
  match e with | .unary op _ _ => op | _ => .not
private def tExprUnArg (e : TExpr) : TExpr :=
  match e with | .unary _ a _ => a | _ => .intConst 0 .i32
private def tExprUnTy (e : TExpr) : CTy :=
  match e with | .unary _ _ ty => ty | _ => .i32

private def tExprCallCallee (e : TExpr) : TExpr :=
  match e with | .call c _ _ _ => c | _ => .intConst 0 .i32
private def tExprCallArgs (e : TExpr) : List TExpr :=
  match e with | .call _ args _ _ => args | _ => []
private def tExprCallKind (e : TExpr) : CallKind :=
  match e with | .call _ _ k _ => k | _ => .direct
private def tExprCallTy (e : TExpr) : CTy :=
  match e with | .call _ _ _ ty => ty | _ => .i32

private def tExprIdentName (e : TExpr) : String :=
  match e with | .ident n _ _ => n | _ => ""
private def tExprIdentKind (e : TExpr) : IdentKind :=
  match e with | .ident _ k _ => k | _ => .local
private def tExprIdentTy (e : TExpr) : CTy :=
  match e with | .ident _ _ ty => ty | _ => .i32

private def tExprIntValue (e : TExpr) : Int :=
  match e with | .intConst v _ => v | _ => 0
private def tExprIntTy (e : TExpr) : CTy :=
  match e with | .intConst _ ty => ty | _ => .i32

private def tExprStrIdx (e : TExpr) : Nat :=
  match e with | .strLit i _ => i | _ => 0
private def tExprStrTy (e : TExpr) : CTy :=
  match e with | .strLit _ ty => ty | _ => .i32

private def tExprAssignOp (e : TExpr) : TAssignOp :=
  match e with | .assign op _ _ _ => op | _ => .assign
private def tExprAssignLhs (e : TExpr) : TExpr :=
  match e with | .assign _ l _ _ => l | _ => .intConst 0 .i32
private def tExprAssignRhs (e : TExpr) : TExpr :=
  match e with | .assign _ _ r _ => r | _ => .intConst 0 .i32
private def tExprAssignTy (e : TExpr) : CTy :=
  match e with | .assign _ _ _ ty => ty | _ => .i32

private def tExprCommaLhs (e : TExpr) : TExpr :=
  match e with | .comma l _ _ => l | _ => .intConst 0 .i32
private def tExprCommaRhs (e : TExpr) : TExpr :=
  match e with | .comma _ r _ => r | _ => .intConst 0 .i32
private def tExprCommaTy (e : TExpr) : CTy :=
  match e with | .comma _ _ ty => ty | _ => .i32

private def tExprCastTo (e : TExpr) : CTy :=
  match e with | .cast to _ => to | _ => .i32
private def tExprCastArg (e : TExpr) : TExpr :=
  match e with | .cast _ a => a | _ => .intConst 0 .i32

private def tExprSubBase (e : TExpr) : TExpr :=
  match e with | .subscript b _ _ => b | _ => .intConst 0 .i32
private def tExprSubIdx (e : TExpr) : TExpr :=
  match e with | .subscript _ i _ => i | _ => .intConst 0 .i32
private def tExprSubTy (e : TExpr) : CTy :=
  match e with | .subscript _ _ ty => ty | _ => .i32

private def tExprPostArg (e : TExpr) : TExpr :=
  match e with | .postIncr a _ => a | _ => .intConst 0 .i32
private def tExprPostTy (e : TExpr) : CTy :=
  match e with | .postIncr _ ty => ty | _ => .i32

private def tExprMemberPtrBase (e : TExpr) : TExpr :=
  match e with | .memberPtr b _ _ _ _ _ _ => b | _ => .intConst 0 .i32
private def tExprMemberPtrRec (e : TExpr) : String :=
  match e with | .memberPtr _ r _ _ _ _ _ => r | _ => ""
private def tExprMemberPtrField (e : TExpr) : String :=
  match e with | .memberPtr _ _ f _ _ _ _ => f | _ => ""
private def tExprMemberPtrOff (e : TExpr) : Nat :=
  match e with | .memberPtr _ _ _ o _ _ _ => o | _ => 0
private def tExprMemberPtrBitOff (e : TExpr) : Option Nat :=
  match e with | .memberPtr _ _ _ _ bo _ _ => bo | _ => none
private def tExprMemberPtrBitWidth (e : TExpr) : Option Nat :=
  match e with | .memberPtr _ _ _ _ _ bw _ => bw | _ => none
private def tExprMemberPtrTy (e : TExpr) : CTy :=
  match e with | .memberPtr _ _ _ _ _ _ ty => ty | _ => .i32

private def tExprStmtBody (e : TExpr) : List TStmt :=
  match e with | .stmtExpr b _ _ => b | _ => []
private def tExprStmtVal (e : TExpr) : Option TExpr :=
  match e with | .stmtExpr _ v _ => v | _ => none
private def tExprStmtTy (e : TExpr) : CTy :=
  match e with | .stmtExpr _ _ ty => ty | _ => .i32

private def tExprSizeofTy (e : TExpr) : CTy :=
  match e with | .sizeofType t => t | _ => .i32
private def tExprSizeofExprArg (e : TExpr) : TExpr :=
  match e with | .sizeofExpr a _ => a | _ => .intConst 0 .i32
private def tExprSizeofExprTy (e : TExpr) : CTy :=
  match e with | .sizeofExpr _ t => t | _ => .i32

private def tExprCompoundTy (e : TExpr) : CTy :=
  match e with | .compound t _ => t | _ => .i32
private def tExprCompoundInits (e : TExpr) : List TInit :=
  match e with | .compound _ is => is | _ => []

private def tExprCondC (e : TExpr) : TExpr :=
  match e with | .cond c _ _ _ => c | _ => .intConst 0 .i32
private def tExprCondA (e : TExpr) : TExpr :=
  match e with | .cond _ a _ _ => a | _ => .intConst 0 .i32
private def tExprCondB (e : TExpr) : TExpr :=
  match e with | .cond _ _ b _ => b | _ => .intConst 0 .i32
private def tExprCondTy (e : TExpr) : CTy :=
  match e with | .cond _ _ _ ty => ty | _ => .i32

private theorem tExpr_binary_decomp (e : TExpr)
    (h : ∃ (op : TBOp) (l r : TExpr) (ty : CTy), e = .binary op l r ty) :
    e = .binary (tExprBinOp e) (tExprBinLhs e) (tExprBinRhs e) (tExprBinTy e) := by
  rcases h with ⟨op, l, r, ty, rfl⟩; rfl

private theorem tExpr_unary_decomp (e : TExpr)
    (h : ∃ (op : TUnOp) (a : TExpr) (ty : CTy), e = .unary op a ty) :
    e = .unary (tExprUnOp e) (tExprUnArg e) (tExprUnTy e) := by
  rcases h with ⟨op, a, ty, rfl⟩; rfl

private theorem tExpr_call_decomp (e : TExpr)
    (h : ∃ (c : TExpr) (args : List TExpr) (k : CallKind) (ty : CTy),
      e = .call c args k ty) :
    e = .call (tExprCallCallee e) (tExprCallArgs e) (tExprCallKind e) (tExprCallTy e) := by
  rcases h with ⟨c, args, k, ty, rfl⟩; rfl

private theorem tExpr_ident_decomp (e : TExpr)
    (h : ∃ (n : String) (k : IdentKind) (ty : CTy), e = .ident n k ty) :
    e = .ident (tExprIdentName e) (tExprIdentKind e) (tExprIdentTy e) := by
  rcases h with ⟨n, k, ty, rfl⟩; rfl

private theorem tExpr_intConst_decomp (e : TExpr)
    (h : ∃ (v : Int) (ty : CTy), e = .intConst v ty) :
    e = .intConst (tExprIntValue e) (tExprIntTy e) := by
  rcases h with ⟨v, ty, rfl⟩; rfl

private theorem tExpr_strLit_decomp (e : TExpr)
    (h : ∃ (i : Nat) (ty : CTy), e = .strLit i ty) :
    e = .strLit (tExprStrIdx e) (tExprStrTy e) := by
  rcases h with ⟨i, ty, rfl⟩; rfl

private theorem tExpr_assign_decomp (e : TExpr)
    (h : ∃ (op : TAssignOp) (l r : TExpr) (ty : CTy), e = .assign op l r ty) :
    e = .assign (tExprAssignOp e) (tExprAssignLhs e) (tExprAssignRhs e)
      (tExprAssignTy e) := by
  rcases h with ⟨op, l, r, ty, rfl⟩; rfl

private theorem tExpr_comma_decomp (e : TExpr)
    (h : ∃ (l r : TExpr) (ty : CTy), e = .comma l r ty) :
    e = .comma (tExprCommaLhs e) (tExprCommaRhs e) (tExprCommaTy e) := by
  rcases h with ⟨l, r, ty, rfl⟩; rfl

private theorem tExpr_cast_decomp (e : TExpr)
    (h : ∃ (to : CTy) (a : TExpr), e = .cast to a) :
    e = .cast (tExprCastTo e) (tExprCastArg e) := by
  rcases h with ⟨to, a, rfl⟩; rfl

private theorem tExpr_subscript_decomp (e : TExpr)
    (h : ∃ (b i : TExpr) (ty : CTy), e = .subscript b i ty) :
    e = .subscript (tExprSubBase e) (tExprSubIdx e) (tExprSubTy e) := by
  rcases h with ⟨b, i, ty, rfl⟩; rfl

private theorem tExpr_postIncr_decomp (e : TExpr)
    (h : ∃ (a : TExpr) (ty : CTy), e = .postIncr a ty) :
    e = .postIncr (tExprPostArg e) (tExprPostTy e) := by
  rcases h with ⟨a, ty, rfl⟩; rfl

private theorem tExpr_memberPtr_decomp (e : TExpr)
    (h : ∃ (b : TExpr) (r f : String) (o : Nat) (bo bw : Option Nat) (ty : CTy),
      e = .memberPtr b r f o bo bw ty) :
    e = .memberPtr (tExprMemberPtrBase e) (tExprMemberPtrRec e)
      (tExprMemberPtrField e) (tExprMemberPtrOff e)
      (tExprMemberPtrBitOff e) (tExprMemberPtrBitWidth e) (tExprMemberPtrTy e) := by
  rcases h with ⟨b, r, f, o, bo, bw, ty, rfl⟩; rfl

private theorem tExpr_stmtExpr_decomp (e : TExpr)
    (h : ∃ (body : List TStmt) (v : Option TExpr) (ty : CTy),
      e = .stmtExpr body v ty) :
    e = .stmtExpr (tExprStmtBody e) (tExprStmtVal e) (tExprStmtTy e) := by
  rcases h with ⟨body, v, ty, rfl⟩; rfl

private theorem tExpr_sizeofType_decomp (e : TExpr)
    (h : ∃ (t : CTy), e = .sizeofType t) :
    e = .sizeofType (tExprSizeofTy e) := by
  rcases h with ⟨t, rfl⟩; rfl

private theorem tExpr_compound_decomp (e : TExpr)
    (h : ∃ (t : CTy) (is : List TInit), e = .compound t is) :
    e = .compound (tExprCompoundTy e) (tExprCompoundInits e) := by
  rcases h with ⟨t, is, rfl⟩; rfl

private theorem tExpr_cond_decomp (e : TExpr)
    (h : ∃ (c a b : TExpr) (ty : CTy), e = .cond c a b ty) :
    e = .cond (tExprCondC e) (tExprCondA e) (tExprCondB e) (tExprCondTy e) := by
  rcases h with ⟨c, a, b, ty, rfl⟩; rfl

/-! ### a2i statement-expression compiled-body projections -/

private def gmrA2iExpr (pc : Nat) : TExpr := tExprBinLhs (gmrJfCond pc)
private def gmrA2iBody (pc : Nat) : List TStmt := tExprStmtBody (gmrA2iExpr pc)
private def gmrA2iVal (pc : Nat) : Option TExpr := tExprStmtVal (gmrA2iExpr pc)
private def gmrA2iTy (pc : Nat) : CTy := tExprStmtTy (gmrA2iExpr pc)

private def gmrA2iCode (pc : Nat) : List Instr :=
  match compileBody (gmrA2iBody pc) with
  | .ok c => c
  | .error _ => []

private def a2iInstrAt (pc idx : Nat) : Option Instr := (gmrA2iCode pc)[idx]?

private def a2iDeclName (pc idx : Nat) : String :=
  match a2iInstrAt pc idx with | some (.decl n _ _) => n | _ => ""
private def a2iDeclTy (pc idx : Nat) : CTy :=
  match a2iInstrAt pc idx with | some (.decl _ t _) => t | _ => .i32
private def a2iDeclInit (pc idx : Nat) : Option TInit :=
  match a2iInstrAt pc idx with | some (.decl _ _ i) => i | _ => none

private def a2iEvalAt (pc idx : Nat) : TExpr :=
  match a2iInstrAt pc idx with | some (.eval e) => e | _ => .intConst 0 .i32

private def a2iJfCondAt (pc idx : Nat) : TExpr :=
  match a2iInstrAt pc idx with | some (.jumpIfFalse e _) => e | _ => .intConst 0 .i32
private def a2iJfPcAt (pc idx : Nat) : Nat :=
  match a2iInstrAt pc idx with | some (.jumpIfFalse _ p) => p | _ => 0

private theorem gmr_a2i_compile_28 :
    compileBody (gmrA2iBody 28) = .ok (gmrA2iCode 28) := by rfl
private theorem gmr_a2i_compile_37 :
    compileBody (gmrA2iBody 37) = .ok (gmrA2iCode 37) := by rfl
private theorem gmr_a2i_compile_46 :
    compileBody (gmrA2iBody 46) = .ok (gmrA2iCode 46) := by rfl

private theorem gmr_a2i_len_28 : (gmrA2iCode 28).length = 10 := by rfl
private theorem gmr_a2i_len_37 : (gmrA2iCode 37).length = 10 := by rfl
private theorem gmr_a2i_len_46 : (gmrA2iCode 46).length = 10 := by rfl

private theorem gmr_a2i_28_0 :
    (gmrA2iCode 28)[0]? = some (.decl (a2iDeclName 28 0)
      (a2iDeclTy 28 0) (a2iDeclInit 28 0)) := by rfl
private theorem gmr_a2i_28_1 :
    (gmrA2iCode 28)[1]? = some (.decl (a2iDeclName 28 1)
      (a2iDeclTy 28 1) (a2iDeclInit 28 1)) := by rfl
private theorem gmr_a2i_28_2 :
    (gmrA2iCode 28)[2]? = some (.decl (a2iDeclName 28 2)
      (a2iDeclTy 28 2) (a2iDeclInit 28 2)) := by rfl
private theorem gmr_a2i_28_3 :
    (gmrA2iCode 28)[3]? = some (.decl (a2iDeclName 28 3)
      (a2iDeclTy 28 3) (a2iDeclInit 28 3)) := by rfl
private theorem gmr_a2i_28_4 :
    (gmrA2iCode 28)[4]? = some (.decl (a2iDeclName 28 4)
      (a2iDeclTy 28 4) (a2iDeclInit 28 4)) := by rfl
private theorem gmr_a2i_28_5 :
    (gmrA2iCode 28)[5]? = some (.eval (a2iEvalAt 28 5)) := by rfl
private theorem gmr_a2i_28_6 :
    (gmrA2iCode 28)[6]? = some (.jumpIfFalse (a2iJfCondAt 28 6) (a2iJfPcAt 28 6)) := by rfl
private theorem gmr_a2i_28_7 :
    (gmrA2iCode 28)[7]? = some (.eval (a2iEvalAt 28 7)) := by rfl
private theorem gmr_a2i_28_8 :
    (gmrA2iCode 28)[8]? = some .nop := by rfl
private theorem gmr_a2i_28_9 :
    (gmrA2iCode 28)[9]? = some (.eval (a2iEvalAt 28 9)) := by rfl

private theorem gmr_a2i_37_0 :
    (gmrA2iCode 37)[0]? = some (.decl (a2iDeclName 37 0)
      (a2iDeclTy 37 0) (a2iDeclInit 37 0)) := by rfl
private theorem gmr_a2i_37_1 :
    (gmrA2iCode 37)[1]? = some (.decl (a2iDeclName 37 1)
      (a2iDeclTy 37 1) (a2iDeclInit 37 1)) := by rfl
private theorem gmr_a2i_37_2 :
    (gmrA2iCode 37)[2]? = some (.decl (a2iDeclName 37 2)
      (a2iDeclTy 37 2) (a2iDeclInit 37 2)) := by rfl
private theorem gmr_a2i_37_3 :
    (gmrA2iCode 37)[3]? = some (.decl (a2iDeclName 37 3)
      (a2iDeclTy 37 3) (a2iDeclInit 37 3)) := by rfl
private theorem gmr_a2i_37_4 :
    (gmrA2iCode 37)[4]? = some (.decl (a2iDeclName 37 4)
      (a2iDeclTy 37 4) (a2iDeclInit 37 4)) := by rfl
private theorem gmr_a2i_37_5 :
    (gmrA2iCode 37)[5]? = some (.eval (a2iEvalAt 37 5)) := by rfl
private theorem gmr_a2i_37_6 :
    (gmrA2iCode 37)[6]? = some (.jumpIfFalse (a2iJfCondAt 37 6) (a2iJfPcAt 37 6)) := by rfl
private theorem gmr_a2i_37_7 :
    (gmrA2iCode 37)[7]? = some (.eval (a2iEvalAt 37 7)) := by rfl
private theorem gmr_a2i_37_8 :
    (gmrA2iCode 37)[8]? = some .nop := by rfl
private theorem gmr_a2i_37_9 :
    (gmrA2iCode 37)[9]? = some (.eval (a2iEvalAt 37 9)) := by rfl

private theorem gmr_a2i_46_0 :
    (gmrA2iCode 46)[0]? = some (.decl (a2iDeclName 46 0)
      (a2iDeclTy 46 0) (a2iDeclInit 46 0)) := by rfl
private theorem gmr_a2i_46_1 :
    (gmrA2iCode 46)[1]? = some (.decl (a2iDeclName 46 1)
      (a2iDeclTy 46 1) (a2iDeclInit 46 1)) := by rfl
private theorem gmr_a2i_46_2 :
    (gmrA2iCode 46)[2]? = some (.decl (a2iDeclName 46 2)
      (a2iDeclTy 46 2) (a2iDeclInit 46 2)) := by rfl
private theorem gmr_a2i_46_3 :
    (gmrA2iCode 46)[3]? = some (.decl (a2iDeclName 46 3)
      (a2iDeclTy 46 3) (a2iDeclInit 46 3)) := by rfl
private theorem gmr_a2i_46_4 :
    (gmrA2iCode 46)[4]? = some (.decl (a2iDeclName 46 4)
      (a2iDeclTy 46 4) (a2iDeclInit 46 4)) := by rfl
private theorem gmr_a2i_46_5 :
    (gmrA2iCode 46)[5]? = some (.eval (a2iEvalAt 46 5)) := by rfl
private theorem gmr_a2i_46_6 :
    (gmrA2iCode 46)[6]? = some (.jumpIfFalse (a2iJfCondAt 46 6) (a2iJfPcAt 46 6)) := by rfl
private theorem gmr_a2i_46_7 :
    (gmrA2iCode 46)[7]? = some (.eval (a2iEvalAt 46 7)) := by rfl
private theorem gmr_a2i_46_8 :
    (gmrA2iCode 46)[8]? = some .nop := by rfl
private theorem gmr_a2i_46_9 :
    (gmrA2iCode 46)[9]? = some (.eval (a2iEvalAt 46 9)) := by rfl

private theorem ev_pure_bind_apply {α β : Type} (a : α) (g : α → EvalM β) (st : WState) :
    ((EvalM.pure a) >>= g) st = g a st := by
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind EvalM.pure
  rfl

private theorem ev_pure_bind_apply' {α β : Type} (a : α) (g : α → EvalM β) (st : WState) :
    EvalM.bind (EvalM.pure a) g st = g a st := by
  unfold EvalM.bind EvalM.pure
  rfl

private theorem gmr_blockWith_some
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (fuel : Nat)
    (body : List TStmt) (code : List Instr) (st st' : WState) (last : Option Val)
    (hcomp : compileBody body = .ok code)
    (hrun : m.run fuel (.enterScope :: (code ++ [.exitScope])) 0 none st =
      .ok (st', .normal, some last)) :
    blockWith ctx o m (fuel + 1) body st = .ok (st', .normal, some last) := by
  unfold blockWith
  simp only [hcomp, ev_pure_bind_apply, totality_evalM_get_bind]
  rw [hrun]
  rfl

private theorem gmr_evalExpr_stmtExpr_rfl
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (body : List TStmt) (value : Option TExpr) (ty : CTy) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1)
      (.stmtExpr body value ty) =
      (do
        let last ← h.block fuel body
        match value with
        | some _ =>
            match last with
            | some v => convertM ty v
            | none => EvalM.fail .undefinedValue
        | none => EvalM.pure .undef : EvalM Val) := rfl

private theorem gmr_eval_stmtExpr_some
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (body : List TStmt) (e : TExpr) (ty : CTy)
    (st st' st'' : WState) (last v' : Val)
    (hblock : h.block fuel body st = .ok (st', .normal, some (some last)))
    (hconv : convertM ty last st' = .ok (st'', .normal, some v')) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1)
      (.stmtExpr body (some e) ty) st = .ok (st'', .normal, some v') := by
  rw [gmr_evalExpr_stmtExpr_rfl]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hblock]
  dsimp only
  rw [hconv]

private theorem gmr_run_nop
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (fuel : Nat)
    (code : List Instr) (pc : Nat) (last : Option Val) (st : WState)
    (h : code[pc]? = some .nop) :
    Sealean.C.Source.Admission.runInstrsWith ctx o m (fuel + 1) code pc last st =
      Sealean.C.Source.Admission.runInstrsWith ctx o m fuel code (pc + 1) last st := by
  rw [VerifyLemmas.runInstrsWith_nop ctx o m fuel code pc last h]

private theorem gmr_run_enterScope
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (fuel : Nat)
    (code : List Instr) (pc : Nat) (last : Option Val) (st : WState)
    (h : code[pc]? = some .enterScope) :
    Sealean.C.Source.Admission.runInstrsWith ctx o m (fuel + 1) code pc last st =
      Sealean.C.Source.Admission.runInstrsWith ctx o m fuel code (pc + 1) last
        (updateTop st (fun f => { f with scopes := (f.locals, f.cursor) :: f.scopes })) := by
  rw [VerifyLemmas.runInstrsWith_enterScope ctx o m fuel code pc last h]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind EvalM.modify
  rfl

private theorem gmr_run_exitScope
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (fuel : Nat)
    (code : List Instr) (pc : Nat) (last : Option Val) (st : WState)
    (h : code[pc]? = some .exitScope) :
    Sealean.C.Source.Admission.runInstrsWith ctx o m (fuel + 1) code pc last st =
      Sealean.C.Source.Admission.runInstrsWith ctx o m fuel code (pc + 1) last
        (updateTop st (fun f =>
          match f.scopes with
          | [] => f
          | (ls, cur) :: rest => { f with scopes := rest, locals := ls, cursor := cur })) := by
  rw [VerifyLemmas.runInstrsWith_exitScope ctx o m fuel code pc last h]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind EvalM.modify
  rfl

private theorem gmr_run_goto
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (fuel : Nat)
    (code : List Instr) (pc : Nat) (last : Option Val) (st : WState)
    (d pc' : Nat) (h : code[pc]? = some (.goto d pc')) :
    Sealean.C.Source.Admission.runInstrsWith ctx o m (fuel + 1) code pc last st =
      Sealean.C.Source.Admission.runInstrsWith ctx o m fuel code pc' last
        (updateTop st (fun f => setScopeTo f d)) := by
  rw [VerifyLemmas.runInstrsWith_goto ctx o m fuel code pc last d pc' h]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind EvalM.modify
  rfl

private theorem gmr_run_eval
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (fuel : Nat)
    (code : List Instr) (pc : Nat) (last : Option Val) (st st' : WState)
    (e : TExpr) (v : Val)
    (h : code[pc]? = some (.eval e))
    (hev : Sealean.C.Source.Admission.evalExpr ctx (machineHooks m) fuel e st =
      .ok (st', .normal, some v)) :
    Sealean.C.Source.Admission.runInstrsWith ctx o m (fuel + 1) code pc last st =
      Sealean.C.Source.Admission.runInstrsWith ctx o m fuel code (pc + 1) (some v) st' := by
  rw [VerifyLemmas.runInstrsWith_eval ctx o m fuel code pc last e h]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hev]

private theorem gmr_run_jumpIfFalse
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (fuel : Nat)
    (code : List Instr) (pc : Nat) (last : Option Val) (st st' : WState)
    (e : TExpr) (pc' : Nat) (v : Val) (b : Bool)
    (h : code[pc]? = some (.jumpIfFalse e pc'))
    (hev : Sealean.C.Source.Admission.evalExpr ctx (machineHooks m) fuel e st =
      .ok (st', .normal, some v))
    (hb : truthyM v st' = .ok (st', .normal, some b)) :
    Sealean.C.Source.Admission.runInstrsWith ctx o m (fuel + 1) code pc last st =
      Sealean.C.Source.Admission.runInstrsWith ctx o m fuel code
        (if b then pc + 1 else pc') last st' := by
  rw [VerifyLemmas.runInstrsWith_jumpIfFalse ctx o m fuel code pc last e pc' h]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hev]
  dsimp only
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hb]

private theorem gmr_evalExpr_unary_not_rfl
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (e : TExpr) (ty : CTy) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.unary .not e ty) =
      (do
        let v ← Sealean.C.Source.Admission.evalExpr ctx h fuel e
        let b ← truthyM v
        convertM ty (.int (if b then 0 else 1)) : EvalM Val) := rfl

private theorem gmr_evalExpr_unary_minus_rfl
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (e : TExpr) (ty : CTy) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.unary .minus e ty) =
      (do
        let v ← Sealean.C.Source.Admission.evalExpr ctx h fuel e
        let v' ← convertM ty v
        match Val.unary ty.toTy .neg v' with
        | .error f => EvalM.fail f
        | .ok r => EvalM.pure r : EvalM Val) := rfl

private theorem gmr_eval_unary_not_i32
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (e : TExpr) (st : WState) (x : Int)
    (he : Sealean.C.Source.Admission.evalExpr ctx h fuel e st =
      .ok (st, .normal, some (.int x))) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1)
      (.unary .not e .i32) st =
      .ok (st, .normal, some (.int (if x = 0 then 1 else 0))) := by
  rw [gmr_evalExpr_unary_not_rfl]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [he]
  dsimp only
  rw [totality_evalM_bind_apply]
  rw [gmr_truthy_int]
  rw [ev_pure_bind_apply']
  have hconv : ∀ b : Bool,
      convertM .i32 (.int (if b then (0 : Int) else 1)) =
        EvalM.pure (.int (if b then 0 else 1)) := by
    intro b; cases b <;> rfl
  rw [hconv]
  rw [totality_evalM_pure_apply]
  by_cases hx : x = 0 <;> simp [hx]

private theorem gmr_eval_unary_minus_01
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (e : TExpr) (st : WState)
    (b : Bool)
    (he : Sealean.C.Source.Admission.evalExpr ctx h fuel e st =
      .ok (st, .normal, some (.int (if b then 0 else 1)))) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1)
      (.unary .minus e .i32) st =
      .ok (st, .normal, some (.int (if b then 0 else Val.normalize 32 (-1)))) := by
  rw [gmr_evalExpr_unary_minus_rfl]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [he]
  dsimp only
  rw [totality_evalM_bind_apply]
  have hconv : convertM .i32 (.int (if b then 0 else 1)) =
      EvalM.pure (.int (if b then 0 else 1)) := by
    cases b <;> rfl
  rw [hconv]
  rw [ev_pure_bind_apply']
  cases b <;> rfl

private theorem gmr_eval_a2i_return
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (st : WState)
    (f : Frame) (statusOff : Nat) (x : Int)
    (hframe : st.frames.head? = some f)
    (hloc : f.local? "status" = some { off := statusOff, ty := .i32 })
    (hload : loadScalar st.obj { block := f.block, off := statusOff } .i32 =
      .ok (.int x)) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 4)
      (.unary .minus
        (.unary .not
          (.unary .not (.ident "status" .local .i32) .i32) .i32) .i32) st =
      .ok (st, .normal,
        some (.int (if x = 0 then 0 else Val.normalize 32 (-1)))) := by
  have h1 : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1)
      (.ident "status" .local .i32) st =
      .ok (st, .normal, some (.int x)) :=
    gmr_eval_local_i32 ctx h fuel "status" st f
      { off := statusOff, ty := .i32 } x hframe hloc hload
  have h2 : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 2)
      (.unary .not (.ident "status" .local .i32) .i32) st =
      .ok (st, .normal, some (.int (if x = 0 then 1 else 0))) :=
    gmr_eval_unary_not_i32 ctx h (fuel + 1) _ st x h1
  by_cases hx : x = 0
  · have h2' : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 2)
        (.unary .not (.ident "status" .local .i32) .i32) st =
        .ok (st, .normal, some (.int 1)) := by simpa [hx] using h2
    have h3 : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 3)
        (.unary .not
          (.unary .not (.ident "status" .local .i32) .i32) .i32) st =
        .ok (st, .normal, some (.int 0)) := by
      have := gmr_eval_unary_not_i32 ctx h (fuel + 2) _ st 1 h2'
      simpa using this
    have h4 : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 4)
        (.unary .minus
          (.unary .not
            (.unary .not (.ident "status" .local .i32) .i32) .i32) .i32) st =
        .ok (st, .normal, some (.int 0)) := by
      have := gmr_eval_unary_minus_01 ctx h (fuel + 3) _ st true h3
      simpa using this
    simpa [hx] using h4
  · have h2' : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 2)
        (.unary .not (.ident "status" .local .i32) .i32) st =
        .ok (st, .normal, some (.int 0)) := by simpa [hx] using h2
    have h3 : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 3)
        (.unary .not
          (.unary .not (.ident "status" .local .i32) .i32) .i32) st =
        .ok (st, .normal, some (.int 1)) := by
      have := gmr_eval_unary_not_i32 ctx h (fuel + 2) _ st 0 h2'
      simpa using this
    have h4 : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 4)
        (.unary .minus
          (.unary .not
            (.unary .not (.ident "status" .local .i32) .i32) .i32) .i32) st =
        .ok (st, .normal, some (.int (Val.normalize 32 (-1)))) := by
      have := gmr_eval_unary_minus_01 ctx h (fuel + 3) _ st false h3
      simpa using this
    simpa [hx] using h4

private theorem gmr_writeLValue_scalar (st : WState) (r : Ref) (ty : CTy)
    (t : OTy) (v : Val) (obj' : ObjMem)
    (hscalar : ty.isScalar = true) (hcty : ctyToOTy? ty = some t)
    (hstore : storeScalar st.obj r t v = .ok obj') :
    writeLValue { ref := r, ty := ty, bit := none } v st =
      .ok (st.setObj obj', .normal, some ()) := by
  unfold writeLValue
  simp only [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [totality_evalM_get_apply]
  dsimp only
  simp only [hscalar, hcty, hstore, EvalM.set]
  exact totality_evalM_set_apply (st.setObj obj') st

private theorem gmr_initInto_expr_do
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (r : Ref) (ty : CTy)
    (e : TExpr) (st st1 : WState) (v v' : Val) (obj' : ObjMem) (t : OTy)
    (hdo : Sealean.C.Source.Admission.initInto ctx h (fuel + 1) r ty (.expr e) =
      (do
        let v ← Sealean.C.Source.Admission.evalExpr ctx h fuel e
        let v' ← convertM ty v
        writeLValue { ref := r, ty := ty, bit := none } v' : EvalM _root_.Unit))
    (hev : Sealean.C.Source.Admission.evalExpr ctx h fuel e st =
      .ok (st1, .normal, some v))
    (hconv : CTy.convert ty v = .ok v')
    (hscalar : ty.isScalar = true) (hcty : ctyToOTy? ty = some t)
    (hstore : storeScalar st1.obj r t v' = .ok obj') :
    Sealean.C.Source.Admission.initInto ctx h (fuel + 1) r ty (.expr e) st =
      .ok (st1.setObj obj', .normal, some ()) := by
  rw [hdo]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hev]
  dsimp only
  rw [totality_evalM_bind_apply]
  have hconvM : convertM ty v = EvalM.pure v' := by
    unfold convertM
    rw [hconv]
  rw [hconvM]
  rw [ev_pure_bind_apply']
  simpa using gmr_writeLValue_scalar st1 r ty t v' obj' hscalar hcty hstore

private theorem gmr_initInto_u64
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (r : Ref) (e : TExpr)
    (st st1 : WState) (v v' : Val) (obj' : ObjMem)
    (hev : Sealean.C.Source.Admission.evalExpr ctx h fuel e st =
      .ok (st1, .normal, some v))
    (hconv : CTy.convert .u64 v = .ok v')
    (hstore : storeScalar st1.obj r .u64 v' = .ok obj') :
    Sealean.C.Source.Admission.initInto ctx h (fuel + 1) r .u64 (.expr e) st =
      .ok (st1.setObj obj', .normal, some ()) :=
  gmr_initInto_expr_do ctx h fuel r .u64 e st st1 v v' obj' .u64
    (by rw [initInto_expr_rfl]; try rfl)
    hev hconv rfl rfl hstore

private theorem gmr_initInto_ptr_u64
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (r : Ref) (e : TExpr)
    (st st1 : WState) (v v' : Val) (obj' : ObjMem)
    (hev : Sealean.C.Source.Admission.evalExpr ctx h fuel e st =
      .ok (st1, .normal, some v))
    (hconv : CTy.convert (.ptr .u64) v = .ok v')
    (hstore : storeScalar st1.obj r (.ptr .u64) v' = .ok obj') :
    Sealean.C.Source.Admission.initInto ctx h (fuel + 1) r (.ptr .u64) (.expr e) st =
      .ok (st1.setObj obj', .normal, some ()) :=
  gmr_initInto_expr_do ctx h fuel r (.ptr .u64) e st st1 v v' obj' (.ptr .u64)
    (by rw [initInto_expr_rfl]; try rfl)
    hev hconv rfl rfl hstore

private theorem gmr_initInto_ptr_ptr_i8
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (r : Ref) (e : TExpr)
    (st st1 : WState) (v v' : Val) (obj' : ObjMem)
    (hev : Sealean.C.Source.Admission.evalExpr ctx h fuel e st =
      .ok (st1, .normal, some v))
    (hconv : CTy.convert (.ptr (.ptr .i8)) v = .ok v')
    (hstore : storeScalar st1.obj r (.ptr (.ptr .i8)) v' = .ok obj') :
    Sealean.C.Source.Admission.initInto ctx h (fuel + 1) r
      (.ptr (.ptr .i8)) (.expr e) st =
      .ok (st1.setObj obj', .normal, some ()) :=
  gmr_initInto_expr_do ctx h fuel r (.ptr (.ptr .i8)) e st st1 v v' obj'
    (.ptr (.ptr .i8))
    (by rw [initInto_expr_rfl]; try rfl)
    hev hconv rfl rfl hstore

private theorem gmr_run_decl_none
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (fuel : Nat)
    (code : List Instr) (pc : Nat) (last : Option Val) (st : WState)
    (name : String) (ty : CTy) (f : Frame) (blk : Alloc)
    (h : code[pc]? = some (.decl name ty none))
    (hframe : st.frames.head? = some f)
    (hblk : st.obj.mem.block? f.block = some blk)
    (hbound : alignTo f.cursor ty.alignOf +
      ctx.initExtent st.currentUnit ty none ≤ blk.size) :
    Sealean.C.Source.Admission.runInstrsWith ctx o m (fuel + 1) code pc last st =
      Sealean.C.Source.Admission.runInstrsWith ctx o m fuel code (pc + 1) last
        (st.setTop { f with
          cursor := alignTo f.cursor ty.alignOf +
            ctx.initExtent st.currentUnit ty none,
          locals := (name, { off := alignTo f.cursor ty.alignOf, ty := ty }) ::
            f.locals }) := by
  rw [VerifyLemmas.runInstrsWith_decl ctx o m fuel code pc last name ty none h]
  have hgt : ¬ (blk.size < alignTo f.cursor ty.alignOf +
      ctx.initExtent st.currentUnit ty none) := Nat.not_lt.mpr hbound
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [totality_evalM_get_apply]
  dsimp only
  rw [hframe]
  dsimp only
  rw [hblk]
  dsimp only
  rw [if_neg hgt]
  simp only [totality_evalM_bind_apply, EvalM.bind, EvalM.set, EvalM.pure,
    totality_evalM_set_apply, totality_evalM_pure_apply]

private theorem gmr_run_decl_expr
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (fuel : Nat)
    (code : List Instr) (pc : Nat) (last : Option Val) (st : WState)
    (name : String) (ty : CTy) (init : TInit) (f : Frame) (blk : Alloc)
    (stSet stOut : WState)
    (h : code[pc]? = some (.decl name ty (some init)))
    (hframe : st.frames.head? = some f)
    (hblk : st.obj.mem.block? f.block = some blk)
    (hbound : alignTo f.cursor ty.alignOf +
      ctx.initExtent st.currentUnit ty (some init) ≤ blk.size)
    (hset : st.setTop { f with
      cursor := alignTo f.cursor ty.alignOf +
        ctx.initExtent st.currentUnit ty (some init),
      locals := (name, { off := alignTo f.cursor ty.alignOf, ty := ty }) ::
        f.locals } = stSet)
    (hinit : Sealean.C.Source.Admission.initInto ctx (machineHooks m) fuel
      { block := f.block, off := alignTo f.cursor ty.alignOf } ty init stSet =
      .ok (stOut, .normal, some ())) :
    Sealean.C.Source.Admission.runInstrsWith ctx o m (fuel + 1) code pc last st =
      Sealean.C.Source.Admission.runInstrsWith ctx o m fuel code (pc + 1) last stOut := by
  rw [VerifyLemmas.runInstrsWith_decl ctx o m fuel code pc last name ty (some init) h]
  have hgt : ¬ (blk.size < alignTo f.cursor ty.alignOf +
      ctx.initExtent st.currentUnit ty (some init)) := Nat.not_lt.mpr hbound
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [totality_evalM_get_apply]
  dsimp only
  rw [hframe]
  dsimp only
  rw [hblk]
  dsimp only
  rw [if_neg hgt]
  rw [hset]
  simp only [totality_evalM_bind_apply, EvalM.bind, EvalM.set, EvalM.pure, hinit,
    totality_evalM_set_apply, totality_evalM_pure_apply]

private theorem gmr_eval_intConst_i32_apply
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (v : Int) (st : WState) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.intConst v .i32) st =
      .ok (st, .normal, some (.int (Val.normalize 32 v))) := by
  rw [gmr_eval_intConst_i32]
  exact totality_evalM_pure_apply (Val.int (Val.normalize 32 v)) st

private theorem gmr_eval_cast_null_ptr_void
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (st : WState) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 2)
      (.cast (.ptr .void) (.intConst 0 .i32)) st =
      .ok (st, .normal, some (.ptr 0 0)) := by
  rw [evalExpr_cast_rfl ctx h (fuel + 1) (.ptr .void) (.intConst 0 .i32)]
  rw [totality_evalM_bind_apply]
  rw [gmr_eval_intConst_i32 ctx h fuel 0]
  rw [ev_pure_bind_apply']
  rfl

private theorem gmr_evalLValue_memberPtr_none_direct
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (base : TExpr) (record field : String) (offset : Nat) (ty : CTy) :
    Sealean.C.Source.Admission.evalLValue ctx h (fuel + 1)
      (.memberPtr base record field offset none none ty) =
      (do
        let p ← Sealean.C.Source.Admission.evalExpr ctx h fuel base
        match p, (none : Option Nat), (none : Option Nat) with
        | .ptr b o, some bit, some w =>
            EvalM.pure ({ ref := { block := b, off := o + offset + bit / 8 }, ty := ty, bit := some (bit % 8, w) } : Sealean.C.Source.Admission.LValue)
        | .ptr b o, _, _ =>
            EvalM.pure ({ ref := { block := b, off := o + offset }, ty := ty, bit := none } : Sealean.C.Source.Admission.LValue)
        | _, _, _ => EvalM.fail .undefinedValue :
          EvalM Sealean.C.Source.Admission.LValue) := rfl

private theorem gmr_eval_addr_memberPtr_m
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (record field : String) (fieldOff : Nat) (ty : CTy)
    (st : WState) (f : Frame) (mapBlk : Block) (mapOff : Offset)
    (hframe : st.frames.head? = some f)
    (hloc : f.local? "m" = some { off := 32, ty := .ptr (.record "map_range" 24 8) })
    (hload : loadScalar st.obj { block := f.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff)) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 3)
      (.unary .address
        (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8)))
          record field fieldOff none none ty) (.ptr ty)) st =
      .ok (st, .normal, some (.ptr mapBlk (mapOff + fieldOff))) := by
  have hbase : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1)
      (.ident "m" .local (.ptr (.record "map_range" 24 8))) st =
      .ok (st, .normal, some (.ptr mapBlk mapOff)) :=
    gmr_eval_local_scalar ctx h fuel "m" (.ptr (.record "map_range" 24 8))
      st f { off := 32, ty := .ptr (.record "map_range" 24 8) }
      (.ptr mapBlk mapOff) (.ptr (.record "map_range" 24 8))
      hframe hloc (by rfl) (by rfl) hload
  have hlv : Sealean.C.Source.Admission.evalLValue ctx h (fuel + 2)
      (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8)))
        record field fieldOff none none ty) st =
      .ok (st, .normal, some ({ ref := { block := mapBlk, off := mapOff + fieldOff }, ty := ty, bit := none } : Sealean.C.Source.Admission.LValue)) := by
    rw [gmr_evalLValue_memberPtr_none_direct ctx h (fuel + 1) _ record field fieldOff ty]
    rw [totality_evalM_bind_apply]
    unfold EvalM.bind
    rw [hbase]
    dsimp only
    rw [totality_evalM_pure_apply]
  rw [evalExpr_unary_address_rfl ctx h (fuel + 2) _ (.ptr ty)]
  dsimp only
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hlv]
  dsimp only
  rw [totality_evalM_pure_apply]

private def a2iDeclExpr (pc idx : Nat) : TExpr :=
  match a2iDeclInit pc idx with
  | some (.expr e) => e
  | _ => .intConst 0 .i32

private def gmrA2iAddrField (field : String) (fieldOff : Nat) : TExpr :=
  .unary .address
    (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8)))
      "map_range" field fieldOff none none .u64) (.ptr .u64)

private def gmrA2iNullPtrExpr : TExpr :=
  .cast (.ptr .void) (.intConst 0 .i32)

private def gmrA2iMaxConstExpr : TExpr :=
  .binary .sub
    (.binary .add
      (.binary .mul (.intConst 2147483647 .i32) (.intConst 2 .u32) .u32)
      (.intConst 1 .u32) .u32)
    (.intConst 1 .i32) .u32

private theorem gmr_a2i_init_28_0 :
    a2iDeclExpr 28 0 = gmrA2iAddrField "upper" 0 := by rfl
private theorem gmr_a2i_init_37_0 :
    a2iDeclExpr 37 0 = gmrA2iAddrField "lower" 8 := by rfl
private theorem gmr_a2i_init_46_0 :
    a2iDeclExpr 46 0 = gmrA2iAddrField "count" 16 := by rfl

private theorem gmr_a2i_init_28_1 : a2iDeclExpr 28 1 = gmrA2iNullPtrExpr := by rfl
private theorem gmr_a2i_init_37_1 : a2iDeclExpr 37 1 = gmrA2iNullPtrExpr := by rfl
private theorem gmr_a2i_init_46_1 : a2iDeclExpr 46 1 = gmrA2iNullPtrExpr := by rfl

private theorem gmr_a2i_init_28_2 :
    a2iDeclExpr 28 2 = .intConst 0 .i32 := by rfl
private theorem gmr_a2i_init_37_2 :
    a2iDeclExpr 37 2 = .intConst 0 .i32 := by rfl
private theorem gmr_a2i_init_46_2 :
    a2iDeclExpr 46 2 = .intConst 1 .i32 := by rfl

private theorem gmr_a2i_init_28_3 :
    a2iDeclExpr 28 3 = gmrA2iMaxConstExpr := by rfl
private theorem gmr_a2i_init_37_3 :
    a2iDeclExpr 37 3 = gmrA2iMaxConstExpr := by rfl

private theorem gmr_a2i_status_none_28 : a2iDeclInit 28 4 = none := by rfl
private theorem gmr_a2i_status_none_37 : a2iDeclInit 37 4 = none := by rfl
private theorem gmr_a2i_status_none_46 : a2iDeclInit 46 4 = none := by rfl

private theorem gmr_eval_max_const
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (st : WState) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 4)
      gmrA2iMaxConstExpr st =
      .ok (st, .normal,
        some (.int (Val.normalize 32 ((2147483647 * 2 + 1) - 1)))) := by
  unfold gmrA2iMaxConstExpr
  rfl

private theorem gmr_evalExpr_memberPtr_none_direct
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (base : TExpr) (record field : String) (offset : Nat) (ty : CTy) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1)
      (.memberPtr base record field offset none none ty) =
      (do
        let lv ← Sealean.C.Source.Admission.evalLValue ctx h fuel
          (.memberPtr base record field offset none none ty)
        readLValue lv : EvalM Val) := rfl

private theorem gmr_eval_memberPtr_read_u64_m
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (field : String) (fieldOff : Nat) (l : Int)
    (st : WState) (f : Frame) (mapBlk : Block) (mapOff : Offset)
    (hframe : st.frames.head? = some f)
    (hloc : f.local? "m" = some { off := 32, ty := .ptr (.record "map_range" 24 8) })
    (hload : loadScalar st.obj { block := f.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff))
    (hloadField : loadScalar st.obj { block := mapBlk, off := mapOff + fieldOff } .u64 =
      .ok (.int l)) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 3)
      (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8)))
        "map_range" field fieldOff none none .u64) st =
      .ok (st, .normal, some (.int l)) := by
  have hbase : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1)
      (.ident "m" .local (.ptr (.record "map_range" 24 8))) st =
      .ok (st, .normal, some (.ptr mapBlk mapOff)) :=
    gmr_eval_local_scalar ctx h fuel "m" (.ptr (.record "map_range" 24 8))
      st f { off := 32, ty := .ptr (.record "map_range" 24 8) }
      (.ptr mapBlk mapOff) (.ptr (.record "map_range" 24 8))
      hframe hloc (by rfl) (by rfl) hload
  have hlv : Sealean.C.Source.Admission.evalLValue ctx h (fuel + 2)
      (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8)))
        "map_range" field fieldOff none none .u64) st =
      .ok (st, .normal, some ({ ref := { block := mapBlk, off := mapOff + fieldOff }, ty := .u64, bit := none } : Sealean.C.Source.Admission.LValue)) := by
    rw [gmr_evalLValue_memberPtr_none_direct ctx h (fuel + 1) _ "map_range" field fieldOff .u64]
    rw [totality_evalM_bind_apply]
    unfold EvalM.bind
    rw [hbase]
    dsimp only
    rw [totality_evalM_pure_apply]
  rw [gmr_evalExpr_memberPtr_none_direct ctx h (fuel + 2) _ "map_range" field fieldOff .u64]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hlv]
  dsimp only
  exact readLValue_scalar st { ref := { block := mapBlk, off := mapOff + fieldOff }, ty := .u64, bit := none } .u64 (.int l) rfl rfl rfl hloadField

private def gmrA2iMaxBaseExpr : TExpr :=
  .binary .add
    (.binary .mul (.intConst 2147483647 .i32) (.intConst 2 .u32) .u32)
    (.intConst 1 .u32) .u32

private def gmrA2iMaxCountExpr : TExpr :=
  .binary .sub gmrA2iMaxBaseExpr
    (.cond
      (.binary .gt
        (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8)))
          "map_range" "lower" 8 none none .u64)
        (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8)))
          "map_range" "upper" 0 none none .u64)
        .i32)
      (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8)))
        "map_range" "lower" 8 none none .u64)
      (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8)))
        "map_range" "upper" 0 none none .u64)
      .u64)
    .u64

private theorem gmr_a2i_init_46_3 :
    a2iDeclExpr 46 3 = gmrA2iMaxCountExpr := by rfl

private theorem gmr_eval_max_base
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (st : WState) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 6)
      gmrA2iMaxBaseExpr st =
      .ok (st, .normal,
        some (.int (Val.normalize 32 (2147483647 * 2 + 1)))) := by
  unfold gmrA2iMaxBaseExpr
  rfl

private theorem probe_normalize_64_of_lt {a : Int}
    (h0 : 0 ≤ a) (h1 : a < (2 : Int) ^ 64) :
    Val.normalize 64 a = a := by
  unfold Val.normalize
  have hp : (2 : Int) ^ 64 = 18446744073709551616 := by decide
  rw [hp]
  exact Int.emod_eq_of_lt h0 (by omega)

private theorem gmr_convertFrom_u64_u64 {a : Int}
    (h0 : 0 ≤ a) (h1 : a < (2 : Int) ^ 64) :
    CTy.convertFrom .u64 .u64 (.int a) = .ok (.int a) := by
  unfold CTy.convertFrom CTy.interpret CTy.intWidth?
  simp only [Option.some.injEq]
  simp [CTy.isUnsigned, probe_normalize_64_of_lt h0 h1]

private theorem gmr_applyBin_gt_u64 (obj : ObjMem) (a b : Int)
    (ha0 : 0 ≤ a) (ha1 : a < (2 : Int) ^ 64)
    (hb0 : 0 ≤ b) (hb1 : b < (2 : Int) ^ 64) :
    applyBin obj .gt .i32 .u64 .u64 (.int a) (.int b) =
      .ok (.int (if a > b then 1 else 0)) := by
  have hcfA := gmr_convertFrom_u64_u64 ha0 ha1
  have hcfB := gmr_convertFrom_u64_u64 hb0 hb1
  have hca : CTy.commonArith .u64 .u64 = .u64 := by
    simp [CTy.commonArith, CTy.promote, CTy.rank, CTy.isInteger, CTy.isUnsigned, CTy.intLike]
  simp only [applyBin, CTy.isPointer, Bool.false_eq_true, false_or, or_self, ite_false,
    cmpOpOf, CTy.decay, hca, hcfA, hcfB]
  have hiA : Ty.interpret Ty.u64 a = a := by
    change Val.normalize 64 a = a
    exact probe_normalize_64_of_lt ha0 ha1
  have hiB : Ty.interpret Ty.u64 b = b := by
    change Val.normalize 64 b = b
    exact probe_normalize_64_of_lt hb0 hb1
  simp only [Val.compare, CTy.toTy, hiA, hiB]
  have hif : (if decide (a > b) = true then (1 : Int) else 0) =
      (if a > b then (1 : Int) else 0) := by
    by_cases hab : a > b <;> simp [hab]
  simp only [hif]

private theorem gmr_applyBin_sub_u64_u32 (obj : ObjMem) (b : Int)
    (hb0 : 0 ≤ b) (hb1 : b < (2 : Int) ^ 64) :
    applyBin obj .sub .u64 .u32 .u64 (.int 4294967295) (.int b) =
      .ok (.int (Val.normalize 64 (4294967295 - b))) := by
  have hconvL : CTy.convert .u64 (.int 4294967295) = .ok (.int 4294967295) := by
    rfl
  have hconvR : CTy.convert .u64 (.int b) = .ok (.int b) := by
    unfold CTy.convert CTy.intWidth?
    show Except.ok (Val.int (Val.normalize 64 b)) = Except.ok (Val.int b)
    rw [probe_normalize_64_of_lt hb0 hb1]
  have hca : CTy.isPointer .u32 = false := rfl
  have hci : CTy.isInteger .u32 = true := rfl
  have hcb : CTy.isPointer .u64 = false := rfl
  have harith : arithOpOf .sub = some Val.ArithOp.sub := rfl
  simp only [applyBin, hca, hci, hcb, Bool.and_false, Bool.false_and, ite_false,
    harith, hconvL, hconvR, Ty.u64, Ty.bitWidth]
  simp [Val.arith, CTy.toTy, Ty.isSigned, Ty.interpret, Ty.u64, Val.ofSigned,
    Val.normalize]
  rw [show Ty.u64.bitWidth = 64 by rfl]
  have hp : (2 : Int) ^ 64 = 18446744073709551616 := by decide
  rw [hp]

private theorem ev_bind_normal' {α β : Type} {f : EvalM α} {g : α → EvalM β}
    {st st' : WState} {a : α} (h : f st = .ok (st', .normal, some a)) :
    EvalM.bind f g st = g a st' := by
  unfold EvalM.bind
  rw [h]

private theorem gmr_eval_max_count_cond
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (st : WState) (f : Frame)
    (mapBlk : Block) (mapOff : Offset) (l u : Int)
    (hframe : st.frames.head? = some f)
    (hloc : f.local? "m" = some { off := 32, ty := .ptr (.record "map_range" 24 8) })
    (hload : loadScalar st.obj { block := f.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff))
    (hloadL : loadScalar st.obj { block := mapBlk, off := mapOff + 8 } .u64 =
      .ok (.int l))
    (hloadU : loadScalar st.obj { block := mapBlk, off := mapOff } .u64 =
      .ok (.int u))
    (hl0 : 0 ≤ l) (hl1 : l < (2 : Int) ^ 64)
    (hu0 : 0 ≤ u) (hu1 : u < (2 : Int) ^ 64) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 6)
      (.cond
        (.binary .gt
          (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8)))
            "map_range" "lower" 8 none none .u64)
          (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8)))
            "map_range" "upper" 0 none none .u64)
          .i32)
        (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8)))
          "map_range" "lower" 8 none none .u64)
        (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8)))
          "map_range" "upper" 0 none none .u64)
        .u64) st =
      .ok (st, .normal, some (.int (if l > u then l else u))) := by
  have hl4 : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 4)
      (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8)))
        "map_range" "lower" 8 none none .u64) st =
      .ok (st, .normal, some (.int l)) :=
    gmr_eval_memberPtr_read_u64_m ctx h (fuel + 1) "lower" 8 l st f mapBlk mapOff
      hframe hloc hload hloadL
  have hu4 : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 4)
      (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8)))
        "map_range" "upper" 0 none none .u64) st =
      .ok (st, .normal, some (.int u)) :=
    gmr_eval_memberPtr_read_u64_m ctx h (fuel + 1) "upper" 0 u st f mapBlk mapOff
      hframe hloc hload hloadU
  have hcond : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 5)
      (.binary .gt
        (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8)))
          "map_range" "lower" 8 none none .u64)
        (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8)))
          "map_range" "upper" 0 none none .u64)
        .i32) st =
      .ok (st, .normal, some (.int (if l > u then 1 else 0))) := by
    rw [totality_evalExpr_binary ctx h (fuel + 4) .gt _ _ .i32]
    rw [totality_evalM_bind_apply]
    rw [ev_bind_normal' hl4]
    dsimp only
    rw [totality_evalM_bind_apply]
    rw [ev_bind_normal' hu4]
    rw [totality_evalM_bind_apply]
    unfold EvalM.bind
    rw [totality_evalM_get_apply]
    dsimp only
    simp only [TExpr.ty]
    rw [gmr_applyBin_gt_u64 st.obj l u hl0 hl1 hu0 hu1]
    rfl
  rw [totality_evalExpr_cond ctx h (fuel + 5) _ _ _ .u64]
  rw [totality_evalM_bind_apply]
  rw [ev_bind_normal' hcond]
  rw [gmr_truthy_int]
  rw [totality_evalM_bind_apply]
  rw [ev_pure_bind_apply']
  have hl5 : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 5)
      (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8)))
        "map_range" "lower" 8 none none .u64) st =
      .ok (st, .normal, some (.int l)) :=
    gmr_eval_memberPtr_read_u64_m ctx h (fuel + 2) "lower" 8 l st f mapBlk mapOff
      hframe hloc hload hloadL
  have hu5 : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 5)
      (.memberPtr (.ident "m" .local (.ptr (.record "map_range" 24 8)))
        "map_range" "upper" 0 none none .u64) st =
      .ok (st, .normal, some (.int u)) :=
    gmr_eval_memberPtr_read_u64_m ctx h (fuel + 2) "upper" 0 u st f mapBlk mapOff
      hframe hloc hload hloadU
  have hcvL : CTy.convert .u64 (.int l) = .ok (.int l) := by
    unfold CTy.convert CTy.intWidth?
    dsimp only
    rw [probe_normalize_64_of_lt hl0 hl1]
  have hcvU : CTy.convert .u64 (.int u) = .ok (.int u) := by
    unfold CTy.convert CTy.intWidth?
    dsimp only
    rw [probe_normalize_64_of_lt hu0 hu1]
  by_cases hlu : l > u
  · have hdec : decide ((if l > u then (1 : Int) else 0) ≠ 0) = true := by
      simp [hlu]
    rw [hdec]
    simp only [if_true]
    rw [totality_evalM_bind_apply]
    rw [ev_bind_normal' hl5]
    have hconvM : convertM .u64 (.int l) = EvalM.pure (.int l) := by
      unfold convertM; rw [hcvL]
    rw [hconvM]
    rw [totality_evalM_pure_apply]
    simp [hlu]
  · have hdec : decide ((if l > u then (1 : Int) else 0) ≠ 0) = false := by
      simp [hlu]
    rw [hdec]
    simp only [Bool.false_eq_true, if_false]
    rw [totality_evalM_bind_apply]
    rw [ev_bind_normal' hu5]
    have hconvM : convertM .u64 (.int u) = EvalM.pure (.int u) := by
      unfold convertM; rw [hcvU]
    rw [hconvM]
    rw [totality_evalM_pure_apply]
    simp [hlu]

private theorem gmr_eval_max_count_expr
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (st : WState) (f : Frame)
    (mapBlk : Block) (mapOff : Offset) (l u : Int)
    (hframe : st.frames.head? = some f)
    (hloc : f.local? "m" = some { off := 32, ty := .ptr (.record "map_range" 24 8) })
    (hload : loadScalar st.obj { block := f.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff))
    (hloadL : loadScalar st.obj { block := mapBlk, off := mapOff + 8 } .u64 =
      .ok (.int l))
    (hloadU : loadScalar st.obj { block := mapBlk, off := mapOff } .u64 =
      .ok (.int u))
    (hl0 : 0 ≤ l) (hl1 : l < (2 : Int) ^ 64)
    (hu0 : 0 ≤ u) (hu1 : u < (2 : Int) ^ 64) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 7)
      gmrA2iMaxCountExpr st =
      .ok (st, .normal, some (.int (Val.normalize 64
        (4294967295 - (if l > u then l else u))))) := by
  have hbase : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 6)
      gmrA2iMaxBaseExpr st =
      .ok (st, .normal, some (.int (Val.normalize 32 (2147483647 * 2 + 1)))) :=
    gmr_eval_max_base ctx h fuel st
  have hcond := gmr_eval_max_count_cond ctx h fuel st f mapBlk mapOff l u
    hframe hloc hload hloadL hloadU hl0 hl1 hu0 hu1
  unfold gmrA2iMaxCountExpr
  rw [totality_evalExpr_binary ctx h (fuel + 6) .sub _ _ .u64]
  rw [totality_evalM_bind_apply]
  rw [ev_bind_normal' hbase]
  dsimp only
  rw [totality_evalM_bind_apply]
  rw [ev_bind_normal' hcond]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [totality_evalM_get_apply]
  dsimp only
  have hbaseVal : Val.normalize 32 (2147483647 * 2 + 1) = 4294967295 := by
    decide
  have hsel0 : 0 ≤ (if l > u then l else u) := by
    by_cases hlu : l > u <;> simp [hlu] <;> omega
  have hsel1 : (if l > u then l else u) < (2 : Int) ^ 64 := by
    by_cases hlu : l > u <;> simp [hlu] <;> omega
  rw [hbaseVal]
  simp only [TExpr.ty, gmrA2iMaxBaseExpr]
  rw [gmr_applyBin_sub_u64_u32 st.obj (if l > u then l else u) hsel0 hsel1]
  rfl

private theorem normalize_64_bounds (x : Int) :
    0 ≤ Val.normalize 64 x ∧ Val.normalize 64 x < (2 : Int) ^ 64 := by
  unfold Val.normalize
  have hp : (2 : Int) ^ 64 = 18446744073709551616 := by decide
  constructor
  · exact Int.emod_nonneg x (by decide)
  · rw [hp]
    exact Int.emod_lt_of_pos x (by decide)

private theorem gmr_storeSlot_shape
    (st : WState) (b : Block) (off : Offset) (t : OTy) (c : Chunk) (v : Val)
    (blk : Alloc) (hsize : blk.size = 84) (hwr : blk.writable = fun _ => true)
    (hc : chunkOf? t = some c)
    (hblk : st.obj.mem.blocks b = some blk)
    (hbound : off + c.size ≤ 84) (halign : off % c.align = 0) :
    ∃ obj', storeScalar st.obj { block := b, off := off } t v = .ok obj' ∧
      obj'.mem.next = st.obj.mem.next ∧
      (∀ x, x ≠ b → obj'.mem.blocks x = st.obj.mem.blocks x) ∧
      ∃ blk', obj'.mem.blocks b = some blk' ∧ blk'.size = 84 ∧
        blk'.writable = fun _ => true := by
  have hbound' : off + c.size ≤ blk.size := by rw [hsize]; exact hbound
  have hw : blk.canWrite off c.size = true := by
    simp [Alloc.canWrite, hwr]
  obtain ⟨obj', hstore, hother, hnext⟩ :=
    totality_storeScalar_ok_of (m := st.obj) (r := { block := b, off := off })
      (t := t) (v := v) hc hblk hbound' halign hw
  obtain ⟨blk0, c0, hblk0, blk', hblk', hsize', hwr'⟩ :=
    totality_storeScalar_block_shape hstore
  have hblk0eq : blk0 = blk := Option.some.inj (hblk0.symm.trans hblk)
  subst hblk0eq
  exact ⟨obj', hstore, hnext, hother, blk', hblk',
    by rw [hsize', hsize], by rw [hwr', hwr]⟩

private theorem gmr_a2i_init_n_field
    (ctx : ExecCtx) (m : Machine) (fuel : Nat)
    (st : WState) (f : Frame) (field : String) (fieldOff : Nat)
    (mapBlk : Block) (mapOff : Offset) (blk : Alloc)
    (hframe : st.frames.head? = some f)
    (hloc : f.local? "m" = some { off := 32, ty := .ptr (.record "map_range" 24 8) })
    (hload : loadScalar st.obj { block := f.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff))
    (hblk : st.obj.mem.blocks f.block = some blk)
    (hsize : blk.size = 84) (hwr : blk.writable = fun _ => true) :
    ∃ obj',
      storeScalar st.obj { block := f.block, off := 48 } (.ptr .u64)
        (.ptr mapBlk (mapOff + fieldOff)) = .ok obj' ∧
      Sealean.C.Source.Admission.initInto ctx (machineHooks m) (fuel + 4)
      { block := f.block, off := 48 } (.ptr .u64)
      (.expr (gmrA2iAddrField field fieldOff)) st =
      .ok (st.setObj obj', .normal, some ()) ∧
      obj'.mem.next = st.obj.mem.next ∧
      (∀ x, x ≠ f.block → obj'.mem.blocks x = st.obj.mem.blocks x) ∧
      ∃ blk', obj'.mem.blocks f.block = some blk' ∧ blk'.size = 84 ∧
        blk'.writable = fun _ => true := by
  have hev : Sealean.C.Source.Admission.evalExpr ctx (machineHooks m) (fuel + 3)
      (gmrA2iAddrField field fieldOff) st =
      .ok (st, .normal, some (.ptr mapBlk (mapOff + fieldOff))) :=
    gmr_eval_addr_memberPtr_m ctx (machineHooks m) fuel "map_range" field fieldOff
      .u64 st f mapBlk mapOff hframe hloc hload
  obtain ⟨obj', hstore, hnext, hother, blk', hblk', hsize', hwr'⟩ :=
    gmr_storeSlot_shape st f.block 48 (.ptr .u64) .ptr (.ptr mapBlk (mapOff + fieldOff))
      blk hsize hwr rfl hblk (by decide) (by decide)
  have hinit := gmr_initInto_ptr_u64 ctx (machineHooks m) (fuel + 3)
    { block := f.block, off := 48 } (gmrA2iAddrField field fieldOff) st st
    (.ptr mapBlk (mapOff + fieldOff)) (.ptr mapBlk (mapOff + fieldOff)) obj'
    hev rfl hstore
  exact ⟨obj', hstore, hinit, hnext, hother, blk', hblk', hsize', hwr'⟩

private theorem gmr_a2i_init_endp
    (ctx : ExecCtx) (m : Machine) (fuel : Nat)
    (st : WState) (f : Frame) (blk : Alloc)
    (hblk : st.obj.mem.blocks f.block = some blk)
    (hsize : blk.size = 84) (hwr : blk.writable = fun _ => true) :
    ∃ obj',
      storeScalar st.obj { block := f.block, off := 56 } (.ptr (.ptr .i8))
        (.ptr 0 0) = .ok obj' ∧
      Sealean.C.Source.Admission.initInto ctx (machineHooks m) (fuel + 3)
      { block := f.block, off := 56 } (.ptr (.ptr .i8))
      (.expr gmrA2iNullPtrExpr) st =
      .ok (st.setObj obj', .normal, some ()) ∧
      obj'.mem.next = st.obj.mem.next ∧
      (∀ x, x ≠ f.block → obj'.mem.blocks x = st.obj.mem.blocks x) ∧
      ∃ blk', obj'.mem.blocks f.block = some blk' ∧ blk'.size = 84 ∧
        blk'.writable = fun _ => true := by
  have hev : Sealean.C.Source.Admission.evalExpr ctx (machineHooks m) (fuel + 2)
      gmrA2iNullPtrExpr st = .ok (st, .normal, some (.ptr 0 0)) :=
    gmr_eval_cast_null_ptr_void ctx (machineHooks m) fuel st
  obtain ⟨obj', hstore, hnext, hother, blk', hblk', hsize', hwr'⟩ :=
    gmr_storeSlot_shape st f.block 56 (.ptr (.ptr .i8)) .ptr (.ptr 0 0)
      blk hsize hwr rfl hblk (by decide) (by decide)
  have hinit := gmr_initInto_ptr_ptr_i8 ctx (machineHooks m) (fuel + 2)
    { block := f.block, off := 56 } gmrA2iNullPtrExpr st st
    (.ptr 0 0) (.ptr 0 0) obj' hev rfl hstore
  exact ⟨obj', hstore, hinit, hnext, hother, blk', hblk', hsize', hwr'⟩

private theorem gmr_a2i_init_min
    (ctx : ExecCtx) (m : Machine) (fuel : Nat)
    (st : WState) (f : Frame) (c : Int) (blk : Alloc)
    (hkeep32 : Val.normalize 32 c = c)
    (hkeep64 : Val.normalize 64 c = c)
    (hblk : st.obj.mem.blocks f.block = some blk)
    (hsize : blk.size = 84) (hwr : blk.writable = fun _ => true) :
    ∃ obj',
      storeScalar st.obj { block := f.block, off := 64 } .u64 (.int c) = .ok obj' ∧
      Sealean.C.Source.Admission.initInto ctx (machineHooks m) (fuel + 2)
      { block := f.block, off := 64 } .u64
      (.expr (.intConst c .i32)) st =
      .ok (st.setObj obj', .normal, some ()) ∧
      obj'.mem.next = st.obj.mem.next ∧
      (∀ x, x ≠ f.block → obj'.mem.blocks x = st.obj.mem.blocks x) ∧
      ∃ blk', obj'.mem.blocks f.block = some blk' ∧ blk'.size = 84 ∧
        blk'.writable = fun _ => true := by
  have hev : Sealean.C.Source.Admission.evalExpr ctx (machineHooks m) (fuel + 1)
      (.intConst c .i32) st = .ok (st, .normal, some (.int c)) := by
    have := gmr_eval_intConst_i32_apply ctx (machineHooks m) fuel c st
    simpa [hkeep32] using this
  have hconv : CTy.convert .u64 (.int c) = .ok (.int c) := by
    unfold CTy.convert CTy.intWidth?
    dsimp only
    rw [hkeep64]
  obtain ⟨obj', hstore, hnext, hother, blk', hblk', hsize', hwr'⟩ :=
    gmr_storeSlot_shape st f.block 64 .u64 .u64 (.int c)
      blk hsize hwr rfl hblk (by decide) (by decide)
  have hinit := gmr_initInto_u64 ctx (machineHooks m) (fuel + 1)
    { block := f.block, off := 64 } (.intConst c .i32) st st
    (.int c) (.int c) obj' hev hconv hstore
  exact ⟨obj', hstore, hinit, hnext, hother, blk', hblk', hsize', hwr'⟩

private theorem gmr_a2i_init_max_const
    (ctx : ExecCtx) (m : Machine) (fuel : Nat)
    (st : WState) (f : Frame) (blk : Alloc)
    (hblk : st.obj.mem.blocks f.block = some blk)
    (hsize : blk.size = 84) (hwr : blk.writable = fun _ => true) :
    ∃ obj',
      storeScalar st.obj { block := f.block, off := 72 } .u64
        (.int 4294967294) = .ok obj' ∧
      Sealean.C.Source.Admission.initInto ctx (machineHooks m) (fuel + 5)
      { block := f.block, off := 72 } .u64
      (.expr gmrA2iMaxConstExpr) st =
      .ok (st.setObj obj', .normal, some ()) ∧
      obj'.mem.next = st.obj.mem.next ∧
      (∀ x, x ≠ f.block → obj'.mem.blocks x = st.obj.mem.blocks x) ∧
      ∃ blk', obj'.mem.blocks f.block = some blk' ∧ blk'.size = 84 ∧
        blk'.writable = fun _ => true := by
  have hnorm : Val.normalize 32 ((2147483647 * 2 + 1) - 1) = 4294967294 := by decide
  have hev : Sealean.C.Source.Admission.evalExpr ctx (machineHooks m) (fuel + 4)
      gmrA2iMaxConstExpr st = .ok (st, .normal, some (.int 4294967294)) := by
    have h := gmr_eval_max_const ctx (machineHooks m) fuel st
    rw [hnorm] at h
    exact h
  have hconv : CTy.convert .u64 (.int 4294967294) = .ok (.int 4294967294) := by
    unfold CTy.convert CTy.intWidth?
    dsimp only
    have h0 : 0 ≤ (4294967294 : Int) := by decide
    have h1 : (4294967294 : Int) < (2 : Int) ^ 64 := by decide
    rw [probe_normalize_64_of_lt h0 h1]
  obtain ⟨obj', hstore, hnext, hother, blk', hblk', hsize', hwr'⟩ :=
    gmr_storeSlot_shape st f.block 72 .u64 .u64 (.int 4294967294)
      blk hsize hwr rfl hblk (by decide) (by decide)
  have hinit := gmr_initInto_u64 ctx (machineHooks m) (fuel + 4)
    { block := f.block, off := 72 } gmrA2iMaxConstExpr st st
    (.int 4294967294) (.int 4294967294) obj' hev hconv hstore
  exact ⟨obj', hstore, hinit, hnext, hother, blk', hblk', hsize', hwr'⟩

private theorem gmr_a2i_init_max_count
    (ctx : ExecCtx) (m : Machine) (fuel : Nat)
    (st : WState) (f : Frame) (mapBlk : Block) (mapOff : Offset) (l u : Int)
    (blk : Alloc)
    (hframe : st.frames.head? = some f)
    (hloc : f.local? "m" = some { off := 32, ty := .ptr (.record "map_range" 24 8) })
    (hload : loadScalar st.obj { block := f.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff))
    (hloadL : loadScalar st.obj { block := mapBlk, off := mapOff + 8 } .u64 =
      .ok (.int l))
    (hloadU : loadScalar st.obj { block := mapBlk, off := mapOff } .u64 =
      .ok (.int u))
    (hl0 : 0 ≤ l) (hl1 : l < (2 : Int) ^ 64)
    (hu0 : 0 ≤ u) (hu1 : u < (2 : Int) ^ 64)
    (hblk : st.obj.mem.blocks f.block = some blk)
    (hsize : blk.size = 84) (hwr : blk.writable = fun _ => true) :
    ∃ obj',
      storeScalar st.obj { block := f.block, off := 72 } .u64
        (.int (Val.normalize 64 (4294967295 - (if l > u then l else u)))) =
        .ok obj' ∧
      Sealean.C.Source.Admission.initInto ctx (machineHooks m) (fuel + 8)
      { block := f.block, off := 72 } .u64
      (.expr gmrA2iMaxCountExpr) st =
      .ok (st.setObj obj', .normal, some ()) ∧
      obj'.mem.next = st.obj.mem.next ∧
      (∀ x, x ≠ f.block → obj'.mem.blocks x = st.obj.mem.blocks x) ∧
      ∃ blk', obj'.mem.blocks f.block = some blk' ∧ blk'.size = 84 ∧
        blk'.writable = fun _ => true := by
  have hev : Sealean.C.Source.Admission.evalExpr ctx (machineHooks m) (fuel + 7)
      gmrA2iMaxCountExpr st =
      .ok (st, .normal, some (.int (Val.normalize 64
        (4294967295 - (if l > u then l else u))))) :=
    gmr_eval_max_count_expr ctx (machineHooks m) fuel st f mapBlk mapOff l u
      hframe hloc hload hloadL hloadU hl0 hl1 hu0 hu1
  obtain ⟨hval0, hval1⟩ :=
    normalize_64_bounds (4294967295 - (if l > u then l else u))
  have hconv : CTy.convert .u64 (.int (Val.normalize 64
      (4294967295 - (if l > u then l else u)))) =
      .ok (.int (Val.normalize 64 (4294967295 - (if l > u then l else u)))) := by
    unfold CTy.convert CTy.intWidth?
    dsimp only
    rw [probe_normalize_64_of_lt hval0 hval1]
  obtain ⟨obj', hstore, hnext, hother, blk', hblk', hsize', hwr'⟩ :=
    gmr_storeSlot_shape st f.block 72 .u64 .u64
      (.int (Val.normalize 64 (4294967295 - (if l > u then l else u))))
      blk hsize hwr rfl hblk (by decide) (by decide)
  have hinit := gmr_initInto_u64 ctx (machineHooks m) (fuel + 7)
    { block := f.block, off := 72 } gmrA2iMaxCountExpr st st
    (.int (Val.normalize 64 (4294967295 - (if l > u then l else u))))
    (.int (Val.normalize 64 (4294967295 - (if l > u then l else u))))
    obj' hev hconv hstore
  exact ⟨obj', hstore, hinit, hnext, hother, blk', hblk', hsize', hwr'⟩

/-! ### PC28 a2i statement-expression condition infrastructure -/

private def gmrA2iCodeW (pc : Nat) : List Instr :=
  .enterScope :: (gmrA2iCode pc ++ [.exitScope])

private theorem gmr_a2i28_decl_name_0 : a2iDeclName 28 0 = "n_" := by rfl
private theorem gmr_a2i28_decl_name_1 : a2iDeclName 28 1 = "endp_" := by rfl
private theorem gmr_a2i28_decl_name_2 : a2iDeclName 28 2 = "min_" := by rfl
private theorem gmr_a2i28_decl_name_3 : a2iDeclName 28 3 = "max_" := by rfl
private theorem gmr_a2i28_decl_name_4 : a2iDeclName 28 4 = "status" := by rfl

private theorem gmr_a2i28_decl_ty_0 : a2iDeclTy 28 0 = .ptr .u64 := by rfl
private theorem gmr_a2i28_decl_ty_1 : a2iDeclTy 28 1 = .ptr (.ptr .i8) := by rfl
private theorem gmr_a2i28_decl_ty_2 : a2iDeclTy 28 2 = .u64 := by rfl
private theorem gmr_a2i28_decl_ty_3 : a2iDeclTy 28 3 = .u64 := by rfl
private theorem gmr_a2i28_decl_ty_4 : a2iDeclTy 28 4 = .i32 := by rfl

private theorem gmr_a2i28_decl_init_0 :
    a2iDeclInit 28 0 = some (.expr (gmrA2iAddrField "upper" 0)) := by rfl
private theorem gmr_a2i28_decl_init_1 :
    a2iDeclInit 28 1 = some (.expr gmrA2iNullPtrExpr) := by rfl
private theorem gmr_a2i28_decl_init_2 :
    a2iDeclInit 28 2 = some (.expr (.intConst 0 .i32)) := by rfl
private theorem gmr_a2i28_decl_init_3 :
    a2iDeclInit 28 3 = some (.expr gmrA2iMaxConstExpr) := by rfl
private theorem gmr_a2i28_decl_init_4 : a2iDeclInit 28 4 = none := by rfl

private def gmrA2iCallExprK (k : Nat) : TExpr :=
  .call (.ident "strtou_noneg" .func
      (.func .u64 [(.ptr .i8), (.ptr (.ptr .i8)), .i32, .u64, .u64, (.ptr .i32)] false))
    [(.subscript (.ident "argv" .local (.ptr (.ptr .i8)))
        (.binary .add (.ident "i" .local .i32) (.intConst (k : Int) .i32) .i32) (.ptr .i8)),
     (.cast (.ptr (.ptr .i8)) (.ident "endp_" .local (.ptr (.ptr .i8)))),
     (.intConst 0 .i32),
     (.ident "min_" .local .u64),
     (.ident "max_" .local .u64),
     (.unary .address (.ident "status" .local .i32) (.ptr .i32))]
    .direct .u64

private def gmrA2i28CallExpr : TExpr := gmrA2iCallExprK 0

private theorem gmr_a2i28_eval_5 :
    a2iEvalAt 28 5 =
      .assign .assign
        (.unary .indirection (.ident "n_" .local (.ptr .u64)) .u64)
        gmrA2i28CallExpr .u64 := by rfl

private theorem gmr_a2i28_jf_6 :
    a2iJfCondAt 28 6 =
      .binary .ne (.ident "status" .local .i32) (.intConst 0 .i32) .i32 := by rfl
private theorem gmr_a2i28_jf_pc_6 : a2iJfPcAt 28 6 = 8 := by rfl

private theorem gmr_a2i28_eval_7 :
    a2iEvalAt 28 7 =
      .assign .assign
        (.unary .indirection
          (.call (.ident "__errno_location" .libFunc
            (.func (.ptr .i32) [] false)) [] .direct (.ptr .i32)) .i32)
        (.ident "status" .local .i32) .i32 := by rfl

private theorem gmr_a2i28_eval_9 :
    a2iEvalAt 28 9 =
      .unary .minus
        (.unary .not (.unary .not (.ident "status" .local .i32) .i32) .i32) .i32 := by rfl

private theorem gmr_a2i28_jfCond :
    gmrJfCond 28 =
      .binary .eq
        (.stmtExpr (gmrA2iBody 28) (gmrA2iVal 28) (gmrA2iTy 28))
        (.unary .minus (.intConst 1 .i32) .i32) .i32 := by rfl

private theorem gmr_a2i28_w_0 :
    (gmrA2iCodeW 28)[0]? = some .enterScope := by rfl
private theorem gmr_a2i28_w_1 :
    (gmrA2iCodeW 28)[1]? = some (.decl (a2iDeclName 28 0)
      (a2iDeclTy 28 0) (a2iDeclInit 28 0)) := by rfl
private theorem gmr_a2i28_w_2 :
    (gmrA2iCodeW 28)[2]? = some (.decl (a2iDeclName 28 1)
      (a2iDeclTy 28 1) (a2iDeclInit 28 1)) := by rfl
private theorem gmr_a2i28_w_3 :
    (gmrA2iCodeW 28)[3]? = some (.decl (a2iDeclName 28 2)
      (a2iDeclTy 28 2) (a2iDeclInit 28 2)) := by rfl
private theorem gmr_a2i28_w_4 :
    (gmrA2iCodeW 28)[4]? = some (.decl (a2iDeclName 28 3)
      (a2iDeclTy 28 3) (a2iDeclInit 28 3)) := by rfl
private theorem gmr_a2i28_w_5 :
    (gmrA2iCodeW 28)[5]? = some (.decl (a2iDeclName 28 4)
      (a2iDeclTy 28 4) (a2iDeclInit 28 4)) := by rfl
private theorem gmr_a2i28_w_6 :
    (gmrA2iCodeW 28)[6]? = some (.eval (a2iEvalAt 28 5)) := by rfl
private theorem gmr_a2i28_w_7 :
    (gmrA2iCodeW 28)[7]? = some (.jumpIfFalse (a2iJfCondAt 28 6) (a2iJfPcAt 28 6)) := by rfl
private theorem gmr_a2i28_w_8 :
    (gmrA2iCodeW 28)[8]? = some (.eval (a2iEvalAt 28 7)) := by rfl
private theorem gmr_a2i28_w_9 :
    (gmrA2iCodeW 28)[9]? = some .nop := by rfl
private theorem gmr_a2i28_w_10 :
    (gmrA2iCodeW 28)[10]? = some (.eval (a2iEvalAt 28 9)) := by rfl
private theorem gmr_a2i28_w_11 :
    (gmrA2iCodeW 28)[11]? = some .exitScope := by rfl

private theorem gmr_normalize64_idem (x : Int) :
    Val.normalize 64 (Val.normalize 64 x) = Val.normalize 64 x := by
  unfold Val.normalize
  have hpow : (2 : Int) ^ 64 = 18446744073709551616 := by decide
  rw [hpow]
  exact Int.emod_eq_of_lt (Int.emod_nonneg x (by decide)) (Int.emod_lt_of_pos x (by decide))

private theorem gmr_signedValue_32_bounds (x : Int) :
    -((2 : Int) ^ 31) ≤ Val.signedValue 32 x ∧ Val.signedValue 32 x < (2 : Int) ^ 31 := by
  unfold Val.signedValue Val.normalize
  dsimp only
  have hp32 : (2 : Int) ^ 32 = 4294967296 := by decide
  have hp31 : (2 : Int) ^ 31 = 2147483648 := by decide
  rw [hp32, hp31]
  have h0 : 0 ≤ x % 4294967296 :=
    Int.emod_nonneg x (by decide : (4294967296 : Int) ≠ 0)
  have h1 : x % 4294967296 < 4294967296 :=
    Int.emod_lt_of_pos x (by decide : (0 : Int) < 4294967296)
  by_cases h : x % 4294967296 < 2147483648
  · rw [if_pos h]
    exact ⟨by omega, h⟩
  · rw [if_neg h]
    exact ⟨by omega, by omega⟩

private theorem gmr_decode_i32_int_bounds (cells : List MemVal) {z : Int}
    (h : Chunk.decode .i32 cells = .int z) :
    -((2 : Int) ^ 31) ≤ z ∧ z < (2 : Int) ^ 31 := by
  unfold Chunk.decode at h
  cases hd : Chunk.decodeBytes cells with
  | none => simp [hd] at h
  | some x =>
      simp only [hd] at h
      injection h with hz
      subst hz
      unfold Chunk.interpret
      simp only [Chunk.signed, Chunk.size, if_true]
      exact gmr_signedValue_32_bounds x

private theorem gmr_loadScalar_i32_bounds {obj : ObjMem} {r : Ref} {z : Int}
    (h : loadScalar obj r .i32 = .ok (.int z)) :
    -((2 : Int) ^ 31) ≤ z ∧ z < (2 : Int) ^ 31 := by
  unfold loadScalar at h
  simp only [chunkOf?] at h
  unfold Mem.load at h
  simp only [Chunk.size, Chunk.align] at h
  cases hb : obj.mem.blocks r.block with
  | none => simp [hb] at h
  | some blk =>
      simp only [hb] at h
      by_cases hgt : r.off + 4 > blk.size
      · have hfalse : False := by simpa [hgt] using h
        exact hfalse.elim
      · simp [hgt] at h
        by_cases hmod : r.off % 4 ≠ 0
        · have hfalse : False := by simpa [hmod] using h
          exact hfalse.elim
        · have hmod0 : r.off % 4 = 0 := by
            by_cases hz : r.off % 4 = 0
            · exact hz
            · exact absurd hz hmod
          simp [hmod0] at h
          by_cases hany : ∃ x, x < 4 ∧ (blk.data (r.off + x) == MemVal.undef) = true
          · simp [hany] at h
          · simp [hany] at h
            exact gmr_decode_i32_int_bounds _ h

private theorem gmr_convertFrom_i32_i32_canon {a : Int}
    (h0 : 0 ≤ a) (h1 : a < (2 : Int) ^ 32) :
    CTy.convertFrom .i32 .i32 (.int a) = .ok (.int a) := by
  have hp32 : (2 : Int) ^ 32 = 4294967296 := by decide
  have hp31 : (2 : Int) ^ 31 = 2147483648 := by decide
  have hnorma : Val.normalize 32 a = a := by
    unfold Val.normalize
    rw [hp32]
    exact Int.emod_eq_of_lt h0 (by omega)
  unfold CTy.convertFrom CTy.interpret CTy.intWidth?
  show Except.ok (Val.int (Val.normalize 32 (Val.signedValue 32 a))) =
    Except.ok (Val.int a)
  unfold Val.signedValue
  dsimp only
  rw [hnorma, hp31, hp32]
  by_cases ha : a < 2147483648
  · rw [if_pos ha]
    exact congrArg (fun z => Except.ok (Val.int z)) hnorma
  · rw [if_neg ha]
    have h := Int.add_emod (a - 4294967296) 4294967296 4294967296
    have hNd : (4294967296 : Int) % 4294967296 = 0 := Int.emod_self
    have hleft : a - 4294967296 + 4294967296 = a := by omega
    rw [hleft, hNd, Int.add_zero] at h
    have hmodN : ((a - 4294967296) % 4294967296) % 4294967296 =
        (a - 4294967296) % 4294967296 :=
      Int.emod_eq_of_lt (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))
    rw [hmodN] at h
    rw [Int.emod_eq_of_lt h0 (by omega)] at h
    have hgoal : Val.normalize 32 (a - 4294967296) = a := by
      unfold Val.normalize
      rw [hp32]
      exact h.symm
    exact congrArg (fun z => Except.ok (Val.int z)) hgoal

private theorem gmr_applyBin_eq_i32 (obj : ObjMem) (a b : Int)
    (ha0 : 0 ≤ a) (ha1 : a < (2 : Int) ^ 32)
    (hb0 : 0 ≤ b) (hb1 : b < (2 : Int) ^ 32) :
    applyBin obj .eq .i32 .i32 .i32 (.int a) (.int b) =
      .ok (.int (if a = b then 1 else 0)) := by
  have hca : CTy.commonArith .i32 .i32 = .i32 := by
    simp [CTy.commonArith, CTy.promote, CTy.rank, CTy.isInteger, CTy.isUnsigned, CTy.intLike]
  have hcfA := gmr_convertFrom_i32_i32_canon ha0 ha1
  have hcfB := gmr_convertFrom_i32_i32_canon hb0 hb1
  simp only [applyBin, CTy.isPointer, Bool.false_eq_true, false_or, or_self, ite_false,
    cmpOpOf, CTy.decay, hca, hcfA, hcfB]
  simp only [Val.compare, CTy.toTy]
  have hif : (if decide (a = b) = true then (1 : Int) else 0) =
      (if a = b then (1 : Int) else 0) := by
    by_cases hab : a = b <;> simp [hab]
  simp only [hif]

private theorem gmr_applyBin_ne_i32_signed (obj : ObjMem) (a b : Int)
    (ha0 : -((2 : Int) ^ 31) ≤ a) (ha1 : a < (2 : Int) ^ 31)
    (hb0 : -((2 : Int) ^ 31) ≤ b) (hb1 : b < (2 : Int) ^ 31) :
    applyBin obj .ne .i32 .i32 .i32 (.int a) (.int b) =
      .ok (.int (if a ≠ b then 1 else 0)) := by
  have hca : CTy.commonArith .i32 .i32 = .i32 := by
    simp [CTy.commonArith, CTy.promote, CTy.rank, CTy.isInteger, CTy.isUnsigned, CTy.intLike]
  have hcfa := gmr_convertFrom_i32_i32 ha0 ha1
  have hcfb := gmr_convertFrom_i32_i32 hb0 hb1
  simp only [applyBin, CTy.isPointer, Bool.false_eq_true, false_or, or_self, ite_false,
    cmpOpOf, CTy.decay, hca, hcfa, hcfb]
  simp only [Val.compare, CTy.toTy]
  have hnorm : ∀ x y : Int, -((2 : Int) ^ 31) ≤ x → x < (2 : Int) ^ 31 →
      -((2 : Int) ^ 31) ≤ y → y < (2 : Int) ^ 31 →
      Val.normalize 32 x = Val.normalize 32 y → x = y := by
    intro x y hx0 hx1 hy0 hy1 heq
    have hx := probe_signedValue_32 hx0 hx1
    have hy := probe_signedValue_32 hy0 hy1
    rw [← hx, ← hy, heq]
  have hif : (if decide (Val.normalize 32 a ≠ Val.normalize 32 b) = true then
      (1 : Int) else 0) = (if a ≠ b then (1 : Int) else 0) := by
    by_cases hab : a = b
    · subst hab; simp
    · have hne : Val.normalize 32 a ≠ Val.normalize 32 b := by
        intro heq; exact hab (hnorm a b ha0 ha1 hb0 hb1 heq)
      simp [hab, hne]
  simp only [hif]

private theorem gmr_applyBin_add_i32_zero (obj : ObjMem) (a : Int)
    (ha0 : 0 ≤ a) (ha1 : a < (2 : Int) ^ 31) :
    applyBin obj .add .i32 .i32 .i32 (.int a) (.int 0) = .ok (.int a) := by
  have hca32 : (2 : Int) ^ 32 = 4294967296 := by decide
  have hca31 : (2 : Int) ^ 31 = 2147483648 := by decide
  have ha32 : a < (2 : Int) ^ 32 := by omega
  have hnorma : Val.normalize 32 a = a := by
    unfold Val.normalize
    rw [hca32]
    exact Int.emod_eq_of_lt ha0 (by omega)
  have hconvA : CTy.convert .i32 (.int a) = .ok (.int a) := by
    unfold CTy.convert CTy.intWidth?
    show Except.ok (Val.int (Val.normalize 32 a)) = Except.ok (Val.int a)
    rw [hnorma]
  have hconvB : CTy.convert .i32 (.int 0) = .ok (.int 0) := by
    unfold CTy.convert CTy.intWidth?
    show Except.ok (Val.int (Val.normalize 32 0)) = Except.ok (Val.int 0)
    decide
  have hfits : Val.fitsSigned 32 a = true := by
    unfold Val.fitsSigned Val.signedMin Val.signedMax
    have hle : -((2 : Int) ^ 31) ≤ a := by omega
    have hle2 : a ≤ (2 : Int) ^ 31 - 1 := by omega
    simp only [decide_eq_true_eq]
    exact ⟨hle, hle2⟩
  have hsigned : Val.signedValue 32 a = a := by
    unfold Val.signedValue
    rw [hnorma]
    simp only [ha1, if_true]
  have hsigned0 : Val.signedValue 32 0 = 0 := by decide
  have hia : Ty.i32.interpret a = a := by
    unfold Ty.interpret
    simp only [Ty.isSigned]
    have hbw : Ty.bitWidth .i32 = 32 := rfl
    rw [hbw]
    simp only [if_true]
    exact hsigned
  have hi0 : Ty.i32.interpret 0 = 0 := by
    unfold Ty.interpret
    simp only [Ty.isSigned]
    have hbw : Ty.bitWidth .i32 = 32 := rfl
    rw [hbw]
    simp only [if_true]
    exact hsigned0
  have harith : Val.arith .i32 .add (.int a) (.int 0) = .ok (.int a) := by
    unfold Val.arith
    have hbw : Ty.bitWidth .i32 = 32 := rfl
    simp only [hbw, hia, hi0, Val.ofSigned]
    have hs : Ty.i32.isSigned = true := rfl
    simp only [hs, if_true, hfits, if_true, show a + 0 = a by omega]
    exact congrArg (fun z => Except.ok (Val.int z)) hnorma
  simp only [applyBin, CTy.isPointer, Bool.false_eq_true, false_or, or_self, ite_false,
    arithOpOf, hconvA, hconvB, CTy.toTy]
  exact harith

private theorem gmr_canonical_u64_maxconst : Canonical .u64 (.int 4294967294) := by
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

private theorem gmr_local?_cons_ne (f : Frame) (name : String) (lv : LocalVal)
    (key : String) (hne : key ≠ name) :
    ({ f with locals := (name, lv) :: f.locals } : Frame).local? key = f.local? key := by
  unfold Frame.local?
  have hnk : name ≠ key := fun h => hne h.symm
  simp only [List.find?_cons, hnk, decide_false, Bool.false_eq_true, if_false]

private theorem gmr_local?_cons_eq (f : Frame) (name : String) (lv : LocalVal) :
    ({ f with locals := (name, lv) :: f.locals } : Frame).local? name = some lv := by
  unfold Frame.local?
  simp [List.find?_cons]

private theorem gmr_enterScope_runtimeInvariant {ctx : ExecCtx} {st : WState}
    (hrt : PinnedRuntimeInvariant ctx st) :
    PinnedRuntimeInvariant ctx
      (updateTop st (fun f => { f with scopes := (f.locals, f.cursor) :: f.scopes })) := by
  cases hf : st.frames with
  | nil =>
      have hupd : updateTop st (fun f => { f with scopes := (f.locals, f.cursor) :: f.scopes }) = st := by
        simp [updateTop, hf]
      rw [hupd]; exact hrt
  | cons f rest =>
      rcases hrt with ⟨hmem, hwmem, hwf, hptr, hstr, hframeInv, hstrlt, hgloblt⟩
      have hupd : updateTop st (fun f => { f with scopes := (f.locals, f.cursor) :: f.scopes }) =
          { st with frames := { f with scopes := (f.locals, f.cursor) :: f.scopes } :: rest } := by
        simp [updateTop, hf]
      rw [hupd]
      refine ⟨hmem, hwmem, hwf, hptr, hstr, ?_, hstrlt, hgloblt⟩
      intro h hh
      simp only [List.mem_cons] at hh
      rcases hh with rfl | hrest
      · obtain ⟨blk, hblk, hcan, hcur, hret, hloc, hsc⟩ :=
          hframeInv f (by rw [hf]; exact List.mem_cons_self)
        refine ⟨blk, hblk, hcan, hcur, hret, hloc, ?_⟩
        intro sc hscmem p hp
        simp only [List.mem_cons] at hscmem
        rcases hscmem with rfl | hscold
        · exact hloc p hp
        · exact hsc sc hscold p hp
      · obtain ⟨blk, hblk, hcan, hcur, hret, hloc, hsc⟩ :=
          hframeInv h (by rw [hf]; exact List.mem_cons_of_mem f hrest)
        exact ⟨blk, hblk, hcan, hcur, hret, hloc, hsc⟩

private theorem gmr_frameUpdate_runtimeInvariant
    {ctx : ExecCtx} {st : WState} {f f' : Frame} {rest : List Frame} {obj' : ObjMem}
    (hrt : PinnedRuntimeInvariant ctx st)
    (hframes : st.frames = f :: rest)
    (hblockNeErr : f.block ≠ Sealean.Extern.errnoBlock)
    (hblockNeGlob : ∀ g ∈ st.globals, g.block ≠ f.block)
    (hblockNeStr : ∀ p ∈ st.strings, p.2 ≠ f.block)
    (hnext : obj'.mem.next = st.obj.mem.next)
    (hother : ∀ b, b ≠ f.block → obj'.mem.blocks b = st.obj.mem.blocks b)
    (hblkShape : ∃ blk blk', st.obj.mem.blocks f.block = some blk ∧
        obj'.mem.blocks f.block = some blk' ∧ blk'.size = blk.size ∧
        blk'.writable = blk.writable)
    (hf' : ∃ blk', obj'.mem.blocks f'.block = some blk' ∧
        blk'.canWrite 0 blk'.size = true ∧ f'.cursor ≤ blk'.size ∧
        f'.retSlot + 8 ≤ blk'.size ∧
        (∀ p ∈ f'.locals, p.2.off + p.2.ty.sizeOf ≤ blk'.size) ∧
        (∀ sc ∈ f'.scopes, ∀ p ∈ sc.1, p.2.off + p.2.ty.sizeOf ≤ blk'.size)) :
    PinnedRuntimeInvariant ctx
      { st with obj := obj', world := ({ st.world with mem := obj'.mem } : Sealean.Extern.World), frames := f' :: rest } := by
  let stNew : WState :=
    { st with obj := obj', world := ({ st.world with mem := obj'.mem } : Sealean.Extern.World), frames := f' :: rest }
  change PinnedRuntimeInvariant ctx stNew
  rcases hrt with ⟨hmem, hwmem, hwf, hptr, hstr, hframeInv, hstrlt, hgloblt⟩
  rcases hmem with ⟨h0, hpos, hneq, hexitlt, hexitnone, hhigh, blkE, herrBlk,
    herrSize, herrWrite, herrCells⟩
  rcases hblkShape with ⟨blkF, blkF', hblkF0, hblkF', hsizeF, hwrF⟩
  have hf0 : f.block ≠ 0 := by
    intro hEq
    rw [hEq, h0] at hblkF0
    simp at hblkF0
  have hfexit : f.block ≠ exitBoundaryBlock := by
    intro hEq
    rw [hEq, hexitnone] at hblkF0
    simp at hblkF0
  have hflt : f.block < st.obj.mem.next := by
    by_cases hlt : f.block < st.obj.mem.next
    · exact hlt
    · exact absurd (hhigh f.block (Nat.le_of_not_gt hlt)) (by rw [hblkF0]; simp)
  have herrBlocks : obj'.mem.blocks Sealean.Extern.errnoBlock =
      st.obj.mem.blocks Sealean.Extern.errnoBlock :=
    hother Sealean.Extern.errnoBlock (Ne.symm hblockNeErr)
  have hnewmem : PinnedMemProfile obj'.mem := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, blkE, ?_, ?_, ?_, ?_⟩
    · rw [hother 0 (Ne.symm hf0)]; exact h0
    · rw [hnext]; exact hpos
    · rw [hnext]; exact hneq
    · rw [hnext]; exact hexitlt
    · rw [hother exitBoundaryBlock (Ne.symm hfexit)]; exact hexitnone
    · intro b hb
      rw [hnext] at hb
      have hbne : b ≠ f.block := by
        intro hEq
        rw [hEq] at hb
        exact Nat.not_le_of_gt hflt hb
      rw [hother b hbne]
      exact hhigh b hb
    · rw [herrBlocks]; exact herrBlk
    · exact herrSize
    · exact herrWrite
    · intro i hi
      obtain ⟨u, hu⟩ := herrCells i hi
      refine ⟨u, ?_⟩
      unfold Mem.cell? at hu ⊢
      rw [herrBlocks]
      exact hu
  have hwf' : ({ st.world with mem := obj'.mem } : Sealean.Extern.World).wellFormedB = true := by
    apply totality_wellFormedB_update_mem hwf
    · rw [hnext]; exact hpos
    · rw [hnext]
      have hne : st.obj.mem.next ≠ f.block := Nat.ne_of_gt hflt
      rw [hother st.obj.mem.next hne]
      exact hhigh st.obj.mem.next (Nat.le_refl _)
  have hptr' : PinnedOptionalPointerGlobals stNew := by
    unfold PinnedOptionalPointerGlobals
    rcases hptr with ⟨hA, hB, hC, hD⟩
    have liftGlobal : ∀ (unit name : String),
        PinnedPointerGlobal st unit name → PinnedPointerGlobal stNew unit name := by
      intro unit name hG g hg
      unfold PinnedPointerGlobal at hG
      have hg0 : st.globalOf? unit name = some g := by
        simpa [stNew, WState.globalOf?] using hg
      obtain ⟨hne, b, o, hload⟩ := hG g hg0
      refine ⟨hne, b, o, ?_⟩
      show loadScalar obj' { block := g.block, off := g.off } (.ptr .void) = .ok (.ptr b o)
      have hgmem : g ∈ st.globals := totality_globalOf?_mem hg0
      have hgb : g.block ≠ f.block := hblockNeGlob g hgmem
      have heq : st.obj.mem.blocks g.block = obj'.mem.blocks g.block :=
        (hother g.block hgb).symm
      rw [← totality_loadScalar_congr_blocks (r := { block := g.block, off := g.off })
        (t := (.ptr .void)) heq]
      exact hload
    exact ⟨liftGlobal _ _ hA, liftGlobal _ _ hB, liftGlobal _ _ hC, liftGlobal _ _ hD⟩
  have hstr' : PinnedStringsProfile ctx stNew := by
    unfold PinnedStringsProfile
    rcases hstr with ⟨h1, h2⟩
    have liftString : ∀ bytes : List Nat,
        PinnedLiteralReady st bytes → PinnedLiteralReady stNew bytes := by
      intro bytes hready
      obtain ⟨b, hsome, hne, hcs⟩ := hready
      refine ⟨b, ?_, hne, ?_⟩
      · show st.stringBlock? bytes = some b; exact hsome
      · show CStringAt obj'.mem b 0 (bytes.map (fun n => UInt8.ofNat n))
        obtain ⟨p, hp, hpb⟩ := totality_stringBlock?_mem hsome
        have hbne : b ≠ f.block := by
          intro hb
          exact hblockNeStr p hp (hpb.trans hb)
        have heq : st.obj.mem.blocks b = obj'.mem.blocks b := (hother b hbne).symm
        rw [← totality_cstringAt_congr_blocks (m := st.obj.mem) (m' := obj'.mem)
          (b := b) heq]
        exact hcs
    exact ⟨fun u hu bytes hb => liftString bytes (h1 u hu bytes hb),
      fun u hu hc bytes hb => liftString bytes (h2 u hu hc bytes hb)⟩
  have hframe' : PinnedFrameInvariant stNew := by
    intro h hh
    change h ∈ f' :: rest at hh
    simp only [List.mem_cons] at hh
    rcases hh with rfl | hmemRest
    · rcases hf' with ⟨blk', hblk', hcan, hcur, hret, hloc, hsc⟩
      exact ⟨blk', hblk', hcan, hcur, hret, hloc, hsc⟩
    · have hmemOld : h ∈ st.frames := by
        rw [hframes]; exact List.mem_cons_of_mem f hmemRest
      obtain ⟨blk, hblk, hcan, hcur, hret, hloc, hscOld⟩ := hframeInv h hmemOld
      by_cases hb : h.block = f.block
      · have hblkeq : blk = blkF := by
          rw [hb] at hblk
          exact Option.some.inj (hblk.symm.trans hblkF0)
        have hcan' : blkF'.canWrite 0 blkF'.size = true := by
          have hcw : blkF'.canWrite 0 blkF'.size = blkF.canWrite 0 blkF.size := by
            unfold Alloc.canWrite
            rw [hsizeF, hwrF]
          rw [hcw]
          rw [← hblkeq]
          exact hcan
        refine ⟨blkF', ?_, hcan', ?_, ?_, ?_, ?_⟩
        · rw [hb]; exact hblkF'
        · rw [hsizeF, ← hblkeq]; exact hcur
        · rw [hsizeF, ← hblkeq]; exact hret
        · intro p hp; rw [hsizeF, ← hblkeq]; exact hloc p hp
        · intro sc hsc; rw [hsizeF, ← hblkeq]; exact hscOld sc hsc
      · have heq : obj'.mem.blocks h.block = st.obj.mem.blocks h.block :=
          hother h.block hb
        refine ⟨blk, ?_, hcan, hcur, hret, hloc, hscOld⟩
        rw [heq]; exact hblk
  refine ⟨hnewmem, ?_, hwf', hptr', hstr', hframe', ?_, ?_⟩
  · change stNew.world.mem = stNew.obj.mem
    rfl
  · intro p hp
    change p.2 < obj'.mem.next
    rw [hnext]
    exact hstrlt p hp
  · intro g hg
    change g.block < obj'.mem.next
    rw [hnext]
    exact hgloblt g hg

private theorem gmr_frame_add_facts
    {obj : ObjMem} {f : Frame} {blk : Alloc} {name : String} {lv : LocalVal} {cur : Nat}
    (hblk : obj.mem.blocks f.block = some blk)
    (hcan : blk.canWrite 0 blk.size = true)
    (hcur : cur ≤ blk.size)
    (hret : f.retSlot + 8 ≤ blk.size)
    (hloc : ∀ p ∈ f.locals, p.2.off + p.2.ty.sizeOf ≤ blk.size)
    (hsc : ∀ sc ∈ f.scopes, ∀ p ∈ sc.1, p.2.off + p.2.ty.sizeOf ≤ blk.size)
    (hlv : lv.off + lv.ty.sizeOf ≤ blk.size) :
    ∃ blk', obj.mem.blocks
        ({ f with cursor := cur, locals := (name, lv) :: f.locals } : Frame).block = some blk' ∧
      blk'.canWrite 0 blk'.size = true ∧
      ({ f with cursor := cur, locals := (name, lv) :: f.locals } : Frame).cursor ≤ blk'.size ∧
      ({ f with cursor := cur, locals := (name, lv) :: f.locals } : Frame).retSlot + 8 ≤ blk'.size ∧
      (∀ p ∈ ({ f with cursor := cur, locals := (name, lv) :: f.locals } : Frame).locals,
        p.2.off + p.2.ty.sizeOf ≤ blk'.size) ∧
      (∀ sc ∈ ({ f with cursor := cur, locals := (name, lv) :: f.locals } : Frame).scopes,
        ∀ p ∈ sc.1, p.2.off + p.2.ty.sizeOf ≤ blk'.size) := by
  refine ⟨blk, hblk, hcan, hcur, hret, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hold
    · exact hlv
    · exact hloc p hold
  · intro sc hs p hp
    exact hsc sc hs p hp

private theorem gmr_eval_cast_ok
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (to : CTy) (e : TExpr)
    (st st' : WState) (v v' : Val)
    (hev : Sealean.C.Source.Admission.evalExpr ctx h fuel e st =
      .ok (st', .normal, some v))
    (hconv : CTy.convert to v = .ok v') :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.cast to e) st =
      .ok (st', .normal, some v') := by
  rw [evalExpr_cast_rfl ctx h fuel to e]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hev]
  dsimp only
  have hconvM : convertM to v = EvalM.pure v' := by
    unfold convertM
    rw [hconv]
  rw [hconvM]
  exact totality_evalM_pure_apply v' st'

private theorem gmr_eval_addr_local
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (name : String) (ty : CTy) (st : WState) (f : Frame) (lv : LocalVal)
    (hframe : st.frames.head? = some f)
    (hloc : f.local? name = some lv) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 2)
      (.unary .address (.ident name .local ty) (.ptr ty)) st =
      .ok (st, .normal, some (.ptr f.block lv.off)) := by
  rw [evalExpr_unary_address_rfl ctx h (fuel + 1)]
  dsimp only
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [gmr_evalLValue_local ctx h fuel name ty st f lv hframe hloc]
  dsimp only
  rw [totality_evalM_pure_apply]

private theorem gmr_evalArgs_cons_rfl (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (a : TExpr) (rest : List TExpr) :
    Sealean.C.Source.Admission.evalArgs ctx h (fuel + 1) (a :: rest) =
      (do
        let v ← Sealean.C.Source.Admission.evalExpr ctx h fuel a
        let vs ← Sealean.C.Source.Admission.evalArgs ctx h fuel rest
        EvalM.pure (v :: vs) : EvalM (List Val)) := rfl

private theorem gmr_evalArgs_nil_rfl (ctx : ExecCtx) (h : Hooks) (fuel : Nat) :
    Sealean.C.Source.Admission.evalArgs ctx h (fuel + 1) [] =
      (EvalM.pure ([] : List Val)) := rfl

private theorem gmr_evalArgs_cons_apply
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (a : TExpr) (rest : List TExpr)
    (st st1 st2 : WState) (v : Val) (vs : List Val)
    (ha : Sealean.C.Source.Admission.evalExpr ctx h fuel a st =
      .ok (st1, .normal, some v))
    (hrest : Sealean.C.Source.Admission.evalArgs ctx h fuel rest st1 =
      .ok (st2, .normal, some vs)) :
    Sealean.C.Source.Admission.evalArgs ctx h (fuel + 1) (a :: rest) st =
      .ok (st2, .normal, some (v :: vs)) := by
  rw [gmr_evalArgs_cons_rfl ctx h fuel a rest]
  rw [totality_evalM_bind_apply]
  rw [ev_bind_normal' ha]
  rw [totality_evalM_bind_apply]
  rw [ev_bind_normal' hrest]
  exact totality_evalM_pure_apply (v :: vs) st2

private theorem gmr_evalArgs_nil_apply
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (st : WState) :
    Sealean.C.Source.Admission.evalArgs ctx h (fuel + 1) [] st =
      .ok (st, .normal, some []) := by
  rw [gmr_evalArgs_nil_rfl ctx h fuel]
  exact totality_evalM_pure_apply [] st

private theorem gmr_ptrAdd_argv (st : WState) (argvBlk : Block) (blk : Alloc) (i : Nat)
    (hblk : st.obj.mem.blocks argvBlk = some blk)
    (hbound : 8 * i ≤ blk.size) :
    Mem.ptrAdd st.obj.mem (.ptr argvBlk 0)
        ((i : Int) * (CTy.sizeOf (.ptr .i8) : Int)) =
      .ok (.ptr argvBlk (8 * i)) := by
  unfold Mem.ptrAdd
  dsimp only
  have hsize : CTy.sizeOf (.ptr .i8) = 8 := rfl
  have hk : ((i : Int) * (CTy.sizeOf (.ptr .i8) : Int)) = ((8 * i : Nat) : Int) := by
    rw [hsize]; omega
  rw [hk]
  have hzero : ((0 : Offset) : Int) + ((8 * i : Nat) : Int) =
      ((8 * i : Nat) : Int) :=
    Int.zero_add _
  rw [hzero]
  have hneg : ¬ (((8 * i : Nat) : Int) < 0) :=
    Int.not_lt.mpr (Int.natCast_nonneg (8 * i))
  simp only [hneg, if_false, hblk, Int.toNat_natCast, hbound, if_true]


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

/-! ## S0 shared proof library -/

/-! ### S0.1 EvalM bind and argument-list laws -/

private theorem s0_evalM_fail_apply {α : Type} (e : Fault) (st : WState) :
    (EvalM.fail e : EvalM α) st = .error e := rfl

private theorem s0_evalM_modify_apply (f : WState → WState) (st : WState) :
    EvalM.modify f st = .ok (f st, .normal, some ()) := rfl

private theorem s0_evalM_abort_apply {α : Type} (st0 : WState) (v : Option Val)
    (st : WState) :
    (EvalM.abort st0 v : EvalM α) st = .ok (st0, .ret v, none) := rfl

private theorem s0_bind_error {α β : Type} {f : EvalM α} {g : α → EvalM β}
    {st : WState} {e : Fault} (h : f st = .error e) :
    EvalM.bind f g st = .error e := by
  unfold EvalM.bind
  rw [h]

private theorem s0_bind_ok_normal_none {α β : Type} {f : EvalM α} {g : α → EvalM β}
    {st st' : WState} (h : f st = .ok (st', .normal, none)) :
    EvalM.bind f g st = .ok (st', .normal, none) := by
  unfold EvalM.bind
  rw [h]

private theorem s0_bind_ok_ret_none {α β : Type} {f : EvalM α} {g : α → EvalM β}
    {st st' : WState} {v : Option Val} (h : f st = .ok (st', .ret v, none)) :
    EvalM.bind f g st = .ok (st', .ret v, none) := by
  unfold EvalM.bind
  rw [h]

private theorem s0_bind_ok_ret_some {α β : Type} {f : EvalM α} {g : α → EvalM β}
    {st st' : WState} {v : Option Val} {a : α}
    (h : f st = .ok (st', .ret v, some a)) :
    EvalM.bind f g st = .ok (st', .ret v, none) := by
  unfold EvalM.bind
  rw [h]

private theorem s0_bind_ok_normal_some {α β : Type} {f : EvalM α} {g : α → EvalM β}
    {st st' : WState} {a : α} (h : f st = .ok (st', .normal, some a)) :
    EvalM.bind f g st = g a st' := by
  unfold EvalM.bind
  rw [h]

private theorem s0_bind_set {β : Type} (st0 : WState) (g : _root_.Unit → EvalM β)
    (st : WState) :
    (EvalM.set st0 >>= g) st = g () st0 := rfl

private theorem s0_bind_modify {β : Type} (f : WState → WState)
    (g : _root_.Unit → EvalM β) (st : WState) :
    (EvalM.modify f >>= g) st = g () (f st) := rfl

private theorem s0_bind_fail {α β : Type} (e : Fault) (g : α → EvalM β) (st : WState) :
    (EvalM.fail e >>= g) st = .error e := rfl

private theorem s0_bind_ret {α β : Type} (v : Option Val) (g : α → EvalM β)
    (st : WState) :
    (EvalM.ret (α := α) v >>= g) st = .ok (st, .ret v, none) := rfl

private theorem s0_bind_abort {α β : Type} (st0 : WState) (v : Option Val)
    (g : α → EvalM β) (st : WState) :
    (EvalM.abort (α := α) st0 v >>= g) st = .ok (st0, .ret v, none) := rfl

private theorem s0_bind_pure_val {α β : Type} (a : α) (g : α → EvalM β)
    (st : WState) :
    EvalM.bind (EvalM.pure a) g st = g a st := by
  unfold EvalM.bind EvalM.pure
  rfl

private theorem s0_evalArgs_nil_apply (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (st : WState) :
    Sealean.C.Source.Admission.evalArgs ctx h (fuel + 1) [] st = .ok (st, .normal, some []) :=
  gmr_evalArgs_nil_apply ctx h fuel st

private theorem s0_evalArgs_cons_apply (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (a : TExpr) (rest : List TExpr) (st st1 st2 : WState) (v : Val) (vs : List Val)
    (ha : Sealean.C.Source.Admission.evalExpr ctx h fuel a st = .ok (st1, .normal, some v))
    (hrest : Sealean.C.Source.Admission.evalArgs ctx h fuel rest st1 = .ok (st2, .normal, some vs)) :
    Sealean.C.Source.Admission.evalArgs ctx h (fuel + 1) (a :: rest) st =
      .ok (st2, .normal, some (v :: vs)) :=
  gmr_evalArgs_cons_apply ctx h fuel a rest st st1 st2 v vs ha hrest

private theorem s0_evalArgs_cons_rfl (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (a : TExpr) (rest : List TExpr) :
    Sealean.C.Source.Admission.evalArgs ctx h (fuel + 1) (a :: rest) =
      (do
        let v ← Sealean.C.Source.Admission.evalExpr ctx h fuel a
        let vs ← Sealean.C.Source.Admission.evalArgs ctx h fuel rest
        EvalM.pure (v :: vs) : EvalM (List Val)) :=
  gmr_evalArgs_cons_rfl ctx h fuel a rest

private theorem s0_evalArgs_nil_rfl (ctx : ExecCtx) (h : Hooks) (fuel : Nat) :
    Sealean.C.Source.Admission.evalArgs ctx h (fuel + 1) [] = (EvalM.pure ([] : List Val)) :=
  gmr_evalArgs_nil_rfl ctx h fuel

/-! ### S0.2 Run-instruction stepping lemmas -/

private theorem s0_run_none
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (fuel : Nat)
    (code : List Instr) (pc : Nat) (last : Option Val)
    (h : code[pc]? = none) :
    runInstrsWith ctx o m (fuel + 1) code pc last = EvalM.pure last := by
  unfold runInstrsWith
  dsimp only
  rw [h]

private theorem s0_run_jumpTo
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (fuel : Nat)
    (code : List Instr) (pc : Nat) (last : Option Val) (st : WState)
    (pc' : Nat) (h : code[pc]? = some (.jumpTo pc')) :
    runInstrsWith ctx o m (fuel + 1) code pc last st =
      runInstrsWith ctx o m fuel code pc' last st := by
  unfold runInstrsWith
  dsimp only
  rw [h]

private theorem s0_run_jumpIfTrue
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (fuel : Nat)
    (code : List Instr) (pc : Nat) (last : Option Val) (st st' : WState)
    (e : TExpr) (pc' : Nat) (v : Val) (b : Bool)
    (h : code[pc]? = some (.jumpIfTrue e pc'))
    (hev : Sealean.C.Source.Admission.evalExpr ctx (machineHooks m) fuel e st = .ok (st', .normal, some v))
    (hb : truthyM v st' = .ok (st', .normal, some b)) :
    runInstrsWith ctx o m (fuel + 1) code pc last st =
      runInstrsWith ctx o m fuel code (if b then pc' else pc + 1) last st' := by
  rw [VerifyLemmas.runInstrsWith_jumpIfTrue ctx o m fuel code pc last e pc' h]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hev]
  dsimp only
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hb]

private theorem s0_run_jumpIfFalse
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (fuel : Nat)
    (code : List Instr) (pc : Nat) (last : Option Val) (st st' : WState)
    (e : TExpr) (pc' : Nat) (v : Val) (b : Bool)
    (h : code[pc]? = some (.jumpIfFalse e pc'))
    (hev : Sealean.C.Source.Admission.evalExpr ctx (machineHooks m) fuel e st = .ok (st', .normal, some v))
    (hb : truthyM v st' = .ok (st', .normal, some b)) :
    runInstrsWith ctx o m (fuel + 1) code pc last st =
      runInstrsWith ctx o m fuel code (if b then pc + 1 else pc') last st' :=
  gmr_run_jumpIfFalse ctx o m fuel code pc last st st' e pc' v b h hev hb

private theorem s0_run_jumpIfFalse_true
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (fuel : Nat)
    (code : List Instr) (pc : Nat) (last : Option Val) (st st' : WState)
    (e : TExpr) (pc' : Nat) (v : Val)
    (h : code[pc]? = some (.jumpIfFalse e pc'))
    (hev : Sealean.C.Source.Admission.evalExpr ctx (machineHooks m) fuel e st = .ok (st', .normal, some v))
    (hb : truthyM v st' = .ok (st', .normal, some true)) :
    runInstrsWith ctx o m (fuel + 1) code pc last st =
      runInstrsWith ctx o m fuel code (pc + 1) last st' := by
  rw [s0_run_jumpIfFalse ctx o m fuel code pc last st st' e pc' v true h hev hb]
  rfl

private theorem s0_run_jumpIfFalse_false
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (fuel : Nat)
    (code : List Instr) (pc : Nat) (last : Option Val) (st st' : WState)
    (e : TExpr) (pc' : Nat) (v : Val)
    (h : code[pc]? = some (.jumpIfFalse e pc'))
    (hev : Sealean.C.Source.Admission.evalExpr ctx (machineHooks m) fuel e st = .ok (st', .normal, some v))
    (hb : truthyM v st' = .ok (st', .normal, some false)) :
    runInstrsWith ctx o m (fuel + 1) code pc last st =
      runInstrsWith ctx o m fuel code pc' last st' := by
  rw [s0_run_jumpIfFalse ctx o m fuel code pc last st st' e pc' v false h hev hb]
  rfl

/-! ### S0.3 Generic expression and memory lemmas -/

private theorem s0_evalExpr_binary_apply
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (op : TBOp)
    (lhs rhs : TExpr) (ty : CTy) (st st1 st2 : WState) (a b v : Val)
    (hnot : op ≠ .and ∧ op ≠ .or)
    (hl : Sealean.C.Source.Admission.evalExpr ctx h fuel lhs st = .ok (st1, .normal, some a))
    (hr : Sealean.C.Source.Admission.evalExpr ctx h fuel rhs st1 = .ok (st2, .normal, some b))
    (hbin : applyBin st2.obj op ty lhs.ty rhs.ty a b = .ok v) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.binary op lhs rhs ty) st =
      .ok (st2, .normal, some v) := by
  rcases hnot with ⟨h1, h2⟩
  rw [totality_evalExpr_binary ctx h fuel op lhs rhs ty]
  rw [totality_evalM_bind_apply]
  rw [ev_bind_normal' hl]
  cases op <;> first
    | exact absurd rfl h1
    | exact absurd rfl h2
    | (try dsimp only
       rw [totality_evalM_bind_apply]
       rw [ev_bind_normal' hr]
       rw [totality_evalM_bind_apply]
       unfold EvalM.bind
       rw [totality_evalM_get_apply]
       dsimp only
       rw [hbin]
       rfl)

private theorem s0_eval_binary_eq_i32
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (lhs rhs : TExpr) (st st1 st2 : WState) (a b : Int)
    (hlty : lhs.ty = .i32) (hrty : rhs.ty = .i32)
    (hl : Sealean.C.Source.Admission.evalExpr ctx h fuel lhs st = .ok (st1, .normal, some (.int a)))
    (hr : Sealean.C.Source.Admission.evalExpr ctx h fuel rhs st1 = .ok (st2, .normal, some (.int b)))
    (ha0 : 0 ≤ a) (ha1 : a < (2 : Int) ^ 32)
    (hb0 : 0 ≤ b) (hb1 : b < (2 : Int) ^ 32) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.binary .eq lhs rhs .i32) st =
      .ok (st2, .normal, some (.int (if a = b then 1 else 0))) := by
  have hbin : applyBin st2.obj .eq .i32 lhs.ty rhs.ty (.int a) (.int b) =
      .ok (.int (if a = b then 1 else 0)) := by
    rw [hlty, hrty]
    exact gmr_applyBin_eq_i32 st2.obj a b ha0 ha1 hb0 hb1
  exact s0_evalExpr_binary_apply ctx h fuel .eq lhs rhs .i32 st st1 st2
    (.int a) (.int b) _ (by decide) hl hr hbin

private theorem s0_eval_minus_one_i32
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (st : WState) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 2) (.unary .minus (.intConst 1 .i32) .i32) st =
      .ok (st, .normal, some (.int (Val.normalize 32 (-1)))) := by
  have hinner : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.intConst 1 .i32) st =
      .ok (st, .normal, some (.int 1)) := by
    have h := gmr_eval_intConst_i32_apply ctx h fuel 1 st
    have hnorm : Val.normalize 32 (1 : Int) = 1 := by decide
    rwa [hnorm] at h
  exact gmr_eval_unary_minus_01 ctx h (fuel + 1) _ st false hinner

private theorem s0_evalLValue_subscript_apply
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (base idx : TExpr) (ty : CTy)
    (st st1 st2 : WState) (b b' : Block) (o o' : Offset) (i : Int)
    (hb : Sealean.C.Source.Admission.evalExpr ctx h fuel base st = .ok (st1, .normal, some (.ptr b o)))
    (hi : Sealean.C.Source.Admission.evalExpr ctx h fuel idx st1 = .ok (st2, .normal, some (.int i)))
    (hptr : Mem.ptrAdd st2.obj.mem (.ptr b o) (i * (ty.sizeOf : Int)) =
      .ok (.ptr b' o')) :
    evalLValue ctx h (fuel + 1) (.subscript base idx ty) st =
      .ok (st2, .normal,
        some { ref := { block := b', off := o' }, ty := ty, bit := none }) := by
  rw [evalLValue_subscript_rfl ctx h fuel base idx ty]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hb]
  dsimp only
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hi]
  dsimp only
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [totality_evalM_get_apply]
  dsimp only
  rw [hptr]
  rfl

private theorem s0_eval_subscript_apply
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (base idx : TExpr) (ty : CTy)
    (st st1 st2 : WState) (b b' : Block) (o o' : Offset) (i : Int)
    (t : OTy) (v : Val)
    (hb : Sealean.C.Source.Admission.evalExpr ctx h fuel base st = .ok (st1, .normal, some (.ptr b o)))
    (hi : Sealean.C.Source.Admission.evalExpr ctx h fuel idx st1 = .ok (st2, .normal, some (.int i)))
    (hptr : Mem.ptrAdd st2.obj.mem (.ptr b o) (i * (ty.sizeOf : Int)) =
      .ok (.ptr b' o'))
    (hscalar : ty.isScalar = true) (hcty : ctyToOTy? ty = some t)
    (hload : loadScalar st2.obj { block := b', off := o' } t = .ok v) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 2) (.subscript base idx ty) st =
      .ok (st2, .normal, some v) := by
  have hlv := s0_evalLValue_subscript_apply ctx h fuel base idx ty
    st st1 st2 b b' o o' i hb hi hptr
  rw [evalExpr_subscript_rfl ctx h (fuel + 1) base idx ty]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hlv]
  exact readLValue_scalar st2
    { ref := { block := b', off := o' }, ty := ty, bit := none }
    t v rfl hscalar hcty hload

private theorem s0_eval_memberPtr_read
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (base : TExpr) (record field : String) (off : Nat) (ty : CTy)
    (st : WState) (b : Block) (o : Offset) (t : OTy) (v : Val)
    (hb : Sealean.C.Source.Admission.evalExpr ctx h fuel base st = .ok (st, .normal, some (.ptr b o)))
    (hscalar : ty.isScalar = true) (hcty : ctyToOTy? ty = some t)
    (hload : loadScalar st.obj { block := b, off := o + off } t = .ok v) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 2)
      (.memberPtr base record field off none none ty) st =
      .ok (st, .normal, some v) := by
  have hlv : evalLValue ctx h (fuel + 1)
      (.memberPtr base record field off none none ty) st =
      .ok (st, .normal,
        some ({ ref := { block := b, off := o + off }, ty := ty, bit := none } :
          Sealean.C.Source.Admission.LValue)) := by
    rw [gmr_evalLValue_memberPtr_none_direct ctx h fuel base record field off ty]
    rw [totality_evalM_bind_apply]
    unfold EvalM.bind
    rw [hb]
    dsimp only
    rw [totality_evalM_pure_apply]
  rw [gmr_evalExpr_memberPtr_none_direct ctx h (fuel + 1) base record field off ty]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hlv]
  exact readLValue_scalar st
    { ref := { block := b, off := o + off }, ty := ty, bit := none }
    t v rfl hscalar hcty hload

private theorem s0_eval_cast
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (to : CTy) (e : TExpr)
    (st st' : WState) (v v' : Val)
    (hev : Sealean.C.Source.Admission.evalExpr ctx h fuel e st = .ok (st', .normal, some v))
    (hconv : CTy.convert to v = .ok v') :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.cast to e) st =
      .ok (st', .normal, some v') :=
  gmr_eval_cast_ok ctx h fuel to e st st' v v' hev hconv

private theorem s0_eval_addr_local
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (name : String) (ty : CTy) (st : WState) (f : Frame) (lv : LocalVal)
    (hframe : st.frames.head? = some f)
    (hloc : f.local? name = some lv) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 2)
      (.unary .address (.ident name .local ty) (.ptr ty)) st =
      .ok (st, .normal, some (.ptr f.block lv.off)) :=
  gmr_eval_addr_local ctx h fuel name ty st f lv hframe hloc

private theorem s0_eval_local_scalar
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (name : String) (ty : CTy) (st : WState) (f : Frame) (lv : LocalVal)
    (v : Val) (t : OTy)
    (hframe : st.frames.head? = some f) (hloc : f.local? name = some lv)
    (hscalar : ty.isScalar = true) (hcty : ctyToOTy? ty = some t)
    (hload : loadScalar st.obj { block := f.block, off := lv.off } t = .ok v) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.ident name .local ty) st =
      .ok (st, .normal, some v) :=
  gmr_eval_local_scalar ctx h fuel name ty st f lv v t hframe hloc
    hscalar hcty hload

private theorem s0_eval_local_i32
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (name : String)
    (st : WState) (f : Frame) (lv : LocalVal) (x : Int)
    (hframe : st.frames.head? = some f) (hloc : f.local? name = some lv)
    (hload : loadScalar st.obj { block := f.block, off := lv.off } .i32 = .ok (.int x)) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.ident name .local .i32) st =
      .ok (st, .normal, some (.int x)) :=
  gmr_eval_local_i32 ctx h fuel name st f lv x hframe hloc hload

private theorem s0_writeLValue_scalar
    (st : WState) (r : Ref) (ty : CTy) (t : OTy) (v : Val) (obj' : ObjMem)
    (hscalar : ty.isScalar = true) (hcty : ctyToOTy? ty = some t)
    (hstore : storeScalar st.obj r t v = .ok obj') :
    writeLValue { ref := r, ty := ty, bit := none } v st =
      .ok (st.setObj obj', .normal, some ()) :=
  gmr_writeLValue_scalar st r ty t v obj' hscalar hcty hstore

private theorem s0_readLValue_scalar
    (st : WState) (lv : Sealean.C.Source.Admission.LValue)
    (t : OTy) (v : Val)
    (hbit : lv.bit = none) (hscalar : lv.ty.isScalar = true)
    (hcty : ctyToOTy? lv.ty = some t)
    (hload : loadScalar st.obj lv.ref t = .ok v) :
    readLValue lv st = .ok (st, .normal, some v) :=
  readLValue_scalar st lv t v hbit hscalar hcty hload

private theorem s0_memProfile_fresh_region {m m' : Mem}
    (hm : PinnedMemProfile m) {size : Nat} {v : Val}
    (hreg : Sealean.Newuidmap.FreshRegion m size (.byte 0) v m') :
    PinnedMemProfile m' ∧
      ∃ b : Block, v = .ptr b 0 ∧ b ≠ exitBoundaryBlock ∧
        b ≠ Sealean.Extern.errnoBlock :=
  gmr_memProfile_fresh_region hm hreg

private theorem s0_memProfile_free {m m' : Mem}
    (hm : PinnedMemProfile m) {args : List Val} {v : Val}
    (hpost : freePost args m v m')
    (hnotErrno : ∀ (a : Val), args = [a] → ∀ b : Block,
      freeTarget a = some b → b ≠ Sealean.Extern.errnoBlock) :
    PinnedMemProfile m' :=
  gmr_memProfile_free hm hpost hnotErrno

private theorem s0_storeScalar_load_other {m : ObjMem} {r : Ref} {t : OTy} {v : Val}
    {m' : ObjMem} (h : storeScalar m r t v = .ok m')
    {r' : Ref} {t' : OTy} {c' c : Chunk}
    (hc' : chunkOf? t' = some c') (hc : chunkOf? t = some c)
    (hdisj : r'.block ≠ r.block ∨ r'.off + c'.size ≤ r.off ∨ r.off + c.size ≤ r'.off) :
    loadScalar m' r' t' = loadScalar m r' t' :=
  loadScalar_store_disjoint h hc' hc hdisj

private theorem s0_storeScalar_shape {m : ObjMem} {r : Ref} {t : OTy} {v : Val}
    {m' : ObjMem} (h : storeScalar m r t v = .ok m') :
    ∃ c, chunkOf? t = some c ∧
      ∃ blk, m.mem.blocks r.block = some blk ∧ r.off + c.size ≤ blk.size ∧
        r.off % c.align = 0 ∧ blk.canWrite r.off c.size = true ∧
        m'.mem = { m.mem with
          blocks := (fun x =>
            if x = r.block then some (blk.writeRange r.off (c.encode v))
            else m.mem.blocks x) } :=
  totality_storeScalar_shape h

private theorem s0_storeScalar_block_shape {m : ObjMem} {r : Ref} {t : OTy} {v : Val}
    {m' : ObjMem} (h : storeScalar m r t v = .ok m') :
    ∃ (blk : Alloc) (c : Chunk), m.mem.blocks r.block = some blk ∧
      ∃ blk' : Alloc, m'.mem.blocks r.block = some blk' ∧
        blk'.size = blk.size ∧ blk'.writable = blk.writable :=
  totality_storeScalar_block_shape h

/-! ### S0.4 Extern-call and helper-call dispatch -/

private theorem s0_externCall_of_step
    {o : ExternOracle} {st st' : WState} {name : String} {vs : List Val}
    {ty : CTy} {v v' : Val}
    (hstep : externStep o st name vs = .ok (st', v))
    (hnotExit : isExitBoundaryVal v = none)
    (hconv : CTy.convert ty v = .ok v') :
    externCall o st name vs ty st = .ok (st', .normal, some v') :=
  gmr_externCall_post hstep hnotExit hconv

private theorem s0_externCall_abort
    {o : ExternOracle} {st st' : WState} {name : String} {vs : List Val}
    {ty : CTy} {v : Val} {e : Nat}
    (hstep : externStep o st name vs = .ok (st', v))
    (hexit : isExitBoundaryVal v = some e) :
    externCall o st name vs ty st = .ok (st', .ret (some v), none) := by
  unfold externCall
  rw [hstep]
  dsimp only
  rw [hexit]
  rfl

private theorem s0_helper_callWith_normal
    {ctx : ExecCtx} {o : ExternOracle} {ranges : Nat}
    {unit entry : String}
    (hunit : ¬ (unit = "idmapping" ∧ entry = "exit_if_null_"))
    (hcontract : PinnedHelperContract ctx o ranges unit entry)
    {currentUnit : String} {ret : CTy} {depth fuel : Nat} {st : WState}
    {args : List Val}
    (hcur : st.currentUnit = some currentUnit)
    (hres : ResolvesTo ctx currentUnit entry unit)
    (hrt : PinnedRuntimeInvariant ctx st)
    (hdepth : 2 ≤ depth)
    (hfuel : pinnedProfileFuel ranges ≤ fuel)
    (hpre : PinnedHelperPre unit entry st args) :
    ∃ (st' : WState) (v : Val),
      callWith ctx o (machineAt ctx o depth) (fuel + 1)
        (.direct entry false) args ret st = .ok (st', .normal, some v) ∧
      ¬ ExitBoundaryResult v ∧
      PinnedRuntimeInvariant ctx st' ∧
      PinnedHelperPreserves unit entry args st st' ∧
      PinnedHelperPost unit entry ranges st args st' v :=
  gmr_helper_call_normal hunit hcontract hcur hres hrt hdepth hfuel hpre

private theorem s0_helper_callWith_normal_profile
    {ctx : ExecCtx} {o : ExternOracle} {ranges : Nat}
    {unit entry : String}
    (hunit : ¬ (unit = "idmapping" ∧ entry = "exit_if_null_"))
    (hcontract : PinnedHelperContract ctx o ranges unit entry)
    {currentUnit : String} {ret : CTy} {depth fuel : Nat} {st : WState}
    {args : List Val}
    (hcur : st.currentUnit = some currentUnit)
    (hres : ResolvesTo ctx currentUnit entry unit)
    (hrt : PinnedRuntimeInvariant ctx st)
    (hdepth : 2 ≤ depth)
    (hfuel : pinnedProfileFuel ranges ≤ fuel)
    (hpre : PinnedHelperPre unit entry st args) :
    ∃ (st' : WState) (v : Val),
      callWith ctx o (machineAt ctx o depth) (fuel + 1)
        (.direct entry false) args ret st = .ok (st', .normal, some v) ∧
      ¬ ExitBoundaryResult v ∧
      PinnedRuntimeInvariant ctx st' ∧
      PinnedHelperPreserves unit entry args st st' ∧
      PinnedHelperPost unit entry ranges st args st' v :=
  s0_helper_callWith_normal hunit hcontract hcur hres hrt hdepth hfuel hpre

private theorem s0_selected_helper_resolution {ctx : ExecCtx}
    (hsel : SelectedBodiesPinned ctx) :
    SelectedHelperResolutionPinned ctx := by
  unfold SelectedBodiesPinned at hsel
  exact hsel.2.2.2.2.2.2.2

private theorem s0_resolve_log_get_logfd {ctx : ExecCtx}
    (hsel : SelectedBodiesPinned ctx) :
    ResolvesTo ctx "idmapping" "log_get_logfd" "shadowlog" := by
  have hres := s0_selected_helper_resolution hsel
  unfold SelectedHelperResolutionPinned at hres
  exact hres.1

private theorem s0_resolve_log_get_progname {ctx : ExecCtx}
    (hsel : SelectedBodiesPinned ctx) :
    ResolvesTo ctx "idmapping" "log_get_progname" "shadowlog" := by
  have hres := s0_selected_helper_resolution hsel
  unfold SelectedHelperResolutionPinned at hres
  exact hres.2.1

private theorem s0_resolve_strtou_noneg {ctx : ExecCtx}
    (hsel : SelectedBodiesPinned ctx) :
    ResolvesTo ctx "idmapping" "strtou_noneg" "idmapping" := by
  have hres := s0_selected_helper_resolution hsel
  unfold SelectedHelperResolutionPinned at hres
  exact hres.2.2.1

private theorem s0_resolve_maps_lower_root {ctx : ExecCtx}
    (hsel : SelectedBodiesPinned ctx) :
    ResolvesTo ctx "idmapping" "maps_lower_root" "idmapping" := by
  have hres := s0_selected_helper_resolution hsel
  unfold SelectedHelperResolutionPinned at hres
  exact hres.2.2.2.1

private theorem s0_resolve_my_capset {ctx : ExecCtx}
    (hsel : SelectedBodiesPinned ctx) :
    ResolvesTo ctx "idmapping" "my_capset" "idmapping" := by
  have hres := s0_selected_helper_resolution hsel
  unfold SelectedHelperResolutionPinned at hres
  exact hres.2.2.2.2.1

private theorem s0_resolve_mallocarray {ctx : ExecCtx}
    (hsel : SelectedBodiesPinned ctx) :
    ResolvesTo ctx "idmapping" "mallocarray" "idmapping" := by
  have hres := s0_selected_helper_resolution hsel
  unfold SelectedHelperResolutionPinned at hres
  exact hres.2.2.2.2.2.1

private theorem s0_resolve_exit_if_null {ctx : ExecCtx}
    (hsel : SelectedBodiesPinned ctx) :
    ResolvesTo ctx "idmapping" "exit_if_null_" "idmapping" := by
  have hres := s0_selected_helper_resolution hsel
  unfold SelectedHelperResolutionPinned at hres
  exact hres.2.2.2.2.2.2.1

private theorem s0_resolve_seprintf {ctx : ExecCtx}
    (hsel : SelectedBodiesPinned ctx) :
    ResolvesTo ctx "idmapping" "seprintf" "idmapping" := by
  have hres := s0_selected_helper_resolution hsel
  unfold SelectedHelperResolutionPinned at hres
  exact hres.2.2.2.2.2.2.2.1

private theorem s0_resolve_samedev_openat {ctx : ExecCtx}
    (hsel : SelectedBodiesPinned ctx) :
    ResolvesTo ctx "idmapping" "samedev_openat" "open" := by
  have hres := s0_selected_helper_resolution hsel
  unfold SelectedHelperResolutionPinned at hres
  exact hres.2.2.2.2.2.2.2.2.1

private theorem s0_resolve_write_full {ctx : ExecCtx}
    (hsel : SelectedBodiesPinned ctx) :
    ResolvesTo ctx "idmapping" "write_full" "write_full" := by
  have hres := s0_selected_helper_resolution hsel
  unfold SelectedHelperResolutionPinned at hres
  exact hres.2.2.2.2.2.2.2.2.2.1

private theorem s0_resolve_fprintec {ctx : ExecCtx}
    (hsel : SelectedBodiesPinned ctx) :
    ResolvesTo ctx "idmapping" "fprintec" "fprintf" := by
  have hres := s0_selected_helper_resolution hsel
  unfold SelectedHelperResolutionPinned at hres
  exact hres.2.2.2.2.2.2.2.2.2.2.1

private theorem s0_resolve_verify_range {ctx : ExecCtx}
    (hsel : SelectedBodiesPinned ctx) :
    ResolvesTo ctx "newuidmap" "verify_range" "newuidmap" := by
  have hres := s0_selected_helper_resolution hsel
  unfold SelectedHelperResolutionPinned at hres
  exact hres.2.2.2.2.2.2.2.2.2.2.2

/-! ### S0.5 Generic compiled-loop induction with linear fuel -/

private theorem s0_loop_steps_reduce
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine)
    (code : List Instr) (lp k c : Nat)
    (P : WState → Nat → Prop)
    (hstep : ∀ (st : WState) (n fuel : Nat) (last : Option Val),
      P st (n + 1) → c ≤ fuel →
        ∃ (st' : WState) (last' : Option Val),
          runInstrsWith ctx o m fuel code lp last st =
            runInstrsWith ctx o m (fuel - k) code lp last' st' ∧
          P st' n) :
    ∀ (n : Nat) (st : WState) (last : Option Val), P st n →
      ∃ (st' : WState) (last' : Option Val), P st' 0 ∧
        runInstrsWith ctx o m (k * n + c) code lp last st =
          runInstrsWith ctx o m c code lp last' st' := by
  intro n
  induction n with
  | zero =>
      intro st last hP
      have hzero : k * 0 + c = c := by rw [Nat.mul_zero, Nat.zero_add]
      refine ⟨st, last, hP, ?_⟩
      rw [hzero]
  | succ n ih =>
      intro st last hP
      have hge : c ≤ k * (n + 1) + c := Nat.le_add_left c (k * (n + 1))
      obtain ⟨st1, last1, hrun, hP1⟩ :=
        hstep st n (k * (n + 1) + c) last hP hge
      have hkmul : k * (n + 1) = k * n + k := by
        rw [Nat.mul_add, Nat.mul_one]
      have hsub : k * (n + 1) + c - k = k * n + c := by
        rw [hkmul]
        omega
      obtain ⟨st2, last2, hP2, hrun2⟩ := ih st1 last1 hP1
      refine ⟨st2, last2, hP2, ?_⟩
      rw [hrun, hsub]
      exact hrun2

private theorem s0_loop_steps_result
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine)
    (code : List Instr) (lp k c : Nat)
    (P : WState → Nat → Prop)
    (hstep : ∀ (st : WState) (n fuel : Nat) (last : Option Val),
      P st (n + 1) → c ≤ fuel →
        ∃ (st' : WState) (last' : Option Val),
          runInstrsWith ctx o m fuel code lp last st =
            runInstrsWith ctx o m (fuel - k) code lp last' st' ∧
          P st' n)
    (hbase : ∀ (st : WState) (last : Option Val), P st 0 →
      ∃ (st' : WState) (fl : Flow) (last' : Option Val),
        runInstrsWith ctx o m c code lp last st = .ok (st', fl, last')) :
    ∀ (n : Nat) (st : WState) (last : Option Val), P st n →
      ∃ (st' : WState) (fl : Flow) (last' : Option Val),
        runInstrsWith ctx o m (k * n + c) code lp last st =
          .ok (st', fl, last') := by
  intro n st last hP
  obtain ⟨st1, last1, hP1, hrun⟩ :=
    s0_loop_steps_reduce ctx o m code lp k c P hstep n st last hP
  obtain ⟨st2, fl, last2, hbaseRun⟩ := hbase st1 last1 hP1
  rw [hrun, hbaseRun]
  exact ⟨st2, fl, last2, rfl⟩

/-! ### S0.6 Concrete-code stepping macros -/

macro "s0_step_nop" : tactic =>
  `(tactic| rw [gmr_run_nop _ _ _ _ _ _ _ _ (by rfl)])

macro "s0_step_enter" : tactic =>
  `(tactic| rw [gmr_run_enterScope _ _ _ _ _ _ _ _ (by rfl)])

macro "s0_step_exit" : tactic =>
  `(tactic| rw [gmr_run_exitScope _ _ _ _ _ _ _ _ (by rfl)])

macro "s0_step_eval" hev:term : tactic =>
  `(tactic| rw [gmr_run_eval _ _ _ _ _ _ _ _ _ _ _ (by rfl) $hev])

macro "s0_step_jf" "[" hev:term "," hb:term "]" : tactic =>
  `(tactic| rw [gmr_run_jumpIfFalse _ _ _ _ _ _ _ _ _ _ _ _ _ (by rfl) $hev $hb])

private theorem s0_step_nop_smoke
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine)
    (fuel : Nat) (last : Option Val) (st : WState) :
    runInstrsWith ctx o m (fuel + 1) gmrCode 32 last st =
      runInstrsWith ctx o m fuel gmrCode 33 last st := by
  s0_step_nop

private theorem s0_step_eval_smoke
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (fuel : Nat)
    (st st' : WState) (v : Val) (last : Option Val)
    (hev : Sealean.C.Source.Admission.evalExpr ctx (machineHooks m) fuel (.intConst 0 .i32) st =
      .ok (st', .normal, some v)) :
    runInstrsWith ctx o m (fuel + 1)
        [.nop, .eval (.intConst 0 .i32)] 1 last st =
      runInstrsWith ctx o m fuel
        [.nop, .eval (.intConst 0 .i32)] 2 (some v) st' := by
  s0_step_eval hev

private theorem s0_step_jf_smoke
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (fuel : Nat)
    (st st' : WState) (v : Val) (b : Bool) (last : Option Val)
    (hev : Sealean.C.Source.Admission.evalExpr ctx (machineHooks m) fuel (.intConst 0 .i32) st =
      .ok (st', .normal, some v))
    (hb : truthyM v st' = .ok (st', .normal, some b)) :
    runInstrsWith ctx o m (fuel + 1)
        [.jumpIfFalse (.intConst 0 .i32) 5] 0 last st =
      runInstrsWith ctx o m fuel
        [.jumpIfFalse (.intConst 0 .i32) 5] (if b then 1 else 5) last st' := by
  s0_step_jf [hev, hb]

/-! ### S0.7 Generic a2i statement-expression condition contract -/

private theorem s0_convertM_i32_int_apply (x : Int) (st : WState) :
    convertM .i32 (.int x) st =
      .ok (st, .normal, some (.int (Val.normalize 32 x))) := rfl

private theorem s0_eval_stmtExpr_some
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (body : List TStmt) (e : TExpr) (ty : CTy)
    (st st' st'' : WState) (last v' : Val)
    (hblock : h.block fuel body st = .ok (st', .normal, some (some last)))
    (hconv : convertM ty last st' = .ok (st'', .normal, some v')) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.stmtExpr body (some e) ty) st =
      .ok (st'', .normal, some v') :=
  gmr_eval_stmtExpr_some ctx h fuel body e ty st st' st'' last v' hblock hconv

/-- A GNU statement expression whose block returns an `.i32` value is compared
with `-1` exactly as the three `a2i` conditions in `get_map_ranges` do. -/
private theorem s0_eval_a2i_stmtExpr_eq_neg1
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (body : List TStmt) (e : TExpr)
    (st st' st'' : WState) (last : Val) (a : Int)
    (hblock : h.block (fuel + 1) body st =
      .ok (st', .normal, some (some last)))
    (hconv : convertM .i32 last st' = .ok (st'', .normal, some (.int a)))
    (ha0 : 0 ≤ a) (ha1 : a < (2 : Int) ^ 32) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 3)
      (.binary .eq
        (.stmtExpr body (some e) .i32)
        (.unary .minus (.intConst 1 .i32) .i32) .i32) st =
      .ok (st'', .normal,
        some (.int (if a = Val.normalize 32 (-1) then 1 else 0))) := by
  have hlhs : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 2)
      (.stmtExpr body (some e) .i32) st =
      .ok (st'', .normal, some (.int a)) :=
    s0_eval_stmtExpr_some ctx h (fuel + 1) body e .i32
      st st' st'' last (.int a) hblock hconv
  have hrhs := s0_eval_minus_one_i32 ctx h fuel st''
  have hb := s0_eval_binary_eq_i32 ctx h (fuel + 2)
    (.stmtExpr body (some e) .i32)
    (.unary .minus (.intConst 1 .i32) .i32)
    st st'' st'' a (Val.normalize 32 (-1))
    rfl rfl hlhs hrhs ha0 ha1
    (by
      unfold Val.normalize
      exact Int.emod_nonneg (-1) (by decide))
    (by
      unfold Val.normalize
      have hp : (2 : Int) ^ 32 = 4294967296 := by decide
      rw [hp]
      exact Int.emod_lt_of_pos (-1) (by decide))
  exact hb

/-! ### S0.8 Shared arithmetic, conversion and load-bound wrappers -/

private theorem s0_convertFrom_i32_i32 {a : Int}
    (hlo : -((2 : Int) ^ 31) ≤ a) (hhi : a < (2 : Int) ^ 31) :
    CTy.convertFrom .i32 .i32 (.int a) = .ok (.int (Val.normalize 32 a)) :=
  gmr_convertFrom_i32_i32 hlo hhi

private theorem s0_convertFrom_i32_i32_canon {a : Int}
    (h0 : 0 ≤ a) (h1 : a < (2 : Int) ^ 32) :
    CTy.convertFrom .i32 .i32 (.int a) = .ok (.int a) :=
  gmr_convertFrom_i32_i32_canon h0 h1

private theorem s0_convertFrom_u64_u64 {a : Int}
    (h0 : 0 ≤ a) (h1 : a < (2 : Int) ^ 64) :
    CTy.convertFrom .u64 .u64 (.int a) = .ok (.int a) :=
  gmr_convertFrom_u64_u64 h0 h1

private theorem s0_applyBin_eq_i32 (obj : ObjMem) (a b : Int)
    (ha0 : 0 ≤ a) (ha1 : a < (2 : Int) ^ 32)
    (hb0 : 0 ≤ b) (hb1 : b < (2 : Int) ^ 32) :
    applyBin obj .eq .i32 .i32 .i32 (.int a) (.int b) =
      .ok (.int (if a = b then 1 else 0)) :=
  gmr_applyBin_eq_i32 obj a b ha0 ha1 hb0 hb1

private theorem s0_applyBin_ne_i32_signed (obj : ObjMem) (a b : Int)
    (ha0 : -((2 : Int) ^ 31) ≤ a) (ha1 : a < (2 : Int) ^ 31)
    (hb0 : -((2 : Int) ^ 31) ≤ b) (hb1 : b < (2 : Int) ^ 31) :
    applyBin obj .ne .i32 .i32 .i32 (.int a) (.int b) =
      .ok (.int (if a ≠ b then 1 else 0)) :=
  gmr_applyBin_ne_i32_signed obj a b ha0 ha1 hb0 hb1

private theorem s0_applyBin_lt_i32 (obj : ObjMem) (a b : Int)
    (ha0 : -((2 : Int) ^ 31) ≤ a) (ha1 : a < (2 : Int) ^ 31)
    (hb0 : -((2 : Int) ^ 31) ≤ b) (hb1 : b < (2 : Int) ^ 31) :
    applyBin obj .lt .i32 .i32 .i32 (.int a) (.int b) =
      .ok (.int (if a < b then 1 else 0)) :=
  gmr_applyBin_lt_i32 obj a b ha0 ha1 hb0 hb1

private theorem s0_applyBin_add_i32_zero (obj : ObjMem) (a : Int)
    (ha0 : 0 ≤ a) (ha1 : a < (2 : Int) ^ 31) :
    applyBin obj .add .i32 .i32 .i32 (.int a) (.int 0) = .ok (.int a) :=
  gmr_applyBin_add_i32_zero obj a ha0 ha1

private theorem s0_applyBin_gt_u64 (obj : ObjMem) (a b : Int)
    (ha0 : 0 ≤ a) (ha1 : a < (2 : Int) ^ 64)
    (hb0 : 0 ≤ b) (hb1 : b < (2 : Int) ^ 64) :
    applyBin obj .gt .i32 .u64 .u64 (.int a) (.int b) =
      .ok (.int (if a > b then 1 else 0)) :=
  gmr_applyBin_gt_u64 obj a b ha0 ha1 hb0 hb1

private theorem s0_applyBin_sub_u64_u32 (obj : ObjMem) (b : Int)
    (hb0 : 0 ≤ b) (hb1 : b < (2 : Int) ^ 64) :
    applyBin obj .sub .u64 .u32 .u64 (.int 4294967295) (.int b) =
      .ok (.int (Val.normalize 64 (4294967295 - b))) :=
  gmr_applyBin_sub_u64_u32 obj b hb0 hb1

private theorem s0_loadScalar_i32_bounds {obj : ObjMem} {r : Ref} {z : Int}
    (h : loadScalar obj r .i32 = .ok (.int z)) :
    -((2 : Int) ^ 31) ≤ z ∧ z < (2 : Int) ^ 31 :=
  gmr_loadScalar_i32_bounds h

private theorem s0_normalize_64_bounds (x : Int) :
    0 ≤ Val.normalize 64 x ∧ Val.normalize 64 x < (2 : Int) ^ 64 :=
  normalize_64_bounds x

private theorem s0_truthy_int (a : Int) :
    truthyM (.int a) = EvalM.pure (decide (a ≠ 0)) :=
  gmr_truthy_int a

/-! ### S0.9 Generic loop-condition helpers -/

private theorem s0_loop_jf_step
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine)
    (code : List Instr) (lp exitPc d fuel : Nat)
    (e : TExpr) (last : Option Val) (st st1 st' : WState)
    (last' : Option Val) (v : Val)
    (hcode : code[lp]? = some (.jumpIfFalse e exitPc))
    (hev : Sealean.C.Source.Admission.evalExpr ctx (machineHooks m) fuel e st =
      .ok (st1, .normal, some v))
    (hb : truthyM v st1 = .ok (st1, .normal, some true))
    (hbody : runInstrsWith ctx o m fuel code (lp + 1) last st1 =
      runInstrsWith ctx o m (fuel - d) code lp last' st')
    (hge : d ≤ fuel) :
    runInstrsWith ctx o m (fuel + 1) code lp last st =
      runInstrsWith ctx o m ((fuel + 1) - (d + 1)) code lp last' st' := by
  rw [s0_run_jumpIfFalse_true ctx o m fuel code lp last st st1 e exitPc v hcode hev hb]
  have hsub : fuel + 1 - (d + 1) = fuel - d := by omega
  rw [hsub]
  exact hbody

private theorem s0_loop_jf_exit
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine)
    (code : List Instr) (lp exitPc fuel : Nat)
    (e : TExpr) (last : Option Val) (st st1 : WState) (v : Val)
    (hcode : code[lp]? = some (.jumpIfFalse e exitPc))
    (hev : Sealean.C.Source.Admission.evalExpr ctx (machineHooks m) fuel e st =
      .ok (st1, .normal, some v))
    (hb : truthyM v st1 = .ok (st1, .normal, some false)) :
    runInstrsWith ctx o m (fuel + 1) code lp last st =
      runInstrsWith ctx o m fuel code exitPc last st1 :=
  s0_run_jumpIfFalse_false ctx o m fuel code lp last st st1 e exitPc v
    hcode hev hb

/-! ### S0.10 Generic a2i condition contract at PC28/37/46 -/

private theorem gmr_a2i37_jfCond :
    gmrJfCond 37 =
      .binary .eq
        (.stmtExpr (gmrA2iBody 37) (gmrA2iVal 37) (gmrA2iTy 37))
        (.unary .minus (.intConst 1 .i32) .i32) .i32 := by rfl

private theorem gmr_a2i46_jfCond :
    gmrJfCond 46 =
      .binary .eq
        (.stmtExpr (gmrA2iBody 46) (gmrA2iVal 46) (gmrA2iTy 46))
        (.unary .minus (.intConst 1 .i32) .i32) .i32 := by rfl

private theorem s0_eval_a2i_jfCond
    (ctx : ExecCtx) (h : Hooks) (pc : Nat) (fuel : Nat)
    (st st' st'' : WState) (last : Val) (a : Int)
    (hjf : gmrJfCond pc =
      .binary .eq
        (.stmtExpr (gmrA2iBody pc) (gmrA2iVal pc) (gmrA2iTy pc))
        (.unary .minus (.intConst 1 .i32) .i32) .i32)
    (hv : ∃ e : TExpr, gmrA2iVal pc = some e)
    (ht : gmrA2iTy pc = .i32)
    (hblock : h.block (fuel + 1) (gmrA2iBody pc) st =
      .ok (st', .normal, some (some last)))
    (hconv : convertM .i32 last st' = .ok (st'', .normal, some (.int a)))
    (ha0 : 0 ≤ a) (ha1 : a < (2 : Int) ^ 32) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 3) (gmrJfCond pc) st =
      .ok (st'', .normal,
        some (.int (if a = Val.normalize 32 (-1) then 1 else 0))) := by
  rcases hv with ⟨e, hv⟩
  rw [hjf, hv, ht]
  exact s0_eval_a2i_stmtExpr_eq_neg1 ctx h fuel (gmrA2iBody pc) e
    st st' st'' last a hblock hconv ha0 ha1

private theorem s0_eval_a2i28_jfCond
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (st st' st'' : WState) (last : Val) (a : Int)
    (hblock : h.block (fuel + 1) (gmrA2iBody 28) st =
      .ok (st', .normal, some (some last)))
    (hconv : convertM .i32 last st' = .ok (st'', .normal, some (.int a)))
    (ha0 : 0 ≤ a) (ha1 : a < (2 : Int) ^ 32) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 3) (gmrJfCond 28) st =
      .ok (st'', .normal,
        some (.int (if a = Val.normalize 32 (-1) then 1 else 0))) :=
  s0_eval_a2i_jfCond ctx h 28 fuel st st' st'' last a gmr_a2i28_jfCond
    ⟨_, rfl⟩ rfl hblock hconv ha0 ha1

private theorem s0_eval_a2i37_jfCond
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (st st' st'' : WState) (last : Val) (a : Int)
    (hblock : h.block (fuel + 1) (gmrA2iBody 37) st =
      .ok (st', .normal, some (some last)))
    (hconv : convertM .i32 last st' = .ok (st'', .normal, some (.int a)))
    (ha0 : 0 ≤ a) (ha1 : a < (2 : Int) ^ 32) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 3) (gmrJfCond 37) st =
      .ok (st'', .normal,
        some (.int (if a = Val.normalize 32 (-1) then 1 else 0))) :=
  s0_eval_a2i_jfCond ctx h 37 fuel st st' st'' last a gmr_a2i37_jfCond
    ⟨_, rfl⟩ rfl hblock hconv ha0 ha1

private theorem s0_eval_a2i46_jfCond
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (st st' st'' : WState) (last : Val) (a : Int)
    (hblock : h.block (fuel + 1) (gmrA2iBody 46) st =
      .ok (st', .normal, some (some last)))
    (hconv : convertM .i32 last st' = .ok (st'', .normal, some (.int a)))
    (ha0 : 0 ≤ a) (ha1 : a < (2 : Int) ^ 32) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 3) (gmrJfCond 46) st =
      .ok (st'', .normal,
        some (.int (if a = Val.normalize 32 (-1) then 1 else 0))) :=
  s0_eval_a2i_jfCond ctx h 46 fuel st st' st'' last a gmr_a2i46_jfCond
    ⟨_, rfl⟩ rfl hblock hconv ha0 ha1

/-! ### S0.11 Generic expression assembly and frame-step helpers -/

private theorem s0_evalLValue_indirection_rfl
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (e : TExpr) (ty : CTy) :
    evalLValue ctx h (fuel + 1) (.unary .indirection e ty) =
      (do
        let p ← Sealean.C.Source.Admission.evalExpr ctx h fuel e
        match p with
        | .ptr b o =>
            EvalM.pure
              ({ ref := { block := b, off := o }, ty := ty, bit := none } :
                Sealean.C.Source.Admission.LValue)
        | _ => EvalM.fail .undefinedValue :
          EvalM Sealean.C.Source.Admission.LValue) := rfl

private theorem s0_evalExpr_call_direct_rfl
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (name : String) (kind : IdentKind) (calleeTy : CTy)
    (args : List TExpr) (ty : CTy) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1)
      (.call (.ident name kind calleeTy) args .direct ty) =
      (do
        let vs ← Sealean.C.Source.Admission.evalArgs ctx h fuel args
        h.call fuel (.direct name (kind == .libFunc)) vs ty : EvalM Val) := rfl

private theorem s0_evalExpr_assign_rfl
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (lhs rhs : TExpr) (ty : CTy) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1)
      (.assign .assign lhs rhs ty) =
      (do
        let lv ← evalLValue ctx h fuel lhs
        let v ← Sealean.C.Source.Admission.evalExpr ctx h fuel rhs
        let v' ← convertM lv.ty v
        writeLValue lv v'
        convertM ty v' : EvalM Val) := rfl

private theorem s0_evalLValue_indirection_apply
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (e : TExpr) (ty : CTy)
    (st st1 : WState) (b : Block) (o : Offset)
    (he : Sealean.C.Source.Admission.evalExpr ctx h fuel e st =
      .ok (st1, .normal, some (.ptr b o))) :
    evalLValue ctx h (fuel + 1) (.unary .indirection e ty) st =
      .ok (st1, .normal,
        some { ref := { block := b, off := o }, ty := ty, bit := none }) := by
  rw [s0_evalLValue_indirection_rfl ctx h fuel e ty]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [he]
  dsimp only
  rw [totality_evalM_pure_apply]

private theorem s0_eval_call_direct_apply
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (name : String) (kind : IdentKind) (calleeTy : CTy)
    (args : List TExpr) (ty : CTy)
    (st st1 st2 : WState) (vs : List Val) (fl : Flow) (v : Val)
    (hargs : Sealean.C.Source.Admission.evalArgs ctx h fuel args st =
      .ok (st1, .normal, some vs))
    (hcall : h.call fuel (.direct name (kind == .libFunc)) vs ty st1 =
      .ok (st2, fl, some v)) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1)
      (.call (.ident name kind calleeTy) args .direct ty) st =
      .ok (st2, fl, some v) := by
  rw [s0_evalExpr_call_direct_rfl ctx h fuel name kind calleeTy args ty]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hargs]
  dsimp only
  exact hcall

private theorem s0_eval_assign_apply
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (lhs rhs : TExpr) (ty : CTy)
    (st st1 st2 st3 : WState) (lv : Sealean.C.Source.Admission.LValue)
    (v v' v'' : Val)
    (hlv : evalLValue ctx h fuel lhs st = .ok (st1, .normal, some lv))
    (hr : Sealean.C.Source.Admission.evalExpr ctx h fuel rhs st1 =
      .ok (st2, .normal, some v))
    (hconv1 : CTy.convert lv.ty v = .ok v')
    (hwrite : writeLValue lv v' st2 = .ok (st3, .normal, some ()))
    (hconv2 : CTy.convert ty v' = .ok v'') :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1)
      (.assign .assign lhs rhs ty) st =
      .ok (st3, .normal, some v'') := by
  rw [s0_evalExpr_assign_rfl ctx h fuel lhs rhs ty]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hlv]
  dsimp only
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hr]
  dsimp only
  have hconv1E : convertM lv.ty v st2 = .ok (st2, .normal, some v') := by
    unfold convertM
    rw [hconv1]
    rfl
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hconv1E]
  dsimp only
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hwrite]
  dsimp only
  have hconv2E : convertM ty v' st3 = .ok (st3, .normal, some v'') := by
    unfold convertM
    rw [hconv2]
    rfl
  rw [hconv2E]

private theorem s0_setTop_frames (st : WState) (f f0 : Frame) (rest : List Frame)
    (h : st.frames = f0 :: rest) :
    (st.setTop f).frames = f :: rest := by
  simp [WState.setTop, h]

private theorem s0_setTop_head (st : WState) (f f0 : Frame) (rest : List Frame)
    (h : st.frames = f0 :: rest) :
    (st.setTop f).frames.head? = some f := by
  rw [s0_setTop_frames st f f0 rest h]
  rfl

private theorem s0_setTop_setObj (st : WState) (f : Frame) (obj : ObjMem) :
    (st.setTop f).setObj obj = (st.setObj obj).setTop f := by
  cases h : st.frames with
  | nil => simp [WState.setTop, WState.setObj, h]
  | cons g rest => simp [WState.setTop, WState.setObj, h]

private theorem s0_setTop_setTop (st : WState) (f g : Frame) :
    (st.setTop f).setTop g = st.setTop g := by
  cases h : st.frames with
  | nil => simp [WState.setTop, h]
  | cons f0 rest => simp [WState.setTop, h]

private theorem s0_setTop_cursor_frames (st : WState) (f f0 : Frame) (rest : List Frame)
    (name : String) (lv : LocalVal) (cur : Nat)
    (h : st.frames = f0 :: rest) :
    (st.setTop { f with cursor := cur, locals := (name, lv) :: f.locals }).frames.head? =
      some { f with cursor := cur, locals := (name, lv) :: f.locals } := by
  simp [WState.setTop, h]

private theorem s0_local_cons_ne (f : Frame) (name : String) (lv : LocalVal)
    (key : String) (hne : key ≠ name) :
    ({ f with locals := (name, lv) :: f.locals } : Frame).local? key = f.local? key :=
  gmr_local?_cons_ne f name lv key hne

private theorem s0_local_cons_eq (f : Frame) (name : String) (lv : LocalVal) :
    ({ f with locals := (name, lv) :: f.locals } : Frame).local? name = some lv :=
  gmr_local?_cons_eq f name lv

/-! ### PC28 a2i condition proof -/

private theorem gmr_normalize32_idem (x : Int) :
    Val.normalize 32 (Val.normalize 32 x) = Val.normalize 32 x := by
  unfold Val.normalize
  have hpow : (2 : Int) ^ 32 = 4294967296 := by decide
  rw [hpow]
  exact Int.emod_eq_of_lt (Int.emod_nonneg x (by decide)) (Int.emod_lt_of_pos x (by decide))

private theorem gmr_head_mem {st : WState} {f : Frame}
    (h : st.frames.head? = some f) : f ∈ st.frames := by
  cases hfr : st.frames with
  | nil => simp [hfr] at h
  | cons g rest =>
      simp only [hfr, List.head?_cons, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self

private theorem gmr_updateTop_cons (st : WState) (g : Frame → Frame)
    (f : Frame) (rest : List Frame) (h : st.frames = f :: rest) :
    (updateTop st g).frames = g f :: rest := by
  simp [updateTop, h]

private theorem gmr_updateTop_head (st : WState) (g : Frame → Frame)
    (f : Frame) (rest : List Frame) (h : st.frames = f :: rest) :
    (updateTop st g).frames.head? = some (g f) := by
  rw [gmr_updateTop_cons st g f rest h]
  rfl

private theorem gmr_block_lt_next {m : Mem} (hm : PinnedMemProfile m) {b : Block}
    (hb : m.blocks b ≠ none) : b < m.next := by
  rcases hm with ⟨_, _, _, _, _, hhigh, _⟩
  exact totality_blocks_ne_none_lt_of_high hhigh hb

private theorem gmr_setTop_obj (st : WState) (f : Frame) :
    (st.setTop f).obj = st.obj := by
  cases h : st.frames <;> simp [WState.setTop, h]

private theorem gmr_setTop_globals (st : WState) (f : Frame) :
    (st.setTop f).globals = st.globals := by
  cases h : st.frames <;> simp [WState.setTop, h]

private theorem gmr_setTop_strings (st : WState) (f : Frame) :
    (st.setTop f).strings = st.strings := by
  cases h : st.frames <;> simp [WState.setTop, h]

private theorem gmr_setTop_unit (st : WState) (f : Frame) :
    (st.setTop f).unit = st.unit := by
  cases h : st.frames <;> simp [WState.setTop, h]

private theorem gmr_updateTop_obj (st : WState) (g : Frame → Frame) :
    (updateTop st g).obj = st.obj := by
  cases h : st.frames <;> simp [updateTop, h]

private theorem gmr_storeScalar_other_blocks {m m' : ObjMem} {r : Ref} {t : OTy}
    {v : Val} (h : storeScalar m r t v = .ok m') {b : Block} (hb : b ≠ r.block) :
    m'.mem.blocks b = m.mem.blocks b := by
  obtain ⟨c, hc, blk, hblk, hbound, halign, hw, hmem⟩ := totality_storeScalar_shape h
  rw [hmem]
  simp [hb]

private theorem gmr_storeScalar_u64_ok {obj : ObjMem} {r : Ref} {v : Val}
    {blk : Alloc} (hblk : obj.mem.blocks r.block = some blk)
    (hbound : r.off + 8 ≤ blk.size) (halign : r.off % 8 = 0)
    (hwr : blk.canWrite r.off 8 = true) :
    ∃ obj', storeScalar obj r .u64 v = .ok obj' ∧
      obj'.mem.next = obj.mem.next ∧
      (∀ b, b ≠ r.block → obj'.mem.blocks b = obj.mem.blocks b) ∧
      ∃ blk', obj'.mem.blocks r.block = some blk' ∧ blk'.size = blk.size ∧
        blk'.writable = blk.writable := by
  obtain ⟨obj', hstore, hother, hnext⟩ :=
    totality_storeScalar_ok_of (m := obj) (r := r) (t := .u64) (v := v)
      (c := .u64) rfl hblk hbound halign hwr
  obtain ⟨blk0, c0, hblk0, blk', hblk', hsize', hwr'⟩ :=
    totality_storeScalar_block_shape hstore
  have hblk0eq : blk0 = blk := Option.some.inj (hblk0.symm.trans hblk)
  subst hblk0eq
  exact ⟨obj', hstore, hnext, hother, blk', hblk', hsize', hwr'⟩

private theorem gmr_runtimeInvariant_store_away
    {ctx : ExecCtx} {st : WState} {r : Ref} {t : OTy} {v : Val} {obj' : ObjMem}
    (hrt : PinnedRuntimeInvariant ctx st)
    (hstore : storeScalar st.obj r t v = .ok obj')
    (hr_ne_errno : r.block ≠ Sealean.Extern.errnoBlock)
    (hr_ne_glob : ∀ g ∈ st.globals, g.block ≠ r.block)
    (hr_ne_str : ∀ p ∈ st.strings, p.2 ≠ r.block) :
    PinnedRuntimeInvariant ctx (st.setObj obj') := by
  obtain ⟨c, hc, blk, hblk, hbound, halign, hw, hmem⟩ :=
    totality_storeScalar_shape hstore
  have hmemBlocks : ∀ b, obj'.mem.blocks b =
      if b = r.block then some (blk.writeRange r.off (c.encode v))
      else st.obj.mem.blocks b := by
    intro b
    rw [hmem]
  have hnext : obj'.mem.next = st.obj.mem.next := by rw [hmem]
  have hother : ∀ b, b ≠ r.block → obj'.mem.blocks b = st.obj.mem.blocks b := by
    intro b hb
    rw [hmemBlocks]
    simp [hb]
  have hblkShape : ∃ a b', st.obj.mem.blocks r.block = some a ∧
      obj'.mem.blocks r.block = some b' ∧ b'.size = a.size ∧ b'.writable = a.writable := by
    refine ⟨blk, blk.writeRange r.off (c.encode v), hblk, ?_,
      Alloc.writeRange_size _ _ _, rfl⟩
    rw [hmemBlocks]
    simp
  rcases hrt with ⟨hmemP, hwmem, hwf, hptr, hstr, hframe, hstrlt, hgloblt⟩
  rcases hmemP with ⟨h0, hpos, hneq, hexitlt, hexitnone, hhigh, blkE, herrBlk,
    herrSize, herrWrite, herrCells⟩
  have hr_blk_ne_none : st.obj.mem.blocks r.block ≠ none := by
    rw [hblk]
    simp
  have hr_lt_next : r.block < st.obj.mem.next :=
    gmr_block_lt_next ⟨h0, hpos, hneq, hexitlt, hexitnone, hhigh, blkE, herrBlk,
      herrSize, herrWrite, herrCells⟩ hr_blk_ne_none
  have hnewmem : PinnedMemProfile obj'.mem := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, blkE, ?_, ?_, ?_, ?_⟩
    · have h0ne : (0 : Block) ≠ r.block := by
        intro hEq
        rw [hEq] at h0
        rw [hblk] at h0
        simp at h0
      rw [hother 0 h0ne]
      exact h0
    · rw [hnext]; exact hpos
    · rw [hnext]; exact hneq
    · rw [hnext]; exact hexitlt
    · have hexitne : exitBoundaryBlock ≠ r.block := by
        intro hEq
        rw [hEq] at hexitnone
        rw [hblk] at hexitnone
        simp at hexitnone
      rw [hother exitBoundaryBlock hexitne]
      exact hexitnone
    · intro b hb
      rw [hnext] at hb
      have hbne : b ≠ r.block := by
        intro hEq
        rw [hEq] at hb
        exact Nat.not_le_of_gt hr_lt_next hb
      rw [hother b hbne]
      exact hhigh b hb
    · rw [hother Sealean.Extern.errnoBlock (Ne.symm hr_ne_errno)]
      exact herrBlk
    · exact herrSize
    · exact herrWrite
    · intro i hi
      obtain ⟨u, hu⟩ := herrCells i hi
      refine ⟨u, ?_⟩
      unfold Mem.cell? at hu ⊢
      rw [hother Sealean.Extern.errnoBlock (Ne.symm hr_ne_errno)]
      exact hu
  have hworldmem : (st.setObj obj').world.mem = (st.setObj obj').obj.mem := rfl
  have hwf' : (st.setObj obj').world.wellFormedB = true := by
    change ({ st.world with mem := obj'.mem } : Sealean.Extern.World).wellFormedB = true
    apply totality_wellFormedB_update_mem hwf (by rw [hnext]; exact hpos)
    rw [hnext, hother st.obj.mem.next (Nat.ne_of_gt hr_lt_next)]
    exact hhigh st.obj.mem.next (Nat.le_refl _)
  have hptr' : PinnedOptionalPointerGlobals (st.setObj obj') := by
    unfold PinnedOptionalPointerGlobals at hptr ⊢
    rcases hptr with ⟨hA, hB, hC, hD⟩
    have lift : ∀ (unit name : String), PinnedPointerGlobal st unit name →
        PinnedPointerGlobal (st.setObj obj') unit name := by
      intro unit name hG g hg
      unfold PinnedPointerGlobal at hG
      have hg0 : st.globalOf? unit name = some g := by
        simpa [WState.setObj, WState.globalOf?] using hg
      obtain ⟨hne, b, o, hload⟩ := hG g hg0
      refine ⟨hne, b, o, ?_⟩
      have hgmem : g ∈ st.globals := totality_globalOf?_mem hg0
      have hgb : g.block ≠ r.block := hr_ne_glob g hgmem
      have heq : obj'.mem.blocks g.block = st.obj.mem.blocks g.block :=
        hother g.block hgb
      show loadScalar obj' { block := g.block, off := g.off } (.ptr .void) = .ok (.ptr b o)
      rw [totality_loadScalar_congr_blocks (obj := obj') (obj' := st.obj)
        (r := { block := g.block, off := g.off }) (t := .ptr .void) heq]
      exact hload
    exact ⟨lift _ _ hA, lift _ _ hB, lift _ _ hC, lift _ _ hD⟩
  have hstr' : PinnedStringsProfile ctx (st.setObj obj') := by
    unfold PinnedStringsProfile at hstr ⊢
    rcases hstr with ⟨h1, h2⟩
    have lift : ∀ bytes : List Nat, PinnedLiteralReady st bytes →
        PinnedLiteralReady (st.setObj obj') bytes := by
      intro bytes hready
      obtain ⟨b, hsome, hne, hcs⟩ := hready
      refine ⟨b, ?_, hne, ?_⟩
      · show st.stringBlock? bytes = some b
        exact hsome
      · obtain ⟨p, hp, hpb⟩ := totality_stringBlock?_mem hsome
        have hbne : b ≠ r.block := by
          intro hb
          exact hr_ne_str p hp (hpb.trans hb)
        have heq : obj'.mem.blocks b = st.obj.mem.blocks b := hother b hbne
        show CStringAt obj'.mem b 0 (bytes.map (fun n => UInt8.ofNat n))
        rw [totality_cstringAt_congr_blocks (m := obj'.mem) (m' := st.obj.mem)
          (b := b) heq]
        exact hcs
    exact ⟨fun u hu bytes hb => lift bytes (h1 u hu bytes hb),
      fun u hu hc bytes hb => lift bytes (h2 u hu hc bytes hb)⟩
  have hframe' : PinnedFrameInvariant (st.setObj obj') := by
    intro f hf
    have hfmem : f ∈ st.frames := by simpa [WState.setObj] using hf
    obtain ⟨b0, hb0, hcan, hcur, hret, hloc, hsc⟩ := hframe f hfmem
    by_cases hfb : f.block = r.block
    · rcases hblkShape with ⟨a, b', ha, hb', hsz, hwr⟩
      have haf : a = b0 := by
        have h1 : some a = some b0 := by
          rw [← ha, ← hfb]
          exact hb0
        exact Option.some.inj h1
      have hb'f : obj'.mem.blocks f.block = some b' := by
        rw [hfb]
        exact hb'
      have hsz' : b0.size = b'.size := by rw [← haf, hsz]
      have hcan' : b'.canWrite 0 b'.size = true := by
        have hcw : b'.canWrite 0 b'.size = a.canWrite 0 a.size := by
          unfold Alloc.canWrite
          rw [hsz, hwr]
        rw [hcw, haf]
        exact hcan
      refine ⟨b', hb'f, hcan', ?_, ?_, ?_, ?_⟩
      · show f.cursor ≤ b'.size
        rw [← hsz']; exact hcur
      · show f.retSlot + 8 ≤ b'.size
        rw [← hsz']; exact hret
      · intro p hp
        show p.2.off + p.2.ty.sizeOf ≤ b'.size
        rw [← hsz']; exact hloc p hp
      · intro sc hs p hp
        show p.2.off + p.2.ty.sizeOf ≤ b'.size
        rw [← hsz']; exact hsc sc hs p hp
    · have heq : obj'.mem.blocks f.block = st.obj.mem.blocks f.block :=
        hother f.block hfb
      refine ⟨b0, ?_, hcan, hcur, hret, hloc, hsc⟩
      change obj'.mem.blocks f.block = some b0
      rw [heq]
      exact hb0
  refine ⟨hnewmem, hworldmem, hwf', hptr', hstr', hframe', ?_, ?_⟩
  · intro p hp
    change p.2 < obj'.mem.next
    rw [hnext]
    exact hstrlt p hp
  · intro g hg
    change g.block < obj'.mem.next
    rw [hnext]
    exact hgloblt g hg

private theorem s0_callWith_lib_apply
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (fuel : Nat)
    (name : String) (vs : List Val) (ty : CTy) (st : WState) :
    callWith ctx o m (fuel + 1) (.direct name true) vs ty st =
      externCall o st name vs ty st := by
  unfold callWith
  simp only [EvalM.bind, EvalM.get]
  rfl

private theorem gmr_eval_intConst_zero_i32 (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (st : WState) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.intConst 0 .i32) st =
      .ok (st, .normal, some (.int 0)) := by
  have hnorm : Val.normalize 32 (0 : Int) = 0 := by decide
  simpa [hnorm] using gmr_eval_intConst_i32_apply ctx h fuel 0 st

private theorem gmr_list6_last {a1 a2 a3 a4 a5 a6 : Val}
    {b1 b2 b3 b4 b5 b6 : Val}
    (h : [a1, a2, a3, a4, a5, a6] = [b1, b2, b3, b4, b5, b6]) : a6 = b6 := by
  simp only [List.cons.injEq, and_true] at h
  exact h.2.2.2.2.2

private theorem gmr_val_ptr_left {b1 b2 : Block} {o1 o2 : Offset}
    (h : (Val.ptr b1 o1) = (Val.ptr b2 o2)) : b1 = b2 := by
  cases h; rfl

private theorem gmr_val_ptr_right {b1 b2 : Block} {o1 o2 : Offset}
    (h : (Val.ptr b1 o1) = (Val.ptr b2 o2)) : o1 = o2 := by
  cases h; rfl

private theorem gmr_a2i28_call_eq :
    gmrA2i28CallExpr =
      .call (.ident "strtou_noneg" .func
        (.func .u64 [(.ptr .i8), (.ptr (.ptr .i8)), .i32, .u64, .u64,
          (.ptr .i32)] false))
        [(.subscript (.ident "argv" .local (.ptr (.ptr .i8)))
            (.binary .add (.ident "i" .local .i32) (.intConst 0 .i32) .i32)
            (.ptr .i8)),
         (.cast (.ptr (.ptr .i8)) (.ident "endp_" .local (.ptr (.ptr .i8)))),
         (.intConst 0 .i32),
         (.ident "min_" .local .u64),
         (.ident "max_" .local .u64),
         (.unary .address (.ident "status" .local .i32) (.ptr .i32))]
        .direct .u64 := by rfl

private theorem gmr_a2i28_x0 :
    (gmrA2iCodeW 28)[0]? = some .enterScope := by rfl
private theorem gmr_a2i28_x1 :
    (gmrA2iCodeW 28)[1]? = some (.decl "n_" (.ptr .u64)
      (some (.expr (gmrA2iAddrField "upper" 0)))) := by
  rw [gmr_a2i28_w_1, gmr_a2i28_decl_name_0, gmr_a2i28_decl_ty_0, gmr_a2i28_decl_init_0]
private theorem gmr_a2i28_x2 :
    (gmrA2iCodeW 28)[2]? = some (.decl "endp_" (.ptr (.ptr .i8))
      (some (.expr gmrA2iNullPtrExpr))) := by
  rw [gmr_a2i28_w_2, gmr_a2i28_decl_name_1, gmr_a2i28_decl_ty_1, gmr_a2i28_decl_init_1]
private theorem gmr_a2i28_x3 :
    (gmrA2iCodeW 28)[3]? = some (.decl "min_" .u64
      (some (.expr (.intConst 0 .i32)))) := by
  rw [gmr_a2i28_w_3, gmr_a2i28_decl_name_2, gmr_a2i28_decl_ty_2, gmr_a2i28_decl_init_2]
private theorem gmr_a2i28_x4 :
    (gmrA2iCodeW 28)[4]? = some (.decl "max_" .u64
      (some (.expr gmrA2iMaxConstExpr))) := by
  rw [gmr_a2i28_w_4, gmr_a2i28_decl_name_3, gmr_a2i28_decl_ty_3, gmr_a2i28_decl_init_3]
private theorem gmr_a2i28_x5 :
    (gmrA2iCodeW 28)[5]? = some (.decl "status" .i32 none) := by
  rw [gmr_a2i28_w_5, gmr_a2i28_decl_name_4, gmr_a2i28_decl_ty_4, gmr_a2i28_decl_init_4]
private theorem gmr_a2i28_x6 :
    (gmrA2iCodeW 28)[6]? =
      some (.eval (.assign .assign
        (.unary .indirection (.ident "n_" .local (.ptr .u64)) .u64)
        gmrA2i28CallExpr .u64)) := by
  rw [gmr_a2i28_w_6, gmr_a2i28_eval_5]
private theorem gmr_a2i28_x7 :
    (gmrA2iCodeW 28)[7]? = some (.jumpIfFalse
      (.binary .ne (.ident "status" .local .i32) (.intConst 0 .i32) .i32) 8) := by
  rw [gmr_a2i28_w_7, gmr_a2i28_jf_6, gmr_a2i28_jf_pc_6]
private theorem gmr_a2i28_x8 :
    (gmrA2iCodeW 28)[8]? =
      some (.eval (.assign .assign
        (.unary .indirection
          (.call (.ident "__errno_location" .libFunc
            (.func (.ptr .i32) [] false)) [] .direct (.ptr .i32)) .i32)
        (.ident "status" .local .i32) .i32)) := by
  rw [gmr_a2i28_w_8, gmr_a2i28_eval_7]
private theorem gmr_a2i28_x9 :
    (gmrA2iCodeW 28)[9]? = some .nop := by
  rw [gmr_a2i28_w_9]
private theorem gmr_a2i28_x10 :
    (gmrA2iCodeW 28)[10]? =
      some (.eval (.unary .minus
        (.unary .not (.unary .not (.ident "status" .local .i32) .i32) .i32) .i32)) := by
  rw [gmr_a2i28_w_10, gmr_a2i28_eval_9]
private theorem gmr_a2i28_x11 :
    (gmrA2iCodeW 28)[11]? = some .exitScope := by
  rw [gmr_a2i28_w_11]
private theorem gmr_a2i28_x12 :
    (gmrA2iCodeW 28)[12]? = none := by rfl

private theorem gmr_dec_enc_aux (n : Nat) {x : Int} (h0 : 0 ≤ x)
    (hlt : x < (256 : Int) ^ n) :
    Chunk.decodeBytes
      ((List.range n).map fun i =>
        MemVal.byte (UInt8.ofNat ((x / ((256 : Int) ^ i)) % 256).toNat)) = some x := by
  induction n generalizing x with
  | zero =>
      simp [Chunk.decodeBytes] at hlt ⊢
      omega
  | succ n ih =>
      have hpow : (256 : Int) ^ (n + 1) = (256 : Int) ^ n * 256 := Int.pow_succ 256 n
      have hx0 : 0 ≤ x / 256 := Int.ediv_nonneg h0 (by decide)
      have hxlt : x / 256 < (256 : Int) ^ n := by
        by_cases hlt' : x / 256 < (256 : Int) ^ n
        · exact hlt'
        · exfalso
          have hge' : (256 : Int) ^ n ≤ x / 256 := by omega
          have hmul := Int.mul_le_mul_of_nonneg_right hge' (show (0:Int) ≤ 256 by decide)
          have hle : 256 * (x / 256) ≤ x := Int.mul_ediv_self_le (x := x) (by decide : (256:Int) ≠ 0)
          rw [hpow] at hlt
          rw [Int.mul_comm] at hmul
          omega
      have htail : List.map (fun i => MemVal.byte
            (UInt8.ofNat ((x / ((256 : Int) ^ i)) % 256).toNat))
            (List.map Nat.succ (List.range n)) =
          (List.range n).map (fun i => MemVal.byte
            (UInt8.ofNat (((x / 256) / ((256 : Int) ^ i)) % 256).toNat)) := by
        rw [List.map_map]
        apply List.map_congr_left
        intro j _
        simp only [Function.comp]
        congr 2
        rw [Int.pow_succ]
        rw [Int.ediv_ediv_of_nonneg (by decide : (0:Int) ≤ 256)]
        congr 1
        rw [Int.mul_comm]
      rw [List.range_succ_eq_map, List.map_cons, htail]
      simp only [Chunk.decodeBytes]
      rw [ih hx0 hxlt]
      simp only [Option.map_some]
      have hb : ((UInt8.ofNat ((x / ((256:Int) ^ 0)) % 256).toNat).toNat : Int) =
          x % 256 := by
        have hpow0 : (256 : Int) ^ 0 = 1 := by decide
        rw [hpow0, Int.ediv_one]
        rw [UInt8.toNat_ofNat']
        have hm : (x % 256).toNat % 256 = (x % 256).toNat := by
          apply Nat.mod_eq_of_lt
          have h1 : 0 ≤ x % 256 := Int.emod_nonneg x (by decide)
          have h2 : x % 256 < 256 := Int.emod_lt_of_pos x (by decide)
          omega
        rw [hm, Int.toNat_of_nonneg (Int.emod_nonneg x (by decide))]
      rw [hb]
      rw [Int.emod_add_mul_ediv]

private theorem gmr_decode_encode_u64 (w : Int) (h0 : 0 ≤ w) (h1 : w < 2 ^ 64) :
    Chunk.decode .u64 (Chunk.encode .u64 (.int w)) = .int w := by
  have h : Chunk.decodeBytes (Chunk.encodeInt .u64 w) = some w := by
    have hlen : (Chunk.encodeInt .u64 w) =
        (List.range 8).map fun i =>
          MemVal.byte (UInt8.ofNat ((w / ((256 : Int) ^ i)) % 256).toNat) := by
      simp [Chunk.encodeInt, Chunk.size]
    rw [hlen]
    exact gmr_dec_enc_aux 8 (x := w) h0 (by simpa using h1)
  have henc : Chunk.encode .u64 (.int w) = Chunk.encodeInt .u64 w := rfl
  rw [henc]
  simp [Chunk.decode, h, Chunk.interpret, Chunk.signed, Val.normalize]
  exact Int.emod_eq_of_lt h0 h1

private theorem totality_canonical_u64_of_bounds (w : Int)
    (h0 : 0 ≤ w) (h1 : w < (2 : Int) ^ 64) :
    Canonical .u64 (.int w) := by
  unfold Canonical Encodable encoded
  simp only [chunkOf?]
  constructor
  · constructor
    · intro h; cases h
    · intro cell h
      simp only [Chunk.encode, Chunk.encodeInt, List.mem_map, List.mem_range] at h
      rcases h with ⟨i, hi, rfl⟩
      intro hne; cases hne
  · exact (gmr_decode_encode_u64 w h0 h1).symm

private theorem totality_canonical_u64_normalize (x : Int) :
    Canonical .u64 (.int (Val.normalize 64 x)) := by
  have hbounds := normalize_64_bounds x
  exact totality_canonical_u64_of_bounds (Val.normalize 64 x) hbounds.1 hbounds.2

private theorem totality_canonical_u64_one : Canonical .u64 (.int 1) := by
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

private theorem gmr_applyBin_add_i32_const (obj : ObjMem) (a b : Int)
    (ha0 : 0 ≤ a) (ha1 : a < (2 : Int) ^ 31)
    (hb0 : 0 ≤ b) (hb1 : b < (2 : Int) ^ 31)
    (hs0 : 0 ≤ a + b) (hs1 : a + b < (2 : Int) ^ 31) :
    applyBin obj .add .i32 .i32 .i32 (.int a) (.int b) =
      .ok (.int (a + b)) := by
  have hca32 : (2 : Int) ^ 32 = 4294967296 := by decide
  have ha32 : a < (2 : Int) ^ 32 := by omega
  have hb32 : b < (2 : Int) ^ 32 := by omega
  have hs32 : a + b < (2 : Int) ^ 32 := by omega
  have hnorma : Val.normalize 32 a = a := by
    unfold Val.normalize
    rw [hca32]
    exact Int.emod_eq_of_lt ha0 (by omega)
  have hnormb : Val.normalize 32 b = b := by
    unfold Val.normalize
    rw [hca32]
    exact Int.emod_eq_of_lt hb0 (by omega)
  have hnorms : Val.normalize 32 (a + b) = a + b := by
    unfold Val.normalize
    rw [hca32]
    exact Int.emod_eq_of_lt hs0 (by omega)
  have hconvA : CTy.convert .i32 (.int a) = .ok (.int a) := by
    unfold CTy.convert CTy.intWidth?
    show Except.ok (Val.int (Val.normalize 32 a)) = Except.ok (Val.int a)
    rw [hnorma]
  have hconvB : CTy.convert .i32 (.int b) = .ok (.int b) := by
    unfold CTy.convert CTy.intWidth?
    show Except.ok (Val.int (Val.normalize 32 b)) = Except.ok (Val.int b)
    rw [hnormb]
  have hfits : Val.fitsSigned 32 (a + b) = true := by
    unfold Val.fitsSigned Val.signedMin Val.signedMax
    have hle : -((2 : Int) ^ 31) ≤ a + b := by omega
    have hle2 : a + b ≤ (2 : Int) ^ 31 - 1 := by omega
    simp only [decide_eq_true_eq]
    exact ⟨hle, hle2⟩
  have hsigneda : Val.signedValue 32 a = a :=
    probe_signedValue_self (by omega) ha1
  have hsignedb : Val.signedValue 32 b = b :=
    probe_signedValue_self (by omega) hb1
  have hia : Ty.i32.interpret a = a := by
    rw [probe_ty_interpret_i32]
    exact hsigneda
  have hib : Ty.i32.interpret b = b := by
    rw [probe_ty_interpret_i32]
    exact hsignedb
  have harith : Val.arith .i32 .add (.int a) (.int b) = .ok (.int (a + b)) := by
    unfold Val.arith
    have hbw : Ty.bitWidth .i32 = 32 := rfl
    simp only [hbw, hia, hib, Val.ofSigned]
    have hs : Ty.i32.isSigned = true := rfl
    simp only [hs, if_true, hfits, if_true]
    exact congrArg (fun z => Except.ok (Val.int z)) hnorms
  simp only [applyBin, CTy.isPointer, Bool.false_eq_true, false_or, or_self, ite_false,
    arithOpOf, hconvA, hconvB, CTy.toTy]
  exact harith

/-- The map-block shape and the freshly written `u64` field survive one a2i
condition evaluation: the block keeps the allocation shape of `mapAlloc` and
the addressed field loads back the normalized parsed value. -/
private def A2iPostMap (mapAlloc : Alloc) (obj : ObjMem) (mapBlk : Block)
    (mapOff : Offset) (fieldOff : Nat) : Prop :=
  (∃ blkM : Alloc, obj.mem.blocks mapBlk = some blkM ∧
     blkM.size = mapAlloc.size ∧ blkM.writable = mapAlloc.writable) ∧
  ∃ z : Int,
    loadScalar obj { block := mapBlk, off := mapOff + fieldOff } .u64 =
      .ok (.int (Val.normalize 64 z)) ∧
    0 ≤ Val.normalize 64 z ∧ Val.normalize 64 z < (2 : Int) ^ 64

private theorem loadScalar_congr_block_data {obj obj' : ObjMem} {r : Ref} {t : OTy}
    {c : Chunk} (hc : chunkOf? t = some c) {blk blk' : Alloc}
    (hb : obj.mem.blocks r.block = some blk)
    (hb' : obj'.mem.blocks r.block = some blk')
    (hsize : blk'.size = blk.size)
    (hdata : ∀ j : Nat, j < c.size →
      blk'.data (r.off + j) = blk.data (r.off + j)) :
    loadScalar obj' r t = loadScalar obj r t := by
  unfold loadScalar
  rw [hc]
  simp only [Mem.load, hb, hb', hsize]
  have hcells : (List.range c.size).map (fun i => blk'.data (r.off + i)) =
      (List.range c.size).map (fun i => blk.data (r.off + i)) := by
    apply List.map_congr_left
    intro i hi
    exact hdata i (List.mem_range.mp hi)
  rw [hcells]

private theorem gmr_load_other4 {o0 o1 o2 o3 o4 : ObjMem} {b : Block}
    {s1 s2 s3 s4 : Nat} {t1 t2 t3 t4 : OTy} {v1 v2 v3 v4 : Val}
    {c1 c2 c3 c4 : Chunk}
    (hc1 : chunkOf? t1 = some c1) (hc2 : chunkOf? t2 = some c2)
    (hc3 : chunkOf? t3 = some c3) (hc4 : chunkOf? t4 = some c4)
    (h1 : storeScalar o0 { block := b, off := s1 } t1 v1 = .ok o1)
    (h2 : storeScalar o1 { block := b, off := s2 } t2 v2 = .ok o2)
    (h3 : storeScalar o2 { block := b, off := s3 } t3 v3 = .ok o3)
    (h4 : storeScalar o3 { block := b, off := s4 } t4 v4 = .ok o4)
    {r : Ref} {t : OTy} {c : Chunk} (hc : chunkOf? t = some c)
    (hd1 : r.block ≠ b ∨ r.off + c.size ≤ s1 ∨ s1 + c1.size ≤ r.off)
    (hd2 : r.block ≠ b ∨ r.off + c.size ≤ s2 ∨ s2 + c2.size ≤ r.off)
    (hd3 : r.block ≠ b ∨ r.off + c.size ≤ s3 ∨ s3 + c3.size ≤ r.off)
    (hd4 : r.block ≠ b ∨ r.off + c.size ≤ s4 ∨ s4 + c4.size ≤ r.off) :
    loadScalar o4 r t = loadScalar o0 r t := by
  rw [s0_storeScalar_load_other h4 hc hc4 hd4,
      s0_storeScalar_load_other h3 hc hc3 hd3,
      s0_storeScalar_load_other h2 hc hc2 hd2,
      s0_storeScalar_load_other h1 hc hc1 hd1]

private theorem gmr_load_status_outside {obj obj' : ObjMem} {fb : Block}
    {blk blk' : Alloc}
    (hb : obj.mem.blocks fb = some blk) (hb' : obj'.mem.blocks fb = some blk')
    (hchange : StatusCellOnlyChange blk blk' 80)
    {r : Ref} {t : OTy} {c : Chunk} (hc : chunkOf? t = some c)
    (hrb : r.block = fb)
    (hlo : r.off + c.size ≤ 80 ∨ 84 ≤ r.off) :
    loadScalar obj' r t = loadScalar obj r t := by
  rcases r with ⟨rb, ro⟩
  dsimp only at hrb hlo ⊢
  change ro + c.size ≤ 80 ∨ 84 ≤ ro at hlo
  subst hrb
  refine loadScalar_congr_block_data hc hb hb' hchange.1 ?_
  intro j hj
  refine hchange.2.2 (ro + j) ?_
  rcases hlo with hlo | hlo
  · exact Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj ro) hlo)
  · exact Or.inr (Nat.le_trans hlo (Nat.le_add_right ro j))

/-- One `a2i` condition evaluation leaves the frame locals, the map-block
shape and every old non-map block intact, and writes only the addressed map
field. -/
private structure A2iPreserve (st st' : WState) (fb mapBlk : Block)
    (mapOff : Offset) (fieldOff : Nat) : Prop where
  unit : st'.unit = st.unit
  globals : st'.globals = st.globals
  strings : st'.strings = st.strings
  frameShape : ∃ blkF : Alloc, st'.obj.mem.blocks fb = some blkF ∧
    blkF.size = 84 ∧ blkF.writable = fun _ => true
  nextLe : st.obj.mem.next ≤ st'.obj.mem.next
  load8 : loadScalar st'.obj { block := fb, off := 8 } .i32 =
    loadScalar st.obj { block := fb, off := 8 } .i32
  load16 : loadScalar st'.obj { block := fb, off := 16 } (.ptr (.ptr .i8)) =
    loadScalar st.obj { block := fb, off := 16 } (.ptr (.ptr .i8))
  load24 : loadScalar st'.obj { block := fb, off := 24 }
      (.ptr (.record "map_range" 24 8)) =
    loadScalar st.obj { block := fb, off := 24 } (.ptr (.record "map_range" 24 8))
  load32 : loadScalar st'.obj { block := fb, off := 32 }
      (.ptr (.record "map_range" 24 8)) =
    loadScalar st.obj { block := fb, off := 32 } (.ptr (.record "map_range" 24 8))
  load40 : loadScalar st'.obj { block := fb, off := 40 } .i32 =
    loadScalar st.obj { block := fb, off := 40 } .i32
  otherBlocks : ∀ b : Block, b < st.obj.mem.next → b ≠ fb → b ≠ mapBlk →
    b ≠ Sealean.Extern.errnoBlock →
    st'.obj.mem.blocks b = st.obj.mem.blocks b
  mapDisjoint : ∀ (r : Ref) (t : OTy) (c : Chunk), chunkOf? t = some c →
    r.block = mapBlk →
    (r.off + c.size ≤ mapOff + fieldOff ∨ mapOff + fieldOff + 8 ≤ r.off) →
    loadScalar st'.obj r t = loadScalar st.obj r t

private theorem A2iPreserve.trans {st1 st2 st3 : WState} {fb mapBlk : Block}
    {mapOff : Offset} {fieldOff : Nat}
    (h12 : A2iPreserve st1 st2 fb mapBlk mapOff fieldOff)
    (h23 : A2iPreserve st2 st3 fb mapBlk mapOff fieldOff) :
    A2iPreserve st1 st3 fb mapBlk mapOff fieldOff where
  unit := h23.unit.trans h12.unit
  globals := h23.globals.trans h12.globals
  strings := h23.strings.trans h12.strings
  frameShape := h23.frameShape
  nextLe := Nat.le_trans h12.nextLe h23.nextLe
  load8 := h23.load8.trans h12.load8
  load16 := h23.load16.trans h12.load16
  load24 := h23.load24.trans h12.load24
  load32 := h23.load32.trans h12.load32
  load40 := h23.load40.trans h12.load40
  otherBlocks := by
    intro b hb hbf hbm hbe
    have hb2 : b < st2.obj.mem.next := Nat.lt_of_lt_of_le hb h12.nextLe
    rw [h23.otherBlocks b hb2 hbf hbm hbe]
    exact h12.otherBlocks b hb hbf hbm hbe
  mapDisjoint := by
    intro r t c hc hrb hdisj
    rw [h23.mapDisjoint r t c hc hrb hdisj]
    exact h12.mapDisjoint r t c hc hrb hdisj

private theorem gmr_a2i_assign5
    (ctx : ExecCtx) (o : ExternOracle) (d ranges f i k fieldOff : Nat)
    (minVal maxVal : Int)
    (hd : 2 ≤ d) (hsel : SelectedBodiesPinned ctx)
    (hext : PinnedExternContract o)
    (hprof : PinnedProfileContract ctx o ranges)
    (hfuel : pinnedProfileFuel ranges ≤ f + 30)
    (st5 : WState) (f5 : Frame) (blk5 : Alloc)
    (mapBlk : Block) (mapOff : Offset) (mapAlloc : Alloc)
    (argvBlk : Block) (argvAlloc : Alloc)
    (strBlk : Block) (strOff : Offset) (sbytes : List UInt8)
    (hframe5 : st5.frames.head? = some f5)
    (hcur5 : st5.currentUnit = some "idmapping")
    (hrt5 : PinnedRuntimeInvariant ctx st5)
    (hblk5 : st5.obj.mem.blocks f5.block = some blk5)
    (hsize5 : blk5.size = 84)
    (hwr5 : blk5.writable = fun _ => true)
    (hf5_ne_errno : f5.block ≠ Sealean.Extern.errnoBlock)
    (hf5_ne_glob : ∀ g ∈ st5.globals, g.block ≠ f5.block)
    (hf5_ne_str : ∀ p ∈ st5.strings, p.2 ≠ f5.block)
    (hlocN : f5.local? "n_" = some { off := 48, ty := .ptr .u64 })
    (hlocEndp : f5.local? "endp_" = some { off := 56, ty := .ptr (.ptr .i8) })
    (hlocMin : f5.local? "min_" = some { off := 64, ty := .u64 })
    (hlocMax : f5.local? "max_" = some { off := 72, ty := .u64 })
    (hlocStatus : f5.local? "status" = some { off := 80, ty := .i32 })
    (hlocArgv : f5.local? "argv" = some { off := 16, ty := .ptr (.ptr .i8) })
    (hlocI : f5.local? "i" = some { off := 40, ty := .i32 })
    (hloadN : loadScalar st5.obj { block := f5.block, off := 48 } (.ptr .u64) =
      .ok (.ptr mapBlk (mapOff + fieldOff)))
    (hloadEndp : loadScalar st5.obj { block := f5.block, off := 56 }
      (.ptr (.ptr .i8)) = .ok (.ptr 0 0))
    (hloadMin : loadScalar st5.obj { block := f5.block, off := 64 } .u64 =
      .ok (.int minVal))
    (hloadMax : loadScalar st5.obj { block := f5.block, off := 72 } .u64 =
      .ok (.int maxVal))
    (hloadArgv : loadScalar st5.obj { block := f5.block, off := 16 }
      (.ptr (.ptr .i8)) = .ok (.ptr argvBlk 0))
    (hloadI : loadScalar st5.obj { block := f5.block, off := 40 } .i32 =
      .ok (.int (i : Int)))
    (hi1 : (i : Int) < (2 : Int) ^ 31)
    (hik : (i : Int) + (k : Int) < (2 : Int) ^ 31)
    (hk1 : (k : Int) < (2 : Int) ^ 31)
    (hargvBlk : st5.obj.mem.blocks argvBlk = some argvAlloc)
    (hargvBound : 8 * (i + k) ≤ argvAlloc.size)
    (hargvLoad : loadScalar st5.obj { block := argvBlk, off := 8 * (i + k) }
      (.ptr .i8) = .ok (.ptr strBlk strOff))
    (hCString : CStringAt st5.obj.mem strBlk strOff sbytes)
    (hmapBlk : st5.obj.mem.blocks mapBlk = some mapAlloc)
    (hmapBound : mapOff + fieldOff + 8 ≤ mapAlloc.size)
    (hmapAlign : (mapOff + fieldOff) % 8 = 0)
    (hmapCan : mapAlloc.canWrite (mapOff + fieldOff) 8 = true)
    (hmapNeErrno : mapBlk ≠ Sealean.Extern.errnoBlock)
    (hmapNeF : mapBlk ≠ f5.block)
    (hmapNeGlob : ∀ g ∈ st5.globals, g.block ≠ mapBlk)
    (hmapNeStr : ∀ p ∈ st5.strings, p.2 ≠ mapBlk) :
    ∃ (st6 : WState) (zs : Int) (v : Val),
      Sealean.C.Source.Admission.evalExpr ctx
        (machineHooks (machineAt ctx o (d + 1))) (f + 33)
        (.assign .assign
          (.unary .indirection (.ident "n_" .local (.ptr .u64)) .u64)
          (gmrA2iCallExprK k) .u64) st5 =
        .ok (st6, .normal, some v) ∧
      st6.frames = st5.frames ∧
      PinnedRuntimeInvariant ctx st6 ∧
      loadScalar st6.obj { block := f5.block, off := 80 } .i32 =
        .ok (.int zs) ∧
      A2iPostMap mapAlloc st6.obj mapBlk mapOff fieldOff ∧
      A2iPreserve st5 st6 f5.block mapBlk mapOff fieldOff := by
  let hk : Hooks := machineHooks (machineAt ctx o (d + 1))
  have hnEval : Sealean.C.Source.Admission.evalExpr ctx hk (f + 31)
      (.ident "n_" .local (.ptr .u64)) st5 =
      .ok (st5, .normal, some (.ptr mapBlk (mapOff + fieldOff))) := by
    simpa [Nat.add_assoc] using
      s0_eval_local_scalar ctx hk (f + 30) "n_" (.ptr .u64) st5 f5
        { off := 48, ty := .ptr .u64 } (.ptr mapBlk (mapOff + fieldOff)) (.ptr .u64)
        hframe5 hlocN rfl rfl hloadN
  have hlvN : evalLValue ctx hk (f + 32)
      (.unary .indirection (.ident "n_" .local (.ptr .u64)) .u64) st5 =
      .ok (st5, .normal,
        some ({ ref := { block := mapBlk, off := mapOff + fieldOff }, ty := .u64, bit := none } :
          Sealean.C.Source.Admission.LValue)) := by
    simpa [Nat.add_assoc] using
      s0_evalLValue_indirection_apply ctx hk (f + 31)
        (.ident "n_" .local (.ptr .u64)) .u64 st5 st5 mapBlk (mapOff + fieldOff) hnEval
  have harg1Base : Sealean.C.Source.Admission.evalExpr ctx hk (f + 28)
      (.ident "argv" .local (.ptr (.ptr .i8))) st5 =
      .ok (st5, .normal, some (.ptr argvBlk 0)) := by
    simpa [Nat.add_assoc] using
      s0_eval_local_scalar ctx hk (f + 27) "argv" (.ptr (.ptr .i8)) st5 f5
        { off := 16, ty := .ptr (.ptr .i8) } (.ptr argvBlk 0) (.ptr (.ptr .i8))
        hframe5 hlocArgv rfl rfl hloadArgv
  have hiEval : Sealean.C.Source.Admission.evalExpr ctx hk (f + 27)
      (.ident "i" .local .i32) st5 =
      .ok (st5, .normal, some (.int (i : Int))) := by
    simpa [Nat.add_assoc] using
      s0_eval_local_i32 ctx hk (f + 26) "i" st5 f5
        { off := 40, ty := .i32 } (i : Int) hframe5 hlocI hloadI
  have hkEval : Sealean.C.Source.Admission.evalExpr ctx hk (f + 27)
      (.intConst (k : Int) .i32) st5 =
      .ok (st5, .normal, some (.int (k : Int))) := by
    have hk0 : 0 ≤ (k : Int) := Int.natCast_nonneg k
    have hkn : Val.normalize 32 (k : Int) = (k : Int) :=
      probe_val_normalize_i32_of_nonneg hk0 (by omega)
    have h := gmr_eval_intConst_i32_apply ctx hk (f + 26) (k : Int) st5
    simpa [hkn] using h
  have hbinAdd : applyBin st5.obj .add .i32 .i32 .i32
      (.int (i : Int)) (.int (k : Int)) =
      .ok (.int ((i : Int) + (k : Int))) :=
    gmr_applyBin_add_i32_const st5.obj (i : Int) (k : Int)
      (by omega) hi1 (Int.natCast_nonneg k) hk1
      (by omega) hik
  have hidxEval : Sealean.C.Source.Admission.evalExpr ctx hk (f + 28)
      (.binary .add (.ident "i" .local .i32) (.intConst (k : Int) .i32) .i32) st5 =
      .ok (st5, .normal, some (.int ((i : Int) + (k : Int)))) := by
    simpa [Nat.add_assoc] using
      s0_evalExpr_binary_apply ctx hk (f + 27) .add
        (.ident "i" .local .i32) (.intConst (k : Int) .i32) .i32 st5 st5 st5
        (.int (i : Int)) (.int (k : Int)) (.int ((i : Int) + (k : Int))) (by decide)
        hiEval hkEval hbinAdd
  have hidxNat : (i : Int) + (k : Int) = ((i + k : Nat) : Int) :=
    (Int.natCast_add i k).symm
  have hptrAdd : Mem.ptrAdd st5.obj.mem (.ptr argvBlk 0)
      (((i : Int) + (k : Int)) * (CTy.sizeOf (.ptr .i8) : Int)) =
      .ok (.ptr argvBlk (8 * (i + k))) := by
    rw [hidxNat]
    exact gmr_ptrAdd_argv st5 argvBlk argvAlloc (i + k) hargvBlk hargvBound
  have harg1 : Sealean.C.Source.Admission.evalExpr ctx hk (f + 30)
      (.subscript (.ident "argv" .local (.ptr (.ptr .i8)))
        (.binary .add (.ident "i" .local .i32) (.intConst (k : Int) .i32) .i32)
        (.ptr .i8)) st5 =
      .ok (st5, .normal, some (.ptr strBlk strOff)) := by
    simpa [Nat.add_assoc] using
      s0_eval_subscript_apply ctx hk (f + 28)
        (.ident "argv" .local (.ptr (.ptr .i8)))
        (.binary .add (.ident "i" .local .i32) (.intConst (k : Int) .i32) .i32)
        (.ptr .i8) st5 st5 st5 argvBlk argvBlk 0 (8 * (i + k)) ((i : Int) + (k : Int))
        (.ptr .i8) (.ptr strBlk strOff) harg1Base hidxEval hptrAdd rfl rfl hargvLoad
  have hendpEval : Sealean.C.Source.Admission.evalExpr ctx hk (f + 28)
      (.ident "endp_" .local (.ptr (.ptr .i8))) st5 =
      .ok (st5, .normal, some (.ptr 0 0)) := by
    simpa [Nat.add_assoc] using
      s0_eval_local_scalar ctx hk (f + 27) "endp_" (.ptr (.ptr .i8)) st5 f5
        { off := 56, ty := .ptr (.ptr .i8) } (.ptr 0 0) (.ptr (.ptr .i8))
        hframe5 hlocEndp rfl rfl hloadEndp
  have harg2 : Sealean.C.Source.Admission.evalExpr ctx hk (f + 29)
      (.cast (.ptr (.ptr .i8)) (.ident "endp_" .local (.ptr (.ptr .i8)))) st5 =
      .ok (st5, .normal, some (.ptr 0 0)) := by
    simpa [Nat.add_assoc] using
      s0_eval_cast ctx hk (f + 28) (.ptr (.ptr .i8))
        (.ident "endp_" .local (.ptr (.ptr .i8))) st5 st5
        (.ptr 0 0) (.ptr 0 0) hendpEval rfl
  have harg3 : Sealean.C.Source.Admission.evalExpr ctx hk (f + 28)
      (.intConst 0 .i32) st5 = .ok (st5, .normal, some (.int 0)) := by
    simpa [Nat.add_assoc] using gmr_eval_intConst_zero_i32 ctx hk (f + 27) st5
  have harg4 : Sealean.C.Source.Admission.evalExpr ctx hk (f + 27)
      (.ident "min_" .local .u64) st5 =
      .ok (st5, .normal, some (.int minVal)) := by
    simpa [Nat.add_assoc] using
      s0_eval_local_scalar ctx hk (f + 26) "min_" .u64 st5 f5
        { off := 64, ty := .u64 } (.int minVal) .u64 hframe5 hlocMin rfl rfl hloadMin
  have harg5 : Sealean.C.Source.Admission.evalExpr ctx hk (f + 26)
      (.ident "max_" .local .u64) st5 =
      .ok (st5, .normal, some (.int maxVal)) := by
    simpa [Nat.add_assoc] using
      s0_eval_local_scalar ctx hk (f + 25) "max_" .u64 st5 f5
        { off := 72, ty := .u64 } (.int maxVal) .u64
        hframe5 hlocMax rfl rfl hloadMax
  have harg6 : Sealean.C.Source.Admission.evalExpr ctx hk (f + 25)
      (.unary .address (.ident "status" .local .i32) (.ptr .i32)) st5 =
      .ok (st5, .normal, some (.ptr f5.block 80)) := by
    simpa [Nat.add_assoc] using
      s0_eval_addr_local ctx hk (f + 23) "status" .i32 st5 f5
        { off := 80, ty := .i32 } hframe5 hlocStatus
  have hargsNil : Sealean.C.Source.Admission.evalArgs ctx hk (f + 25) [] st5 =
      .ok (st5, .normal, some []) := by
    simpa [Nat.add_assoc] using s0_evalArgs_nil_apply ctx hk (f + 24) st5
  have hargs6 : Sealean.C.Source.Admission.evalArgs ctx hk (f + 26)
      [(.unary .address (.ident "status" .local .i32) (.ptr .i32))] st5 =
      .ok (st5, .normal, some [.ptr f5.block 80]) := by
    simpa [Nat.add_assoc] using
      s0_evalArgs_cons_apply ctx hk (f + 25)
        (.unary .address (.ident "status" .local .i32) (.ptr .i32)) []
        st5 st5 st5 (.ptr f5.block 80) [] harg6 hargsNil
  have hargs5 : Sealean.C.Source.Admission.evalArgs ctx hk (f + 27)
      [(.ident "max_" .local .u64),
       (.unary .address (.ident "status" .local .i32) (.ptr .i32))] st5 =
      .ok (st5, .normal, some [.int maxVal, .ptr f5.block 80]) := by
    simpa [Nat.add_assoc] using
      s0_evalArgs_cons_apply ctx hk (f + 26)
        (.ident "max_" .local .u64)
        [(.unary .address (.ident "status" .local .i32) (.ptr .i32))]
        st5 st5 st5 (.int maxVal) [.ptr f5.block 80] harg5 hargs6
  have hargs4 : Sealean.C.Source.Admission.evalArgs ctx hk (f + 28)
      [(.ident "min_" .local .u64), (.ident "max_" .local .u64),
       (.unary .address (.ident "status" .local .i32) (.ptr .i32))] st5 =
      .ok (st5, .normal,
        some [.int minVal, .int maxVal, .ptr f5.block 80]) := by
    simpa [Nat.add_assoc] using
      s0_evalArgs_cons_apply ctx hk (f + 27)
        (.ident "min_" .local .u64)
        [(.ident "max_" .local .u64),
         (.unary .address (.ident "status" .local .i32) (.ptr .i32))]
        st5 st5 st5 (.int minVal) [.int maxVal, .ptr f5.block 80] harg4 hargs5
  have hargs3 : Sealean.C.Source.Admission.evalArgs ctx hk (f + 29)
      [(.intConst 0 .i32), (.ident "min_" .local .u64),
       (.ident "max_" .local .u64),
       (.unary .address (.ident "status" .local .i32) (.ptr .i32))] st5 =
      .ok (st5, .normal,
        some [.int 0, .int minVal, .int maxVal, .ptr f5.block 80]) := by
    simpa [Nat.add_assoc] using
      s0_evalArgs_cons_apply ctx hk (f + 28) (.intConst 0 .i32)
        [(.ident "min_" .local .u64), (.ident "max_" .local .u64),
         (.unary .address (.ident "status" .local .i32) (.ptr .i32))]
        st5 st5 st5 (.int 0) [.int minVal, .int maxVal, .ptr f5.block 80]
        harg3 hargs4
  have hargs2 : Sealean.C.Source.Admission.evalArgs ctx hk (f + 30)
      [(.cast (.ptr (.ptr .i8)) (.ident "endp_" .local (.ptr (.ptr .i8)))),
       (.intConst 0 .i32), (.ident "min_" .local .u64),
       (.ident "max_" .local .u64),
       (.unary .address (.ident "status" .local .i32) (.ptr .i32))] st5 =
      .ok (st5, .normal,
        some [.ptr 0 0, .int 0, .int minVal, .int maxVal, .ptr f5.block 80]) := by
    simpa [Nat.add_assoc] using
      s0_evalArgs_cons_apply ctx hk (f + 29)
        (.cast (.ptr (.ptr .i8)) (.ident "endp_" .local (.ptr (.ptr .i8))))
        [(.intConst 0 .i32), (.ident "min_" .local .u64),
         (.ident "max_" .local .u64),
         (.unary .address (.ident "status" .local .i32) (.ptr .i32))]
        st5 st5 st5 (.ptr 0 0) [.int 0, .int minVal, .int maxVal, .ptr f5.block 80]
        harg2 hargs3
  have hargs1 : Sealean.C.Source.Admission.evalArgs ctx hk (f + 31)
      [(.subscript (.ident "argv" .local (.ptr (.ptr .i8)))
          (.binary .add (.ident "i" .local .i32) (.intConst (k : Int) .i32) .i32)
          (.ptr .i8)),
       (.cast (.ptr (.ptr .i8)) (.ident "endp_" .local (.ptr (.ptr .i8)))),
       (.intConst 0 .i32), (.ident "min_" .local .u64),
       (.ident "max_" .local .u64),
       (.unary .address (.ident "status" .local .i32) (.ptr .i32))] st5 =
      .ok (st5, .normal,
        some [.ptr strBlk strOff, .ptr 0 0, .int 0, .int minVal,
          .int maxVal, .ptr f5.block 80]) := by
    simpa [Nat.add_assoc] using
      s0_evalArgs_cons_apply ctx hk (f + 30)
        (.subscript (.ident "argv" .local (.ptr (.ptr .i8)))
          (.binary .add (.ident "i" .local .i32) (.intConst (k : Int) .i32) .i32)
          (.ptr .i8))
        [(.cast (.ptr (.ptr .i8)) (.ident "endp_" .local (.ptr (.ptr .i8)))),
         (.intConst 0 .i32), (.ident "min_" .local .u64),
         (.ident "max_" .local .u64),
         (.unary .address (.ident "status" .local .i32) (.ptr .i32))]
        st5 st5 st5 (.ptr strBlk strOff)
        [.ptr 0 0, .int 0, .int minVal, .int maxVal, .ptr f5.block 80]
        harg1 hargs2
  have hres : ResolvesTo ctx "idmapping" "strtou_noneg" "idmapping" :=
    s0_resolve_strtou_noneg hsel
  have hpre : PinnedHelperPre "idmapping" "strtou_noneg" st5
      [.ptr strBlk strOff, .ptr 0 0, .int 0, .int minVal,
        .int maxVal, .ptr f5.block 80] := by
    unfold PinnedHelperPre
    refine ⟨.ptr strBlk strOff, 0, minVal, maxVal, f5.block, 80, blk5,
      strBlk, strOff, sbytes, rfl, rfl, hCString, hblk5, ?_, ?_, ?_, ?_⟩
    · rw [hsize5]; decide
    · decide
    · simp [Alloc.canWrite, hwr5]
    · exact ⟨hf5_ne_errno, ⟨f5, gmr_head_mem hframe5, rfl⟩,
        hf5_ne_glob, hf5_ne_str⟩
  obtain ⟨stH, vH, hcallH, hnotExitH, hrtH, hpresH, hpostH⟩ :=
    gmr_helper_strtou_noneg (ctx := ctx) (o := o) (ranges := ranges)
      (currentUnit := "idmapping") (ret := .u64) (depth := d) (fuel := f + 30)
      (st := st5)
      (args := [.ptr strBlk strOff, .ptr 0 0, .int 0, .int minVal,
        .int maxVal, .ptr f5.block 80])
      hprof hcur5 hres hrt5 hd hfuel hpre
  rcases hpostH with ⟨z, zs, sb, so, s', base', lo', hi', hargsPost, hvH, hloadStatusH⟩
  have hlastPost : (Val.ptr sb so) = Val.ptr f5.block 80 := by
    have h := hargsPost
    simp only [List.cons.injEq, and_true] at h
    exact h.2.2.2.2.2.symm
  have hsbso : sb = f5.block ∧ so = 80 :=
    ⟨gmr_val_ptr_left hlastPost, gmr_val_ptr_right hlastPost⟩
  rcases hsbso with ⟨hsb, hso⟩
  have hloadStatusH' : loadScalar stH.obj { block := f5.block, off := 80 } .i32 =
      .ok (.int zs) := by
    simpa [hsb, hso] using hloadStatusH
  have hcallHook : hk.call (f + 31) (.direct "strtou_noneg" false)
      [.ptr strBlk strOff, .ptr 0 0, .int 0, .int minVal,
        .int maxVal, .ptr f5.block 80] .u64 st5 =
      .ok (stH, .normal, some vH) := by
    simpa [hk, machineHooks, machineAt, Nat.add_assoc] using hcallH
  have hcallEval : Sealean.C.Source.Admission.evalExpr ctx hk (f + 32)
      (gmrA2iCallExprK k) st5 = .ok (stH, .normal, some vH) := by
    unfold gmrA2iCallExprK
    simpa [Nat.add_assoc] using
      s0_eval_call_direct_apply ctx hk (f + 31) "strtou_noneg" .func
        (.func .u64 [(.ptr .i8), (.ptr (.ptr .i8)), .i32, .u64, .u64,
          (.ptr .i32)] false)
        [(.subscript (.ident "argv" .local (.ptr (.ptr .i8)))
            (.binary .add (.ident "i" .local .i32) (.intConst (k : Int) .i32) .i32)
            (.ptr .i8)),
         (.cast (.ptr (.ptr .i8)) (.ident "endp_" .local (.ptr (.ptr .i8)))),
         (.intConst 0 .i32), (.ident "min_" .local .u64),
         (.ident "max_" .local .u64),
         (.unary .address (.ident "status" .local .i32) (.ptr .i32))] .u64
        st5 st5 stH
        [.ptr strBlk strOff, .ptr 0 0, .int 0, .int minVal,
          .int maxVal, .ptr f5.block 80] .normal vH hargs1 hcallHook
  have hrt5mem : PinnedMemProfile st5.obj.mem := hrt5.1
  have hmapLt : mapBlk < st5.obj.mem.next :=
    gmr_block_lt_next hrt5mem (by rw [hmapBlk]; simp)
  have hglobH : stH.globals = st5.globals := hpresH.2.2.1
  have hstrH : stH.strings = st5.strings := hpresH.2.2.2.1
  have hblocksMapH : stH.obj.mem.blocks mapBlk = some mapAlloc := by
    rcases hpresH.2.2.2.2.2.2 mapBlk hmapLt with hstat | herr | heq
    · rcases hstat with ⟨_, _, sbP, soP, sP, baseP, loP, hiP, blkP, blkP',
        hmapEq, hargsP, _⟩
      have hlastP : (Val.ptr sbP soP) = Val.ptr f5.block 80 := by
        have h := hargsP
        simp only [List.cons.injEq, and_true] at h
        exact h.2.2.2.2.2.symm
      have hsbP : sbP = f5.block := gmr_val_ptr_left hlastP
      exact absurd (hmapEq.trans hsbP) hmapNeF
    · exact absurd herr hmapNeErrno
    · simpa [hmapBlk] using heq
  let vconv : Val := .int (Val.normalize 64 z)
  have hconv1 : CTy.convert .u64 vH = .ok vconv := by
    rw [hvH]; rfl
  obtain ⟨objN, hstoreN, hnextN, hotherN, blkN, hblkN, hsizeN, hwrN⟩ :=
    gmr_storeScalar_u64_ok (obj := stH.obj)
      (r := { block := mapBlk, off := mapOff + fieldOff })
      (v := vconv) (blk := mapAlloc) hblocksMapH hmapBound hmapAlign hmapCan
  have hwrite : writeLValue
      ({ ref := { block := mapBlk, off := mapOff + fieldOff }, ty := .u64, bit := none } :
        Sealean.C.Source.Admission.LValue) vconv stH =
      .ok (stH.setObj objN, .normal, some ()) :=
    s0_writeLValue_scalar stH { block := mapBlk, off := mapOff + fieldOff }
      .u64 .u64 vconv objN rfl rfl hstoreN
  have hconv2 : CTy.convert .u64 vconv = .ok vconv := by
    change CTy.convert .u64 (.int (Val.normalize 64 z)) =
      .ok (.int (Val.normalize 64 z))
    unfold CTy.convert CTy.intWidth?
    dsimp only
    rw [gmr_normalize64_idem z]
  have hassign : Sealean.C.Source.Admission.evalExpr ctx hk (f + 33)
      (.assign .assign
        (.unary .indirection (.ident "n_" .local (.ptr .u64)) .u64)
        (gmrA2iCallExprK k) .u64) st5 =
      .ok (stH.setObj objN, .normal, some vconv) :=
    s0_eval_assign_apply ctx hk (f + 32)
      (.unary .indirection (.ident "n_" .local (.ptr .u64)) .u64)
      (gmrA2iCallExprK k) .u64 st5 st5 stH (stH.setObj objN)
      { ref := { block := mapBlk, off := mapOff + fieldOff }, ty := .u64, bit := none }
      vH vconv vconv hlvN hcallEval hconv1 hwrite hconv2
  have hmapNeGlobH : ∀ g ∈ stH.globals, g.block ≠ mapBlk := by
    intro g hg
    rw [hglobH] at hg
    exact hmapNeGlob g hg
  have hmapNeStrH : ∀ p ∈ stH.strings, p.2 ≠ mapBlk := by
    intro p hp
    rw [hstrH] at hp
    exact hmapNeStr p hp
  have hrt6 : PinnedRuntimeInvariant ctx (stH.setObj objN) :=
    gmr_runtimeInvariant_store_away hrtH hstoreN hmapNeErrno hmapNeGlobH hmapNeStrH
  have hframes6 : (stH.setObj objN).frames = st5.frames := hpresH.1
  have hstatus6 : loadScalar (stH.setObj objN).obj { block := f5.block, off := 80 } .i32 =
      .ok (.int zs) := by
    change loadScalar objN { block := f5.block, off := 80 } .i32 = .ok (.int zs)
    rw [totality_loadScalar_congr_blocks (obj := objN) (obj' := stH.obj)
      (r := { block := f5.block, off := 80 }) (t := .i32)
      (hotherN f5.block (Ne.symm hmapNeF))]
    exact hloadStatusH'
  have hfieldLoad6 :
      loadScalar (stH.setObj objN).obj { block := mapBlk, off := mapOff + fieldOff } .u64 =
        .ok (.int (Val.normalize 64 z)) := by
    change loadScalar objN { block := mapBlk, off := mapOff + fieldOff } .u64 =
      .ok (.int (Val.normalize 64 z))
    exact storeScalar_load_canonical hstoreN (totality_canonical_u64_normalize z)
  have hfieldBounds := normalize_64_bounds z
  have hshape6 : ∃ blkM : Alloc, (stH.setObj objN).obj.mem.blocks mapBlk = some blkM ∧
      blkM.size = mapAlloc.size ∧ blkM.writable = mapAlloc.writable :=
    ⟨blkN, hblkN, hsizeN, hwrN⟩
  have hfbLt : f5.block < st5.obj.mem.next :=
    gmr_block_lt_next hrt5mem (by rw [hblk5]; simp)
  have hframeCase :
      ∃ blkH : Alloc, stH.obj.mem.blocks f5.block = some blkH ∧
        blkH.size = 84 ∧ blkH.writable = (fun _ => true) ∧
        (∀ (r : Ref) (t : OTy) (c : Chunk), chunkOf? t = some c →
          r.block = f5.block →
          (r.off + c.size ≤ 80 ∨ 84 ≤ r.off) →
          loadScalar stH.obj r t = loadScalar st5.obj r t) := by
    rcases hpresH.2.2.2.2.2.2 f5.block hfbLt with hstat | herr | heq
    · rcases hstat with ⟨_, _, sbP, soP, sP, baseP, loP, hiP, blkP, blkP',
        hbEq, hargsP, hblkP, hblkP', hchg⟩
      have hlastP : (Val.ptr sbP soP) = Val.ptr f5.block 80 := by
        have h := hargsP
        simp only [List.cons.injEq, and_true] at h
        exact h.2.2.2.2.2.symm
      have hsbP : sbP = f5.block := gmr_val_ptr_left hlastP
      have hsoP : soP = 80 := gmr_val_ptr_right hlastP
      have hbEq' : f5.block = sbP := hbEq
      rw [hsbP] at hblkP hblkP'
      have hblkP5 : blkP = blk5 := Option.some.inj (hblkP.symm.trans hblk5)
      rw [hblkP5, hsoP] at hchg
      refine ⟨blkP', hblkP', ?_, ?_, ?_⟩
      · rw [hchg.1, hsize5]
      · rw [hchg.2.1, hwr5]
      · intro r t c hc hrb hlo
        exact gmr_load_status_outside hblk5 hblkP' hchg hc hrb hlo
    · exact absurd herr hf5_ne_errno
    · refine ⟨blk5, by rw [heq, hblk5], hsize5, hwr5, ?_⟩
      intro r t c hc hrb hlo
      exact totality_loadScalar_congr_blocks (obj := stH.obj) (obj' := st5.obj)
        (r := r) (t := t) (by rw [hrb]; exact heq)
  rcases hframeCase with ⟨blkH, hblkH, hsizeH, hwrH, hloadH⟩
  have hblockOther : ∀ b : Block, b < st5.obj.mem.next → b ≠ f5.block →
      b ≠ mapBlk → b ≠ Sealean.Extern.errnoBlock →
      objN.mem.blocks b = st5.obj.mem.blocks b := by
    intro b hb hbf hbm hbe
    rcases hpresH.2.2.2.2.2.2 b hb with hstat | herr | heq
    · rcases hstat with ⟨_, _, sbP, soP, _, _, _, _, _, _, hbEq, hargsP, _, _, _⟩
      have hlastP : (Val.ptr sbP soP) = Val.ptr f5.block 80 := by
        have h := hargsP
        simp only [List.cons.injEq, and_true] at h
        exact h.2.2.2.2.2.symm
      have hbfEq : b = f5.block := hbEq.trans (gmr_val_ptr_left hlastP)
      exact absurd hbfEq hbf
    · exact absurd herr hbe
    · rw [hotherN b hbm, heq]
  have hframeLoadObj : ∀ (r : Ref) (t : OTy) (c : Chunk), chunkOf? t = some c →
      r.block = f5.block → (r.off + c.size ≤ 80 ∨ 84 ≤ r.off) →
      loadScalar objN r t = loadScalar st5.obj r t := by
    intro r t c hc hrb hlo
    have hEq : loadScalar objN r t = loadScalar stH.obj r t :=
      totality_loadScalar_congr_blocks (obj := objN) (obj' := stH.obj)
        (r := r) (t := t)
        (by rw [hrb, hotherN f5.block (Ne.symm hmapNeF)])
    rw [hEq]
    exact hloadH r t c hc hrb hlo
  have hmapLoadDisj : ∀ (r : Ref) (t : OTy) (c : Chunk), chunkOf? t = some c →
      r.block = mapBlk →
      (r.off + c.size ≤ mapOff + fieldOff ∨ mapOff + fieldOff + 8 ≤ r.off) →
      loadScalar objN r t = loadScalar st5.obj r t := by
    intro r t ct hc hrb hdisj
    have hdisj' :
        r.block ≠ mapBlk ∨
          r.off + ct.size ≤ mapOff + fieldOff ∨
            (mapOff + fieldOff) + Chunk.size .u64 ≤ r.off := by
      rcases hdisj with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simpa [Chunk.size] using h))
    have h1 : loadScalar objN r t = loadScalar stH.obj r t :=
      s0_storeScalar_load_other (h := hstoreN) hc rfl hdisj'
    have h2 : loadScalar stH.obj r t = loadScalar st5.obj r t :=
      totality_loadScalar_congr_blocks (obj := stH.obj) (obj' := st5.obj)
        (r := r) (t := t) (by rw [hrb, hblocksMapH, hmapBlk])
    exact h1.trans h2
  have hpreserve6 : A2iPreserve st5 (stH.setObj objN) f5.block mapBlk mapOff fieldOff :=
    { unit := by simpa [WState.setObj] using hpresH.2.1
      globals := by simpa [WState.setObj] using hglobH
      strings := by simpa [WState.setObj] using hstrH
      frameShape := ⟨blkH, by
          change objN.mem.blocks f5.block = some blkH
          rw [hotherN f5.block (Ne.symm hmapNeF)]
          exact hblkH, hsizeH, hwrH⟩
      nextLe := by
        change st5.obj.mem.next ≤ objN.mem.next
        rw [hnextN]
        exact hpresH.2.2.2.2.2.1
      load8 := hframeLoadObj { block := f5.block, off := 8 } .i32 .i32 rfl rfl
        (Or.inl (by simp [Chunk.size]))
      load16 := hframeLoadObj { block := f5.block, off := 16 } (.ptr (.ptr .i8))
        .ptr rfl rfl (Or.inl (by simp [Chunk.size]))
      load24 := hframeLoadObj { block := f5.block, off := 24 }
        (.ptr (.record "map_range" 24 8)) .ptr rfl rfl
        (Or.inl (by simp [Chunk.size]))
      load32 := hframeLoadObj { block := f5.block, off := 32 }
        (.ptr (.record "map_range" 24 8)) .ptr rfl rfl
        (Or.inl (by simp [Chunk.size]))
      load40 := hframeLoadObj { block := f5.block, off := 40 } .i32 .i32 rfl rfl
        (Or.inl (by simp [Chunk.size]))
      otherBlocks := by
        intro b hb hbf hbm hbe
        have h := hblockOther b hb hbf hbm hbe
        simpa [WState.setObj] using h
      mapDisjoint := by
        intro r t c hc hrb hdisj
        simpa [WState.setObj] using hmapLoadDisj r t c hc hrb hdisj }
  have hpostMap6 : A2iPostMap mapAlloc (stH.setObj objN).obj mapBlk mapOff fieldOff :=
    ⟨hshape6, z, hfieldLoad6, hfieldBounds.1, hfieldBounds.2⟩
  exact ⟨stH.setObj objN, zs, vconv, hassign, hframes6, hrt6, hstatus6,
    hpostMap6, hpreserve6⟩

private theorem gmr_errno_store_i32 {obj : ObjMem} (hm : PinnedMemProfile obj.mem)
    (z : Int) :
    ∃ obj', storeScalar obj { block := Sealean.Extern.errnoBlock, off := 0 }
        .i32 (.int z) = .ok obj' ∧
      PinnedMemProfile obj'.mem ∧
      obj'.mem.next = obj.mem.next ∧
      (∀ b, b ≠ Sealean.Extern.errnoBlock → obj'.mem.blocks b = obj.mem.blocks b) ∧
      (∃ blk blk', obj.mem.blocks Sealean.Extern.errnoBlock = some blk ∧
        obj'.mem.blocks Sealean.Extern.errnoBlock = some blk' ∧
        blk'.size = blk.size ∧ blk'.writable = blk.writable) := by
  rcases hm with ⟨h0, hpos, hneq, hlt, henone, hhigh, blk, hblk, hsize, hwr, hcells⟩
  obtain ⟨obj', hstore, hother, hnext⟩ :=
    totality_storeScalar_ok_of (m := obj)
      (r := { block := Sealean.Extern.errnoBlock, off := 0 })
      (t := .i32) (v := .int z) (c := .i32) rfl hblk
      (by simpa [Chunk.size] using hsize) (by decide)
      (by simpa [Chunk.size] using hwr)
  obtain ⟨c0, hc0, blk0, hblk0, hbnd0, hal0, hw0, hmem0⟩ := totality_storeScalar_shape hstore
  have hc0eq : c0 = .i32 := Option.some.inj (hc0.symm.trans rfl)
  have hblk0eq : blk0 = blk := Option.some.inj (hblk0.symm.trans hblk)
  subst hc0eq; subst hblk0eq
  let blk' : Alloc := Alloc.writeRange blk0 0 (Chunk.encode .i32 (.int z))
  have hmem0' : obj'.mem = { obj.mem with
      blocks := fun x => if x = Sealean.Extern.errnoBlock then some blk'
        else obj.mem.blocks x } := by
    simpa [blk'] using hmem0
  have hblk' : obj'.mem.blocks Sealean.Extern.errnoBlock = some blk' := by
    rw [hmem0']; simp
  have herrBlock_lt_exit : Sealean.Extern.errnoBlock < exitBoundaryBlock := by decide
  have herr_lt_next : Sealean.Extern.errnoBlock < obj.mem.next :=
    Nat.lt_trans herrBlock_lt_exit hlt
  have hnewmem : PinnedMemProfile obj'.mem := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, blk', hblk', ?_, ?_, ?_⟩
    · rw [hother 0 (by decide)]; exact h0
    · rw [hnext]; exact hpos
    · rw [hnext]; exact hneq
    · rw [hnext]; exact hlt
    · rw [hother exitBoundaryBlock (by decide)]; exact henone
    · intro b hb
      rw [hnext] at hb
      have hbne : b ≠ Sealean.Extern.errnoBlock := by
        intro hEq
        rw [hEq] at hb
        exact Nat.not_le_of_gt herr_lt_next hb
      rw [hother b hbne]
      exact hhigh b hb
    · change 4 ≤ (Alloc.writeRange blk0 0 (Chunk.encode .i32 (.int z))).size
      rw [Alloc.writeRange_size]; exact hsize
    · change blk'.canWrite 0 4 = true
      have hcan : blk'.canWrite 0 4 = blk0.canWrite 0 4 := rfl
      rw [hcan]
      exact hwr
    · intro i hi
      have hilt : i < blk'.size := Nat.lt_of_lt_of_le hi hsize
      have hcell : obj'.mem.cell? Sealean.Extern.errnoBlock i = some (blk'.data i) := by
        unfold Mem.cell?
        rw [hblk']
        simp [hilt]
      have hlen : (Chunk.encode .i32 (.int z)).length = 4 := by
        simp [Chunk.encode, Chunk.encodeInt, Chunk.size]
      have hdat : blk'.data i = (Chunk.encode .i32 (.int z)).getD i .undef := by
        have hi' : i < (Chunk.encode .i32 (.int z)).length := by rw [hlen]; exact hi
        have hw := Alloc.writeRange_at blk0 0 (Chunk.encode .i32 (.int z)) hi'
        simpa [blk'] using hw
      obtain ⟨u, hu⟩ := encode_i32_getD_byte z i hi
      refine ⟨u, ?_⟩
      rw [hcell, hdat, hu]
  exact ⟨obj', hstore, hnewmem, hnext, hother, blk0, blk', hblk, hblk',
    by change (Alloc.writeRange blk0 0 (Chunk.encode .i32 (.int z))).size = blk0.size
       exact Alloc.writeRange_size _ _ _, rfl⟩

private theorem gmr_runtimeInvariant_errno_update
    {ctx : ExecCtx} {st st' : WState}
    (hrt : PinnedRuntimeInvariant ctx st)
    (hm : PinnedMemProfile st'.obj.mem)
    (hwf : st'.world.wellFormedB = true)
    (hwm : st'.world.mem = st'.obj.mem)
    (hblocks : ∀ b : Block, b ≠ Sealean.Extern.errnoBlock →
      st'.obj.mem.blocks b = st.obj.mem.blocks b)
    (hshape : ∃ blk blk', st.obj.mem.blocks Sealean.Extern.errnoBlock = some blk ∧
      st'.obj.mem.blocks Sealean.Extern.errnoBlock = some blk' ∧
      blk'.size = blk.size ∧ blk'.writable = blk.writable)
    (hnext : st'.obj.mem.next = st.obj.mem.next)
    (hframes : st'.frames = st.frames)
    (hunit : st'.unit = st.unit)
    (hglobals : st'.globals = st.globals)
    (hstrings : st'.strings = st.strings) :
    PinnedRuntimeInvariant ctx st' := by
  rcases hrt with ⟨hmem, hwmem, hwf0, hptr, hstr, hframeInv, hstrlt, hgloblt⟩
  rcases hshape with ⟨blkE, blkE', hblkE, hblkE', hszE, hwrE⟩
  have hptr' : PinnedOptionalPointerGlobals st' := by
    unfold PinnedOptionalPointerGlobals at hptr ⊢
    rcases hptr with ⟨hA, hB, hC, hD⟩
    have lift : ∀ (unit name : String), PinnedPointerGlobal st unit name →
        PinnedPointerGlobal st' unit name := by
      intro unit name hG g hg
      unfold PinnedPointerGlobal at hG
      have hg0 : st.globalOf? unit name = some g := by
        simpa [WState.globalOf?, hglobals] using hg
      obtain ⟨hne, b, o, hload⟩ := hG g hg0
      refine ⟨hne, b, o, ?_⟩
      have heq : st'.obj.mem.blocks g.block = st.obj.mem.blocks g.block :=
        hblocks g.block hne
      show loadScalar st'.obj { block := g.block, off := g.off } (.ptr .void) =
        .ok (.ptr b o)
      rw [totality_loadScalar_congr_blocks (obj := st'.obj) (obj' := st.obj)
        (r := { block := g.block, off := g.off }) (t := .ptr .void) heq]
      exact hload
    exact ⟨lift _ _ hA, lift _ _ hB, lift _ _ hC, lift _ _ hD⟩
  have hstr' : PinnedStringsProfile ctx st' := by
    unfold PinnedStringsProfile at hstr ⊢
    rcases hstr with ⟨h1, h2⟩
    have lift : ∀ bytes : List Nat, PinnedLiteralReady st bytes →
        PinnedLiteralReady st' bytes := by
      intro bytes hready
      obtain ⟨b, hsome, hne, hcs⟩ := hready
      refine ⟨b, ?_, hne, ?_⟩
      · show st'.stringBlock? bytes = some b
        simpa [WState.stringBlock?, hstrings] using hsome
      · have heq : st'.obj.mem.blocks b = st.obj.mem.blocks b :=
          hblocks b hne
        show CStringAt st'.obj.mem b 0 (bytes.map (fun n => UInt8.ofNat n))
        rw [totality_cstringAt_congr_blocks (m := st'.obj.mem) (m' := st.obj.mem)
          (b := b) heq]
        exact hcs
    exact ⟨fun u hu bytes hb => lift bytes (h1 u hu bytes hb),
      fun u hu hc bytes hb => lift bytes (h2 u hu hc bytes hb)⟩
  have hframe' : PinnedFrameInvariant st' := by
    intro f hf
    have hfmem : f ∈ st.frames := by simpa [hframes] using hf
    obtain ⟨b0, hb0, hcan, hcur, hret, hloc, hsc⟩ := hframeInv f hfmem
    by_cases hfb : f.block = Sealean.Extern.errnoBlock
    · have hblkEq : st.obj.mem.blocks f.block = some blkE := by
        rw [hfb]; exact hblkE
      have hb0eq : b0 = blkE := Option.some.inj (hb0.symm.trans hblkEq)
      subst hb0eq
      have hfblk' : st'.obj.mem.blocks f.block = some blkE' := by
        rw [hfb]; exact hblkE'
      have hcan' : blkE'.canWrite 0 blkE'.size = true := by
        rw [hszE]
        unfold Alloc.canWrite at hcan ⊢
        rw [hwrE]
        exact hcan
      refine ⟨blkE', hfblk', hcan', ?_, ?_, ?_, ?_⟩
      · show f.cursor ≤ blkE'.size
        rw [hszE]; exact hcur
      · show f.retSlot + 8 ≤ blkE'.size
        rw [hszE]; exact hret
      · intro p hp
        show p.2.off + p.2.ty.sizeOf ≤ blkE'.size
        rw [hszE]; exact hloc p hp
      · intro sc hs p hp
        show p.2.off + p.2.ty.sizeOf ≤ blkE'.size
        rw [hszE]; exact hsc sc hs p hp
    · have heq : st'.obj.mem.blocks f.block = st.obj.mem.blocks f.block :=
        hblocks f.block hfb
      refine ⟨b0, ?_, hcan, hcur, hret, hloc, hsc⟩
      change st'.obj.mem.blocks f.block = some b0
      rw [heq]
      exact hb0
  refine ⟨hm, hwm, hwf, hptr', hstr', hframe', ?_, ?_⟩
  · intro p hp
    have hp' : p ∈ st.strings := by simpa [hstrings] using hp
    have h := hstrlt p hp'
    rw [hnext]
    exact h
  · intro g hg
    have hg' : g ∈ st.globals := by simpa [hglobals] using hg
    have h := hgloblt g hg'
    rw [hnext]
    exact h

private theorem gmr_restoreTop_runtimeInvariant
    {ctx : ExecCtx} {st : WState} {oldTop fr : Frame} {rest : List Frame}
    (hrt : PinnedRuntimeInvariant ctx st)
    (hframes : st.frames = oldTop :: rest)
    (hfr : ∃ blk : Alloc, st.obj.mem.blocks fr.block = some blk ∧
      blk.canWrite 0 blk.size = true ∧ fr.cursor ≤ blk.size ∧
      fr.retSlot + 8 ≤ blk.size ∧
      (∀ p ∈ fr.locals, p.2.off + p.2.ty.sizeOf ≤ blk.size) ∧
      (∀ sc ∈ fr.scopes, ∀ p ∈ sc.1, p.2.off + p.2.ty.sizeOf ≤ blk.size)) :
    PinnedRuntimeInvariant ctx { st with frames := fr :: rest } := by
  rcases hrt with ⟨hmem, hwmem, hwf, hptr, hstr, hframeInv, hstrlt, hgloblt⟩
  refine ⟨hmem, hwmem, hwf, hptr, hstr, ?_, hstrlt, hgloblt⟩
  intro f hf
  simp only [List.mem_cons] at hf
  rcases hf with rfl | hrest
  · exact hfr
  · exact hframeInv f (by rw [hframes]; exact List.mem_cons_of_mem oldTop hrest)

private theorem gmr_eval_a2i_cond
    (ctx : ExecCtx) (o : ExternOracle) (d ranges f i pc k fieldOff : Nat)
    (field : String) (minVal : Int) (maxExpr : TExpr)
    (hd : 2 ≤ d) (hsel : SelectedBodiesPinned ctx)
    (hext : PinnedExternContract o)
    (hprof : PinnedProfileContract ctx o ranges)
    (hfuel : pinnedProfileFuel ranges ≤ f + 30)
    (hminCanon : Canonical .u64 (.int minVal))
    (hmin32 : Val.normalize 32 minVal = minVal)
    (hmin64 : Val.normalize 64 minVal = minVal)
    (hik : (i : Int) + (k : Int) < (2 : Int) ^ 31)
    (hk1 : (k : Int) < (2 : Int) ^ 31)
    (st : WState) (fr : Frame) (rest : List Frame) (blk0 : Alloc)
    (mapBlk : Block) (mapOff : Offset) (mapAlloc : Alloc)
    (argvBlk : Block) (argvAlloc : Alloc)
    (strBlk : Block) (strOff : Offset) (sbytes : List UInt8)
    (hframes : st.frames = fr :: rest)
    (hunit : fr.unit = "idmapping")
    (hcursor : fr.cursor = 44)
    (hblk0 : st.obj.mem.blocks fr.block = some blk0)
    (hsize0 : blk0.size = 84)
    (hwr0 : blk0.writable = fun _ => true)
    (hrt : PinnedRuntimeInvariant ctx st)
    (hfrNeErrno : fr.block ≠ Sealean.Extern.errnoBlock)
    (hfrNeGlob : ∀ g ∈ st.globals, g.block ≠ fr.block)
    (hfrNeStr : ∀ p ∈ st.strings, p.2 ≠ fr.block)
    (hlocM : fr.local? "m" = some { off := 32, ty := .ptr (.record "map_range" 24 8) })
    (hlocArgv : fr.local? "argv" = some { off := 16, ty := .ptr (.ptr .i8) })
    (hlocI : fr.local? "i" = some { off := 40, ty := .i32 })
    (hloadM : loadScalar st.obj { block := fr.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff))
    (hloadArgv : loadScalar st.obj { block := fr.block, off := 16 }
      (.ptr (.ptr .i8)) = .ok (.ptr argvBlk 0))
    (hloadI : loadScalar st.obj { block := fr.block, off := 40 } .i32 =
      .ok (.int (i : Int)))
    (hi1 : (i : Int) < (2 : Int) ^ 31)
    (hargvBlk : st.obj.mem.blocks argvBlk = some argvAlloc)
    (hargvBound : 8 * (i + k) ≤ argvAlloc.size)
    (hargvLoad : loadScalar st.obj { block := argvBlk, off := 8 * (i + k) }
      (.ptr .i8) = .ok (.ptr strBlk strOff))
    (hCString : CStringAt st.obj.mem strBlk strOff sbytes)
    (hargvNeF : argvBlk ≠ fr.block)
    (hstrNeF : strBlk ≠ fr.block)
    (hmapBlk : st.obj.mem.blocks mapBlk = some mapAlloc)
    (hmapBound : mapOff + fieldOff + 8 ≤ mapAlloc.size)
    (hmapAlign : (mapOff + fieldOff) % 8 = 0)
    (hmapCan : mapAlloc.canWrite (mapOff + fieldOff) 8 = true)
    (hmapNeErrno : mapBlk ≠ Sealean.Extern.errnoBlock)
    (hmapNeF : mapBlk ≠ fr.block)
    (hmapNeGlob : ∀ g ∈ st.globals, g.block ≠ mapBlk)
    (hmapNeStr : ∀ p ∈ st.strings, p.2 ≠ mapBlk)
    (hmaxStep : ∀ (s : WState) (fmax : Frame) (blkM : Alloc),
      s.frames.head? = some fmax →
      s.obj.mem.blocks fmax.block = some blkM →
      blkM.size = 84 → blkM.writable = (fun _ => true) →
      fmax.local? "m" = some { off := 32, ty := .ptr (.record "map_range" 24 8) } →
      loadScalar s.obj { block := fmax.block, off := 32 }
        (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff) →
      (∀ b, b ≠ fmax.block → s.obj.mem.blocks b = st.obj.mem.blocks b) →
      s.obj.mem.next = st.obj.mem.next →
      fmax.block ≠ mapBlk →
      ∃ (objN4 : ObjMem) (maxVal : Int),
        Canonical .u64 (.int maxVal) ∧
        storeScalar s.obj { block := fmax.block, off := 72 } .u64 (.int maxVal) =
          .ok objN4 ∧
        Sealean.C.Source.Admission.initInto ctx
          (machineHooks (machineAt ctx o (d + 1))) (f + 35)
          { block := fmax.block, off := 72 } .u64 (.expr maxExpr) s =
          .ok (s.setObj objN4, .normal, some ()) ∧
        objN4.mem.next = s.obj.mem.next ∧
        (∀ x, x ≠ fmax.block → objN4.mem.blocks x = s.obj.mem.blocks x) ∧
        ∃ blk', objN4.mem.blocks fmax.block = some blk' ∧ blk'.size = 84 ∧
          blk'.writable = fun _ => true)
    (hx0 : (gmrA2iCodeW pc)[0]? = some .enterScope)
    (hx1 : (gmrA2iCodeW pc)[1]? = some (.decl "n_" (.ptr .u64)
      (some (.expr (gmrA2iAddrField field fieldOff)))))
    (hx2 : (gmrA2iCodeW pc)[2]? = some (.decl "endp_" (.ptr (.ptr .i8))
      (some (.expr gmrA2iNullPtrExpr))))
    (hx3 : (gmrA2iCodeW pc)[3]? = some (.decl "min_" .u64
      (some (.expr (.intConst minVal .i32)))))
    (hx4 : (gmrA2iCodeW pc)[4]? = some (.decl "max_" .u64
      (some (.expr maxExpr))))
    (hx5 : (gmrA2iCodeW pc)[5]? = some (.decl "status" .i32 none))
    (hx6 : (gmrA2iCodeW pc)[6]? =
      some (.eval (.assign .assign
        (.unary .indirection (.ident "n_" .local (.ptr .u64)) .u64)
        (gmrA2iCallExprK k) .u64)))
    (hx7 : (gmrA2iCodeW pc)[7]? = some (.jumpIfFalse
      (.binary .ne (.ident "status" .local .i32) (.intConst 0 .i32) .i32) 8))
    (hx8 : (gmrA2iCodeW pc)[8]? =
      some (.eval (.assign .assign
        (.unary .indirection
          (.call (.ident "__errno_location" .libFunc
            (.func (.ptr .i32) [] false)) [] .direct (.ptr .i32)) .i32)
        (.ident "status" .local .i32) .i32)))
    (hx9 : (gmrA2iCodeW pc)[9]? = some .nop)
    (hx10 : (gmrA2iCodeW pc)[10]? =
      some (.eval (.unary .minus
        (.unary .not (.unary .not (.ident "status" .local .i32) .i32) .i32) .i32)))
    (hx11 : (gmrA2iCodeW pc)[11]? = some .exitScope)
    (hx12 : (gmrA2iCodeW pc)[12]? = none)
    (hcompile : compileBody (gmrA2iBody pc) = .ok (gmrA2iCode pc))
    (hjfCond : gmrJfCond pc =
      .binary .eq
        (.stmtExpr (gmrA2iBody pc) (gmrA2iVal pc) (gmrA2iTy pc))
        (.unary .minus (.intConst 1 .i32) .i32) .i32)
    (hjfVal : ∃ e : TExpr, gmrA2iVal pc = some e)
    (hjfTy : gmrA2iTy pc = .i32) :
    ∃ (st' : WState) (zs : Int),
      Sealean.C.Source.Admission.evalExpr ctx
        (machineHooks (machineAt ctx o (d + 3))) (f + 43) (gmrJfCond pc) st =
        .ok (st', .normal, some (.int (if zs = 0 then 0 else 1))) ∧
      st'.frames = st.frames ∧
      loadScalar st'.obj { block := fr.block, off := 80 } .i32 =
        .ok (.int zs) ∧
      PinnedRuntimeInvariant ctx st' ∧
      A2iPostMap mapAlloc st'.obj mapBlk mapOff fieldOff ∧
      A2iPreserve st st' fr.block mapBlk mapOff fieldOff := by
  rcases st with ⟨obj, world, globals, frames, strings, unit⟩
  simp only at hframes
  subst frames
  let st : WState := { obj := obj, world := world, globals := globals, frames := fr :: rest, strings := strings, unit := unit }
  have hframes : st.frames = fr :: rest := rfl
  let f1 : Frame := { fr with scopes := (fr.locals, fr.cursor) :: fr.scopes }
  let f2 : Frame := { f1 with cursor := 56, locals := ("n_", { off := 48, ty := .ptr .u64 }) :: f1.locals }
  let f3 : Frame := { f2 with cursor := 64, locals := ("endp_", { off := 56, ty := .ptr (.ptr .i8) }) :: f2.locals }
  let f4 : Frame := { f3 with cursor := 72, locals := ("min_", { off := 64, ty := .u64 }) :: f3.locals }
  let f5 : Frame := { f4 with cursor := 80, locals := ("max_", { off := 72, ty := .u64 }) :: f4.locals }
  let f6 : Frame := { f5 with cursor := 84, locals := ("status", { off := 80, ty := .i32 }) :: f5.locals }
  let st1 : WState := { st with frames := f1 :: rest }
  have hfr1 : st1.frames = f1 :: rest := rfl
  have hframe1 : st1.frames.head? = some f1 := by rw [hfr1]; rfl
  have hrt1 : PinnedRuntimeInvariant ctx st1 :=
    gmr_enterScope_runtimeInvariant hrt
  have hstep0 :
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 40) (gmrA2iCodeW pc)
        0 none st =
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 39) (gmrA2iCodeW pc)
        1 none st1 := by
    have h := gmr_run_enterScope ctx o (machineAt ctx o (d + 1)) (f + 39)
      (gmrA2iCodeW pc) 0 none st hx0
    simpa [st, st1, updateTop, Nat.add_assoc] using h
  -- declaration 0: n_
  have hoff1 : alignTo f1.cursor 8 = 48 := by
    have hc : f1.cursor = 44 := hcursor
    rw [hc]; decide
  have hext1 : ctx.initExtent st1.currentUnit (.ptr .u64)
      (some (.expr (gmrA2iAddrField field fieldOff))) = 8 := rfl
  have hset1 : st1.setTop { f1 with cursor := alignTo f1.cursor 8 + ctx.initExtent st1.currentUnit (.ptr .u64) (some (.expr (gmrA2iAddrField field fieldOff))), locals := ("n_", LocalVal.mk (alignTo f1.cursor 8) (CTy.ptr CTy.u64)) :: f1.locals } = st1.setTop f2 := by
    rw [hoff1, hext1]
  have hframeSet1 : (st1.setTop f2).frames.head? = some f2 :=
    s0_setTop_head st1 f2 f1 rest hfr1
  have hlocM2 : f2.local? "m" =
      some { off := 32, ty := .ptr (.record "map_range" 24 8) } := by
    simpa [f2, f1, Frame.local?] using hlocM
  have hloadM2 : loadScalar (st1.setTop f2).obj { block := f2.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff) := by
    simpa [st, st1, f2, f1, updateTop, WState.setTop] using hloadM
  have hblkSet1 : (st1.setTop f2).obj.mem.blocks f2.block = some blk0 := by
    rw [gmr_setTop_obj st1 f2]
    simpa [st, st1, f2, f1, updateTop, Mem.block?] using hblk0
  have hbound1 : alignTo f1.cursor 8 +
      ctx.initExtent st1.currentUnit (.ptr .u64)
        (some (.expr (gmrA2iAddrField field fieldOff))) ≤ blk0.size := by
    rw [hoff1, hext1, hsize0]; decide
  obtain ⟨objN1, hstore1, hinit1, hnext1, hother1, blkN1, hblkN1, hsizeN1, hwrN1⟩ :=
    gmr_a2i_init_n_field ctx (machineAt ctx o (d + 1)) (f + 34)
      (st1.setTop f2) f2 field fieldOff mapBlk mapOff blk0
      hframeSet1 hlocM2 hloadM2 hblkSet1 hsize0 hwr0
  let st2 : WState := (st1.setTop f2).setObj objN1
  have hfr2 : st2.frames = f2 :: rest :=
    s0_setTop_frames st1 f2 f1 rest hfr1
  have hframe2 : st2.frames.head? = some f2 := by rw [hfr2]; rfl
  have hrun1 :
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 39) (gmrA2iCodeW pc)
        1 none st1 =
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 38) (gmrA2iCodeW pc)
        2 none st2 := by
    have h := gmr_run_decl_expr ctx o (machineAt ctx o (d + 1)) (f + 38)
      (gmrA2iCodeW pc) 1 none st1 "n_" (.ptr .u64)
      (.expr (gmrA2iAddrField field fieldOff)) f1 blk0
      (st1.setTop f2) st2 hx1 hframe1 (by simpa [st, st1, f2, f1, Mem.block?] using hblk0) hbound1 hset1 ?_
    · simpa [Nat.add_assoc] using h
    · simpa [hoff1, CTy.alignOf, f2, f1, st2] using hinit1
  have hblkCur1 : objN1.mem.blocks fr.block = some blkN1 := by
    simpa [f2] using hblkN1
  -- declaration 1: endp_
  have hoff2 : alignTo f2.cursor 8 = 56 := by
    show alignTo 56 8 = 56
    decide
  have hext2 : ctx.initExtent st2.currentUnit (.ptr (.ptr .i8))
      (some (.expr gmrA2iNullPtrExpr)) = 8 := rfl
  have hset2 : st2.setTop { f2 with cursor := alignTo f2.cursor 8 + ctx.initExtent st2.currentUnit (.ptr (.ptr .i8)) (some (.expr gmrA2iNullPtrExpr)), locals := ("endp_", LocalVal.mk (alignTo f2.cursor 8) (CTy.ptr (CTy.ptr CTy.i8))) :: f2.locals } = st2.setTop f3 := by
    rw [hoff2, hext2]
  have hframeSet2 : (st2.setTop f3).frames.head? = some f3 :=
    s0_setTop_head st2 f3 f2 rest hfr2
  have hblkSet2 : (st2.setTop f3).obj.mem.blocks f3.block = some blkN1 := by
    rw [gmr_setTop_obj st2 f3]
    simpa [st2, f3, f2, f1, WState.setObj] using hblkCur1
  have hbound2 : alignTo f2.cursor 8 +
      ctx.initExtent st2.currentUnit (.ptr (.ptr .i8))
        (some (.expr gmrA2iNullPtrExpr)) ≤ blkN1.size := by
    rw [hoff2, hext2, hsizeN1]; decide
  obtain ⟨objN2, hstore2, hinit2, hnext2, hother2, blkN2, hblkN2, hsizeN2, hwrN2⟩ :=
    gmr_a2i_init_endp ctx (machineAt ctx o (d + 1)) (f + 34)
      (st2.setTop f3) f3 blkN1 hblkSet2 hsizeN1 hwrN1
  let st3 : WState := (st2.setTop f3).setObj objN2
  have hfr3 : st3.frames = f3 :: rest :=
    s0_setTop_frames st2 f3 f2 rest hfr2
  have hframe3 : st3.frames.head? = some f3 := by rw [hfr3]; rfl
  have hrun2 :
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 38) (gmrA2iCodeW pc)
        2 none st2 =
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 37) (gmrA2iCodeW pc)
        3 none st3 := by
    have h := gmr_run_decl_expr ctx o (machineAt ctx o (d + 1)) (f + 37)
      (gmrA2iCodeW pc) 2 none st2 "endp_" (.ptr (.ptr .i8))
      (.expr gmrA2iNullPtrExpr) f2 blkN1
      (st2.setTop f3) st3 hx2 hframe2 (by simpa [st2, f2, f1, WState.setObj, Mem.block?] using hblkCur1) hbound2 hset2 ?_
    · simpa [Nat.add_assoc] using h
    · simpa [hoff2, CTy.alignOf, f3, f2, st3] using hinit2
  have hblkCur2 : objN2.mem.blocks fr.block = some blkN2 := by
    simpa [f3] using hblkN2
  -- declaration 2: min_
  have hoff3 : alignTo f3.cursor 8 = 64 := by
    show alignTo 64 8 = 64
    decide
  have hext3 : ctx.initExtent st3.currentUnit .u64
      (some (.expr (.intConst minVal .i32))) = 8 := rfl
  have hset3 : st3.setTop { f3 with cursor := alignTo f3.cursor 8 + ctx.initExtent st3.currentUnit .u64 (some (.expr (.intConst minVal .i32))), locals := ("min_", LocalVal.mk (alignTo f3.cursor 8) CTy.u64) :: f3.locals } = st3.setTop f4 := by
    rw [hoff3, hext3]
  have hframeSet3 : (st3.setTop f4).frames.head? = some f4 :=
    s0_setTop_head st3 f4 f3 rest hfr3
  have hblkSet3 : (st3.setTop f4).obj.mem.blocks f4.block = some blkN2 := by
    rw [gmr_setTop_obj st3 f4]
    simpa [st3, f4, f3, f2, WState.setObj] using hblkCur2
  have hbound3 : alignTo f3.cursor 8 +
      ctx.initExtent st3.currentUnit .u64 (some (.expr (.intConst minVal .i32))) ≤
      blkN2.size := by
    rw [hoff3, hext3, hsizeN2]; decide
  obtain ⟨objN3, hstore3, hinit3, hnext3, hother3, blkN3, hblkN3, hsizeN3, hwrN3⟩ :=
    gmr_a2i_init_min ctx (machineAt ctx o (d + 1)) (f + 34)
      (st3.setTop f4) f4 minVal blkN2 hmin32 hmin64
      hblkSet3 hsizeN2 hwrN2
  let st4 : WState := (st3.setTop f4).setObj objN3
  have hfr4 : st4.frames = f4 :: rest :=
    s0_setTop_frames st3 f4 f3 rest hfr3
  have hframe4 : st4.frames.head? = some f4 := by rw [hfr4]; rfl
  have hrun3 :
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 37) (gmrA2iCodeW pc)
        3 none st3 =
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 36) (gmrA2iCodeW pc)
        4 none st4 := by
    have h := gmr_run_decl_expr ctx o (machineAt ctx o (d + 1)) (f + 36)
      (gmrA2iCodeW pc) 3 none st3 "min_" .u64
      (.expr (.intConst minVal .i32)) f3 blkN2
      (st3.setTop f4) st4 hx3 hframe3 (by simpa [st3, f3, f2, f1, WState.setObj, Mem.block?] using hblkCur2) hbound3 hset3 ?_
    · simpa [Nat.add_assoc] using h
    · simpa [hoff3, CTy.alignOf, f4, f3, st4] using hinit3
  have hblkCur3 : objN3.mem.blocks fr.block = some blkN3 := by
    simpa [f4] using hblkN3
  have hs1 : storeScalar st.obj { block := fr.block, off := 48 } (.ptr .u64)
      (.ptr mapBlk (mapOff + fieldOff)) = .ok objN1 := by
    have h := hstore1
    rw [gmr_setTop_obj st1 f2] at h
    simpa [st1, f2, f1] using h
  have hs2 : storeScalar objN1 { block := fr.block, off := 56 } (.ptr (.ptr .i8))
      (.ptr 0 0) = .ok objN2 := by
    have h := hstore2
    rw [gmr_setTop_obj st2 f3] at h
    simpa [st2, f3, f2, f1, WState.setObj] using h
  have hs3 : storeScalar objN2 { block := fr.block, off := 64 } .u64 (.int minVal) =
      .ok objN3 := by
    have h := hstore3
    rw [gmr_setTop_obj st3 f4] at h
    simpa [st3, f4, f3, f2, f1, WState.setObj] using h
  have hoth1 : ∀ b, b ≠ fr.block → objN1.mem.blocks b = st.obj.mem.blocks b :=
    fun b hb => by simpa [st1, updateTop, WState.setTop] using gmr_storeScalar_other_blocks hs1 hb
  have hoth2 : ∀ b, b ≠ fr.block → objN2.mem.blocks b = objN1.mem.blocks b :=
    fun b hb => gmr_storeScalar_other_blocks hs2 hb
  have hoth3 : ∀ b, b ≠ fr.block → objN3.mem.blocks b = objN2.mem.blocks b :=
    fun b hb => gmr_storeScalar_other_blocks hs3 hb
  have hn1 : objN1.mem.next = st.obj.mem.next := by
    simpa [st1, updateTop, WState.setTop] using hnext1
  have hn2 : objN2.mem.next = objN1.mem.next := by
    have h := hnext2
    rw [gmr_setTop_obj st2 f3] at h
    simpa [st2, WState.setObj] using h
  have hn3 : objN3.mem.next = objN2.mem.next := by
    have h := hnext3
    rw [gmr_setTop_obj st3 f4] at h
    simpa [st3, WState.setObj] using h
  have hloadM1 : loadScalar objN1 { block := fr.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff) := by
    rw [s0_storeScalar_load_other (c' := .ptr) (c := .ptr)
      (r' := { block := fr.block, off := 32 }) (t' := .ptr (.record "map_range" 24 8))
      (r := { block := fr.block, off := 48 }) (t := .ptr .u64)
      hs1 rfl rfl (Or.inr (Or.inl (by simp [Chunk.size])))]
    exact hloadM
  have hloadM2 : loadScalar objN2 { block := fr.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff) := by
    rw [s0_storeScalar_load_other (c' := .ptr) (c := .ptr)
      (r' := { block := fr.block, off := 32 }) (t' := .ptr (.record "map_range" 24 8))
      (r := { block := fr.block, off := 56 }) (t := .ptr (.ptr .i8))
      hs2 rfl rfl (Or.inr (Or.inl (by simp [Chunk.size])))]
    exact hloadM1
  have hloadM3 : loadScalar objN3 { block := fr.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff) := by
    rw [s0_storeScalar_load_other (c' := .ptr) (c := .u64)
      (r' := { block := fr.block, off := 32 }) (t' := .ptr (.record "map_range" 24 8))
      (r := { block := fr.block, off := 64 }) (t := .u64)
      hs3 rfl rfl (Or.inr (Or.inl (by simp [Chunk.size])))]
    exact hloadM2
  -- declaration 3: max_
  have hoff4 : alignTo f4.cursor 8 = 72 := by
    show alignTo 72 8 = 72
    decide
  have hext4 : ctx.initExtent st4.currentUnit .u64
      (some (.expr maxExpr)) = 8 := by
    unfold ExecCtx.initExtent
    cases maxExpr <;> rfl
  have hset4 : st4.setTop { f4 with cursor := alignTo f4.cursor 8 + ctx.initExtent st4.currentUnit .u64 (some (.expr maxExpr)), locals := ("max_", LocalVal.mk (alignTo f4.cursor 8) CTy.u64) :: f4.locals } = st4.setTop f5 := by
    rw [hoff4, hext4]
  have hframeSet4 : (st4.setTop f5).frames.head? = some f5 :=
    s0_setTop_head st4 f5 f4 rest hfr4
  have hblkSet4 : (st4.setTop f5).obj.mem.blocks f5.block = some blkN3 := by
    rw [gmr_setTop_obj st4 f5]
    simpa [st4, f5, f4, f3, WState.setObj] using hblkCur3
  have hbound4 : alignTo f4.cursor 8 +
      ctx.initExtent st4.currentUnit .u64 (some (.expr maxExpr)) ≤
      blkN3.size := by
    rw [hoff4, hext4, hsizeN3]; decide
  have hloc5 : f5.local? "m" =
      some { off := 32, ty := .ptr (.record "map_range" 24 8) } := by
    simpa [f5, f4, f3, f2, f1, Frame.local?] using hlocM
  have hload5 : loadScalar (st4.setTop f5).obj { block := f5.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff) := by
    rw [gmr_setTop_obj st4 f5]
    change loadScalar objN3 { block := fr.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff)
    exact hloadM3
  have hblocksMax : ∀ b, b ≠ f5.block →
      (st4.setTop f5).obj.mem.blocks b = st.obj.mem.blocks b := by
    intro b hb
    rw [gmr_setTop_obj st4 f5]
    have hb' : b ≠ fr.block := by simpa [f5, f4, f3, f2, f1] using hb
    change objN3.mem.blocks b = st.obj.mem.blocks b
    rw [hoth3 b hb', hoth2 b hb', hoth1 b hb']
  have hnextMax : (st4.setTop f5).obj.mem.next = st.obj.mem.next := by
    rw [gmr_setTop_obj st4 f5]
    change objN3.mem.next = st.obj.mem.next
    rw [hn3, hn2, hn1]
  have hf5ne : f5.block ≠ mapBlk := by
    have h := hmapNeF.symm
    simpa [f5, f4, f3, f2, f1] using h
  obtain ⟨objN4, maxVal, hmaxCanon, hstore4, hinit4, hnext4, hother4, blkN4, hblkN4,
    hsizeN4, hwrN4⟩ :=
    hmaxStep (st4.setTop f5) f5 blkN3 hframeSet4 hblkSet4 hsizeN3 hwrN3
      hloc5 hload5 hblocksMax hnextMax hf5ne
  let st5 : WState := (st4.setTop f5).setObj objN4
  have hfr5 : st5.frames = f5 :: rest :=
    s0_setTop_frames st4 f5 f4 rest hfr4
  have hframe5 : st5.frames.head? = some f5 := by rw [hfr5]; rfl
  have hrun4 :
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 36) (gmrA2iCodeW pc)
        4 none st4 =
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 35) (gmrA2iCodeW pc)
        5 none st5 := by
    have h := gmr_run_decl_expr ctx o (machineAt ctx o (d + 1)) (f + 35)
      (gmrA2iCodeW pc) 4 none st4 "max_" .u64
      (.expr maxExpr) f4 blkN3
      (st4.setTop f5) st5 hx4 hframe4 (by simpa [st4, f4, f3, f2, f1, WState.setObj, Mem.block?] using hblkCur3) hbound4 hset4 ?_
    · simpa [Nat.add_assoc] using h
    · simpa [hoff4, CTy.alignOf, f5, f4, st5] using hinit4
  have hblkCur4 : objN4.mem.blocks fr.block = some blkN4 := by
    simpa [f5] using hblkN4
  -- declaration 4: status (no initialiser)
  have hoff5 : alignTo f5.cursor 4 = 80 := by
    show alignTo 80 4 = 80
    decide
  have hext5 : ctx.initExtent st5.currentUnit .i32 none = 4 := rfl
  have hset5 : st5.setTop { f5 with cursor := alignTo f5.cursor 4 + ctx.initExtent st5.currentUnit .i32 none, locals := ("status", LocalVal.mk (alignTo f5.cursor 4) CTy.i32) :: f5.locals } = st5.setTop f6 := by
    rw [hoff5, hext5]
  have hblkSet5 : (st5.setTop f6).obj.mem.blocks f6.block = some blkN4 := by
    rw [gmr_setTop_obj st5 f6]
    simpa [st5, f6, f5, f4, WState.setObj] using hblkCur4
  have hbound5 : alignTo f5.cursor 4 +
      ctx.initExtent st5.currentUnit .i32 none ≤ blkN4.size := by
    rw [hoff5, hext5, hsizeN4]; decide
  let st6 : WState := st5.setTop f6
  have hframeSet5 : (st5.setTop f6).frames.head? = some f6 :=
    s0_setTop_head st5 f6 f5 rest hfr5
  have hblkPre5 : st5.obj.mem.block? f5.block = some blkN4 := by
    simpa [st5, f5, f4, f3, WState.setObj, Mem.block?] using hblkCur4
  have hrun5 :
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 35) (gmrA2iCodeW pc)
        5 none st5 =
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 34) (gmrA2iCodeW pc)
        6 none st6 := by
    have h := gmr_run_decl_none ctx o (machineAt ctx o (d + 1)) (f + 34)
      (gmrA2iCodeW pc) 5 none st5 "status" .i32 f5 blkN4
      hx5 hframe5 hblkPre5 hbound5
    simpa [hset5, CTy.alignOf, st6, Nat.add_assoc] using h
  have hfr6 : st6.frames = f6 :: rest :=
    s0_setTop_frames st5 f6 f5 rest hfr5
  have hframe6 : st6.frames.head? = some f6 := by rw [hfr6]; rfl
  have hf6block : f6.block = fr.block := rfl
  have hf6unit : f6.unit = "idmapping" := by
    simpa [f6, f5, f4, f3, f2, f1] using hunit
  have hcur6 : st6.currentUnit = some "idmapping" := by
    rw [show st6.currentUnit = some f6.unit from by simp [WState.currentUnit, hfr6]]
    rw [hf6unit]
  have hglob6 : st6.globals = st.globals := rfl
  have hstr6 : st6.strings = st.strings := rfl
  -- normalised stores from the four initialised declarations
  have hs4 : storeScalar objN3 { block := fr.block, off := 72 } .u64
      (.int maxVal) = .ok objN4 := by
    have h := hstore4
    rw [gmr_setTop_obj st4 f5] at h
    simpa [st4, f5, f4, f3, f2, f1, WState.setObj] using h
  -- final frame loads at the PC6 state
  have hloadN1 : loadScalar objN1 { block := fr.block, off := 48 } (.ptr .u64) =
      .ok (.ptr mapBlk (mapOff + fieldOff)) :=
    storeScalar_load_canonical hs1 (totality_canonical_ptr .u64 mapBlk (mapOff + fieldOff))
  have hloadN2 : loadScalar objN2 { block := fr.block, off := 48 } (.ptr .u64) =
      .ok (.ptr mapBlk (mapOff + fieldOff)) := by
    rw [s0_storeScalar_load_other (c' := .ptr) (c := .ptr)
      (r' := { block := fr.block, off := 48 }) (t' := .ptr .u64)
      (r := { block := fr.block, off := 56 }) (t := .ptr (.ptr .i8))
      hs2 rfl rfl (Or.inr (Or.inl (by simp [Chunk.size])))]
    exact hloadN1
  have hloadN3 : loadScalar objN3 { block := fr.block, off := 48 } (.ptr .u64) =
      .ok (.ptr mapBlk (mapOff + fieldOff)) := by
    rw [s0_storeScalar_load_other (c' := .ptr) (c := .u64)
      (r' := { block := fr.block, off := 48 }) (t' := .ptr .u64)
      (r := { block := fr.block, off := 64 }) (t := .u64)
      hs3 rfl rfl (Or.inr (Or.inl (by simp [Chunk.size])))]
    exact hloadN2
  have hloadN4 : loadScalar objN4 { block := fr.block, off := 48 } (.ptr .u64) =
      .ok (.ptr mapBlk (mapOff + fieldOff)) := by
    rw [s0_storeScalar_load_other (c' := .ptr) (c := .u64)
      (r' := { block := fr.block, off := 48 }) (t' := .ptr .u64)
      (r := { block := fr.block, off := 72 }) (t := .u64)
      hs4 rfl rfl (Or.inr (Or.inl (by simp [Chunk.size])))]
    exact hloadN3
  have hloadEndp1 : loadScalar objN2 { block := fr.block, off := 56 }
      (.ptr (.ptr .i8)) = .ok (.ptr 0 0) :=
    storeScalar_load_canonical hs2 (totality_canonical_ptr (.ptr .i8) 0 0)
  have hloadEndp2 : loadScalar objN3 { block := fr.block, off := 56 }
      (.ptr (.ptr .i8)) = .ok (.ptr 0 0) := by
    rw [s0_storeScalar_load_other (c' := .ptr) (c := .u64)
      (r' := { block := fr.block, off := 56 }) (t' := .ptr (.ptr .i8))
      (r := { block := fr.block, off := 64 }) (t := .u64)
      hs3 rfl rfl (Or.inr (Or.inl (by simp [Chunk.size])))]
    exact hloadEndp1
  have hloadEndp3 : loadScalar objN4 { block := fr.block, off := 56 }
      (.ptr (.ptr .i8)) = .ok (.ptr 0 0) := by
    rw [s0_storeScalar_load_other (c' := .ptr) (c := .u64)
      (r' := { block := fr.block, off := 56 }) (t' := .ptr (.ptr .i8))
      (r := { block := fr.block, off := 72 }) (t := .u64)
      hs4 rfl rfl (Or.inr (Or.inl (by simp [Chunk.size])))]
    exact hloadEndp2
  have hloadMin1 : loadScalar objN3 { block := fr.block, off := 64 } .u64 =
      .ok (.int minVal) :=
    storeScalar_load_canonical hs3 hminCanon
  have hloadMin2 : loadScalar objN4 { block := fr.block, off := 64 } .u64 =
      .ok (.int minVal) := by
    rw [s0_storeScalar_load_other (c' := .u64) (c := .u64)
      (r' := { block := fr.block, off := 64 }) (t' := .u64)
      (r := { block := fr.block, off := 72 }) (t := .u64)
      hs4 rfl rfl (Or.inr (Or.inl (by simp [Chunk.size])))]
    exact hloadMin1
  have hloadMax1 : loadScalar objN4 { block := fr.block, off := 72 } .u64 =
      .ok (.int maxVal) :=
    storeScalar_load_canonical hs4 hmaxCanon
  have hloadArgv1 : loadScalar objN1 { block := fr.block, off := 16 }
      (.ptr (.ptr .i8)) = .ok (.ptr argvBlk 0) := by
    rw [s0_storeScalar_load_other (c' := .ptr) (c := .ptr)
      (r' := { block := fr.block, off := 16 }) (t' := .ptr (.ptr .i8))
      (r := { block := fr.block, off := 48 }) (t := .ptr .u64)
      hs1 rfl rfl (Or.inr (Or.inl (by simp [Chunk.size])))]
    exact hloadArgv
  have hloadArgv2 : loadScalar objN2 { block := fr.block, off := 16 }
      (.ptr (.ptr .i8)) = .ok (.ptr argvBlk 0) := by
    rw [s0_storeScalar_load_other (c' := .ptr) (c := .ptr)
      (r' := { block := fr.block, off := 16 }) (t' := .ptr (.ptr .i8))
      (r := { block := fr.block, off := 56 }) (t := .ptr (.ptr .i8))
      hs2 rfl rfl (Or.inr (Or.inl (by simp [Chunk.size])))]
    exact hloadArgv1
  have hloadArgv3 : loadScalar objN3 { block := fr.block, off := 16 }
      (.ptr (.ptr .i8)) = .ok (.ptr argvBlk 0) := by
    rw [s0_storeScalar_load_other (c' := .ptr) (c := .u64)
      (r' := { block := fr.block, off := 16 }) (t' := .ptr (.ptr .i8))
      (r := { block := fr.block, off := 64 }) (t := .u64)
      hs3 rfl rfl (Or.inr (Or.inl (by simp [Chunk.size])))]
    exact hloadArgv2
  have hloadArgv4 : loadScalar objN4 { block := fr.block, off := 16 }
      (.ptr (.ptr .i8)) = .ok (.ptr argvBlk 0) := by
    rw [s0_storeScalar_load_other (c' := .ptr) (c := .u64)
      (r' := { block := fr.block, off := 16 }) (t' := .ptr (.ptr .i8))
      (r := { block := fr.block, off := 72 }) (t := .u64)
      hs4 rfl rfl (Or.inr (Or.inl (by simp [Chunk.size])))]
    exact hloadArgv3
  have hloadI1 : loadScalar objN1 { block := fr.block, off := 40 } .i32 =
      .ok (.int (i : Int)) := by
    rw [s0_storeScalar_load_other (c' := .i32) (c := .ptr)
      (r' := { block := fr.block, off := 40 }) (t' := .i32)
      (r := { block := fr.block, off := 48 }) (t := .ptr .u64)
      hs1 rfl rfl (Or.inr (Or.inl (by simp [Chunk.size])))]
    exact hloadI
  have hloadI2 : loadScalar objN2 { block := fr.block, off := 40 } .i32 =
      .ok (.int (i : Int)) := by
    rw [s0_storeScalar_load_other (c' := .i32) (c := .ptr)
      (r' := { block := fr.block, off := 40 }) (t' := .i32)
      (r := { block := fr.block, off := 56 }) (t := .ptr (.ptr .i8))
      hs2 rfl rfl (Or.inr (Or.inl (by simp [Chunk.size])))]
    exact hloadI1
  have hloadI3 : loadScalar objN3 { block := fr.block, off := 40 } .i32 =
      .ok (.int (i : Int)) := by
    rw [s0_storeScalar_load_other (c' := .i32) (c := .u64)
      (r' := { block := fr.block, off := 40 }) (t' := .i32)
      (r := { block := fr.block, off := 64 }) (t := .u64)
      hs3 rfl rfl (Or.inr (Or.inl (by simp [Chunk.size])))]
    exact hloadI2
  have hloadI4 : loadScalar objN4 { block := fr.block, off := 40 } .i32 =
      .ok (.int (i : Int)) := by
    rw [s0_storeScalar_load_other (c' := .i32) (c := .u64)
      (r' := { block := fr.block, off := 40 }) (t' := .i32)
      (r := { block := fr.block, off := 72 }) (t := .u64)
      hs4 rfl rfl (Or.inr (Or.inl (by simp [Chunk.size])))]
    exact hloadI3
  -- blocks other than the frame block throughout the declaration stores
  have hoth4 : ∀ b, b ≠ fr.block → objN4.mem.blocks b = objN3.mem.blocks b :=
    fun b hb => gmr_storeScalar_other_blocks hs4 hb
  have hn4 : objN4.mem.next = objN3.mem.next := by
    have h := hnext4
    rw [gmr_setTop_obj st4 f5] at h
    simpa [st4, WState.setObj] using h
  have hnextFinal : objN4.mem.next = st1.obj.mem.next := by
    rw [hn4, hn3, hn2, hn1]
  have hotherFinal : ∀ b, b ≠ fr.block →
      objN4.mem.blocks b = st1.obj.mem.blocks b := by
    intro b hb
    rw [hoth4 b hb, hoth3 b hb, hoth2 b hb, hoth1 b hb]
  -- invariant at the PC6 state
  obtain ⟨blkF, hblkF, hcanF, hcurF, hretF, hlocF, hscF⟩ :=
    hrt.2.2.2.2.2.1 fr (by rw [hframes]; exact List.mem_cons_self)
  have hblkFeq : blkF = blk0 := Option.some.inj (hblkF.symm.trans hblk0)
  have hlocF84 : ∀ p ∈ fr.locals, p.2.off + p.2.ty.sizeOf ≤ 84 := by
    intro p hp
    have h := hlocF p hp
    rw [hblkFeq, hsize0] at h
    exact h
  have hscF84 : ∀ sc ∈ fr.scopes, ∀ p ∈ sc.1,
      p.2.off + p.2.ty.sizeOf ≤ 84 := by
    intro sc hsc p hp
    have h := hscF sc hsc p hp
    rw [hblkFeq, hsize0] at h
    exact h
  have hretF84 : fr.retSlot + 8 ≤ 84 := by
    have h := hretF
    rw [hblkFeq, hsize0] at h
    exact h
  have hf6frame : ∃ blk : Alloc, objN4.mem.blocks f6.block = some blk ∧
      blk.canWrite 0 blk.size = true ∧ f6.cursor ≤ blk.size ∧
      f6.retSlot + 8 ≤ blk.size ∧
      (∀ p ∈ f6.locals, p.2.off + p.2.ty.sizeOf ≤ blk.size) ∧
      (∀ sc ∈ f6.scopes, ∀ p ∈ sc.1, p.2.off + p.2.ty.sizeOf ≤ blk.size) := by
    refine ⟨blkN4, by simpa [hf6block] using hblkCur4, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Alloc.canWrite, hwrN4]
    · simp [f6, f5, f4, f3, f2, f1, hsizeN4]
    · rw [hsizeN4]; exact hretF84
    · intro p hp
      rw [hsizeN4]
      simp only [f6, f5, f4, f3, f2, List.mem_cons] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | hpOld
      · decide
      · decide
      · decide
      · decide
      · decide
      · exact hlocF84 p hpOld
    · intro sc hsc p hp
      rw [hsizeN4]
      simp only [f6, f5, f4, f3, f2, f1, List.mem_cons] at hsc
      rcases hsc with rfl | hscOld
      · exact hlocF84 p hp
      · exact hscF84 sc hscOld p hp
  have hrt6 : PinnedRuntimeInvariant ctx st6 := by
    have h := gmr_frameUpdate_runtimeInvariant
      (ctx := ctx) (st := st1) (f := f1) (f' := f6) (rest := rest) (obj' := objN4)
      hrt1 hfr1 (by simpa [f1] using hfrNeErrno)
      (by intro g hg; simpa [st1, f1, updateTop] using hfrNeGlob g hg)
      (by intro p hp; simpa [st1, f1, updateTop] using hfrNeStr p hp)
      (by simpa [st1] using hnextFinal)
      (by intro b hb; simpa [st1, f1] using hotherFinal b hb)
      ⟨blk0, blkN4, hblk0, by simpa [hf6block] using hblkCur4,
        by rw [hsizeN4, hsize0], by rw [hwrN4, hwr0]⟩
      hf6frame
    simpa [st6, st5, st4, st3, st2, st1, WState.setObj, WState.setTop, updateTop] using h
  -- facts for the PC6 assignment
  have hlocN6 : f6.local? "n_" = some { off := 48, ty := .ptr .u64 } := by
    simp [f6, f5, f4, f3, f2, Frame.local?]
  have hlocEndp6 : f6.local? "endp_" = some { off := 56, ty := .ptr (.ptr .i8) } := by
    simp [f6, f5, f4, f3, f2, Frame.local?]
  have hlocMin6 : f6.local? "min_" = some { off := 64, ty := .u64 } := by
    simp [f6, f5, f4, f3, f2, Frame.local?]
  have hlocMax6 : f6.local? "max_" = some { off := 72, ty := .u64 } := by
    simp [f6, f5, f4, f3, f2, Frame.local?]
  have hlocStatus6 : f6.local? "status" = some { off := 80, ty := .i32 } := by
    simp [f6, Frame.local?]
  have hlocArgv6 : f6.local? "argv" = some { off := 16, ty := .ptr (.ptr .i8) } := by
    simpa [f6, f5, f4, f3, f2, f1, Frame.local?] using hlocArgv
  have hlocI6 : f6.local? "i" = some { off := 40, ty := .i32 } := by
    simpa [f6, f5, f4, f3, f2, f1, Frame.local?] using hlocI
  have hargvBlocks4 : objN4.mem.blocks argvBlk = st.obj.mem.blocks argvBlk := by
    rw [hoth4 argvBlk hargvNeF, hoth3 argvBlk hargvNeF,
      hoth2 argvBlk hargvNeF, hoth1 argvBlk hargvNeF]
  have hargvBlk6 : objN4.mem.blocks argvBlk = some argvAlloc := by
    rw [hargvBlocks4]; exact hargvBlk
  have hargvLoad6 : loadScalar objN4 { block := argvBlk, off := 8 * (i + k) }
      (.ptr .i8) = .ok (.ptr strBlk strOff) := by
    rw [totality_loadScalar_congr_blocks (obj := objN4) (obj' := st.obj)
      (r := { block := argvBlk, off := 8 * (i + k) }) (t := .ptr .i8) hargvBlocks4]
    exact hargvLoad
  have hstrBlocks4 : objN4.mem.blocks strBlk = st.obj.mem.blocks strBlk := by
    rw [hoth4 strBlk hstrNeF, hoth3 strBlk hstrNeF,
      hoth2 strBlk hstrNeF, hoth1 strBlk hstrNeF]
  have hCString6 : CStringAt objN4.mem strBlk strOff sbytes := by
    rw [totality_cstringAt_congr_blocks (m := objN4.mem) (m' := st.obj.mem)
      (b := strBlk) hstrBlocks4]
    exact hCString
  have hmapBlocks4 : objN4.mem.blocks mapBlk = st.obj.mem.blocks mapBlk := by
    rw [hoth4 mapBlk hmapNeF, hoth3 mapBlk hmapNeF,
      hoth2 mapBlk hmapNeF, hoth1 mapBlk hmapNeF]
  have hmapBlk6 : objN4.mem.blocks mapBlk = some mapAlloc := by
    rw [hmapBlocks4]; exact hmapBlk
  have hblk6 : st6.obj.mem.blocks f6.block = some blkN4 := by
    have hobj : st6.obj = objN4 := by
      rw [show st6.obj = (st5.setTop f6).obj from rfl, gmr_setTop_obj]
      rfl
    rw [hobj]
    simpa [f6, f5, f4, f3, f2, f1] using hblkCur4
  have hf6NeErrno : f6.block ≠ Sealean.Extern.errnoBlock := by
    simpa [hf6block] using hfrNeErrno
  have hf6NeGlob : ∀ g ∈ st6.globals, g.block ≠ f6.block := by
    intro g hg
    rw [hf6block]
    have hg' : g ∈ st.globals := by simpa [hglob6] using hg
    exact hfrNeGlob g hg'
  have hf6NeStr : ∀ p ∈ st6.strings, p.2 ≠ f6.block := by
    intro p hp
    rw [hf6block]
    have hp' : p ∈ st.strings := by simpa [hstr6] using hp
    exact hfrNeStr p hp'
  have hmapNeF6 : mapBlk ≠ f6.block := by
    rw [hf6block]; exact hmapNeF
  have hmapNeGlob6 : ∀ g ∈ st6.globals, g.block ≠ mapBlk := by
    intro g hg
    have hg' : g ∈ st.globals := by simpa [hglob6] using hg
    exact hmapNeGlob g hg'
  have hmapNeStr6 : ∀ p ∈ st6.strings, p.2 ≠ mapBlk := by
    intro p hp
    have hp' : p ∈ st.strings := by simpa [hstr6] using hp
    exact hmapNeStr p hp'
  have hloadN6 : loadScalar st6.obj { block := fr.block, off := 48 } (.ptr .u64) =
      .ok (.ptr mapBlk (mapOff + fieldOff)) := hloadN4
  have hloadEndp6 : loadScalar st6.obj { block := fr.block, off := 56 }
      (.ptr (.ptr .i8)) = .ok (.ptr 0 0) := hloadEndp3
  have hloadMin6 : loadScalar st6.obj { block := fr.block, off := 64 } .u64 =
      .ok (.int minVal) := hloadMin2
  have hloadMax6 : loadScalar st6.obj { block := fr.block, off := 72 } .u64 =
      .ok (.int maxVal) := hloadMax1
  have hloadArgv6 : loadScalar st6.obj { block := fr.block, off := 16 }
      (.ptr (.ptr .i8)) = .ok (.ptr argvBlk 0) := hloadArgv4
  have hloadI6 : loadScalar st6.obj { block := fr.block, off := 40 } .i32 =
      .ok (.int (i : Int)) := hloadI4
  obtain ⟨stA, zs, vA, hassignEval, hframesA, hrtA, hstatusA, hpostMapA,
    hpreserveA⟩ :=
    gmr_a2i_assign5 ctx o d ranges f i k fieldOff minVal maxVal
      hd hsel hext hprof hfuel
      st6 f6 blkN4 mapBlk mapOff mapAlloc argvBlk argvAlloc strBlk strOff sbytes
      hframe6 hcur6 hrt6 hblk6 hsizeN4 hwrN4 hf6NeErrno hf6NeGlob hf6NeStr
      hlocN6 hlocEndp6 hlocMin6 hlocMax6 hlocStatus6 hlocArgv6 hlocI6
      hloadN6 hloadEndp6 hloadMin6 hloadMax6 hloadArgv6 hloadI6 hi1 hik hk1
      hargvBlk6 hargvBound hargvLoad6 hCString6 hmapBlk6 hmapBound hmapAlign hmapCan
      hmapNeErrno hmapNeF6 hmapNeGlob6 hmapNeStr6
  -- PC7: status != 0
  have hframeA : stA.frames.head? = some f6 := by
    rw [hframesA, hfr6]; rfl
  have hstatusLocal : Sealean.C.Source.Admission.evalExpr ctx
      (machineHooks (machineAt ctx o (d + 1))) (f + 31)
      (.ident "status" .local .i32) stA = .ok (stA, .normal, some (.int zs)) := by
    simpa [Nat.add_assoc] using
      s0_eval_local_i32 ctx (machineHooks (machineAt ctx o (d + 1))) (f + 30)
        "status" stA f6 { off := 80, ty := .i32 } zs hframeA hlocStatus6 hstatusA
  have hzero31 : Sealean.C.Source.Admission.evalExpr ctx
      (machineHooks (machineAt ctx o (d + 1))) (f + 31)
      (.intConst 0 .i32) stA = .ok (stA, .normal, some (.int 0)) := by
    simpa [Nat.add_assoc] using
      gmr_eval_intConst_zero_i32 ctx (machineHooks (machineAt ctx o (d + 1))) (f + 30) stA
  have hzsBounds := gmr_loadScalar_i32_bounds hstatusA
  have hbinNe : applyBin stA.obj .ne .i32 .i32 .i32 (.int zs) (.int 0) =
      .ok (.int (if zs ≠ 0 then 1 else 0)) :=
    s0_applyBin_ne_i32_signed stA.obj zs 0 hzsBounds.1 hzsBounds.2
      (by decide) (by decide)
  have hcondEval : Sealean.C.Source.Admission.evalExpr ctx
      (machineHooks (machineAt ctx o (d + 1))) (f + 32)
      (.binary .ne (.ident "status" .local .i32) (.intConst 0 .i32) .i32) stA =
      .ok (stA, .normal, some (.int (if zs ≠ 0 then 1 else 0))) := by
    simpa [Nat.add_assoc] using
      s0_evalExpr_binary_apply ctx (machineHooks (machineAt ctx o (d + 1))) (f + 31) .ne
        (.ident "status" .local .i32) (.intConst 0 .i32) .i32 stA stA stA
        (.int zs) (.int 0) (.int (if zs ≠ 0 then 1 else 0)) (by decide)
        hstatusLocal hzero31 hbinNe
  have htruthy : truthyM (.int (if zs ≠ 0 then (1 : Int) else 0)) stA =
      .ok (stA, .normal, some (decide (zs ≠ 0))) := by
    rw [gmr_truthy_int]
    have hd : decide ((if zs ≠ 0 then (1 : Int) else 0) ≠ 0) = decide (zs ≠ 0) := by
      by_cases hz : zs = 0 <;> simp [hz]
    rw [hd]
    exact totality_evalM_pure_apply (decide (zs ≠ 0)) stA
  have hrun6 :
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 34) (gmrA2iCodeW pc)
        6 none st6 =
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 33) (gmrA2iCodeW pc)
        7 (some vA) stA := by
    have h := gmr_run_eval ctx o (machineAt ctx o (d + 1)) (f + 33)
      (gmrA2iCodeW pc) 6 none st6 stA
      (.assign .assign
        (.unary .indirection (.ident "n_" .local (.ptr .u64)) .u64)
        (gmrA2iCallExprK k) .u64) vA hx6 hassignEval
    simpa [Nat.add_assoc] using h
  have hrun7 :
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 33) (gmrA2iCodeW pc)
        7 (some vA) stA =
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 32) (gmrA2iCodeW pc)
        8 (some vA) stA := by
    have h := gmr_run_jumpIfFalse ctx o (machineAt ctx o (d + 1)) (f + 32)
      (gmrA2iCodeW pc) 7 (some vA) stA stA
      (.binary .ne (.ident "status" .local .i32) (.intConst 0 .i32) .i32) 8
      (.int (if zs ≠ 0 then 1 else 0)) (decide (zs ≠ 0))
      hx7 hcondEval htruthy
    simpa [Nat.add_assoc] using h
  -- PC8: errno = status
  let hk : Hooks := machineHooks (machineAt ctx o (d + 1))
  have hcallErrno : hk.call (f + 28) (.direct "__errno_location" true) []
      (.ptr .i32) stA =
      externCall o stA "__errno_location" [] (.ptr .i32) stA := by
    simpa [hk, machineHooks, machineAt, Nat.add_assoc] using
      s0_callWith_lib_apply ctx o (machineAt ctx o d) (f + 27)
        "__errno_location" [] (.ptr .i32) stA
  obtain ⟨stE, hExtCall, hmE, hwmE, hblocksE, hnextE, hframesE, hunitE, hglobalsE,
    hstringsE, hwfE, hshapeE⟩ :=
    gmr_externCall_errno_location (ctx := ctx) (o := o) (st := stA)
      (vs := []) hext hrtA rfl
  have hrtE : PinnedRuntimeInvariant ctx stE :=
    gmr_runtimeInvariant_errno_update hrtA hmE hwfE hwmE hblocksE hshapeE
      hnextE hframesE hunitE hglobalsE hstringsE
  have hargsNil28 : Sealean.C.Source.Admission.evalArgs ctx hk (f + 28) [] stA =
      .ok (stA, .normal, some []) := by
    simpa [Nat.add_assoc] using s0_evalArgs_nil_apply ctx hk (f + 27) stA
  have hcallEvalErrno : Sealean.C.Source.Admission.evalExpr ctx hk (f + 29)
      (.call (.ident "__errno_location" .libFunc
        (.func (.ptr .i32) [] false)) [] .direct (.ptr .i32)) stA =
      .ok (stE, .normal, some (.ptr Sealean.Extern.errnoBlock 0)) := by
    simpa [Nat.add_assoc] using
      s0_eval_call_direct_apply ctx hk (f + 28) "__errno_location" .libFunc
        (.func (.ptr .i32) [] false) [] (.ptr .i32) stA stA stE
        [] .normal (.ptr Sealean.Extern.errnoBlock 0) hargsNil28
        (by
          have hbeq : (IdentKind.libFunc == IdentKind.libFunc) = true := by decide
          rw [hbeq, hcallErrno]
          exact hExtCall)
  have hlvErrno : evalLValue ctx hk (f + 30)
      (.unary .indirection
        (.call (.ident "__errno_location" .libFunc
          (.func (.ptr .i32) [] false)) [] .direct (.ptr .i32)) .i32) stA =
      .ok (stE, .normal,
        some ({ ref := { block := Sealean.Extern.errnoBlock, off := 0 }, ty := CTy.i32, bit := none } : Sealean.C.Source.Admission.LValue)) := by
    simpa [Nat.add_assoc] using
      s0_evalLValue_indirection_apply ctx hk (f + 29)
        (.call (.ident "__errno_location" .libFunc
          (.func (.ptr .i32) [] false)) [] .direct (.ptr .i32)) .i32
        stA stE Sealean.Extern.errnoBlock 0 hcallEvalErrno
  have hframeE : stE.frames.head? = some f6 := by
    rw [hframesE, hframesA, hfr6]; rfl
  have hstatusE : loadScalar stE.obj { block := f6.block, off := 80 } .i32 =
      .ok (.int zs) := by
    rw [totality_loadScalar_congr_blocks (obj := stE.obj) (obj' := stA.obj)
      (r := { block := f6.block, off := 80 }) (t := .i32)
      (hblocksE f6.block hf6NeErrno)]
    exact hstatusA
  have hstatusEeval : Sealean.C.Source.Admission.evalExpr ctx hk (f + 30)
      (.ident "status" .local .i32) stE =
      .ok (stE, .normal, some (.int zs)) := by
    simpa [Nat.add_assoc] using
      s0_eval_local_i32 ctx hk (f + 29) "status" stE f6
        { off := 80, ty := .i32 } zs hframeE hlocStatus6 hstatusE
  have hconvErr1 : CTy.convert .i32 (.int zs) =
      .ok (.int (Val.normalize 32 zs)) := rfl
  obtain ⟨objErr, hstoreErr, hmF, hnextErr, hotherErr, hshapeErr⟩ :=
    gmr_errno_store_i32 hmE (Val.normalize 32 zs)
  have hwriteErr : writeLValue
      ({ ref := { block := Sealean.Extern.errnoBlock, off := 0 }, ty := CTy.i32, bit := none } : Sealean.C.Source.Admission.LValue)
      (.int (Val.normalize 32 zs)) stE =
      .ok (stE.setObj objErr, .normal, some ()) :=
    s0_writeLValue_scalar stE { block := Sealean.Extern.errnoBlock, off := 0 }
      .i32 .i32 (.int (Val.normalize 32 zs)) objErr rfl rfl hstoreErr
  have hconvErr2 : CTy.convert .i32 (.int (Val.normalize 32 zs)) =
      .ok (.int (Val.normalize 32 zs)) := by
    have hc : CTy.convert .i32 (.int (Val.normalize 32 zs)) =
        .ok (.int (Val.normalize 32 (Val.normalize 32 zs))) := rfl
    rw [hc, gmr_normalize32_idem zs]
  have herrAssign : Sealean.C.Source.Admission.evalExpr ctx hk (f + 31)
      (.assign .assign
        (.unary .indirection
          (.call (.ident "__errno_location" .libFunc
            (.func (.ptr .i32) [] false)) [] .direct (.ptr .i32)) .i32)
        (.ident "status" .local .i32) .i32) stA =
      .ok (stE.setObj objErr, .normal, some (.int (Val.normalize 32 zs))) := by
    simpa [Nat.add_assoc] using
      s0_eval_assign_apply ctx hk (f + 30)
        (.unary .indirection
          (.call (.ident "__errno_location" .libFunc
            (.func (.ptr .i32) [] false)) [] .direct (.ptr .i32)) .i32)
        (.ident "status" .local .i32) .i32 stA stE stE (stE.setObj objErr)
        ({ ref := { block := Sealean.Extern.errnoBlock, off := 0 }, ty := CTy.i32, bit := none } : Sealean.C.Source.Admission.LValue)
        (.int zs) (.int (Val.normalize 32 zs)) (.int (Val.normalize 32 zs))
        hlvErrno hstatusEeval hconvErr1 hwriteErr hconvErr2
  let stF : WState := stE.setObj objErr
  have hrtF : PinnedRuntimeInvariant ctx stF := by
    have hwfF : stF.world.wellFormedB = true := by
      show ({ stE.world with mem := objErr.mem } : Sealean.Extern.World).wellFormedB = true
      exact totality_wellFormedB_update_mem hrtE.2.2.1 hmF.2.1
        (hmF.2.2.2.2.2.1 objErr.mem.next (Nat.le_refl _))
    exact gmr_runtimeInvariant_errno_update hrtE hmF hwfF rfl hotherErr hshapeErr
      hnextErr rfl rfl rfl rfl
  have hrun8 :
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 32) (gmrA2iCodeW pc)
        8 (some vA) stA =
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 31) (gmrA2iCodeW pc)
        9 (some (.int (Val.normalize 32 zs))) stF := by
    have h := gmr_run_eval ctx o (machineAt ctx o (d + 1)) (f + 31)
      (gmrA2iCodeW pc) 8 (some vA) stA stF
      (.assign .assign
        (.unary .indirection
          (.call (.ident "__errno_location" .libFunc
            (.func (.ptr .i32) [] false)) [] .direct (.ptr .i32)) .i32)
        (.ident "status" .local .i32) .i32)
      (.int (Val.normalize 32 zs)) hx8 herrAssign
    simpa [stF, Nat.add_assoc] using h
  have hstepNop :
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 31) (gmrA2iCodeW pc)
        9 (some (.int (Val.normalize 32 zs))) stF =
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 30) (gmrA2iCodeW pc)
        10 (some (.int (Val.normalize 32 zs))) stF := by
    have h := gmr_run_nop ctx o (machineAt ctx o (d + 1)) (f + 30)
      (gmrA2iCodeW pc) 9 (some (.int (Val.normalize 32 zs))) stF hx9
    simpa [Nat.add_assoc] using h
  have hframesF : stF.frames = stA.frames := by
    simp [stF, WState.setObj, hframesE]
  have hframeF : stF.frames.head? = some f6 := by
    rw [hframesF, hframesA, hfr6]; rfl
  have hstatusF : loadScalar stF.obj { block := f6.block, off := 80 } .i32 =
      .ok (.int zs) := by
    change loadScalar objErr { block := f6.block, off := 80 } .i32 = .ok (.int zs)
    rw [totality_loadScalar_congr_blocks (obj := objErr) (obj' := stE.obj)
      (r := { block := f6.block, off := 80 }) (t := .i32)
      (hotherErr f6.block hf6NeErrno)]
    exact hstatusE
  have hretEval : Sealean.C.Source.Admission.evalExpr ctx hk (f + 29)
      (.unary .minus
        (.unary .not (.unary .not (.ident "status" .local .i32) .i32) .i32) .i32) stF =
      .ok (stF, .normal,
        some (.int (if zs = 0 then 0 else Val.normalize 32 (-1)))) := by
    simpa [Nat.add_assoc] using
      gmr_eval_a2i_return ctx hk (f + 25) stF f6 80 zs hframeF hlocStatus6 hstatusF
  let resVal : Val := .int (if zs = 0 then 0 else Val.normalize 32 (-1))
  have hrun10 :
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 30) (gmrA2iCodeW pc)
        10 (some (.int (Val.normalize 32 zs))) stF =
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 29) (gmrA2iCodeW pc)
        11 (some resVal) stF := by
    have h := gmr_run_eval ctx o (machineAt ctx o (d + 1)) (f + 29)
      (gmrA2iCodeW pc) 10 (some (.int (Val.normalize 32 zs))) stF stF
      (.unary .minus
        (.unary .not (.unary .not (.ident "status" .local .i32) .i32) .i32) .i32)
      resVal hx10 hretEval
    simpa [resVal, Nat.add_assoc] using h
  let restoreFrame : Frame → Frame := fun f =>
    match f.scopes with
    | [] => f
    | (ls, cur) :: rest => { f with scopes := rest, locals := ls, cursor := cur }
  let stExit : WState := updateTop stF restoreFrame
  have hrestoref : restoreFrame f6 = fr := by
    simp [restoreFrame, f6, f5, f4, f3, f2, f1]
  have hrun11 :
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 29) (gmrA2iCodeW pc)
        11 (some resVal) stF =
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 28) (gmrA2iCodeW pc)
        12 (some resVal) stExit := by
    have h := gmr_run_exitScope ctx o (machineAt ctx o (d + 1)) (f + 28)
      (gmrA2iCodeW pc) 11 (some resVal) stF hx11
    simpa [stExit, restoreFrame, Nat.add_assoc] using h
  have hrunFinal :
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 40) (gmrA2iCodeW pc)
        0 none st =
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 28) (gmrA2iCodeW pc)
        12 (some resVal) stExit := by
    rw [hstep0, hrun1, hrun2, hrun3, hrun4, hrun5, hrun6, hrun7,
      hrun8, hstepNop, hrun10, hrun11]
  have hrunDone :
      runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 28) (gmrA2iCodeW pc)
        12 (some resVal) stExit =
      .ok (stExit, .normal, some (some resVal)) := by
    have h := s0_run_none ctx o (machineAt ctx o (d + 1)) (f + 27)
      (gmrA2iCodeW pc) 12 (some resVal) hx12
    have h' : runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 28)
        (gmrA2iCodeW pc) 12 (some resVal) stExit =
        (EvalM.pure (some resVal)) stExit := by
      simpa [Nat.add_assoc] using congrFun h stExit
    simpa [EvalM.pure] using h'
  have hrunFull : runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 40)
      (gmrA2iCodeW pc) 0 none st =
      .ok (stExit, .normal, some (some resVal)) := by
    rw [hrunFinal, hrunDone]
  have hrunBlock : (machineAt ctx o (d + 2)).run (f + 40)
      (.enterScope :: (gmrA2iCode pc ++ [.exitScope])) 0 none st =
      .ok (stExit, .normal, some (some resVal)) := by
    change runInstrsWith ctx o (machineAt ctx o (d + 1)) (f + 40)
      (.enterScope :: (gmrA2iCode pc ++ [.exitScope])) 0 none st =
      .ok (stExit, .normal, some (some resVal))
    simpa [gmrA2iCodeW] using hrunFull
  have hblockWith : blockWith ctx o (machineAt ctx o (d + 2)) (f + 41)
      (gmrA2iBody pc) st = .ok (stExit, .normal, some (some resVal)) :=
    gmr_blockWith_some ctx o (machineAt ctx o (d + 2)) (f + 40)
      (gmrA2iBody pc) (gmrA2iCode pc) st stExit (some resVal)
      hcompile hrunBlock
  have hblockOuter : (machineHooks (machineAt ctx o (d + 3))).block (f + 41)
      (gmrA2iBody pc) st = .ok (stExit, .normal, some (some resVal)) := by
    change blockWith ctx o (machineAt ctx o (d + 2)) (f + 41) (gmrA2iBody pc) st =
      .ok (stExit, .normal, some (some resVal))
    exact hblockWith
  let x : Int := if zs = 0 then 0 else Val.normalize 32 (-1)
  have hresVal : resVal = .int x := rfl
  have hconvLast : convertM .i32 resVal stExit =
      .ok (stExit, .normal, some (.int x)) := by
    have hconv : CTy.convert .i32 (.int x) = .ok (.int x) := by
      by_cases hz : zs = 0
      · have hx : x = 0 := by simp [x, hz]
        rw [hx]
        have h0 : Val.normalize 32 (0 : Int) = 0 := by decide
        change Except.ok (Val.int (Val.normalize 32 0)) = Except.ok (Val.int 0)
        rw [h0]
      · have hx : x = Val.normalize 32 (-1) := by simp [x, hz]
        rw [hx]
        change Except.ok (Val.int (Val.normalize 32 (Val.normalize 32 (-1)))) =
          Except.ok (Val.int (Val.normalize 32 (-1)))
        rw [gmr_normalize32_idem]
    rw [hresVal]
    unfold convertM
    rw [hconv]
    rfl
  have hxbounds : 0 ≤ x ∧ x < (2 : Int) ^ 32 := by
    by_cases hz : zs = 0
    · have hx : x = 0 := by simp [x, hz]
      rw [hx]
      constructor <;> decide
    · have hx : x = Val.normalize 32 (-1) := by simp [x, hz]
      rw [hx]
      unfold Val.normalize
      have hp : (2 : Int) ^ 32 = 4294967296 := by decide
      rw [hp]
      constructor
      · exact Int.emod_nonneg (-1) (by decide)
      · exact Int.emod_lt_of_pos (-1) (by decide)
  have hcondFinal :=
    s0_eval_a2i_jfCond ctx (machineHooks (machineAt ctx o (d + 3))) pc (f + 40)
      st stExit stExit resVal x hjfCond hjfVal hjfTy hblockOuter hconvLast
      hxbounds.1 hxbounds.2
  have hcondOut :
      Sealean.C.Source.Admission.evalExpr ctx
        (machineHooks (machineAt ctx o (d + 3))) (f + 43) (gmrJfCond pc) st =
        .ok (stExit, .normal, some (.int (if zs = 0 then 0 else 1))) := by
    by_cases hz : zs = 0
    · have hx0 : x = 0 := by simp [x, hz]
      have hne : (0 : Int) ≠ Val.normalize 32 (-1) := by decide
      simpa [hx0, hz, hne] using hcondFinal
    · have hx1 : x = Val.normalize 32 (-1) := by simp [x, hz]
      have hz0 : (if zs = 0 then (0 : Int) else 1) = 1 := by simp [hz]
      simpa [hx1, hz, hz0] using hcondFinal
  have hframesExit : stExit.frames = st.frames := by
    have hfrF : stF.frames = f6 :: rest := by
      rw [hframesF, hframesA, hfr6]
    have h := gmr_updateTop_cons stF restoreFrame f6 rest hfrF
    rw [show stExit.frames = restoreFrame f6 :: rest from h, hrestoref]
  have hstatusExit : loadScalar stExit.obj { block := fr.block, off := 80 } .i32 =
      .ok (.int zs) := by
    rw [show stExit.obj = stF.obj from gmr_updateTop_obj stF restoreFrame]
    have hfb : f6.block = fr.block := hf6block
    simpa [hfb] using hstatusF
  have hrtExit : PinnedRuntimeInvariant ctx stExit := by
    have hfrF : stF.frames = f6 :: rest := by
      rw [hframesF, hframesA, hfr6]
    have hfrOk : ∃ blk : Alloc, stF.obj.mem.blocks fr.block = some blk ∧
        blk.canWrite 0 blk.size = true ∧ fr.cursor ≤ blk.size ∧
        fr.retSlot + 8 ≤ blk.size ∧
        (∀ p ∈ fr.locals, p.2.off + p.2.ty.sizeOf ≤ blk.size) ∧
        (∀ sc ∈ fr.scopes, ∀ p ∈ sc.1, p.2.off + p.2.ty.sizeOf ≤ blk.size) := by
      rcases hrtF with ⟨_, _, _, _, _, hframeInvF, _, _⟩
      obtain ⟨blkTop, hblkTop, hcanTop, hcurTop, hretTop, hlocTop, hscTop⟩ :=
        hframeInvF f6 (by rw [hfrF]; exact List.mem_cons_self)
      refine ⟨blkTop, ?_, hcanTop, ?_, ?_, ?_, ?_⟩
      · simpa [hf6block] using hblkTop
      · show fr.cursor ≤ blkTop.size
        have hc : f6.cursor = 84 := rfl
        have hcur84 : (84 : Nat) ≤ blkTop.size := by
          rw [hc] at hcurTop
          exact hcurTop
        rw [hcursor]
        exact Nat.le_trans (by decide : 44 ≤ 84) hcur84
      · show fr.retSlot + 8 ≤ blkTop.size
        simpa [f6, f5, f4, f3, f2, f1] using hretTop
      · intro p hp
        show p.2.off + p.2.ty.sizeOf ≤ blkTop.size
        have hp6 : p ∈ f6.locals := by
          simp only [f6, f5, f4, f3, f2, f1, List.mem_cons]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))
        exact hlocTop p hp6
      · intro sc hsc p hp
        show p.2.off + p.2.ty.sizeOf ≤ blkTop.size
        have hsc6 : sc ∈ f6.scopes := by
          simp only [f6, f5, f4, f3, f2, f1, List.mem_cons]
          exact Or.inr hsc
        exact hscTop sc hsc6 p hp
    have hraw := gmr_restoreTop_runtimeInvariant hrtF hfrF hfrOk
    have heq : stExit = { stF with frames := fr :: rest } := by
      simp [stExit, updateTop, hfrF, hrestoref]
    rw [heq]
    exact hraw
  have hobjExit : stExit.obj = objErr := by
    rw [show stExit.obj = stF.obj from gmr_updateTop_obj stF restoreFrame]
    rfl
  rcases hpostMapA with ⟨⟨blkM, hblkM, hszM, hwrM⟩, zW, hloadA, hb0, hb1⟩
  have hblkE : stE.obj.mem.blocks mapBlk = some blkM := by
    rw [hblocksE mapBlk hmapNeErrno]; exact hblkM
  have hblkErr : objErr.mem.blocks mapBlk = some blkM := by
    rw [hotherErr mapBlk hmapNeErrno]; exact hblkE
  have hloadExit :
      loadScalar stExit.obj { block := mapBlk, off := mapOff + fieldOff } .u64 =
        .ok (.int (Val.normalize 64 zW)) := by
    rw [hobjExit,
      totality_loadScalar_congr_blocks (obj := objErr) (obj' := stE.obj)
        (r := { block := mapBlk, off := mapOff + fieldOff }) (t := .u64)
        (hotherErr mapBlk hmapNeErrno),
      totality_loadScalar_congr_blocks (obj := stE.obj) (obj' := stA.obj)
        (r := { block := mapBlk, off := mapOff + fieldOff }) (t := .u64)
        (hblocksE mapBlk hmapNeErrno)]
    exact hloadA
  have hpostMapExit : A2iPostMap mapAlloc stExit.obj mapBlk mapOff fieldOff :=
    ⟨⟨blkM, by rw [hobjExit]; exact hblkErr, hszM, hwrM⟩, zW, hloadExit, hb0, hb1⟩
  have hobj6 : st6.obj = objN4 := rfl
  have hframeLow : ∀ (r : Ref) (t : OTy) (c : Chunk), chunkOf? t = some c →
      r.block = fr.block → r.off + c.size ≤ 48 →
      loadScalar objN4 r t = loadScalar st.obj r t := by
    intro r t c hc hrb hlt
    exact gmr_load_other4 (o0 := st.obj) (o1 := objN1) (o2 := objN2)
      (o3 := objN3) (o4 := objN4) (b := fr.block)
      (s1 := 48) (s2 := 56) (s3 := 64) (s4 := 72)
      (t1 := .ptr .u64) (t2 := .ptr (.ptr .i8)) (t3 := .u64) (t4 := .u64)
      (v1 := .ptr mapBlk (mapOff + fieldOff)) (v2 := .ptr 0 0)
      (v3 := .int minVal) (v4 := .int maxVal)
      (c1 := .ptr) (c2 := .ptr) (c3 := .u64) (c4 := .u64)
      rfl rfl rfl rfl hs1 hs2 hs3 hs4 hc
      (Or.inr (Or.inl hlt))
      (Or.inr (Or.inl (Nat.le_trans hlt (by decide : (48 : Nat) ≤ 56))))
      (Or.inr (Or.inl (Nat.le_trans hlt (by decide : (48 : Nat) ≤ 64))))
      (Or.inr (Or.inl (Nat.le_trans hlt (by decide : (48 : Nat) ≤ 72))))
  have hP0 : A2iPreserve st st6 f6.block mapBlk mapOff fieldOff :=
    { unit := rfl
      globals := rfl
      strings := rfl
      frameShape := ⟨blkN4, hblk6, hsizeN4, hwrN4⟩
      nextLe := by
        show st.obj.mem.next ≤ objN4.mem.next
        rw [hnextFinal]
        change st.obj.mem.next ≤ st1.obj.mem.next
        exact Nat.le_refl _
      load8 := by
        have h := hframeLow { block := fr.block, off := 8 } .i32 .i32 rfl rfl
          (by simp [Chunk.size])
        simpa [hobj6, hf6block] using h
      load16 := by
        have h := hframeLow { block := fr.block, off := 16 } (.ptr (.ptr .i8))
          .ptr rfl rfl (by simp [Chunk.size])
        simpa [hobj6, hf6block] using h
      load24 := by
        have h := hframeLow { block := fr.block, off := 24 }
          (.ptr (.record "map_range" 24 8)) .ptr rfl rfl (by simp [Chunk.size])
        simpa [hobj6, hf6block] using h
      load32 := by
        have h := hframeLow { block := fr.block, off := 32 }
          (.ptr (.record "map_range" 24 8)) .ptr rfl rfl (by simp [Chunk.size])
        simpa [hobj6, hf6block] using h
      load40 := by
        have h := hframeLow { block := fr.block, off := 40 } .i32 .i32 rfl rfl
          (by simp [Chunk.size])
        simpa [hobj6, hf6block] using h
      otherBlocks := by
        intro b hb hbf hbm hbe
        have hbf' : b ≠ fr.block := by simpa [hf6block] using hbf
        have h := hotherFinal b hbf'
        have h' : objN4.mem.blocks b = st.obj.mem.blocks b := by
          simpa [st1] using h
        simpa [hobj6] using h'
      mapDisjoint := by
        intro r t c hc hrb hdisj
        have h := totality_loadScalar_congr_blocks (obj := objN4) (obj' := st.obj)
          (r := r) (t := t)
          (by rw [hrb, hotherFinal mapBlk (by simpa [hf6block] using hmapNeF)])
        simpa [hobj6] using h }
  have hPE : A2iPreserve stA stE f6.block mapBlk mapOff fieldOff :=
    { unit := hunitE
      globals := hglobalsE
      strings := hstringsE
      frameShape := by
        rcases hpreserveA.frameShape with ⟨blkF, hblkF, hszF, hwrF⟩
        refine ⟨blkF, ?_, hszF, hwrF⟩
        rw [hblocksE f6.block hf6NeErrno]
        exact hblkF
      nextLe := Nat.le_of_eq hnextE.symm
      load8 := by
        rw [totality_loadScalar_congr_blocks (obj := stE.obj) (obj' := stA.obj)
          (r := { block := f6.block, off := 8 }) (t := .i32)
          (hblocksE f6.block hf6NeErrno)]
      load16 := by
        rw [totality_loadScalar_congr_blocks (obj := stE.obj) (obj' := stA.obj)
          (r := { block := f6.block, off := 16 }) (t := (.ptr (.ptr .i8)))
          (hblocksE f6.block hf6NeErrno)]
      load24 := by
        rw [totality_loadScalar_congr_blocks (obj := stE.obj) (obj' := stA.obj)
          (r := { block := f6.block, off := 24 })
          (t := (.ptr (.record "map_range" 24 8)))
          (hblocksE f6.block hf6NeErrno)]
      load32 := by
        rw [totality_loadScalar_congr_blocks (obj := stE.obj) (obj' := stA.obj)
          (r := { block := f6.block, off := 32 })
          (t := (.ptr (.record "map_range" 24 8)))
          (hblocksE f6.block hf6NeErrno)]
      load40 := by
        rw [totality_loadScalar_congr_blocks (obj := stE.obj) (obj' := stA.obj)
          (r := { block := f6.block, off := 40 }) (t := .i32)
          (hblocksE f6.block hf6NeErrno)]
      otherBlocks := by
        intro b hb hbf hbm hbe
        exact hblocksE b hbe
      mapDisjoint := by
        intro r t c hc hrb hdisj
        rw [totality_loadScalar_congr_blocks (obj := stE.obj) (obj' := stA.obj)
          (r := r) (t := t)
          (by rw [hrb, hblocksE mapBlk hmapNeErrno])] }
  have hPE2 : A2iPreserve stE stExit f6.block mapBlk mapOff fieldOff :=
    { unit := by
        change (updateTop stF restoreFrame).unit = stE.unit
        unfold updateTop
        cases stF.frames <;> rfl
      globals := by
        change (updateTop stF restoreFrame).globals = stE.globals
        unfold updateTop
        cases stF.frames <;> rfl
      strings := by
        change (updateTop stF restoreFrame).strings = stE.strings
        unfold updateTop
        cases stF.frames <;> rfl
      frameShape := by
        rcases hPE.frameShape with ⟨blkF, hblkF, hszF, hwrF⟩
        refine ⟨blkF, ?_, hszF, hwrF⟩
        rw [hobjExit, hotherErr f6.block hf6NeErrno]
        exact hblkF
      nextLe := by
        change stE.obj.mem.next ≤ stExit.obj.mem.next
        rw [hobjExit]
        change stE.obj.mem.next ≤ objErr.mem.next
        rw [hnextErr]
        exact Nat.le_refl _
      load8 := by
        have hExit : loadScalar stExit.obj { block := f6.block, off := 8 } .i32 =
            loadScalar stE.obj { block := f6.block, off := 8 } .i32 := by
          rw [hobjExit]
          exact totality_loadScalar_congr_blocks (obj := objErr) (obj' := stE.obj)
            (r := { block := f6.block, off := 8 }) (t := .i32)
            (hotherErr f6.block hf6NeErrno)
        exact hExit
      load16 := by
        have hExit : loadScalar stExit.obj { block := f6.block, off := 16 }
            (.ptr (.ptr .i8)) =
            loadScalar stE.obj { block := f6.block, off := 16 }
              (.ptr (.ptr .i8)) := by
          rw [hobjExit]
          exact totality_loadScalar_congr_blocks (obj := objErr) (obj' := stE.obj)
            (r := { block := f6.block, off := 16 }) (t := .ptr (.ptr .i8))
            (hotherErr f6.block hf6NeErrno)
        exact hExit
      load24 := by
        have hExit : loadScalar stExit.obj { block := f6.block, off := 24 }
            (.ptr (.record "map_range" 24 8)) =
            loadScalar stE.obj { block := f6.block, off := 24 }
              (.ptr (.record "map_range" 24 8)) := by
          rw [hobjExit]
          exact totality_loadScalar_congr_blocks (obj := objErr) (obj' := stE.obj)
            (r := { block := f6.block, off := 24 })
            (t := .ptr (.record "map_range" 24 8))
            (hotherErr f6.block hf6NeErrno)
        exact hExit
      load32 := by
        have hExit : loadScalar stExit.obj { block := f6.block, off := 32 }
            (.ptr (.record "map_range" 24 8)) =
            loadScalar stE.obj { block := f6.block, off := 32 }
              (.ptr (.record "map_range" 24 8)) := by
          rw [hobjExit]
          exact totality_loadScalar_congr_blocks (obj := objErr) (obj' := stE.obj)
            (r := { block := f6.block, off := 32 })
            (t := .ptr (.record "map_range" 24 8))
            (hotherErr f6.block hf6NeErrno)
        exact hExit
      load40 := by
        have hExit : loadScalar stExit.obj { block := f6.block, off := 40 } .i32 =
            loadScalar stE.obj { block := f6.block, off := 40 } .i32 := by
          rw [hobjExit]
          exact totality_loadScalar_congr_blocks (obj := objErr) (obj' := stE.obj)
            (r := { block := f6.block, off := 40 }) (t := .i32)
            (hotherErr f6.block hf6NeErrno)
        exact hExit
      otherBlocks := by
        intro b hb hbf hbm hbe
        rw [hobjExit]
        exact hotherErr b hbe
      mapDisjoint := by
        intro r t c hc hrb hdisj
        have hExit : loadScalar stExit.obj r t = loadScalar stE.obj r t := by
          rw [hobjExit]
          exact totality_loadScalar_congr_blocks (obj := objErr) (obj' := stE.obj)
            (r := r) (t := t)
            (by rw [hrb]; exact hotherErr mapBlk hmapNeErrno)
        exact hExit }
  have hchain : A2iPreserve st stExit f6.block mapBlk mapOff fieldOff :=
    hP0.trans (hpreserveA.trans (hPE.trans hPE2))
  have hpresExit : A2iPreserve st stExit fr.block mapBlk mapOff fieldOff := by
    simpa [hf6block] using hchain
  exact ⟨stExit, zs, hcondOut, hframesExit, hstatusExit, hrtExit, hpostMapExit,
    hpresExit⟩

private theorem gmr_a2i37_eval_5 :
    a2iEvalAt 37 5 =
      .assign .assign
        (.unary .indirection (.ident "n_" .local (.ptr .u64)) .u64)
        (gmrA2iCallExprK 1) .u64 := by rfl

private theorem gmr_a2i46_eval_5 :
    a2iEvalAt 46 5 =
      .assign .assign
        (.unary .indirection (.ident "n_" .local (.ptr .u64)) .u64)
        (gmrA2iCallExprK 2) .u64 := by rfl

private theorem gmr_a2i37_jf_6 :
    a2iJfCondAt 37 6 =
      .binary .ne (.ident "status" .local .i32) (.intConst 0 .i32) .i32 := by rfl
private theorem gmr_a2i46_jf_6 :
    a2iJfCondAt 46 6 =
      .binary .ne (.ident "status" .local .i32) (.intConst 0 .i32) .i32 := by rfl
private theorem gmr_a2i37_jf_pc_6 : a2iJfPcAt 37 6 = 8 := by rfl
private theorem gmr_a2i46_jf_pc_6 : a2iJfPcAt 46 6 = 8 := by rfl
private theorem gmr_a2i37_eval_7 :
    a2iEvalAt 37 7 =
      .assign .assign
        (.unary .indirection
          (.call (.ident "__errno_location" .libFunc
            (.func (.ptr .i32) [] false)) [] .direct (.ptr .i32)) .i32)
        (.ident "status" .local .i32) .i32 := by rfl
private theorem gmr_a2i46_eval_7 :
    a2iEvalAt 46 7 =
      .assign .assign
        (.unary .indirection
          (.call (.ident "__errno_location" .libFunc
            (.func (.ptr .i32) [] false)) [] .direct (.ptr .i32)) .i32)
        (.ident "status" .local .i32) .i32 := by rfl
private theorem gmr_a2i37_eval_9 :
    a2iEvalAt 37 9 =
      .unary .minus
        (.unary .not (.unary .not (.ident "status" .local .i32) .i32) .i32) .i32 := by rfl
private theorem gmr_a2i46_eval_9 :
    a2iEvalAt 46 9 =
      .unary .minus
        (.unary .not (.unary .not (.ident "status" .local .i32) .i32) .i32) .i32 := by rfl

private theorem gmr_a2i37_x0 :
    (gmrA2iCodeW 37)[0]? = some .enterScope := by rfl
private theorem gmr_a2i37_x1 :
    (gmrA2iCodeW 37)[1]? = some (.decl "n_" (.ptr .u64)
      (some (.expr (gmrA2iAddrField "lower" 8)))) := by rfl
private theorem gmr_a2i37_x2 :
    (gmrA2iCodeW 37)[2]? = some (.decl "endp_" (.ptr (.ptr .i8))
      (some (.expr gmrA2iNullPtrExpr))) := by rfl
private theorem gmr_a2i37_x3 :
    (gmrA2iCodeW 37)[3]? = some (.decl "min_" .u64
      (some (.expr (.intConst 0 .i32)))) := by rfl
private theorem gmr_a2i37_x4 :
    (gmrA2iCodeW 37)[4]? = some (.decl "max_" .u64
      (some (.expr gmrA2iMaxConstExpr))) := by rfl
private theorem gmr_a2i37_x5 :
    (gmrA2iCodeW 37)[5]? = some (.decl "status" .i32 none) := by rfl
private theorem gmr_a2i37_x6 :
    (gmrA2iCodeW 37)[6]? =
      some (.eval (.assign .assign
        (.unary .indirection (.ident "n_" .local (.ptr .u64)) .u64)
        (gmrA2iCallExprK 1) .u64)) := by rfl
private theorem gmr_a2i37_x7 :
    (gmrA2iCodeW 37)[7]? = some (.jumpIfFalse
      (.binary .ne (.ident "status" .local .i32) (.intConst 0 .i32) .i32) 8) := by rfl
private theorem gmr_a2i37_x8 :
    (gmrA2iCodeW 37)[8]? =
      some (.eval (.assign .assign
        (.unary .indirection
          (.call (.ident "__errno_location" .libFunc
            (.func (.ptr .i32) [] false)) [] .direct (.ptr .i32)) .i32)
        (.ident "status" .local .i32) .i32)) := by rfl
private theorem gmr_a2i37_x9 :
    (gmrA2iCodeW 37)[9]? = some .nop := by rfl
private theorem gmr_a2i37_x10 :
    (gmrA2iCodeW 37)[10]? =
      some (.eval (.unary .minus
        (.unary .not (.unary .not (.ident "status" .local .i32) .i32) .i32) .i32)) := by rfl
private theorem gmr_a2i37_x11 :
    (gmrA2iCodeW 37)[11]? = some .exitScope := by rfl
private theorem gmr_a2i37_x12 :
    (gmrA2iCodeW 37)[12]? = none := by rfl

private theorem gmr_a2i46_x0 :
    (gmrA2iCodeW 46)[0]? = some .enterScope := by rfl
private theorem gmr_a2i46_x1 :
    (gmrA2iCodeW 46)[1]? = some (.decl "n_" (.ptr .u64)
      (some (.expr (gmrA2iAddrField "count" 16)))) := by rfl
private theorem gmr_a2i46_x2 :
    (gmrA2iCodeW 46)[2]? = some (.decl "endp_" (.ptr (.ptr .i8))
      (some (.expr gmrA2iNullPtrExpr))) := by rfl
private theorem gmr_a2i46_x3 :
    (gmrA2iCodeW 46)[3]? = some (.decl "min_" .u64
      (some (.expr (.intConst 1 .i32)))) := by rfl
private theorem gmr_a2i46_x4 :
    (gmrA2iCodeW 46)[4]? = some (.decl "max_" .u64
      (some (.expr gmrA2iMaxCountExpr))) := by rfl
private theorem gmr_a2i46_x5 :
    (gmrA2iCodeW 46)[5]? = some (.decl "status" .i32 none) := by rfl
private theorem gmr_a2i46_x6 :
    (gmrA2iCodeW 46)[6]? =
      some (.eval (.assign .assign
        (.unary .indirection (.ident "n_" .local (.ptr .u64)) .u64)
        (gmrA2iCallExprK 2) .u64)) := by rfl
private theorem gmr_a2i46_x7 :
    (gmrA2iCodeW 46)[7]? = some (.jumpIfFalse
      (.binary .ne (.ident "status" .local .i32) (.intConst 0 .i32) .i32) 8) := by rfl
private theorem gmr_a2i46_x8 :
    (gmrA2iCodeW 46)[8]? =
      some (.eval (.assign .assign
        (.unary .indirection
          (.call (.ident "__errno_location" .libFunc
            (.func (.ptr .i32) [] false)) [] .direct (.ptr .i32)) .i32)
        (.ident "status" .local .i32) .i32)) := by rfl
private theorem gmr_a2i46_x9 :
    (gmrA2iCodeW 46)[9]? = some .nop := by rfl
private theorem gmr_a2i46_x10 :
    (gmrA2iCodeW 46)[10]? =
      some (.eval (.unary .minus
        (.unary .not (.unary .not (.ident "status" .local .i32) .i32) .i32) .i32)) := by rfl
private theorem gmr_a2i46_x11 :
    (gmrA2iCodeW 46)[11]? = some .exitScope := by rfl
private theorem gmr_a2i46_x12 :
    (gmrA2iCodeW 46)[12]? = none := by rfl

private theorem gmr_run_a2i_jf_step
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (fuel pc next : Nat)
    (last : Option Val) (st st' : WState) (zs : Int)
    (hcode : gmrCode[pc]? = some (.jumpIfFalse (gmrJfCond pc) next))
    (hev : Sealean.C.Source.Admission.evalExpr ctx (machineHooks m) fuel
        (gmrJfCond pc) st =
        .ok (st', .normal, some (.int (if zs = 0 then 0 else 1)))) :
    runInstrsWith ctx o m (fuel + 1) gmrCode pc last st =
      runInstrsWith ctx o m fuel gmrCode
        (if decide (zs ≠ 0) then pc + 1 else next) last st' := by
  have htruthy : truthyM (.int (if zs = 0 then (0 : Int) else 1)) st' =
      .ok (st', .normal, some (decide (zs ≠ 0))) := by
    rw [gmr_truthy_int]
    have hd : decide ((if zs = 0 then (0 : Int) else 1) ≠ 0) = decide (zs ≠ 0) := by
      by_cases hz : zs = 0 <;> simp [hz]
    rw [hd]
    exact totality_evalM_pure_apply (decide (zs ≠ 0)) st'
  exact gmr_run_jumpIfFalse ctx o m fuel gmrCode pc last st st'
    (gmrJfCond pc) next (.int (if zs = 0 then 0 else 1)) (decide (zs ≠ 0))
    hcode hev htruthy

private theorem gmr_a2i_maxStep_const
    (ctx : ExecCtx) (o : ExternOracle) (d f : Nat)
    (st : WState) (fmax : Frame) (blkM : Alloc)
    (_hframe : st.frames.head? = some fmax)
    (hblk : st.obj.mem.blocks fmax.block = some blkM)
    (hsize : blkM.size = 84) (hwr : blkM.writable = fun _ => true) :
    ∃ (objN4 : ObjMem) (maxVal : Int),
      Canonical .u64 (.int maxVal) ∧
      storeScalar st.obj { block := fmax.block, off := 72 } .u64 (.int maxVal) =
        .ok objN4 ∧
      Sealean.C.Source.Admission.initInto ctx
        (machineHooks (machineAt ctx o (d + 1))) (f + 35)
        { block := fmax.block, off := 72 } .u64 (.expr gmrA2iMaxConstExpr) st =
        .ok (st.setObj objN4, .normal, some ()) ∧
      objN4.mem.next = st.obj.mem.next ∧
      (∀ x, x ≠ fmax.block → objN4.mem.blocks x = st.obj.mem.blocks x) ∧
      ∃ blk', objN4.mem.blocks fmax.block = some blk' ∧ blk'.size = 84 ∧
        blk'.writable = fun _ => true := by
  obtain ⟨obj', hstore, hinit, hnext, hother, blk', hblk', hsize', hwr'⟩ :=
    gmr_a2i_init_max_const ctx (machineAt ctx o (d + 1)) (f + 30)
      st fmax blkM hblk hsize hwr
  exact ⟨obj', 4294967294, gmr_canonical_u64_maxconst, hstore, hinit, hnext, hother,
    blk', hblk', hsize', hwr'⟩

private theorem gmr_eval_a2i28_cond
    (ctx : ExecCtx) (o : ExternOracle) (d ranges f i : Nat)
    (hd : 2 ≤ d) (hsel : SelectedBodiesPinned ctx)
    (hext : PinnedExternContract o)
    (hprof : PinnedProfileContract ctx o ranges)
    (hfuel : pinnedProfileFuel ranges ≤ f + 30)
    (st : WState) (fr : Frame) (rest : List Frame) (blk0 : Alloc)
    (mapBlk : Block) (mapOff : Offset) (mapAlloc : Alloc)
    (argvBlk : Block) (argvAlloc : Alloc)
    (strBlk : Block) (strOff : Offset) (sbytes : List UInt8)
    (hframes : st.frames = fr :: rest)
    (hunit : fr.unit = "idmapping")
    (hcursor : fr.cursor = 44)
    (hblk0 : st.obj.mem.blocks fr.block = some blk0)
    (hsize0 : blk0.size = 84)
    (hwr0 : blk0.writable = fun _ => true)
    (hrt : PinnedRuntimeInvariant ctx st)
    (hfrNeErrno : fr.block ≠ Sealean.Extern.errnoBlock)
    (hfrNeGlob : ∀ g ∈ st.globals, g.block ≠ fr.block)
    (hfrNeStr : ∀ p ∈ st.strings, p.2 ≠ fr.block)
    (hlocM : fr.local? "m" = some { off := 32, ty := .ptr (.record "map_range" 24 8) })
    (hlocArgv : fr.local? "argv" = some { off := 16, ty := .ptr (.ptr .i8) })
    (hlocI : fr.local? "i" = some { off := 40, ty := .i32 })
    (hloadM : loadScalar st.obj { block := fr.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff))
    (hloadArgv : loadScalar st.obj { block := fr.block, off := 16 }
      (.ptr (.ptr .i8)) = .ok (.ptr argvBlk 0))
    (hloadI : loadScalar st.obj { block := fr.block, off := 40 } .i32 =
      .ok (.int (i : Int)))
    (hi1 : (i : Int) < (2 : Int) ^ 31)
    (hargvBlk : st.obj.mem.blocks argvBlk = some argvAlloc)
    (hargvBound : 8 * i ≤ argvAlloc.size)
    (hargvLoad : loadScalar st.obj { block := argvBlk, off := 8 * i }
      (.ptr .i8) = .ok (.ptr strBlk strOff))
    (hCString : CStringAt st.obj.mem strBlk strOff sbytes)
    (hargvNeF : argvBlk ≠ fr.block)
    (hstrNeF : strBlk ≠ fr.block)
    (hmapBlk : st.obj.mem.blocks mapBlk = some mapAlloc)
    (hmapBound : mapOff + 8 ≤ mapAlloc.size)
    (hmapAlign : mapOff % 8 = 0)
    (hmapCan : mapAlloc.canWrite mapOff 8 = true)
    (hmapNeErrno : mapBlk ≠ Sealean.Extern.errnoBlock)
    (hmapNeF : mapBlk ≠ fr.block)
    (hmapNeGlob : ∀ g ∈ st.globals, g.block ≠ mapBlk)
    (hmapNeStr : ∀ p ∈ st.strings, p.2 ≠ mapBlk) :
    ∃ (st' : WState) (zs : Int),
      Sealean.C.Source.Admission.evalExpr ctx
        (machineHooks (machineAt ctx o (d + 3))) (f + 43) (gmrJfCond 28) st =
        .ok (st', .normal, some (.int (if zs = 0 then 0 else 1))) ∧
      st'.frames = st.frames ∧
      loadScalar st'.obj { block := fr.block, off := 80 } .i32 =
        .ok (.int zs) ∧
      PinnedRuntimeInvariant ctx st' ∧
      A2iPostMap mapAlloc st'.obj mapBlk mapOff 0 ∧
      A2iPreserve st st' fr.block mapBlk mapOff 0 := by
  have hik : (i : Int) + (0 : Int) < (2 : Int) ^ 31 := by simpa using hi1
  have hk1 : ((0 : Nat) : Int) < (2 : Int) ^ 31 := by decide
  have hmaxStep : ∀ (s : WState) (fmax : Frame) (blkM : Alloc),
      s.frames.head? = some fmax →
      s.obj.mem.blocks fmax.block = some blkM →
      blkM.size = 84 → blkM.writable = (fun _ => true) →
      fmax.local? "m" = some { off := 32, ty := .ptr (.record "map_range" 24 8) } →
      loadScalar s.obj { block := fmax.block, off := 32 }
        (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff) →
      (∀ b, b ≠ fmax.block → s.obj.mem.blocks b = st.obj.mem.blocks b) →
      s.obj.mem.next = st.obj.mem.next →
      fmax.block ≠ mapBlk →
      ∃ (objN4 : ObjMem) (maxVal : Int),
        Canonical .u64 (.int maxVal) ∧
        storeScalar s.obj { block := fmax.block, off := 72 } .u64 (.int maxVal) =
          .ok objN4 ∧
        Sealean.C.Source.Admission.initInto ctx
          (machineHooks (machineAt ctx o (d + 1))) (f + 35)
          { block := fmax.block, off := 72 } .u64 (.expr gmrA2iMaxConstExpr) s =
          .ok (s.setObj objN4, .normal, some ()) ∧
        objN4.mem.next = s.obj.mem.next ∧
        (∀ x, x ≠ fmax.block → objN4.mem.blocks x = s.obj.mem.blocks x) ∧
        ∃ blk', objN4.mem.blocks fmax.block = some blk' ∧ blk'.size = 84 ∧
          blk'.writable = fun _ => true := by
    intro s fmax blkM hframe hblk hsize hwr hloc hload hblocksS hnextS hne
    exact gmr_a2i_maxStep_const ctx o d f s fmax blkM
      hframe hblk hsize hwr
  exact gmr_eval_a2i_cond ctx o d ranges f i 28 0 0 "upper" 0 gmrA2iMaxConstExpr
    hd hsel hext hprof hfuel totality_canonical_u64_zero (by decide) (by decide)
    hik hk1 st fr rest blk0 mapBlk mapOff mapAlloc argvBlk argvAlloc strBlk strOff sbytes
    hframes hunit hcursor hblk0 hsize0 hwr0 hrt hfrNeErrno hfrNeGlob hfrNeStr
    hlocM hlocArgv hlocI hloadM hloadArgv hloadI hi1
    hargvBlk (by simpa using hargvBound) (by simpa using hargvLoad)
    hCString hargvNeF hstrNeF
    hmapBlk (by simpa using hmapBound) (by simpa using hmapAlign) (by simpa using hmapCan)
    hmapNeErrno hmapNeF hmapNeGlob hmapNeStr hmaxStep
    gmr_a2i28_x0 gmr_a2i28_x1 gmr_a2i28_x2 gmr_a2i28_x3 gmr_a2i28_x4 gmr_a2i28_x5
    gmr_a2i28_x6 gmr_a2i28_x7 gmr_a2i28_x8 gmr_a2i28_x9 gmr_a2i28_x10 gmr_a2i28_x11
    gmr_a2i28_x12 gmr_a2i_compile_28 gmr_a2i28_jfCond ⟨_, rfl⟩ rfl

private theorem gmr_eval_a2i37_cond
    (ctx : ExecCtx) (o : ExternOracle) (d ranges f i : Nat)
    (hd : 2 ≤ d) (hsel : SelectedBodiesPinned ctx)
    (hext : PinnedExternContract o)
    (hprof : PinnedProfileContract ctx o ranges)
    (hfuel : pinnedProfileFuel ranges ≤ f + 30)
    (st : WState) (fr : Frame) (rest : List Frame) (blk0 : Alloc)
    (mapBlk : Block) (mapOff : Offset) (mapAlloc : Alloc)
    (argvBlk : Block) (argvAlloc : Alloc)
    (strBlk : Block) (strOff : Offset) (sbytes : List UInt8)
    (hframes : st.frames = fr :: rest)
    (hunit : fr.unit = "idmapping")
    (hcursor : fr.cursor = 44)
    (hblk0 : st.obj.mem.blocks fr.block = some blk0)
    (hsize0 : blk0.size = 84)
    (hwr0 : blk0.writable = fun _ => true)
    (hrt : PinnedRuntimeInvariant ctx st)
    (hfrNeErrno : fr.block ≠ Sealean.Extern.errnoBlock)
    (hfrNeGlob : ∀ g ∈ st.globals, g.block ≠ fr.block)
    (hfrNeStr : ∀ p ∈ st.strings, p.2 ≠ fr.block)
    (hlocM : fr.local? "m" = some { off := 32, ty := .ptr (.record "map_range" 24 8) })
    (hlocArgv : fr.local? "argv" = some { off := 16, ty := .ptr (.ptr .i8) })
    (hlocI : fr.local? "i" = some { off := 40, ty := .i32 })
    (hloadM : loadScalar st.obj { block := fr.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff))
    (hloadArgv : loadScalar st.obj { block := fr.block, off := 16 }
      (.ptr (.ptr .i8)) = .ok (.ptr argvBlk 0))
    (hloadI : loadScalar st.obj { block := fr.block, off := 40 } .i32 =
      .ok (.int (i : Int)))
    (hi1 : (i : Int) < (2 : Int) ^ 31)
    (hik : (i : Int) + (1 : Int) < (2 : Int) ^ 31)
    (hargvBlk : st.obj.mem.blocks argvBlk = some argvAlloc)
    (hargvBound : 8 * (i + 1) ≤ argvAlloc.size)
    (hargvLoad : loadScalar st.obj { block := argvBlk, off := 8 * (i + 1) }
      (.ptr .i8) = .ok (.ptr strBlk strOff))
    (hCString : CStringAt st.obj.mem strBlk strOff sbytes)
    (hargvNeF : argvBlk ≠ fr.block)
    (hstrNeF : strBlk ≠ fr.block)
    (hmapBlk : st.obj.mem.blocks mapBlk = some mapAlloc)
    (hmapBound : mapOff + 8 + 8 ≤ mapAlloc.size)
    (hmapAlign : (mapOff + 8) % 8 = 0)
    (hmapCan : mapAlloc.canWrite (mapOff + 8) 8 = true)
    (hmapNeErrno : mapBlk ≠ Sealean.Extern.errnoBlock)
    (hmapNeF : mapBlk ≠ fr.block)
    (hmapNeGlob : ∀ g ∈ st.globals, g.block ≠ mapBlk)
    (hmapNeStr : ∀ p ∈ st.strings, p.2 ≠ mapBlk) :
    ∃ (st' : WState) (zs : Int),
      Sealean.C.Source.Admission.evalExpr ctx
        (machineHooks (machineAt ctx o (d + 3))) (f + 43) (gmrJfCond 37) st =
        .ok (st', .normal, some (.int (if zs = 0 then 0 else 1))) ∧
      st'.frames = st.frames ∧
      loadScalar st'.obj { block := fr.block, off := 80 } .i32 =
        .ok (.int zs) ∧
      PinnedRuntimeInvariant ctx st' ∧
      A2iPostMap mapAlloc st'.obj mapBlk mapOff 8 ∧
      A2iPreserve st st' fr.block mapBlk mapOff 8 := by
  have hk1 : ((1 : Nat) : Int) < (2 : Int) ^ 31 := by decide
  have hmaxStep : ∀ (s : WState) (fmax : Frame) (blkM : Alloc),
      s.frames.head? = some fmax →
      s.obj.mem.blocks fmax.block = some blkM →
      blkM.size = 84 → blkM.writable = (fun _ => true) →
      fmax.local? "m" = some { off := 32, ty := .ptr (.record "map_range" 24 8) } →
      loadScalar s.obj { block := fmax.block, off := 32 }
        (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff) →
      (∀ b, b ≠ fmax.block → s.obj.mem.blocks b = st.obj.mem.blocks b) →
      s.obj.mem.next = st.obj.mem.next →
      fmax.block ≠ mapBlk →
      ∃ (objN4 : ObjMem) (maxVal : Int),
        Canonical .u64 (.int maxVal) ∧
        storeScalar s.obj { block := fmax.block, off := 72 } .u64 (.int maxVal) =
          .ok objN4 ∧
        Sealean.C.Source.Admission.initInto ctx
          (machineHooks (machineAt ctx o (d + 1))) (f + 35)
          { block := fmax.block, off := 72 } .u64 (.expr gmrA2iMaxConstExpr) s =
          .ok (s.setObj objN4, .normal, some ()) ∧
        objN4.mem.next = s.obj.mem.next ∧
        (∀ x, x ≠ fmax.block → objN4.mem.blocks x = s.obj.mem.blocks x) ∧
        ∃ blk', objN4.mem.blocks fmax.block = some blk' ∧ blk'.size = 84 ∧
          blk'.writable = fun _ => true := by
    intro s fmax blkM hframe hblk hsize hwr hloc hload hblocksS hnextS hne
    exact gmr_a2i_maxStep_const ctx o d f s fmax blkM
      hframe hblk hsize hwr
  exact gmr_eval_a2i_cond ctx o d ranges f i 37 1 8 "lower" 0 gmrA2iMaxConstExpr
    hd hsel hext hprof hfuel totality_canonical_u64_zero (by decide) (by decide)
    hik hk1 st fr rest blk0 mapBlk mapOff mapAlloc argvBlk argvAlloc strBlk strOff sbytes
    hframes hunit hcursor hblk0 hsize0 hwr0 hrt hfrNeErrno hfrNeGlob hfrNeStr
    hlocM hlocArgv hlocI hloadM hloadArgv hloadI hi1 hargvBlk hargvBound hargvLoad
    hCString hargvNeF hstrNeF hmapBlk hmapBound hmapAlign hmapCan
    hmapNeErrno hmapNeF hmapNeGlob hmapNeStr hmaxStep
    gmr_a2i37_x0 gmr_a2i37_x1 gmr_a2i37_x2 gmr_a2i37_x3 gmr_a2i37_x4 gmr_a2i37_x5
    gmr_a2i37_x6 gmr_a2i37_x7 gmr_a2i37_x8 gmr_a2i37_x9 gmr_a2i37_x10 gmr_a2i37_x11
    gmr_a2i37_x12 gmr_a2i_compile_37 gmr_a2i37_jfCond ⟨_, rfl⟩ rfl

private theorem gmr_eval_a2i46_cond
    (ctx : ExecCtx) (o : ExternOracle) (d ranges f i : Nat)
    (hd : 2 ≤ d) (hsel : SelectedBodiesPinned ctx)
    (hext : PinnedExternContract o)
    (hprof : PinnedProfileContract ctx o ranges)
    (hfuel : pinnedProfileFuel ranges ≤ f + 30)
    (st : WState) (fr : Frame) (rest : List Frame) (blk0 : Alloc)
    (mapBlk : Block) (mapOff : Offset) (mapAlloc : Alloc)
    (argvBlk : Block) (argvAlloc : Alloc)
    (strBlk : Block) (strOff : Offset) (sbytes : List UInt8) (l u : Int)
    (hframes : st.frames = fr :: rest)
    (hunit : fr.unit = "idmapping")
    (hcursor : fr.cursor = 44)
    (hblk0 : st.obj.mem.blocks fr.block = some blk0)
    (hsize0 : blk0.size = 84)
    (hwr0 : blk0.writable = fun _ => true)
    (hrt : PinnedRuntimeInvariant ctx st)
    (hfrNeErrno : fr.block ≠ Sealean.Extern.errnoBlock)
    (hfrNeGlob : ∀ g ∈ st.globals, g.block ≠ fr.block)
    (hfrNeStr : ∀ p ∈ st.strings, p.2 ≠ fr.block)
    (hlocM : fr.local? "m" = some { off := 32, ty := .ptr (.record "map_range" 24 8) })
    (hlocArgv : fr.local? "argv" = some { off := 16, ty := .ptr (.ptr .i8) })
    (hlocI : fr.local? "i" = some { off := 40, ty := .i32 })
    (hloadM : loadScalar st.obj { block := fr.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff))
    (hloadArgv : loadScalar st.obj { block := fr.block, off := 16 }
      (.ptr (.ptr .i8)) = .ok (.ptr argvBlk 0))
    (hloadI : loadScalar st.obj { block := fr.block, off := 40 } .i32 =
      .ok (.int (i : Int)))
    (hi1 : (i : Int) < (2 : Int) ^ 31)
    (hik : (i : Int) + (2 : Int) < (2 : Int) ^ 31)
    (hargvBlk : st.obj.mem.blocks argvBlk = some argvAlloc)
    (hargvBound : 8 * (i + 2) ≤ argvAlloc.size)
    (hargvLoad : loadScalar st.obj { block := argvBlk, off := 8 * (i + 2) }
      (.ptr .i8) = .ok (.ptr strBlk strOff))
    (hCString : CStringAt st.obj.mem strBlk strOff sbytes)
    (hargvNeF : argvBlk ≠ fr.block)
    (hstrNeF : strBlk ≠ fr.block)
    (hmapBlk : st.obj.mem.blocks mapBlk = some mapAlloc)
    (hmapBound : mapOff + 16 + 8 ≤ mapAlloc.size)
    (hmapAlign : (mapOff + 16) % 8 = 0)
    (hmapCan : mapAlloc.canWrite (mapOff + 16) 8 = true)
    (hloadL : loadScalar st.obj { block := mapBlk, off := mapOff + 8 } .u64 =
      .ok (.int l))
    (hloadU : loadScalar st.obj { block := mapBlk, off := mapOff } .u64 =
      .ok (.int u))
    (hl0 : 0 ≤ l) (hl1 : l < (2 : Int) ^ 64)
    (hu0 : 0 ≤ u) (hu1 : u < (2 : Int) ^ 64)
    (hmapNeErrno : mapBlk ≠ Sealean.Extern.errnoBlock)
    (hmapNeF : mapBlk ≠ fr.block)
    (hmapNeGlob : ∀ g ∈ st.globals, g.block ≠ mapBlk)
    (hmapNeStr : ∀ p ∈ st.strings, p.2 ≠ mapBlk) :
    ∃ (st' : WState) (zs : Int),
      Sealean.C.Source.Admission.evalExpr ctx
        (machineHooks (machineAt ctx o (d + 3))) (f + 43) (gmrJfCond 46) st =
        .ok (st', .normal, some (.int (if zs = 0 then 0 else 1))) ∧
      st'.frames = st.frames ∧
      loadScalar st'.obj { block := fr.block, off := 80 } .i32 =
        .ok (.int zs) ∧
      PinnedRuntimeInvariant ctx st' ∧
      A2iPostMap mapAlloc st'.obj mapBlk mapOff 16 ∧
      A2iPreserve st st' fr.block mapBlk mapOff 16 := by
  have hk1 : ((2 : Nat) : Int) < (2 : Int) ^ 31 := by decide
  have hmin32 : Val.normalize 32 (1 : Int) = 1 := by decide
  have hmin64 : Val.normalize 64 (1 : Int) = 1 := by decide
  have hmaxStep : ∀ (s : WState) (fmax : Frame) (blkM : Alloc),
      s.frames.head? = some fmax →
      s.obj.mem.blocks fmax.block = some blkM →
      blkM.size = 84 → blkM.writable = (fun _ => true) →
      fmax.local? "m" = some { off := 32, ty := .ptr (.record "map_range" 24 8) } →
      loadScalar s.obj { block := fmax.block, off := 32 }
        (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff) →
      (∀ b, b ≠ fmax.block → s.obj.mem.blocks b = st.obj.mem.blocks b) →
      s.obj.mem.next = st.obj.mem.next →
      fmax.block ≠ mapBlk →
      ∃ (objN4 : ObjMem) (maxVal : Int),
        Canonical .u64 (.int maxVal) ∧
        storeScalar s.obj { block := fmax.block, off := 72 } .u64 (.int maxVal) =
          .ok objN4 ∧
        Sealean.C.Source.Admission.initInto ctx
          (machineHooks (machineAt ctx o (d + 1))) (f + 35)
          { block := fmax.block, off := 72 } .u64 (.expr gmrA2iMaxCountExpr) s =
          .ok (s.setObj objN4, .normal, some ()) ∧
        objN4.mem.next = s.obj.mem.next ∧
        (∀ x, x ≠ fmax.block → objN4.mem.blocks x = s.obj.mem.blocks x) ∧
        ∃ blk', objN4.mem.blocks fmax.block = some blk' ∧ blk'.size = 84 ∧
          blk'.writable = fun _ => true := by
    intro s fmax blkM hframe hblk hsize hwr hloc hload hblocksS hnextS hne
    have hne' : mapBlk ≠ fmax.block := Ne.symm hne
    have hloadLs : loadScalar s.obj { block := mapBlk, off := mapOff + 8 } .u64 =
        .ok (.int l) := by
      rw [totality_loadScalar_congr_blocks (obj := s.obj) (obj' := st.obj)
        (r := { block := mapBlk, off := mapOff + 8 }) (t := .u64)
        (hblocksS mapBlk hne')]
      exact hloadL
    have hloadUs : loadScalar s.obj { block := mapBlk, off := mapOff } .u64 =
        .ok (.int u) := by
      rw [totality_loadScalar_congr_blocks (obj := s.obj) (obj' := st.obj)
        (r := { block := mapBlk, off := mapOff }) (t := .u64)
        (hblocksS mapBlk hne')]
      exact hloadU
    obtain ⟨objN, hstore, hinit, hnext, hother, blkN, hblkN, hsizeN, hwrN⟩ :=
      gmr_a2i_init_max_count ctx (machineAt ctx o (d + 1)) (f + 27)
        s fmax mapBlk mapOff l u blkM hframe hloc hload hloadLs hloadUs
        hl0 hl1 hu0 hu1 hblk hsize hwr
    exact ⟨objN, Val.normalize 64 (4294967295 - (if l > u then l else u)),
      totality_canonical_u64_normalize (4294967295 - (if l > u then l else u)),
      hstore, hinit, hnext, hother, blkN, hblkN, hsizeN, hwrN⟩
  exact gmr_eval_a2i_cond ctx o d ranges f i 46 2 16 "count" 1 gmrA2iMaxCountExpr
    hd hsel hext hprof hfuel totality_canonical_u64_one hmin32 hmin64
    hik hk1 st fr rest blk0 mapBlk mapOff mapAlloc argvBlk argvAlloc strBlk strOff sbytes
    hframes hunit hcursor hblk0 hsize0 hwr0 hrt hfrNeErrno hfrNeGlob hfrNeStr
    hlocM hlocArgv hlocI hloadM hloadArgv hloadI hi1 hargvBlk hargvBound hargvLoad
    hCString hargvNeF hstrNeF hmapBlk hmapBound hmapAlign hmapCan
    hmapNeErrno hmapNeF hmapNeGlob hmapNeStr hmaxStep
    gmr_a2i46_x0 gmr_a2i46_x1 gmr_a2i46_x2 gmr_a2i46_x3 gmr_a2i46_x4 gmr_a2i46_x5
    gmr_a2i46_x6 gmr_a2i46_x7 gmr_a2i46_x8 gmr_a2i46_x9 gmr_a2i46_x10 gmr_a2i46_x11
    gmr_a2i46_x12 gmr_a2i_compile_46 gmr_a2i46_jfCond ⟨_, rfl⟩ rfl

private theorem gmr_run_a2i28_jf_step
    (ctx : ExecCtx) (o : ExternOracle) (d ranges f i : Nat)
    (hd : 2 ≤ d) (hsel : SelectedBodiesPinned ctx)
    (hext : PinnedExternContract o)
    (hprof : PinnedProfileContract ctx o ranges)
    (hfuel : pinnedProfileFuel ranges ≤ f + 30)
    (st : WState) (fr : Frame) (rest : List Frame) (blk0 : Alloc)
    (mapBlk : Block) (mapOff : Offset) (mapAlloc : Alloc)
    (argvBlk : Block) (argvAlloc : Alloc)
    (strBlk : Block) (strOff : Offset) (sbytes : List UInt8)
    (hframes : st.frames = fr :: rest)
    (hunit : fr.unit = "idmapping")
    (hcursor : fr.cursor = 44)
    (hblk0 : st.obj.mem.blocks fr.block = some blk0)
    (hsize0 : blk0.size = 84)
    (hwr0 : blk0.writable = fun _ => true)
    (hrt : PinnedRuntimeInvariant ctx st)
    (hfrNeErrno : fr.block ≠ Sealean.Extern.errnoBlock)
    (hfrNeGlob : ∀ g ∈ st.globals, g.block ≠ fr.block)
    (hfrNeStr : ∀ p ∈ st.strings, p.2 ≠ fr.block)
    (hlocM : fr.local? "m" = some { off := 32, ty := .ptr (.record "map_range" 24 8) })
    (hlocArgv : fr.local? "argv" = some { off := 16, ty := .ptr (.ptr .i8) })
    (hlocI : fr.local? "i" = some { off := 40, ty := .i32 })
    (hloadM : loadScalar st.obj { block := fr.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff))
    (hloadArgv : loadScalar st.obj { block := fr.block, off := 16 }
      (.ptr (.ptr .i8)) = .ok (.ptr argvBlk 0))
    (hloadI : loadScalar st.obj { block := fr.block, off := 40 } .i32 =
      .ok (.int (i : Int)))
    (hi1 : (i : Int) < (2 : Int) ^ 31)
    (hargvBlk : st.obj.mem.blocks argvBlk = some argvAlloc)
    (hargvBound : 8 * i ≤ argvAlloc.size)
    (hargvLoad : loadScalar st.obj { block := argvBlk, off := 8 * i }
      (.ptr .i8) = .ok (.ptr strBlk strOff))
    (hCString : CStringAt st.obj.mem strBlk strOff sbytes)
    (hargvNeF : argvBlk ≠ fr.block)
    (hstrNeF : strBlk ≠ fr.block)
    (hmapBlk : st.obj.mem.blocks mapBlk = some mapAlloc)
    (hmapBound : mapOff + 8 ≤ mapAlloc.size)
    (hmapAlign : mapOff % 8 = 0)
    (hmapCan : mapAlloc.canWrite mapOff 8 = true)
    (hmapNeErrno : mapBlk ≠ Sealean.Extern.errnoBlock)
    (hmapNeF : mapBlk ≠ fr.block)
    (hmapNeGlob : ∀ g ∈ st.globals, g.block ≠ mapBlk)
    (hmapNeStr : ∀ p ∈ st.strings, p.2 ≠ mapBlk)
    (next : Nat)
    (hcode : gmrCode[28]? = some (.jumpIfFalse (gmrJfCond 28) next))
    (last : Option Val) :
    ∃ (st' : WState) (zs : Int),
      runInstrsWith ctx o (machineAt ctx o (d + 3)) (f + 44) gmrCode 28 last st =
        runInstrsWith ctx o (machineAt ctx o (d + 3)) (f + 43) gmrCode
          (if decide (zs ≠ 0) then 28 + 1 else next) last st' ∧
      st'.frames = st.frames ∧
      loadScalar st'.obj { block := fr.block, off := 80 } .i32 = .ok (.int zs) ∧
      PinnedRuntimeInvariant ctx st' ∧
      A2iPostMap mapAlloc st'.obj mapBlk mapOff 0 ∧
      A2iPreserve st st' fr.block mapBlk mapOff 0 := by
  obtain ⟨st', zs, hev, hframes', hstatus, hrt', hpostMap, hpres⟩ :=
    gmr_eval_a2i28_cond ctx o d ranges f i hd hsel hext hprof hfuel
      st fr rest blk0 mapBlk mapOff mapAlloc argvBlk argvAlloc strBlk strOff sbytes
      hframes hunit hcursor hblk0 hsize0 hwr0 hrt hfrNeErrno hfrNeGlob hfrNeStr
      hlocM hlocArgv hlocI hloadM hloadArgv hloadI hi1 hargvBlk hargvBound hargvLoad
      hCString hargvNeF hstrNeF hmapBlk hmapBound hmapAlign hmapCan
      hmapNeErrno hmapNeF hmapNeGlob hmapNeStr
  refine ⟨st', zs, ?_, hframes', hstatus, hrt', hpostMap, hpres⟩
  exact gmr_run_a2i_jf_step ctx o (machineAt ctx o (d + 3)) (f + 43) 28 next
    last st st' zs hcode hev

private theorem gmr_run_a2i37_jf_step
    (ctx : ExecCtx) (o : ExternOracle) (d ranges f i : Nat)
    (hd : 2 ≤ d) (hsel : SelectedBodiesPinned ctx)
    (hext : PinnedExternContract o)
    (hprof : PinnedProfileContract ctx o ranges)
    (hfuel : pinnedProfileFuel ranges ≤ f + 30)
    (st : WState) (fr : Frame) (rest : List Frame) (blk0 : Alloc)
    (mapBlk : Block) (mapOff : Offset) (mapAlloc : Alloc)
    (argvBlk : Block) (argvAlloc : Alloc)
    (strBlk : Block) (strOff : Offset) (sbytes : List UInt8)
    (hframes : st.frames = fr :: rest)
    (hunit : fr.unit = "idmapping")
    (hcursor : fr.cursor = 44)
    (hblk0 : st.obj.mem.blocks fr.block = some blk0)
    (hsize0 : blk0.size = 84)
    (hwr0 : blk0.writable = fun _ => true)
    (hrt : PinnedRuntimeInvariant ctx st)
    (hfrNeErrno : fr.block ≠ Sealean.Extern.errnoBlock)
    (hfrNeGlob : ∀ g ∈ st.globals, g.block ≠ fr.block)
    (hfrNeStr : ∀ p ∈ st.strings, p.2 ≠ fr.block)
    (hlocM : fr.local? "m" = some { off := 32, ty := .ptr (.record "map_range" 24 8) })
    (hlocArgv : fr.local? "argv" = some { off := 16, ty := .ptr (.ptr .i8) })
    (hlocI : fr.local? "i" = some { off := 40, ty := .i32 })
    (hloadM : loadScalar st.obj { block := fr.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff))
    (hloadArgv : loadScalar st.obj { block := fr.block, off := 16 }
      (.ptr (.ptr .i8)) = .ok (.ptr argvBlk 0))
    (hloadI : loadScalar st.obj { block := fr.block, off := 40 } .i32 =
      .ok (.int (i : Int)))
    (hi1 : (i : Int) < (2 : Int) ^ 31)
    (hik : (i : Int) + (1 : Int) < (2 : Int) ^ 31)
    (hargvBlk : st.obj.mem.blocks argvBlk = some argvAlloc)
    (hargvBound : 8 * (i + 1) ≤ argvAlloc.size)
    (hargvLoad : loadScalar st.obj { block := argvBlk, off := 8 * (i + 1) }
      (.ptr .i8) = .ok (.ptr strBlk strOff))
    (hCString : CStringAt st.obj.mem strBlk strOff sbytes)
    (hargvNeF : argvBlk ≠ fr.block)
    (hstrNeF : strBlk ≠ fr.block)
    (hmapBlk : st.obj.mem.blocks mapBlk = some mapAlloc)
    (hmapBound : mapOff + 8 + 8 ≤ mapAlloc.size)
    (hmapAlign : (mapOff + 8) % 8 = 0)
    (hmapCan : mapAlloc.canWrite (mapOff + 8) 8 = true)
    (hmapNeErrno : mapBlk ≠ Sealean.Extern.errnoBlock)
    (hmapNeF : mapBlk ≠ fr.block)
    (hmapNeGlob : ∀ g ∈ st.globals, g.block ≠ mapBlk)
    (hmapNeStr : ∀ p ∈ st.strings, p.2 ≠ mapBlk)
    (next : Nat)
    (hcode : gmrCode[37]? = some (.jumpIfFalse (gmrJfCond 37) next))
    (last : Option Val) :
    ∃ (st' : WState) (zs : Int),
      runInstrsWith ctx o (machineAt ctx o (d + 3)) (f + 44) gmrCode 37 last st =
        runInstrsWith ctx o (machineAt ctx o (d + 3)) (f + 43) gmrCode
          (if decide (zs ≠ 0) then 37 + 1 else next) last st' ∧
      st'.frames = st.frames ∧
      loadScalar st'.obj { block := fr.block, off := 80 } .i32 = .ok (.int zs) ∧
      PinnedRuntimeInvariant ctx st' ∧
      A2iPostMap mapAlloc st'.obj mapBlk mapOff 8 ∧
      A2iPreserve st st' fr.block mapBlk mapOff 8 := by
  obtain ⟨st', zs, hev, hframes', hstatus, hrt', hpostMap, hpres⟩ :=
    gmr_eval_a2i37_cond ctx o d ranges f i hd hsel hext hprof hfuel
      st fr rest blk0 mapBlk mapOff mapAlloc argvBlk argvAlloc strBlk strOff sbytes
      hframes hunit hcursor hblk0 hsize0 hwr0 hrt hfrNeErrno hfrNeGlob hfrNeStr
      hlocM hlocArgv hlocI hloadM hloadArgv hloadI hi1 hik hargvBlk hargvBound hargvLoad
      hCString hargvNeF hstrNeF hmapBlk hmapBound hmapAlign hmapCan
      hmapNeErrno hmapNeF hmapNeGlob hmapNeStr
  refine ⟨st', zs, ?_, hframes', hstatus, hrt', hpostMap, hpres⟩
  exact gmr_run_a2i_jf_step ctx o (machineAt ctx o (d + 3)) (f + 43) 37 next
    last st st' zs hcode hev

private theorem gmr_run_a2i46_jf_step
    (ctx : ExecCtx) (o : ExternOracle) (d ranges f i : Nat)
    (hd : 2 ≤ d) (hsel : SelectedBodiesPinned ctx)
    (hext : PinnedExternContract o)
    (hprof : PinnedProfileContract ctx o ranges)
    (hfuel : pinnedProfileFuel ranges ≤ f + 30)
    (st : WState) (fr : Frame) (rest : List Frame) (blk0 : Alloc)
    (mapBlk : Block) (mapOff : Offset) (mapAlloc : Alloc)
    (argvBlk : Block) (argvAlloc : Alloc)
    (strBlk : Block) (strOff : Offset) (sbytes : List UInt8) (l u : Int)
    (hframes : st.frames = fr :: rest)
    (hunit : fr.unit = "idmapping")
    (hcursor : fr.cursor = 44)
    (hblk0 : st.obj.mem.blocks fr.block = some blk0)
    (hsize0 : blk0.size = 84)
    (hwr0 : blk0.writable = fun _ => true)
    (hrt : PinnedRuntimeInvariant ctx st)
    (hfrNeErrno : fr.block ≠ Sealean.Extern.errnoBlock)
    (hfrNeGlob : ∀ g ∈ st.globals, g.block ≠ fr.block)
    (hfrNeStr : ∀ p ∈ st.strings, p.2 ≠ fr.block)
    (hlocM : fr.local? "m" = some { off := 32, ty := .ptr (.record "map_range" 24 8) })
    (hlocArgv : fr.local? "argv" = some { off := 16, ty := .ptr (.ptr .i8) })
    (hlocI : fr.local? "i" = some { off := 40, ty := .i32 })
    (hloadM : loadScalar st.obj { block := fr.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff))
    (hloadArgv : loadScalar st.obj { block := fr.block, off := 16 }
      (.ptr (.ptr .i8)) = .ok (.ptr argvBlk 0))
    (hloadI : loadScalar st.obj { block := fr.block, off := 40 } .i32 =
      .ok (.int (i : Int)))
    (hi1 : (i : Int) < (2 : Int) ^ 31)
    (hik : (i : Int) + (2 : Int) < (2 : Int) ^ 31)
    (hargvBlk : st.obj.mem.blocks argvBlk = some argvAlloc)
    (hargvBound : 8 * (i + 2) ≤ argvAlloc.size)
    (hargvLoad : loadScalar st.obj { block := argvBlk, off := 8 * (i + 2) }
      (.ptr .i8) = .ok (.ptr strBlk strOff))
    (hCString : CStringAt st.obj.mem strBlk strOff sbytes)
    (hargvNeF : argvBlk ≠ fr.block)
    (hstrNeF : strBlk ≠ fr.block)
    (hmapBlk : st.obj.mem.blocks mapBlk = some mapAlloc)
    (hmapBound : mapOff + 16 + 8 ≤ mapAlloc.size)
    (hmapAlign : (mapOff + 16) % 8 = 0)
    (hmapCan : mapAlloc.canWrite (mapOff + 16) 8 = true)
    (hloadL : loadScalar st.obj { block := mapBlk, off := mapOff + 8 } .u64 =
      .ok (.int l))
    (hloadU : loadScalar st.obj { block := mapBlk, off := mapOff } .u64 =
      .ok (.int u))
    (hl0 : 0 ≤ l) (hl1 : l < (2 : Int) ^ 64)
    (hu0 : 0 ≤ u) (hu1 : u < (2 : Int) ^ 64)
    (hmapNeErrno : mapBlk ≠ Sealean.Extern.errnoBlock)
    (hmapNeF : mapBlk ≠ fr.block)
    (hmapNeGlob : ∀ g ∈ st.globals, g.block ≠ mapBlk)
    (hmapNeStr : ∀ p ∈ st.strings, p.2 ≠ mapBlk)
    (next : Nat)
    (hcode : gmrCode[46]? = some (.jumpIfFalse (gmrJfCond 46) next))
    (last : Option Val) :
    ∃ (st' : WState) (zs : Int),
      runInstrsWith ctx o (machineAt ctx o (d + 3)) (f + 44) gmrCode 46 last st =
        runInstrsWith ctx o (machineAt ctx o (d + 3)) (f + 43) gmrCode
          (if decide (zs ≠ 0) then 46 + 1 else next) last st' ∧
      st'.frames = st.frames ∧
      loadScalar st'.obj { block := fr.block, off := 80 } .i32 = .ok (.int zs) ∧
      PinnedRuntimeInvariant ctx st' ∧
      A2iPostMap mapAlloc st'.obj mapBlk mapOff 16 ∧
      A2iPreserve st st' fr.block mapBlk mapOff 16 := by
  obtain ⟨st', zs, hev, hframes', hstatus, hrt', hpostMap, hpres⟩ :=
    gmr_eval_a2i46_cond ctx o d ranges f i hd hsel hext hprof hfuel
      st fr rest blk0 mapBlk mapOff mapAlloc argvBlk argvAlloc strBlk strOff sbytes l u
      hframes hunit hcursor hblk0 hsize0 hwr0 hrt hfrNeErrno hfrNeGlob hfrNeStr
      hlocM hlocArgv hlocI hloadM hloadArgv hloadI hi1 hik hargvBlk hargvBound hargvLoad
      hCString hargvNeF hstrNeF hmapBlk hmapBound hmapAlign hmapCan hloadL hloadU
      hl0 hl1 hu0 hu1 hmapNeErrno hmapNeF hmapNeGlob hmapNeStr
  refine ⟨st', zs, ?_, hframes', hstatus, hrt', hpostMap, hpres⟩
  exact gmr_run_a2i_jf_step ctx o (machineAt ctx o (d + 3)) (f + 43) 46 next
    last st st' zs hcode hev

/-! ## C9 loop invariant, condition branch, exit path and induction -/

private def gmrLoopCondExpr : TExpr :=
  TExpr.binary TBOp.lt
    (TExpr.ident "i" IdentKind.local CTy.i32)
    (TExpr.binary TBOp.mul (TExpr.ident "ranges" IdentKind.local CTy.i32)
      (TExpr.intConst 3 CTy.i32) CTy.i32)
    CTy.i32

private theorem gmr_at_26_exact :
    gmrCode[26]? = some (.jumpIfFalse gmrLoopCondExpr 59) := by rfl

private theorem gmr_at_28_exact :
    gmrCode[28]? = some (.jumpIfFalse (gmrJfCond 28) 36) := by rfl

private theorem gmr_at_37_exact :
    gmrCode[37]? = some (.jumpIfFalse (gmrJfCond 37) 45) := by rfl

private theorem gmr_at_46_exact :
    gmrCode[46]? = some (.jumpIfFalse (gmrJfCond 46) 54) := by rfl

private theorem gmr_applyBin_mul_i32 (obj : ObjMem) (a b : Int)
    (hloa : -((2 : Int) ^ 31) ≤ a) (hhia : a < (2 : Int) ^ 31)
    (hlob : -((2 : Int) ^ 31) ≤ b) (hhib : b < (2 : Int) ^ 31)
    (hp0 : -((2 : Int) ^ 31) ≤ a * b) (hp1 : a * b < (2 : Int) ^ 31) :
    applyBin obj .mul .i32 .i32 .i32 (.int a) (.int b) =
      .ok (.int (Val.normalize 32 (a * b))) := by
  have hconvA : CTy.convert .i32 (.int a) =
      .ok (.int (Val.normalize 32 a)) := rfl
  have hconvB : CTy.convert .i32 (.int b) =
      .ok (.int (Val.normalize 32 b)) := rfl
  have hsa : Val.signedValue 32 (Val.normalize 32 a) = a :=
    probe_signedValue_32 hloa hhia
  have hsb : Val.signedValue 32 (Val.normalize 32 b) = b :=
    probe_signedValue_32 hlob hhib
  have hia : Ty.i32.interpret (Val.normalize 32 a) = a := by
    rw [probe_ty_interpret_i32]
    exact hsa
  have hib : Ty.i32.interpret (Val.normalize 32 b) = b := by
    rw [probe_ty_interpret_i32]
    exact hsb
  have hfits : Val.fitsSigned 32 (a * b) = true := by
    unfold Val.fitsSigned Val.signedMin Val.signedMax
    have hpow31 : (2 : Int) ^ 31 = 2147483648 := by decide
    have hle2 : a * b ≤ (2 : Int) ^ 31 - 1 := by omega
    simp only [decide_eq_true_eq]
    exact ⟨hp0, hle2⟩
  have harith :
      Val.arith .i32 .mul (.int (Val.normalize 32 a)) (.int (Val.normalize 32 b)) =
        .ok (.int (Val.normalize 32 (a * b))) := by
    unfold Val.arith
    have hbw : Ty.bitWidth .i32 = 32 := rfl
    simp only [hbw, hia, hib, Val.ofSigned]
    have hs : Ty.i32.isSigned = true := rfl
    simp only [hs, if_true, hfits, if_true]
  simp only [applyBin, CTy.isPointer, Bool.false_eq_true, false_or, or_self,
    ite_false, arithOpOf, hconvA, hconvB, CTy.toTy]
  exact harith

private theorem gmr_eval_loop_cond
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (st : WState)
    (fr : Frame) (ranges k : Nat)
    (hframe : st.frames.head? = some fr)
    (hlocI : fr.local? "i" = some { off := 40, ty := .i32 })
    (hlocR : fr.local? "ranges" = some { off := 8, ty := .i32 })
    (hloadI : loadScalar st.obj { block := fr.block, off := 40 } .i32 =
      .ok (.int (3 * (k : Int))))
    (hloadR : loadScalar st.obj { block := fr.block, off := 8 } .i32 =
      .ok (.int (ranges : Int)))
    (hk : k ≤ ranges)
    (hbound : 3 * (ranges : Int) < (2 : Int) ^ 31) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 7) gmrLoopCondExpr st =
      .ok (st, .normal,
        some (.int (if 3 * (k : Int) < 3 * (ranges : Int) then 1 else 0))) := by
  have hiVal : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 6)
      (TExpr.ident "i" IdentKind.local CTy.i32) st =
      .ok (st, .normal, some (.int (3 * (k : Int)))) :=
    gmr_eval_local_i32 ctx h (fuel + 5) "i" st fr
      { off := 40, ty := .i32 } (3 * (k : Int)) hframe hlocI hloadI
  have hRVal : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 5)
      (TExpr.ident "ranges" IdentKind.local CTy.i32) st =
      .ok (st, .normal, some (.int (ranges : Int))) :=
    gmr_eval_local_i32 ctx h (fuel + 4) "ranges" st fr
      { off := 8, ty := .i32 } (ranges : Int) hframe hlocR hloadR
  have hCVal : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 5)
      (TExpr.intConst 3 CTy.i32) st =
      .ok (st, .normal, some (.int 3)) := by
    have h3 := gmr_eval_intConst_i32_apply ctx h (fuel + 4) 3 st
    have hn : Val.normalize 32 (3 : Int) = 3 := by decide
    rwa [hn] at h3
  have hpow31 : (2 : Int) ^ 31 = 2147483648 := by decide
  have hpow32 : (2 : Int) ^ 32 = 4294967296 := by decide
  have hr0 : 0 ≤ (ranges : Int) := Int.natCast_nonneg ranges
  have hr1 : (ranges : Int) < (2 : Int) ^ 31 := by omega
  have h30 : 0 ≤ (3 : Int) := by decide
  have h31 : (3 : Int) < (2 : Int) ^ 31 := by decide
  have hrprod0 : 0 ≤ (ranges : Int) * 3 := by
    rw [Int.mul_comm]
    omega
  have hrprod1 : (ranges : Int) * 3 < (2 : Int) ^ 31 := by
    rw [Int.mul_comm]
    exact hbound
  have hmulBin : applyBin st.obj .mul .i32 .i32 .i32 (.int (ranges : Int)) (.int 3) =
      .ok (.int (3 * (ranges : Int))) := by
    have hm := gmr_applyBin_mul_i32 st.obj (ranges : Int) 3
      (by omega) hr1 (by omega) h31 (by omega) hrprod1
    have hn : Val.normalize 32 ((ranges : Int) * 3) = 3 * (ranges : Int) := by
      rw [show (ranges : Int) * 3 = 3 * (ranges : Int) from Int.mul_comm _ _]
      have h0 : 0 ≤ 3 * (ranges : Int) := by omega
      have h1 : 3 * (ranges : Int) < (2 : Int) ^ 32 := by
        have h32 : (2 : Int) ^ 32 = 4294967296 := by decide
        omega
      exact probe_val_normalize_i32_of_nonneg h0 h1
    simpa [hn] using hm
  have hinMul : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 6)
      (TExpr.binary TBOp.mul (TExpr.ident "ranges" IdentKind.local CTy.i32)
        (TExpr.intConst 3 CTy.i32) CTy.i32) st =
      .ok (st, .normal, some (.int (3 * (ranges : Int)))) :=
    s0_evalExpr_binary_apply ctx h (fuel + 5) .mul
      (TExpr.ident "ranges" IdentKind.local CTy.i32)
      (TExpr.intConst 3 CTy.i32) CTy.i32
      st st st (.int (ranges : Int)) (.int 3) (.int (3 * (ranges : Int)))
      (by decide) hRVal hCVal hmulBin
  have hik0 : -((2 : Int) ^ 31) ≤ 3 * (k : Int) := by
    have h0 : 0 ≤ 3 * (k : Int) := by
      have hk0 : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
      omega
    omega
  have hik1 : 3 * (k : Int) < (2 : Int) ^ 31 := by
    have hk' : (k : Int) ≤ (ranges : Int) := by exact_mod_cast hk
    omega
  have hir0 : -((2 : Int) ^ 31) ≤ 3 * (ranges : Int) := by
    have h0 : 0 ≤ 3 * (ranges : Int) := by omega
    omega
  have hir1 : 3 * (ranges : Int) < (2 : Int) ^ 31 := hbound
  have hltBin : applyBin st.obj .lt .i32 .i32 .i32
      (.int (3 * (k : Int))) (.int (3 * (ranges : Int))) =
      .ok (.int (if 3 * (k : Int) < 3 * (ranges : Int) then 1 else 0)) :=
    gmr_applyBin_lt_i32 st.obj _ _ hik0 hik1 hir0 hir1
  exact s0_evalExpr_binary_apply ctx h (fuel + 6) .lt
    (TExpr.ident "i" IdentKind.local CTy.i32)
    (TExpr.binary TBOp.mul (TExpr.ident "ranges" IdentKind.local CTy.i32)
      (TExpr.intConst 3 CTy.i32) CTy.i32) CTy.i32
    st st st (.int (3 * (k : Int))) (.int (3 * (ranges : Int)))
    (.int (if 3 * (k : Int) < 3 * (ranges : Int) then 1 else 0))
    (by decide) hiVal hinMul hltBin

private structure GmrLoopInv
    (ctx : ExecCtx) (ranges : Nat)
    (fr : Frame) (rest : List Frame) (blk0 : Alloc)
    (mapBlk argvBlk : Block) (mapOff : Offset)
    (mapAlloc argvAlloc : Alloc) (k : Nat) (st : WState) : Prop where
  frames : st.frames = fr :: rest
  unit : fr.unit = "idmapping"
  cursor : fr.cursor = 44
  frameShape : ∃ blk : Alloc, st.obj.mem.blocks fr.block = some blk ∧
    blk.size = 84 ∧ blk.writable = (fun _ => true)
  runtime : PinnedRuntimeInvariant ctx st
  frameNeErrno : fr.block ≠ Sealean.Extern.errnoBlock
  frameNeGlob : ∀ g ∈ st.globals, g.block ≠ fr.block
  frameNeStr : ∀ p ∈ st.strings, p.2 ≠ fr.block
  locM : fr.local? "m" = some { off := 32, ty := .ptr (.record "map_range" 24 8) }
  locArgv : fr.local? "argv" = some { off := 16, ty := .ptr (.ptr .i8) }
  locI : fr.local? "i" = some { off := 40, ty := .i32 }
  locMappings : fr.local? "mappings" =
    some { off := 24, ty := .ptr (.record "map_range" 24 8) }
  locRanges : fr.local? "ranges" = some { off := 8, ty := .i32 }
  loadM : loadScalar st.obj { block := fr.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk (mapOff + 24 * k))
  loadArgv : loadScalar st.obj { block := fr.block, off := 16 }
      (.ptr (.ptr .i8)) = .ok (.ptr argvBlk 0)
  loadI : loadScalar st.obj { block := fr.block, off := 40 } .i32 =
    .ok (.int (3 * (k : Int)))
  loadMappings : loadScalar st.obj { block := fr.block, off := 24 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff)
  loadRanges : loadScalar st.obj { block := fr.block, off := 8 } .i32 =
    .ok (.int (ranges : Int))
  kLe : k ≤ ranges
  mapOffZero : mapOff = 0
  overflowBound : 3 * (ranges : Int) < (2 : Int) ^ 31
  mapShape : ∃ blk : Alloc, st.obj.mem.blocks mapBlk = some blk ∧
    blk.size = 24 * ranges ∧ blk.canWrite 0 (24 * ranges) = true
  curBound8 : k < ranges → mapOff + 24 * k + 8 ≤ 24 * ranges
  curBound16 : k < ranges → mapOff + 24 * k + 16 ≤ 24 * ranges
  curBound24 : k < ranges → mapOff + 24 * k + 24 ≤ 24 * ranges
  curAlign0 : (mapOff + 24 * k) % 8 = 0
  curAlign8 : (mapOff + 24 * k + 8) % 8 = 0
  curAlign16 : (mapOff + 24 * k + 16) % 8 = 0
  mapNeErrno : mapBlk ≠ Sealean.Extern.errnoBlock
  mapNeFrame : mapBlk ≠ fr.block
  mapNeGlob : ∀ g ∈ st.globals, g.block ≠ mapBlk
  mapNeStr : ∀ p ∈ st.strings, p.2 ≠ mapBlk
  mapBlkNeArgv : mapBlk ≠ argvBlk
  argvShape : ∃ blk : Alloc, st.obj.mem.blocks argvBlk = some blk ∧
    8 * (3 * ranges) ≤ blk.size
  argvNeErrno : argvBlk ≠ Sealean.Extern.errnoBlock
  argvNeFrame : argvBlk ≠ fr.block
  argvNeMap : argvBlk ≠ mapBlk
  /- Disjointness from the frame, errno cell and map block is kept because map
  writes and status-cell writes read it; admission constrains argv string
  pointers by their pointers and contents, not by argvBlk identity. -/
  argvRows : ∀ j : Nat, k ≤ j → j < ranges →
    (∃ (sb : Block) (so : Offset) (sbytes : List UInt8),
      loadScalar st.obj { block := argvBlk, off := 8 * (3 * j) } (.ptr .i8) =
        .ok (.ptr sb so) ∧
      CStringAt st.obj.mem sb so sbytes ∧
      sb ≠ fr.block ∧ sb ≠ Sealean.Extern.errnoBlock ∧ sb ≠ mapBlk) ∧
    (∃ (sb : Block) (so : Offset) (sbytes : List UInt8),
      loadScalar st.obj { block := argvBlk, off := 8 * (3 * j + 1) } (.ptr .i8) =
        .ok (.ptr sb so) ∧
      CStringAt st.obj.mem sb so sbytes ∧
      sb ≠ fr.block ∧ sb ≠ Sealean.Extern.errnoBlock ∧ sb ≠ mapBlk) ∧
    (∃ (sb : Block) (so : Offset) (sbytes : List UInt8),
      loadScalar st.obj { block := argvBlk, off := 8 * (3 * j + 2) } (.ptr .i8) =
        .ok (.ptr sb so) ∧
      CStringAt st.obj.mem sb so sbytes ∧
      sb ≠ fr.block ∧ sb ≠ Sealean.Extern.errnoBlock ∧ sb ≠ mapBlk)
  zeroFrom : ∀ j : Nat, k < j → j < ranges →
    loadScalar st.obj { block := mapBlk, off := mapOff + 24 * j } .u64 =
      .ok (.int 0) ∧
    loadScalar st.obj { block := mapBlk, off := mapOff + 24 * j + 8 } .u64 =
      .ok (.int 0) ∧
    loadScalar st.obj { block := mapBlk, off := mapOff + 24 * j + 16 } .u64 =
      .ok (.int 0)
  exitMappings : ∃ (ls : List (String × LocalVal)) (cur : Offset)
      (scRest : List (List (String × LocalVal) × Offset)),
      fr.scopes = (ls, cur) :: scRest ∧
      ({ fr with scopes := scRest, locals := ls, cursor := cur } : Frame).local? "mappings" =
        some { off := 24, ty := .ptr (.record "map_range" 24 8) }

private def gmrRestoreScope (f : Frame) : Frame :=
  match f.scopes with
  | [] => f
  | (ls, cur) :: rest => { f with scopes := rest, locals := ls, cursor := cur }

private theorem gmr_loop_cond_step
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine)
    (ranges : Nat) (fr : Frame) (rest : List Frame) (blk0 : Alloc)
    (mapBlk argvBlk : Block) (mapOff : Offset)
    (mapAlloc argvAlloc : Alloc) (k : Nat) (st : WState)
    (hinv : GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc k st)
    (fuel : Nat) (last : Option Val) :
    runInstrsWith ctx o m (fuel + 9) gmrCode 25 last st =
      runInstrsWith ctx o m (fuel + 7) gmrCode
        (if decide (3 * (k : Int) < 3 * (ranges : Int)) then 27 else 59)
        last st := by
  have hframe : st.frames.head? = some fr := by
    rw [hinv.frames]; rfl
  have hev := gmr_eval_loop_cond ctx (machineHooks m) fuel st fr ranges k
    hframe hinv.locI hinv.locRanges hinv.loadI hinv.loadRanges hinv.kLe
    hinv.overflowBound
  have hb : truthyM (.int (if 3 * (k : Int) < 3 * (ranges : Int)
      then 1 else 0)) st =
      .ok (st, .normal, some (decide (3 * (k : Int) < 3 * (ranges : Int)))) := by
    rw [gmr_truthy_int]
    have hdec :
        decide ((if 3 * (k : Int) < 3 * (ranges : Int)
          then (1 : Int) else 0) ≠ 0) =
        decide (3 * (k : Int) < 3 * (ranges : Int)) := by
      by_cases hh : 3 * (k : Int) < 3 * (ranges : Int)
      · simp [hh]
      · simp [hh]
    rw [hdec]
    exact totality_evalM_pure_apply _ st
  have hstep26 : runInstrsWith ctx o m (fuel + 8) gmrCode 26 last st =
      runInstrsWith ctx o m (fuel + 7) gmrCode
        (if decide (3 * (k : Int) < 3 * (ranges : Int)) then 27 else 59)
        last st := by
    have h := gmr_run_jumpIfFalse ctx o m (fuel + 7) gmrCode 26 last st st
      gmrLoopCondExpr 59
      (.int (if 3 * (k : Int) < 3 * (ranges : Int) then 1 else 0))
      (decide (3 * (k : Int) < 3 * (ranges : Int)))
      gmr_at_26_exact hev hb
    simpa using h
  have hstep25 : runInstrsWith ctx o m (fuel + 9) gmrCode 25 last st =
      runInstrsWith ctx o m (fuel + 8) gmrCode 26 last st := by
    have h := gmr_run_nop ctx o m (fuel + 8) gmrCode 25 last st gmr_at_25
    simpa using h
  rw [hstep25, hstep26]

private theorem gmr_loop_exit_run
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine)
    (ranges : Nat) (fr : Frame) (rest : List Frame) (blk0 : Alloc)
    (mapBlk argvBlk : Block) (mapOff : Offset)
    (mapAlloc argvAlloc : Alloc) (k : Nat) (st : WState)
    (hinv : GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc k st)
    (hk : k = ranges)
    (fuel : Nat) (last : Option Val) :
    ∃ st60 : WState,
      runInstrsWith ctx o m (fuel + 9) gmrCode 25 last st =
        .ok (st60, .ret (some (.ptr mapBlk mapOff)), none) ∧
      st60 = updateTop st gmrRestoreScope ∧
      st60.obj = st.obj ∧
      ∃ fr60 : Frame, st60.frames = fr60 :: rest ∧ fr60.block = fr.block ∧
        fr60.local? "mappings" =
          some { off := 24, ty := .ptr (.record "map_range" 24 8) } := by
  have hframe : st.frames.head? = some fr := by
    rw [hinv.frames]; rfl
  have hev := gmr_eval_loop_cond ctx (machineHooks m) fuel st fr ranges k
    hframe hinv.locI hinv.locRanges hinv.loadI hinv.loadRanges hinv.kLe
    hinv.overflowBound
  have hcondFalse :
      ¬ 3 * (k : Int) < 3 * (ranges : Int) := by
    rw [hk]
    exact Int.lt_irrefl _
  have hev0 : Sealean.C.Source.Admission.evalExpr ctx (machineHooks m) (fuel + 7)
      gmrLoopCondExpr st = .ok (st, .normal, some (.int 0)) := by
    have h := hev
    have hv : (if 3 * (k : Int) < 3 * (ranges : Int)
        then (1 : Int) else 0) = 0 := by
      by_cases hc : 3 * (k : Int) < 3 * (ranges : Int)
      · exact absurd hc hcondFalse
      · rw [if_neg hc]
    rw [hv] at h
    exact h
  have hb0 : truthyM (.int 0) st = .ok (st, .normal, some false) := by
    rw [gmr_truthy_int]
    have : decide ((0 : Int) ≠ 0) = false := by decide
    rw [this]
    exact totality_evalM_pure_apply false st
  have hstep25 : runInstrsWith ctx o m (fuel + 9) gmrCode 25 last st =
      runInstrsWith ctx o m (fuel + 8) gmrCode 26 last st := by
    have h := gmr_run_nop ctx o m (fuel + 8) gmrCode 25 last st gmr_at_25
    simpa using h
  have hstep26 : runInstrsWith ctx o m (fuel + 8) gmrCode 26 last st =
      runInstrsWith ctx o m (fuel + 7) gmrCode 59 last st := by
    have h := gmr_run_jumpIfFalse ctx o m (fuel + 7) gmrCode 26 last st st
      gmrLoopCondExpr 59 (.int 0) false gmr_at_26_exact hev0 hb0
    simpa using h
  have hstep59 : runInstrsWith ctx o m (fuel + 7) gmrCode 59 last st =
      runInstrsWith ctx o m (fuel + 6) gmrCode 60 last st := by
    have h := gmr_run_nop ctx o m (fuel + 6) gmrCode 59 last st gmr_at_59
    simpa using h
  have hstep60 : runInstrsWith ctx o m (fuel + 6) gmrCode 60 last st =
      runInstrsWith ctx o m (fuel + 5) gmrCode 61 last
        (updateTop st gmrRestoreScope) := by
    have h := gmr_run_exitScope ctx o m (fuel + 5) gmrCode 60 last st gmr_at_60
    change runInstrsWith ctx o m (fuel + 5 + 1) gmrCode 60 last st =
      runInstrsWith ctx o m (fuel + 5) gmrCode 61 last
        (updateTop st (fun f : Frame => match f.scopes with
          | [] => f
          | (ls, cur) :: rest => { f with scopes := rest, locals := ls, cursor := cur }))
    exact h
  let st60 : WState := updateTop st gmrRestoreScope
  obtain ⟨ls, cur, scRest, hscopes, hloc60⟩ := hinv.exitMappings
  let fr60 : Frame := { fr with scopes := scRest, locals := ls, cursor := cur }
  have hrestore : gmrRestoreScope fr = fr60 := by
    simp [gmrRestoreScope, hscopes, fr60]
  have hst60 : st60 = { st with frames := fr60 :: rest } := by
    dsimp [st60]
    rw [updateTop, hinv.frames]
    dsimp only
    rw [hrestore]
  have hframe60 : st60.frames.head? = some fr60 := by
    rw [hst60]; rfl
  have hobj60 : st60.obj = st.obj := by
    simp [st60, updateTop, hinv.frames]
  have hload60 : loadScalar st60.obj { block := fr60.block, off := 24 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk mapOff) := by
    rw [hobj60]
    have hb : fr60.block = fr.block := rfl
    rw [hb]
    exact hinv.loadMappings
  let eRet : TExpr := .ident "mappings" .local (.ptr (.record "map_range" 24 8))
  have hevalRet : Sealean.C.Source.Admission.evalExpr ctx (machineHooks m) (fuel + 4)
      eRet st60 = .ok (st60, .normal, some (.ptr mapBlk mapOff)) := by
    have hloc60' : fr60.local? "mappings" =
        some { off := 24, ty := .ptr (.record "map_range" 24 8) } := by
      simpa [fr60] using hloc60
    have hscalar :
        (CTy.ptr (.record "map_range" 24 8)).isScalar = true := by decide
    have hcty :
        ctyToOTy? (CTy.ptr (.record "map_range" 24 8)) =
          some (.ptr (.record "map_range" 24 8)) := by rfl
    exact gmr_eval_local_scalar ctx (machineHooks m) (fuel + 3) "mappings"
      (.ptr (.record "map_range" 24 8)) st60 fr60
      { off := 24, ty := .ptr (.record "map_range" 24 8) }
      (.ptr mapBlk mapOff) (.ptr (.record "map_range" 24 8))
      hframe60 hloc60' hscalar hcty hload60
  have hstep61 : runInstrsWith ctx o m (fuel + 5) gmrCode 61 last st60 =
      .ok (st60, .ret (some (.ptr mapBlk mapOff)), none) := by
    have hcode : gmrCode[61]? = some (.ret (some eRet)) := by rfl
    have h := totality_runInstrsWith_ret_some ctx o m (fuel + 4) gmrCode 61
      last eRet hcode
    rw [h]
    rw [totality_evalM_bind_apply]
    unfold EvalM.bind
    rw [hevalRet]
    dsimp only
    exact totality_evalM_ret_apply (some (.ptr mapBlk mapOff)) st60
  have hchain :
      runInstrsWith ctx o m (fuel + 9) gmrCode 25 last st =
        .ok (st60, .ret (some (.ptr mapBlk mapOff)), none) := by
    rw [hstep25, hstep26, hstep59, hstep60, hstep61]
  refine ⟨st60, hchain, ?_, hobj60, fr60, ?_, rfl, ?_⟩
  · rfl
  · rw [hst60]
  · simpa [fr60] using hloc60

private theorem gmrLoopInv_map_canWrite
    (ctx : ExecCtx) (ranges : Nat)
    (fr : Frame) (rest : List Frame) (blk0 : Alloc)
    (mapBlk argvBlk : Block) (mapOff : Offset)
    (mapAlloc argvAlloc : Alloc) (k : Nat) (st : WState)
    (hinv : GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc k st) (off : Nat) (hbound : off + 8 ≤ 24 * ranges) :
    ∀ blk : Alloc, st.obj.mem.blocks mapBlk = some blk →
      blk.canWrite off 8 = true := by
  intro blk hblk
  rcases hinv.mapShape with ⟨blk0', hblk0', _, hcan⟩
  have hEq : blk0' = blk := Option.some.inj (hblk0'.symm.trans hblk)
  rw [show blk = blk0' from hEq.symm]
  unfold Alloc.canWrite at hcan ⊢
  apply List.all_eq_true.mpr
  intro i hi
  have hi' : i < 8 := List.mem_range.mp hi
  have hoff : off + i < 24 * ranges := by omega
  have hall := List.all_eq_true.mp hcan
  have h := hall (off + i) (List.mem_range.mpr hoff)
  simpa using h

private theorem gmr_loop_a2i28_step
    (ctx : ExecCtx) (o : ExternOracle) (d ranges f : Nat)
    (fr : Frame) (rest : List Frame) (blk0 : Alloc)
    (mapBlk argvBlk : Block) (mapOff : Offset)
    (mapAlloc argvAlloc : Alloc) (k : Nat) (st : WState)
    (hinv : GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc k st)
    (hk : k < ranges) (hd : 2 ≤ d) (hsel : SelectedBodiesPinned ctx)
    (hext : PinnedExternContract o)
    (hprof : PinnedProfileContract ctx o ranges)
    (hfuel : pinnedProfileFuel ranges ≤ f + 30)
    (strBlk : Block) (strOff : Offset) (sbytes : List UInt8)
    (hargvLoad : loadScalar st.obj { block := argvBlk, off := 8 * (3 * k) }
      (.ptr .i8) = .ok (.ptr strBlk strOff))
    (hCString : CStringAt st.obj.mem strBlk strOff sbytes)
    (hstrNeF : strBlk ≠ fr.block)
    (last : Option Val) :
    ∃ (st' : WState) (zs : Int) (mapCur : Alloc),
      runInstrsWith ctx o (machineAt ctx o (d + 3)) (f + 44) gmrCode 28 last st =
        runInstrsWith ctx o (machineAt ctx o (d + 3)) (f + 43) gmrCode
          (if decide (zs ≠ 0) then 29 else 36) last st' ∧
      st'.frames = st.frames ∧
      loadScalar st'.obj { block := fr.block, off := 80 } .i32 = .ok (.int zs) ∧
      PinnedRuntimeInvariant ctx st' ∧
      st.obj.mem.blocks mapBlk = some mapCur ∧
      mapCur.size = 24 * ranges ∧
      mapCur.canWrite 0 (24 * ranges) = true ∧
      (∃ blkM : Alloc, st'.obj.mem.blocks mapBlk = some blkM ∧
        blkM.size = 24 * ranges ∧ blkM.canWrite 0 (24 * ranges) = true) ∧
      A2iPostMap mapCur st'.obj mapBlk (mapOff + 24 * k) 0 ∧
      A2iPreserve st st' fr.block mapBlk (mapOff + 24 * k) 0 := by
  have hpow31 : (2 : Int) ^ 31 = 2147483648 := by decide
  have hcast : ((3 * k : Nat) : Int) = 3 * (k : Int) := by
    simpa using (Int.natCast_mul 3 k)
  have hloadI : loadScalar st.obj { block := fr.block, off := 40 } .i32 =
      .ok (.int ((3 * k : Nat) : Int)) := by
    rw [hcast]; exact hinv.loadI
  have hi1 : (((3 * k : Nat) : Int) < (2 : Int) ^ 31) := by
    rw [hpow31, hcast]
    have hb : 3 * (ranges : Int) < 2147483648 := by
      rw [← hpow31]; exact hinv.overflowBound
    have hk' : (k : Int) < (ranges : Int) := Int.ofNat_lt.mpr hk
    omega
  obtain ⟨blkF, hblkF, hsizeF, hwrF⟩ := hinv.frameShape
  obtain ⟨mapCur, hmapCur, hszMap, hwrMap⟩ := hinv.mapShape
  obtain ⟨argvCur, hargvCur, hszArgv⟩ := hinv.argvShape
  have hargvBound : 8 * (3 * k) ≤ argvCur.size := by
    have hle : 3 * k ≤ 3 * ranges :=
      Nat.mul_le_mul_left 3 (Nat.le_of_lt hk)
    exact Nat.le_trans (Nat.mul_le_mul_left 8 hle) hszArgv
  have hframe : st.frames = fr :: rest := hinv.frames
  have hmapCan : mapCur.canWrite (mapOff + 24 * k) 8 = true :=
    gmrLoopInv_map_canWrite ctx ranges fr rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc k st hinv (mapOff + 24 * k)
      (by have hb := hinv.curBound8 hk; omega) mapCur hmapCur
  obtain ⟨st', zs, hrun, hframes', hstatus, hrt', hpostMap, hpres⟩ :=
    gmr_run_a2i28_jf_step ctx o d ranges f (3 * k) hd hsel hext hprof hfuel
      st fr rest blkF mapBlk (mapOff + 24 * k) mapCur
      argvBlk argvCur strBlk strOff sbytes
      hframe hinv.unit hinv.cursor hblkF hsizeF hwrF
      hinv.runtime hinv.frameNeErrno hinv.frameNeGlob hinv.frameNeStr
      hinv.locM hinv.locArgv hinv.locI hinv.loadM hinv.loadArgv hloadI hi1
      hargvCur hargvBound hargvLoad hCString hinv.argvNeFrame hstrNeF
      hmapCur (by rw [hszMap]; exact hinv.curBound8 hk) hinv.curAlign0 hmapCan
      hinv.mapNeErrno hinv.mapNeFrame hinv.mapNeGlob hinv.mapNeStr
      36 gmr_at_28_exact last
  have hshapeMap : ∃ blkM : Alloc, st'.obj.mem.blocks mapBlk = some blkM ∧
      blkM.size = 24 * ranges ∧ blkM.canWrite 0 (24 * ranges) = true := by
    rcases hpostMap with ⟨⟨blkM, hblkM, hszM, hwrM⟩, _⟩
    exact ⟨blkM, hblkM, by rw [hszM, hszMap], by unfold Alloc.canWrite; rw [hwrM]; exact hwrMap⟩
  refine ⟨st', zs, mapCur, hrun, hframes', hstatus, hrt', hmapCur, hszMap, hwrMap,
    hshapeMap, hpostMap, hpres⟩

private theorem gmr_loop_a2i37_step
    (ctx : ExecCtx) (o : ExternOracle) (d ranges f : Nat)
    (fr : Frame) (rest : List Frame) (blk0 : Alloc)
    (mapBlk argvBlk : Block) (mapOff : Offset)
    (mapAlloc argvAlloc : Alloc) (k : Nat) (st : WState)
    (hinv : GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc k st)
    (hk : k < ranges) (hd : 2 ≤ d) (hsel : SelectedBodiesPinned ctx)
    (hext : PinnedExternContract o)
    (hprof : PinnedProfileContract ctx o ranges)
    (hfuel : pinnedProfileFuel ranges ≤ f + 30)
    (strBlk : Block) (strOff : Offset) (sbytes : List UInt8)
    (hargvLoad : loadScalar st.obj { block := argvBlk, off := 8 * (3 * k + 1) }
      (.ptr .i8) = .ok (.ptr strBlk strOff))
    (hCString : CStringAt st.obj.mem strBlk strOff sbytes)
    (hstrNeF : strBlk ≠ fr.block)
    (last : Option Val) :
    ∃ (st' : WState) (zs : Int) (mapCur : Alloc),
      runInstrsWith ctx o (machineAt ctx o (d + 3)) (f + 44) gmrCode 37 last st =
        runInstrsWith ctx o (machineAt ctx o (d + 3)) (f + 43) gmrCode
          (if decide (zs ≠ 0) then 38 else 45) last st' ∧
      st'.frames = st.frames ∧
      loadScalar st'.obj { block := fr.block, off := 80 } .i32 = .ok (.int zs) ∧
      PinnedRuntimeInvariant ctx st' ∧
      st.obj.mem.blocks mapBlk = some mapCur ∧
      mapCur.size = 24 * ranges ∧
      mapCur.canWrite 0 (24 * ranges) = true ∧
      (∃ blkM : Alloc, st'.obj.mem.blocks mapBlk = some blkM ∧
        blkM.size = 24 * ranges ∧ blkM.canWrite 0 (24 * ranges) = true) ∧
      A2iPostMap mapCur st'.obj mapBlk (mapOff + 24 * k) 8 ∧
      A2iPreserve st st' fr.block mapBlk (mapOff + 24 * k) 8 := by
  have hpow31 : (2 : Int) ^ 31 = 2147483648 := by decide
  have hcast : ((3 * k : Nat) : Int) = 3 * (k : Int) := by
    simpa using (Int.natCast_mul 3 k)
  have hloadI : loadScalar st.obj { block := fr.block, off := 40 } .i32 =
      .ok (.int ((3 * k : Nat) : Int)) := by
    rw [hcast]; exact hinv.loadI
  have hi1 : (((3 * k : Nat) : Int) < (2 : Int) ^ 31) := by
    rw [hpow31, hcast]
    have hb : 3 * (ranges : Int) < 2147483648 := by
      rw [← hpow31]; exact hinv.overflowBound
    have hk' : (k : Int) < (ranges : Int) := Int.ofNat_lt.mpr hk
    omega
  have hik : (((3 * k : Nat) : Int) + 1 < (2 : Int) ^ 31) := by
    rw [hpow31, hcast]
    have hb : 3 * (ranges : Int) < 2147483648 := by
      rw [← hpow31]; exact hinv.overflowBound
    have hk' : (k : Int) + 1 ≤ (ranges : Int) := by
      exact_mod_cast Nat.succ_le_of_lt hk
    omega
  obtain ⟨blkF, hblkF, hsizeF, hwrF⟩ := hinv.frameShape
  obtain ⟨mapCur, hmapCur, hszMap, hwrMap⟩ := hinv.mapShape
  obtain ⟨argvCur, hargvCur, hszArgv⟩ := hinv.argvShape
  have hargvBound : 8 * (3 * k + 1) ≤ argvCur.size := by
    have hle : 3 * k + 1 ≤ 3 * ranges := by
      have hk1 : k + 1 ≤ ranges := Nat.succ_le_of_lt hk
      omega
    exact Nat.le_trans (Nat.mul_le_mul_left 8 hle) hszArgv
  have hmapCan : mapCur.canWrite (mapOff + 24 * k + 8) 8 = true :=
    gmrLoopInv_map_canWrite ctx ranges fr rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc k st hinv (mapOff + 24 * k + 8)
      (by have hb := hinv.curBound16 hk; omega) mapCur hmapCur
  obtain ⟨st', zs, hrun, hframes', hstatus, hrt', hpostMap, hpres⟩ :=
    gmr_run_a2i37_jf_step ctx o d ranges f (3 * k) hd hsel hext hprof hfuel
      st fr rest blkF mapBlk (mapOff + 24 * k) mapCur
      argvBlk argvCur strBlk strOff sbytes
      hinv.frames hinv.unit hinv.cursor hblkF hsizeF
      hwrF hinv.runtime hinv.frameNeErrno hinv.frameNeGlob
      hinv.frameNeStr hinv.locM hinv.locArgv hinv.locI hinv.loadM hinv.loadArgv
      hloadI hi1 hik hargvCur hargvBound hargvLoad hCString
      hinv.argvNeFrame hstrNeF hmapCur
        (by rw [hszMap]; have hb := hinv.curBound16 hk; omega) hinv.curAlign8
      hmapCan hinv.mapNeErrno hinv.mapNeFrame hinv.mapNeGlob hinv.mapNeStr
      45 gmr_at_37_exact last
  have hshapeMap : ∃ blkM : Alloc, st'.obj.mem.blocks mapBlk = some blkM ∧
      blkM.size = 24 * ranges ∧ blkM.canWrite 0 (24 * ranges) = true := by
    rcases hpostMap with ⟨⟨blkM, hblkM, hszM, hwrM⟩, _⟩
    exact ⟨blkM, hblkM, by rw [hszM, hszMap], by unfold Alloc.canWrite; rw [hwrM]; exact hwrMap⟩
  refine ⟨st', zs, mapCur, hrun, hframes', hstatus, hrt', hmapCur, hszMap, hwrMap,
    hshapeMap, hpostMap, hpres⟩

private theorem gmr_loop_a2i46_step
    (ctx : ExecCtx) (o : ExternOracle) (d ranges f : Nat)
    (fr : Frame) (rest : List Frame) (blk0 : Alloc)
    (mapBlk argvBlk : Block) (mapOff : Offset)
    (mapAlloc argvAlloc : Alloc) (k : Nat) (st : WState)
    (hinv : GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc k st)
    (hk : k < ranges) (hd : 2 ≤ d) (hsel : SelectedBodiesPinned ctx)
    (hext : PinnedExternContract o)
    (hprof : PinnedProfileContract ctx o ranges)
    (hfuel : pinnedProfileFuel ranges ≤ f + 30)
    (strBlk : Block) (strOff : Offset) (sbytes : List UInt8)
    (hargvLoad : loadScalar st.obj { block := argvBlk, off := 8 * (3 * k + 2) }
      (.ptr .i8) = .ok (.ptr strBlk strOff))
    (hCString : CStringAt st.obj.mem strBlk strOff sbytes)
    (hstrNeF : strBlk ≠ fr.block)
    (l u : Int)
    (hloadL : loadScalar st.obj { block := mapBlk, off := mapOff + 24 * k + 8 } .u64 =
      .ok (.int l))
    (hloadU : loadScalar st.obj { block := mapBlk, off := mapOff + 24 * k } .u64 =
      .ok (.int u))
    (hl0 : 0 ≤ l) (hl1 : l < (2 : Int) ^ 64)
    (hu0 : 0 ≤ u) (hu1 : u < (2 : Int) ^ 64)
    (last : Option Val) :
    ∃ (st' : WState) (zs : Int) (mapCur : Alloc),
      runInstrsWith ctx o (machineAt ctx o (d + 3)) (f + 44) gmrCode 46 last st =
        runInstrsWith ctx o (machineAt ctx o (d + 3)) (f + 43) gmrCode
          (if decide (zs ≠ 0) then 47 else 54) last st' ∧
      st'.frames = st.frames ∧
      loadScalar st'.obj { block := fr.block, off := 80 } .i32 = .ok (.int zs) ∧
      PinnedRuntimeInvariant ctx st' ∧
      st.obj.mem.blocks mapBlk = some mapCur ∧
      mapCur.size = 24 * ranges ∧
      mapCur.canWrite 0 (24 * ranges) = true ∧
      (∃ blkM : Alloc, st'.obj.mem.blocks mapBlk = some blkM ∧
        blkM.size = 24 * ranges ∧ blkM.canWrite 0 (24 * ranges) = true) ∧
      A2iPostMap mapCur st'.obj mapBlk (mapOff + 24 * k) 16 ∧
      A2iPreserve st st' fr.block mapBlk (mapOff + 24 * k) 16 := by
  have hpow31 : (2 : Int) ^ 31 = 2147483648 := by decide
  have hcast : ((3 * k : Nat) : Int) = 3 * (k : Int) := by
    simpa using (Int.natCast_mul 3 k)
  have hloadI : loadScalar st.obj { block := fr.block, off := 40 } .i32 =
      .ok (.int ((3 * k : Nat) : Int)) := by
    rw [hcast]; exact hinv.loadI
  have hi1 : (((3 * k : Nat) : Int) < (2 : Int) ^ 31) := by
    rw [hpow31, hcast]
    have hb : 3 * (ranges : Int) < 2147483648 := by
      rw [← hpow31]; exact hinv.overflowBound
    have hk' : (k : Int) < (ranges : Int) := Int.ofNat_lt.mpr hk
    omega
  have hik : (((3 * k : Nat) : Int) + 2 < (2 : Int) ^ 31) := by
    rw [hpow31, hcast]
    have hb : 3 * (ranges : Int) < 2147483648 := by
      rw [← hpow31]; exact hinv.overflowBound
    have hk2 : (k : Int) + 1 ≤ (ranges : Int) := by
      exact_mod_cast Nat.succ_le_of_lt hk
    omega
  obtain ⟨blkF, hblkF, hsizeF, hwrF⟩ := hinv.frameShape
  obtain ⟨mapCur, hmapCur, hszMap, hwrMap⟩ := hinv.mapShape
  obtain ⟨argvCur, hargvCur, hszArgv⟩ := hinv.argvShape
  have hargvBound : 8 * (3 * k + 2) ≤ argvCur.size := by
    have hle : 3 * k + 2 ≤ 3 * ranges := by
      have hk1 : k + 1 ≤ ranges := Nat.succ_le_of_lt hk
      omega
    exact Nat.le_trans (Nat.mul_le_mul_left 8 hle) hszArgv
  have hmapCan : mapCur.canWrite (mapOff + 24 * k + 16) 8 = true :=
    gmrLoopInv_map_canWrite ctx ranges fr rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc k st hinv (mapOff + 24 * k + 16)
      (by have hb := hinv.curBound24 hk; omega) mapCur hmapCur
  obtain ⟨st', zs, hrun, hframes', hstatus, hrt', hpostMap, hpres⟩ :=
    gmr_run_a2i46_jf_step ctx o d ranges f (3 * k) hd hsel hext hprof hfuel
      st fr rest blkF mapBlk (mapOff + 24 * k) mapCur
      argvBlk argvCur strBlk strOff sbytes l u
      hinv.frames hinv.unit hinv.cursor hblkF hsizeF
      hwrF hinv.runtime hinv.frameNeErrno hinv.frameNeGlob
      hinv.frameNeStr hinv.locM hinv.locArgv hinv.locI hinv.loadM hinv.loadArgv
      hloadI hi1 hik hargvCur hargvBound hargvLoad hCString
      hinv.argvNeFrame hstrNeF hmapCur
        (by rw [hszMap]; have hb := hinv.curBound24 hk; omega) hinv.curAlign16
      hmapCan hloadL hloadU hl0 hl1 hu0 hu1 hinv.mapNeErrno hinv.mapNeFrame
      hinv.mapNeGlob hinv.mapNeStr 54 gmr_at_46_exact last
  have hshapeMap : ∃ blkM : Alloc, st'.obj.mem.blocks mapBlk = some blkM ∧
      blkM.size = 24 * ranges ∧ blkM.canWrite 0 (24 * ranges) = true := by
    rcases hpostMap with ⟨⟨blkM, hblkM, hszM, hwrM⟩, _⟩
    exact ⟨blkM, hblkM, by rw [hszM, hszMap], by unfold Alloc.canWrite; rw [hwrM]; exact hwrMap⟩
  refine ⟨st', zs, mapCur, hrun, hframes', hstatus, hrt', hmapCur, hszMap, hwrMap,
    hshapeMap, hpostMap, hpres⟩

/-- After the `upper` (offset 0) and `lower` (offset 8) writes of one loop
iteration, the upper field written first survives the lower write, and both
fields load their normalized `u64` writes with the map-block shape intact. -/
private theorem gmr_map_fields_after_upper_lower
    (st st1 st2 : WState) (fb mapBlk : Block) (base : Offset)
    (mapAlloc1 mapAlloc2 : Alloc)
    (h1pres : A2iPreserve st st1 fb mapBlk base 0)
    (h1post : A2iPostMap mapAlloc1 st1.obj mapBlk base 0)
    (h2pres : A2iPreserve st1 st2 fb mapBlk base 8)
    (h2post : A2iPostMap mapAlloc2 st2.obj mapBlk base 8) :
    ∃ u l : Int,
      loadScalar st2.obj { block := mapBlk, off := base } .u64 = .ok (.int u) ∧
      0 ≤ u ∧ u < (2 : Int) ^ 64 ∧
      loadScalar st2.obj { block := mapBlk, off := base + 8 } .u64 = .ok (.int l) ∧
      0 ≤ l ∧ l < (2 : Int) ^ 64 ∧
      ∃ blkM : Alloc, st2.obj.mem.blocks mapBlk = some blkM ∧
        blkM.size = mapAlloc2.size ∧ blkM.writable = mapAlloc2.writable := by
  rcases h1post with ⟨_, z1, hload1, hz10, hz11⟩
  rcases h2post with ⟨hshape2, z2, hload2, hz20, hz21⟩
  refine ⟨Val.normalize 64 z1, Val.normalize 64 z2, ?_, hz10, hz11,
    hload2, hz20, hz21, hshape2⟩
  have hdisj :
      ({ block := mapBlk, off := base } : Ref).off + Chunk.size .u64 ≤
          base + 8 ∨
        base + 8 + 8 ≤ ({ block := mapBlk, off := base } : Ref).off := by
    left
    simp [Chunk.size]
  have hpres := h2pres.mapDisjoint { block := mapBlk, off := base } .u64 .u64
    rfl rfl hdisj
  rw [hpres]
  exact hload1


private def gmrErrnoCallExpr : TExpr :=
  .call (.ident "__errno_location" .libFunc (.func (.ptr .i32) [] false))
    [] .direct (.ptr .i32)

private def gmrErrnoDeref : TExpr :=
  .unary .indirection gmrErrnoCallExpr .i32

private def gmrErrnoEq34 : TExpr :=
  .binary .eq gmrErrnoDeref (.intConst 34 .i32) .i32

private def gmrFprintfErrnoExpr : TExpr :=
  .call (.ident "fprintf" .libFunc (.func .i32 [(.ptr .void), (.ptr .void)] true))
    [.call (.ident "log_get_logfd" .func
        (.func (.ptr (.opaque "_IO_FILE")) [] false))
        [] .direct (.ptr (.opaque "_IO_FILE")),
     .strLit 7 (.array .i8 31),
     .call (.ident "log_get_progname" .func (.func (.ptr .i8) [] false))
        [] .direct (.ptr .i8)]
    .direct .i32

private def gmrFreeMappingsExpr : TExpr :=
  .call (.ident "free" .libFunc (.func .void [(.ptr .void)] false))
    [.ident "mappings" .local (.ptr (.record "map_range" 24 8))]
    .direct .void

private def gmrRetNullExpr : TExpr :=
  .cast (.ptr .void) (.intConst 0 .i32)

private def gmrLoopIncExpr : TExpr :=
  .comma
    (.assign .add (.ident "i" .local .i32) (.intConst 3 .i32) .i32)
    (.postIncr (.ident "m" .local (.ptr (.record "map_range" 24 8)))
      (.ptr (.record "map_range" 24 8)))
    (.ptr (.record "map_range" 24 8))

private theorem gmr_jf30_cond : gmrJfCond 30 = gmrErrnoEq34 := by rfl
private theorem gmr_jf30_next : gmrJfNext 30 = 32 := by rfl
private theorem gmr_jf39_cond : gmrJfCond 39 = gmrErrnoEq34 := by rfl
private theorem gmr_jf39_next : gmrJfNext 39 = 41 := by rfl
private theorem gmr_jf48_cond : gmrJfCond 48 = gmrErrnoEq34 := by rfl
private theorem gmr_jf48_next : gmrJfNext 48 = 50 := by rfl
private theorem gmr_eval31_exact : gmrEvalAt 31 = gmrFprintfErrnoExpr := by rfl
private theorem gmr_eval33_exact : gmrEvalAt 33 = gmrFreeMappingsExpr := by rfl
private theorem gmr_eval40_exact : gmrEvalAt 40 = gmrFprintfErrnoExpr := by rfl
private theorem gmr_eval42_exact : gmrEvalAt 42 = gmrFreeMappingsExpr := by rfl
private theorem gmr_eval49_exact : gmrEvalAt 49 = gmrFprintfErrnoExpr := by rfl
private theorem gmr_eval51_exact : gmrEvalAt 51 = gmrFreeMappingsExpr := by rfl
private theorem gmr_eval57_exact : gmrEvalAt 57 = gmrLoopIncExpr := by rfl

private theorem gmr_at_30_exact :
    gmrCode[30]? = some (.jumpIfFalse gmrErrnoEq34 32) := by
  rw [gmr_at_30, gmr_jf30_cond, gmr_jf30_next]
private theorem gmr_at_31_exact :
    gmrCode[31]? = some (.eval gmrFprintfErrnoExpr) := by
  rw [gmr_at_31, gmr_eval31_exact]
private theorem gmr_at_33_exact :
    gmrCode[33]? = some (.eval gmrFreeMappingsExpr) := by
  rw [gmr_at_33, gmr_eval33_exact]
private theorem gmr_at_34_exact :
    gmrCode[34]? = some (.ret (some gmrRetNullExpr)) := gmr_at_34
private theorem gmr_at_39_exact :
    gmrCode[39]? = some (.jumpIfFalse gmrErrnoEq34 41) := by
  rw [gmr_at_39, gmr_jf39_cond, gmr_jf39_next]
private theorem gmr_at_40_exact :
    gmrCode[40]? = some (.eval gmrFprintfErrnoExpr) := by
  rw [gmr_at_40, gmr_eval40_exact]
private theorem gmr_at_42_exact :
    gmrCode[42]? = some (.eval gmrFreeMappingsExpr) := by
  rw [gmr_at_42, gmr_eval42_exact]
private theorem gmr_at_43_exact :
    gmrCode[43]? = some (.ret (some gmrRetNullExpr)) := gmr_at_43
private theorem gmr_at_48_exact :
    gmrCode[48]? = some (.jumpIfFalse gmrErrnoEq34 50) := by
  rw [gmr_at_48, gmr_jf48_cond, gmr_jf48_next]
private theorem gmr_at_49_exact :
    gmrCode[49]? = some (.eval gmrFprintfErrnoExpr) := by
  rw [gmr_at_49, gmr_eval49_exact]
private theorem gmr_at_51_exact :
    gmrCode[51]? = some (.eval gmrFreeMappingsExpr) := by
  rw [gmr_at_51, gmr_eval51_exact]
private theorem gmr_at_52_exact :
    gmrCode[52]? = some (.ret (some gmrRetNullExpr)) := gmr_at_52
private theorem gmr_at_57_exact :
    gmrCode[57]? = some (.eval gmrLoopIncExpr) := by
  rw [gmr_at_57, gmr_eval57_exact]

private theorem gmr_ret_null_rfl
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (st : WState) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 2) gmrRetNullExpr st =
      .ok (st, .normal, some (.ptr 0 0)) := by
  unfold gmrRetNullExpr
  exact gmr_eval_cast_null_ptr_void ctx h fuel st

private theorem gmr_setScopeTo_two (f : Frame) (h : f.scopes.length = 2) :
    setScopeTo f 2 = f := by
  unfold setScopeTo
  cases hs : f.scopes with
  | nil => simp [hs] at h
  | cons x xs =>
      cases xs with
      | nil => simp [hs] at h
      | cons y ys =>
          cases ys with
          | nil => simp [popTo, hs]
          | cons z zs => simp [hs] at h

private theorem GmrLoopInv.after_a2i
    {ctx : ExecCtx} {ranges : Nat}
    {fr : Frame} {rest : List Frame} {blk0 : Alloc}
    {mapBlk argvBlk : Block} {mapOff : Offset}
    {mapAlloc argvAlloc : Alloc} {k : Nat} {st st' : WState}
    (hinv : GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc k st)
    (fieldOff : Nat) (hfield : fieldOff + 8 ≤ 24)
    (hframes : st'.frames = st.frames)
    (hrt : PinnedRuntimeInvariant ctx st')
    (hpres : A2iPreserve st st' fr.block mapBlk (mapOff + 24 * k) fieldOff)
    (hmapShape : ∃ blkM : Alloc, st'.obj.mem.blocks mapBlk = some blkM ∧
      blkM.size = 24 * ranges ∧ blkM.canWrite 0 (24 * ranges) = true) :
    GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc k st' := by
  have hargvLt : argvBlk < st.obj.mem.next := by
    rcases hinv.argvShape with ⟨blkA, hblkA, _⟩
    exact gmr_block_lt_next hinv.runtime.1 (by rw [hblkA]; simp)
  have hblockArgv : st'.obj.mem.blocks argvBlk = st.obj.mem.blocks argvBlk :=
    hpres.otherBlocks argvBlk hargvLt hinv.argvNeFrame hinv.argvNeMap hinv.argvNeErrno
  have hkeepPtr : ∀ (sb : Block) (so : Offset) (sbytes : List UInt8) (off : Offset),
      loadScalar st.obj { block := argvBlk, off := off } (.ptr .i8) =
        .ok (.ptr sb so) →
      CStringAt st.obj.mem sb so sbytes →
      sb ≠ fr.block → sb ≠ Sealean.Extern.errnoBlock → sb ≠ mapBlk →
      loadScalar st'.obj { block := argvBlk, off := off } (.ptr .i8) =
        .ok (.ptr sb so) ∧
      CStringAt st'.obj.mem sb so sbytes ∧
      sb ≠ fr.block ∧ sb ≠ Sealean.Extern.errnoBlock ∧ sb ≠ mapBlk := by
    intro sb so sbytes off hload hcs hneF hneE hneM
    have hsbLt : sb < st.obj.mem.next :=
      gmr_block_lt_next hinv.runtime.1 (totality_cstringAt_blocks_ne hcs)
    have hblockSb : st'.obj.mem.blocks sb = st.obj.mem.blocks sb :=
      hpres.otherBlocks sb hsbLt hneF hneM hneE
    refine ⟨?_, ?_, hneF, hneE, hneM⟩
    · have h1 := totality_loadScalar_congr_blocks (obj := st'.obj) (obj' := st.obj)
        (r := { block := argvBlk, off := off }) (t := .ptr .i8) hblockArgv
      rw [h1]
      exact hload
    · have h1 := totality_cstringAt_congr_blocks (m := st'.obj.mem)
        (m' := st.obj.mem) (b := sb) (o := so) (s := sbytes) hblockSb
      rw [h1]
      exact hcs
  have hzero : ∀ j : Nat, k < j → j < ranges →
      loadScalar st'.obj { block := mapBlk, off := mapOff + 24 * j } .u64 =
        .ok (.int 0) ∧
      loadScalar st'.obj { block := mapBlk, off := mapOff + 24 * j + 8 } .u64 =
        .ok (.int 0) ∧
      loadScalar st'.obj { block := mapBlk, off := mapOff + 24 * j + 16 } .u64 =
        .ok (.int 0) := by
    intro j hkj hjr
    obtain ⟨hU, hL, hC⟩ := hinv.zeroFrom j hkj hjr
    have hkj1 : k + 1 ≤ j := Nat.succ_le_of_lt hkj
    have h24 : 24 * k + 24 ≤ 24 * j := by
      have hm := Nat.mul_le_mul_left 24 hkj1
      simpa [Nat.mul_add, Nat.mul_one] using hm
    have hmid : 24 * k + (fieldOff + 8) ≤ 24 * k + 24 :=
      Nat.add_le_add_left hfield (24 * k)
    have hmain : 24 * k + (fieldOff + 8) ≤ 24 * j :=
      Nat.le_trans hmid h24
    have hbase : mapOff + 24 * k + fieldOff + 8 ≤ mapOff + 24 * j := by
      rw [Nat.add_assoc (mapOff + 24 * k) fieldOff 8,
        Nat.add_assoc mapOff (24 * k) (fieldOff + 8)]
      exact Nat.add_le_add_left hmain mapOff
    refine ⟨?_, ?_, ?_⟩
    · have hdisj :
          (({ block := mapBlk, off := mapOff + 24 * j } : Ref).off +
            Chunk.size .u64 ≤ mapOff + 24 * k + fieldOff ∨
            mapOff + 24 * k + fieldOff + 8 ≤
              ({ block := mapBlk, off := mapOff + 24 * j } : Ref).off) :=
        Or.inr (by
          change mapOff + 24 * k + fieldOff + 8 ≤ mapOff + 24 * j
          exact hbase)
      have hp := hpres.mapDisjoint { block := mapBlk, off := mapOff + 24 * j }
        .u64 .u64 rfl rfl hdisj
      rw [hp]
      exact hU
    · have hdisj :
          (({ block := mapBlk, off := mapOff + 24 * j + 8 } : Ref).off +
            Chunk.size .u64 ≤ mapOff + 24 * k + fieldOff ∨
            mapOff + 24 * k + fieldOff + 8 ≤
              ({ block := mapBlk, off := mapOff + 24 * j + 8 } : Ref).off) :=
        Or.inr (by
          change mapOff + 24 * k + fieldOff + 8 ≤ mapOff + 24 * j + 8
          exact Nat.le_trans hbase (Nat.le_add_right (mapOff + 24 * j) 8))
      have hp := hpres.mapDisjoint { block := mapBlk, off := mapOff + 24 * j + 8 }
        .u64 .u64 rfl rfl hdisj
      rw [hp]
      exact hL
    · have hdisj :
          (({ block := mapBlk, off := mapOff + 24 * j + 16 } : Ref).off +
            Chunk.size .u64 ≤ mapOff + 24 * k + fieldOff ∨
            mapOff + 24 * k + fieldOff + 8 ≤
              ({ block := mapBlk, off := mapOff + 24 * j + 16 } : Ref).off) :=
        Or.inr (by
          change mapOff + 24 * k + fieldOff + 8 ≤ mapOff + 24 * j + 16
          exact Nat.le_trans hbase (Nat.le_add_right (mapOff + 24 * j) 16))
      have hp := hpres.mapDisjoint { block := mapBlk, off := mapOff + 24 * j + 16 }
        .u64 .u64 rfl rfl hdisj
      rw [hp]
      exact hC
  exact {
    frames := by rw [hframes]; exact hinv.frames
    unit := hinv.unit
    cursor := hinv.cursor
    frameShape := hpres.frameShape
    runtime := hrt
    frameNeErrno := hinv.frameNeErrno
    frameNeGlob := by
      intro g hg
      rw [hpres.globals] at hg
      exact hinv.frameNeGlob g hg
    frameNeStr := by
      intro p hp
      rw [hpres.strings] at hp
      exact hinv.frameNeStr p hp
    locM := hinv.locM
    locArgv := hinv.locArgv
    locI := hinv.locI
    locMappings := hinv.locMappings
    locRanges := hinv.locRanges
    loadM := hpres.load32.trans hinv.loadM
    loadArgv := hpres.load16.trans hinv.loadArgv
    loadI := hpres.load40.trans hinv.loadI
    loadMappings := hpres.load24.trans hinv.loadMappings
    loadRanges := hpres.load8.trans hinv.loadRanges
    kLe := hinv.kLe
    mapOffZero := hinv.mapOffZero
    overflowBound := hinv.overflowBound
    mapShape := hmapShape
    curBound8 := hinv.curBound8
    curBound16 := hinv.curBound16
    curBound24 := hinv.curBound24
    curAlign0 := hinv.curAlign0
    curAlign8 := hinv.curAlign8
    curAlign16 := hinv.curAlign16
    mapNeErrno := hinv.mapNeErrno
    mapNeFrame := hinv.mapNeFrame
    mapNeGlob := by
      intro g hg
      rw [hpres.globals] at hg
      exact hinv.mapNeGlob g hg
    mapNeStr := by
      intro p hp
      rw [hpres.strings] at hp
      exact hinv.mapNeStr p hp
    mapBlkNeArgv := hinv.mapBlkNeArgv
    argvShape := by
      rcases hinv.argvShape with ⟨blkA, hblkA, hbound⟩
      exact ⟨blkA, by rw [hblockArgv]; exact hblkA, hbound⟩
    argvNeErrno := hinv.argvNeErrno
    argvNeFrame := hinv.argvNeFrame
    argvNeMap := hinv.argvNeMap
    argvRows := by
      intro j hkj hjr
      obtain ⟨p0, p1, p2⟩ := hinv.argvRows j hkj hjr
      obtain ⟨sb0, so0, sb0b, hload0, hcs0, hneF0, hneE0, hneM0⟩ := p0
      obtain ⟨sb1, so1, sb1b, hload1, hcs1, hneF1, hneE1, hneM1⟩ := p1
      obtain ⟨sb2, so2, sb2b, hload2, hcs2, hneF2, hneE2, hneM2⟩ := p2
      refine ⟨⟨sb0, so0, sb0b, ?_⟩, ⟨sb1, so1, sb1b, ?_⟩,
        ⟨sb2, so2, sb2b, ?_⟩⟩
      · exact hkeepPtr sb0 so0 sb0b (8 * (3 * j)) hload0 hcs0
          hneF0 hneE0 hneM0
      · exact hkeepPtr sb1 so1 sb1b (8 * (3 * j + 1)) hload1 hcs1
          hneF1 hneE1 hneM1
      · exact hkeepPtr sb2 so2 sb2b (8 * (3 * j + 2)) hload2 hcs2
          hneF2 hneE2 hneM2
    zeroFrom := hzero
    exitMappings := hinv.exitMappings }

private theorem totality_canonical_i32_of_bounds (x : Int)
    (h0 : 0 ≤ x) (hhi : x < (2 : Int) ^ 31) :
    Canonical .i32 (.int x) := by
  unfold Canonical Encodable encoded
  simp only [chunkOf?]
  constructor
  · constructor
    · intro h; cases h
    · intro cell hc
      simp only [Chunk.encode, Chunk.encodeInt, List.mem_map, List.mem_range] at hc
      rcases hc with ⟨i, hi, rfl⟩
      intro hne; cases hne
  · have hdecBytes : Chunk.decodeBytes (Chunk.encodeInt .i32 x) = some x := by
      have hlen : Chunk.encodeInt .i32 x = (List.range 4).map fun i =>
          MemVal.byte (UInt8.ofNat ((x / ((256 : Int) ^ i)) % 256).toNat) := by
        simp [Chunk.encodeInt, Chunk.size]
      rw [hlen]
      have hp : (2 : Int) ^ 32 = (256 : Int) ^ 4 := by decide
      have hlt : x < (256 : Int) ^ 4 := by rw [← hp]; omega
      exact gmr_dec_enc_aux 4 (x := x) h0 hlt
    have hsigned : Val.signedValue 32 x = x := by
      unfold Val.signedValue
      dsimp only
      have hnorm : Val.normalize 32 x = x := by
        unfold Val.normalize
        have hp : (2 : Int) ^ 32 = 4294967296 := by decide
        rw [hp]
        exact Int.emod_eq_of_lt h0 (by omega)
      rw [hnorm]
      have hpow31 : (2 : Int) ^ (32 - 1) = (2 : Int) ^ 31 := by decide
      rw [hpow31, if_pos hhi]
    show (.int x : Val) = Chunk.decode .i32 (Chunk.encode .i32 (.int x))
    rw [show Chunk.encode .i32 (.int x) = Chunk.encodeInt .i32 x from rfl]
    unfold Chunk.decode
    rw [hdecBytes]
    dsimp only
    unfold Chunk.interpret
    have hsig : Chunk.signed .i32 = true := rfl
    rw [hsig]
    simp only [if_true]
    simpa [Chunk.size, hsigned]

private theorem gmr_ptrAdd_record24 (st : WState) (mapBlk : Block) (blk : Alloc)
    (off : Offset) (hblk : st.obj.mem.blocks mapBlk = some blk)
    (hbound : off + 24 ≤ blk.size) :
    Mem.ptrAdd st.obj.mem (.ptr mapBlk off)
      ((1 : Int) * (CTy.sizeOf (.record "map_range" 24 8) : Int)) =
      .ok (.ptr mapBlk (off + 24)) := by
  unfold Mem.ptrAdd
  dsimp only
  have hsize : CTy.sizeOf (.record "map_range" 24 8) = 24 := rfl
  have hk : (1 : Int) * ((CTy.sizeOf (.record "map_range" 24 8) : Nat) : Int) =
      ((24 : Nat) : Int) := by rw [hsize]; decide
  rw [hk]
  have hoff : ((off : Offset) : Int) + ((24 : Nat) : Int) =
      ((off + 24 : Nat) : Int) := (Int.natCast_add off 24).symm
  rw [hoff]
  have hneg : ¬ (((off + 24 : Nat) : Int) < 0) :=
    Int.not_lt.mpr (Int.natCast_nonneg (off + 24))
  simp only [hneg, if_false, hblk, Int.toNat_natCast, hbound, if_true]

private theorem totality_evalExpr_postIncr (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (e : TExpr) (ty : CTy) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.postIncr e ty) =
      (do
        let lv ← evalLValue ctx h fuel e
        let old ← readLValue lv
        let st ← EvalM.get
        match stepValue st lv.ty old 1 with
        | .error f => EvalM.fail f
        | .ok new => do
            writeLValue lv new
            convertM ty old : EvalM Val) := rfl

private theorem totality_evalExpr_comma (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (lhs rhs : TExpr) (ty : CTy) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.comma lhs rhs ty) =
      (do
        let _ ← Sealean.C.Source.Admission.evalExpr ctx h fuel lhs
        let v ← Sealean.C.Source.Admission.evalExpr ctx h fuel rhs
        convertM ty v : EvalM Val) := rfl

private theorem s0_eval_compound_assign_apply
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (op : TAssignOp)
    (lhs rhs : TExpr) (ty : CTy)
    (st st1 st2 st3 : WState) (lv : Sealean.C.Source.Admission.LValue)
    (old v new new' v'' : Val)
    (hop : op ≠ .assign)
    (hlv : evalLValue ctx h fuel lhs st = .ok (st1, .normal, some lv))
    (hread : readLValue lv st1 = .ok (st1, .normal, some old))
    (hr : Sealean.C.Source.Admission.evalExpr ctx h fuel rhs st1 =
      .ok (st2, .normal, some v))
    (happly : applyBin st2.obj (compoundBinOp op) lv.ty lv.ty rhs.ty old v =
      .ok new)
    (hconv1 : CTy.convert lv.ty new = .ok new')
    (hwrite : writeLValue lv new' st2 = .ok (st3, .normal, some ()))
    (hconv2 : CTy.convert ty new' = .ok v'') :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1)
      (.assign op lhs rhs ty) st = .ok (st3, .normal, some v'') := by
  rw [totality_evalExpr_assign ctx h fuel op lhs rhs ty]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hlv]
  dsimp only
  rw [if_neg hop]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hread]
  dsimp only
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hr]
  dsimp only
  rw [totality_evalM_get_bind]
  rw [happly]
  dsimp only
  have hconv1M : convertM lv.ty new st2 = .ok (st2, .normal, some new') := by
    unfold convertM
    rw [hconv1]
    rfl
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hconv1M]
  dsimp only
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hwrite]
  dsimp only
  have hconv2M : convertM ty new' st3 = .ok (st3, .normal, some v'') := by
    unfold convertM
    rw [hconv2]
    rfl
  rw [hconv2M]

private theorem s0_eval_postIncr_apply
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (e : TExpr) (ty : CTy)
    (st st1 st2 : WState) (lv : Sealean.C.Source.Admission.LValue)
    (old new v' : Val)
    (hlv : evalLValue ctx h (fuel + 1) e st = .ok (st1, .normal, some lv))
    (hread : readLValue lv st1 = .ok (st1, .normal, some old))
    (hstep : stepValue st1 lv.ty old 1 = .ok new)
    (hwrite : writeLValue lv new st1 = .ok (st2, .normal, some ()))
    (hconv : CTy.convert ty old = .ok v') :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 2) (.postIncr e ty) st =
      .ok (st2, .normal, some v') := by
  rw [totality_evalExpr_postIncr ctx h (fuel + 1) e ty]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hlv]
  dsimp only
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hread]
  dsimp only
  rw [totality_evalM_get_bind]
  rw [hstep]
  dsimp only
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hwrite]
  dsimp only
  have hconvM : convertM ty old st2 = .ok (st2, .normal, some v') := by
    unfold convertM
    rw [hconv]
    rfl
  rw [hconvM]

private theorem gmr_evalAt57_apply
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (st : WState) (fr : Frame) (mapBlk : Block) (mapOff : Offset)
    (k ranges : Nat)
    (hframe : st.frames.head? = some fr)
    (hlocM : fr.local? "m" = some { off := 32, ty := .ptr (.record "map_range" 24 8) })
    (hlocI : fr.local? "i" = some { off := 40, ty := .i32 })
    (hloadM : loadScalar st.obj { block := fr.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk (mapOff + 24 * k)))
    (hloadI : loadScalar st.obj { block := fr.block, off := 40 } .i32 =
      .ok (.int (3 * (k : Int))))
    (hfrShape : ∃ blk : Alloc, st.obj.mem.blocks fr.block = some blk ∧
      blk.size = 84 ∧ blk.writable = (fun _ => true))
    (hmapShape : ∃ blk : Alloc, st.obj.mem.blocks mapBlk = some blk ∧
      blk.size = 24 * ranges ∧ blk.canWrite 0 (24 * ranges) = true)
    (hboundI : 3 * (k : Int) + 3 < (2 : Int) ^ 31)
    (hboundM : mapOff + 24 * k + 24 ≤ 24 * ranges)
    (hrt : PinnedRuntimeInvariant ctx st)
    (hfrNeErrno : fr.block ≠ Sealean.Extern.errnoBlock)
    (hfrNeGlob : ∀ g ∈ st.globals, g.block ≠ fr.block)
    (hfrNeStr : ∀ p ∈ st.strings, p.2 ≠ fr.block)
    (hmapNeF : mapBlk ≠ fr.block) :
    ∃ st' : WState,
      Sealean.C.Source.Admission.evalExpr ctx h (fuel + 5) gmrLoopIncExpr st =
        .ok (st', .normal, some (.ptr mapBlk (mapOff + 24 * k))) ∧
      st'.frames = st.frames ∧
      st'.globals = st.globals ∧
      st'.strings = st.strings ∧
      st'.unit = st.unit ∧
      PinnedRuntimeInvariant ctx st' ∧
      (∃ blkF' : Alloc, st'.obj.mem.blocks fr.block = some blkF' ∧
        blkF'.size = 84 ∧ blkF'.writable = (fun _ => true)) ∧
      (∀ b : Block, b ≠ fr.block → st'.obj.mem.blocks b = st.obj.mem.blocks b) ∧
      st'.obj.mem.next = st.obj.mem.next ∧
      loadScalar st'.obj { block := fr.block, off := 40 } .i32 =
        .ok (.int (3 * (k : Int) + 3)) ∧
      loadScalar st'.obj { block := fr.block, off := 32 }
        (.ptr (.record "map_range" 24 8)) =
        .ok (.ptr mapBlk (mapOff + 24 * k + 24)) ∧
      loadScalar st'.obj { block := fr.block, off := 8 } .i32 =
        loadScalar st.obj { block := fr.block, off := 8 } .i32 ∧
      loadScalar st'.obj { block := fr.block, off := 16 } (.ptr (.ptr .i8)) =
        loadScalar st.obj { block := fr.block, off := 16 } (.ptr (.ptr .i8)) ∧
      loadScalar st'.obj { block := fr.block, off := 24 }
        (.ptr (.record "map_range" 24 8)) =
        loadScalar st.obj { block := fr.block, off := 24 }
          (.ptr (.record "map_range" 24 8)) := by
  rcases hfrShape with ⟨blkF, hblkF, hsizeF, hwrF⟩
  rcases hmapShape with ⟨blkM, hblkM, hsizeM, _⟩
  have h3k0 : 0 ≤ 3 * (k : Int) :=
    Int.mul_nonneg (by decide) (Int.natCast_nonneg k)
  have h3k3_0 : 0 ≤ 3 * (k : Int) + 3 := by omega
  have h3k3_1 : 3 * (k : Int) + 3 < (2 : Int) ^ 32 := by
    have hpow : (2 : Int) ^ 31 = 2147483648 := by decide
    have hpow32 : (2 : Int) ^ 32 = 4294967296 := by decide
    omega
  have h3k1 : 3 * (k : Int) < (2 : Int) ^ 31 := by omega
  have hlvI : evalLValue ctx h (fuel + 3) (.ident "i" .local .i32) st =
      .ok (st, .normal,
        some { ref := { block := fr.block, off := 40 }, ty := .i32, bit := none }) :=
    gmr_evalLValue_local ctx h (fuel + 2) "i" .i32 st fr
      { off := 40, ty := .i32 } hframe hlocI
  have hreadI : readLValue
      ({ ref := { block := fr.block, off := 40 }, ty := .i32, bit := none } :
        Sealean.C.Source.Admission.LValue) st =
      .ok (st, .normal, some (.int (3 * (k : Int)))) :=
    readLValue_scalar st
      { ref := { block := fr.block, off := 40 }, ty := .i32, bit := none }
      .i32 (.int (3 * (k : Int))) rfl rfl rfl hloadI
  have hrhsI : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 3)
      (.intConst 3 .i32) st = .ok (st, .normal, some (.int 3)) := by
    have h3 := gmr_eval_intConst_i32_apply ctx h (fuel + 2) 3 st
    have hn : Val.normalize 32 (3 : Int) = 3 := by decide
    simpa [hn] using h3
  have haddBin : applyBin st.obj .add .i32 .i32 .i32
      (.int (3 * (k : Int))) (.int 3) =
      .ok (.int (3 * (k : Int) + 3)) :=
    gmr_applyBin_add_i32_const st.obj (3 * (k : Int)) 3 h3k0 h3k1
      (by decide) (by decide) h3k3_0 hboundI
  have hconvNew : CTy.convert .i32 (.int (3 * (k : Int) + 3)) =
      .ok (.int (3 * (k : Int) + 3)) := by
    unfold CTy.convert CTy.intWidth?
    dsimp only
    rw [probe_val_normalize_i32_of_nonneg h3k3_0 h3k3_1]
  obtain ⟨objI, hstoreI, hnextI, hotherI, blkFI, hblkFI, hsizeFI, hwrFI⟩ :=
    gmr_storeSlot_shape st fr.block 40 .i32 .i32 (.int (3 * (k : Int) + 3))
      blkF hsizeF hwrF rfl hblkF (by decide) (by decide)
  have hwriteI : writeLValue
      ({ ref := { block := fr.block, off := 40 }, ty := .i32, bit := none } :
        Sealean.C.Source.Admission.LValue) (.int (3 * (k : Int) + 3)) st =
      .ok (st.setObj objI, .normal, some ()) :=
    gmr_writeLValue_scalar st { block := fr.block, off := 40 } .i32 .i32
      (.int (3 * (k : Int) + 3)) objI rfl rfl hstoreI
  have hlhsEval : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 4)
      (.assign .add (.ident "i" .local .i32) (.intConst 3 .i32) .i32) st =
      .ok (st.setObj objI, .normal, some (.int (3 * (k : Int) + 3))) :=
    s0_eval_compound_assign_apply ctx h (fuel + 3) .add
      (.ident "i" .local .i32) (.intConst 3 .i32) .i32
      st st st (st.setObj objI)
      { ref := { block := fr.block, off := 40 }, ty := .i32, bit := none }
      (.int (3 * (k : Int))) (.int 3) (.int (3 * (k : Int) + 3))
      (.int (3 * (k : Int) + 3)) (.int (3 * (k : Int) + 3))
      (by decide) hlvI hreadI hrhsI haddBin hconvNew hwriteI hconvNew
  let st1 : WState := st.setObj objI
  have hframes1 : st1.frames = st.frames := rfl
  have hframe1 : st1.frames.head? = some fr := by rw [hframes1]; exact hframe
  have hrt1 : PinnedRuntimeInvariant ctx st1 :=
    gmr_runtimeInvariant_store_away hrt hstoreI hfrNeErrno hfrNeGlob hfrNeStr
  have hloadM1 : loadScalar st1.obj { block := fr.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk (mapOff + 24 * k)) := by
    have h := loadScalar_store_disjoint (h := hstoreI)
      (r' := { block := fr.block, off := 32 })
      (t' := (.ptr (.record "map_range" 24 8)))
      (c' := .ptr) (c := .i32) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    rw [show st1.obj = objI from rfl, h]
    exact hloadM
  have hlvM : evalLValue ctx h (fuel + 3)
      (.ident "m" .local (.ptr (.record "map_range" 24 8))) st1 =
      .ok (st1, .normal,
        some { ref := { block := fr.block, off := 32 }, ty := .ptr (.record "map_range" 24 8), bit := none }) :=
    gmr_evalLValue_local ctx h (fuel + 2) "m"
      (.ptr (.record "map_range" 24 8)) st1 fr
      { off := 32, ty := .ptr (.record "map_range" 24 8) } hframe1 hlocM
  have hreadM : readLValue
      ({ ref := { block := fr.block, off := 32 },
         ty := .ptr (.record "map_range" 24 8), bit := none } :
        Sealean.C.Source.Admission.LValue) st1 =
      .ok (st1, .normal, some (.ptr mapBlk (mapOff + 24 * k))) :=
    readLValue_scalar st1
      { ref := { block := fr.block, off := 32 },
        ty := .ptr (.record "map_range" 24 8), bit := none }
      (.ptr (.record "map_range" 24 8)) (.ptr mapBlk (mapOff + 24 * k))
      rfl rfl rfl hloadM1
  have hmapBlk1 : st1.obj.mem.blocks mapBlk = some blkM := by
    change objI.mem.blocks mapBlk = some blkM
    rw [hotherI mapBlk hmapNeF]
    exact hblkM
  have hboundM1 : mapOff + 24 * k + 24 ≤ blkM.size := by
    rw [hsizeM]
    exact hboundM
  have hstepM : stepValue st1
      (.ptr (.record "map_range" 24 8) : CTy)
      (.ptr mapBlk (mapOff + 24 * k)) 1 =
      .ok (.ptr mapBlk (mapOff + 24 * k + 24)) := by
    unfold stepValue ptrStep
    exact gmr_ptrAdd_record24 st1 mapBlk blkM (mapOff + 24 * k)
      hmapBlk1 hboundM1
  have hconvPush : CTy.convert (.ptr (.record "map_range" 24 8))
      (.ptr mapBlk (mapOff + 24 * k + 24)) =
      .ok (.ptr mapBlk (mapOff + 24 * k + 24)) := rfl
  obtain ⟨objM, hstoreM, hnextM, hotherM, blkFM, hblkFM, hsizeFM, hwrFM⟩ :=
    gmr_storeSlot_shape st1 fr.block 32
      (.ptr (.record "map_range" 24 8)) .ptr
      (.ptr mapBlk (mapOff + 24 * k + 24))
      blkFI hsizeFI hwrFI rfl hblkFI (by decide) (by decide)
  have hwriteM : writeLValue
      ({ ref := { block := fr.block, off := 32 },
         ty := .ptr (.record "map_range" 24 8), bit := none } :
        Sealean.C.Source.Admission.LValue)
      (.ptr mapBlk (mapOff + 24 * k + 24)) st1 =
      .ok (st1.setObj objM, .normal, some ()) :=
    gmr_writeLValue_scalar st1 { block := fr.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) (.ptr (.record "map_range" 24 8))
      (.ptr mapBlk (mapOff + 24 * k + 24)) objM rfl rfl hstoreM
  have hrhsM : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 4)
      (.postIncr (.ident "m" .local (.ptr (.record "map_range" 24 8)))
        (.ptr (.record "map_range" 24 8))) st1 =
      .ok (st1.setObj objM, .normal, some (.ptr mapBlk (mapOff + 24 * k))) :=
    s0_eval_postIncr_apply ctx h (fuel + 2)
      (.ident "m" .local (.ptr (.record "map_range" 24 8)))
      (.ptr (.record "map_range" 24 8)) st1 st1 (st1.setObj objM)
      { ref := { block := fr.block, off := 32 },
        ty := .ptr (.record "map_range" 24 8), bit := none }
      (.ptr mapBlk (mapOff + 24 * k))
      (.ptr mapBlk (mapOff + 24 * k + 24))
      (.ptr mapBlk (mapOff + 24 * k))
      hlvM hreadM hstepM hwriteM rfl
  let st2 : WState := st1.setObj objM
  have hrhsM' : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 4)
      (.postIncr (.ident "m" .local (.ptr (.record "map_range" 24 8)))
        (.ptr (.record "map_range" 24 8))) (st.setObj objI) =
      .ok (st1.setObj objM, .normal, some (.ptr mapBlk (mapOff + 24 * k))) := by
    simpa [st1] using hrhsM
  have hcomma : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 5)
      gmrLoopIncExpr st =
      .ok (st2, .normal, some (.ptr mapBlk (mapOff + 24 * k))) := by
    unfold gmrLoopIncExpr
    rw [totality_evalExpr_comma ctx h (fuel + 4)
      (.assign .add (.ident "i" .local .i32) (.intConst 3 .i32) .i32)
      (.postIncr (.ident "m" .local (.ptr (.record "map_range" 24 8)))
        (.ptr (.record "map_range" 24 8)))
      (.ptr (.record "map_range" 24 8))]
    rw [totality_evalM_bind_apply]
    unfold EvalM.bind
    rw [hlhsEval]
    dsimp only
    rw [totality_evalM_bind_apply]
    unfold EvalM.bind
    rw [hrhsM']
    dsimp only
    have hconvOld : CTy.convert (.ptr (.record "map_range" 24 8))
        (.ptr mapBlk (mapOff + 24 * k)) =
        .ok (.ptr mapBlk (mapOff + 24 * k)) := rfl
    have hconvME : convertM (.ptr (.record "map_range" 24 8))
        (.ptr mapBlk (mapOff + 24 * k)) st2 =
        .ok (st2, .normal, some (.ptr mapBlk (mapOff + 24 * k))) := by
      unfold convertM
      rw [hconvOld]
      rfl
    rw [hconvME]
  have hframes2 : st2.frames = st.frames := rfl
  have hglobals2 : st2.globals = st.globals := rfl
  have hstrings2 : st2.strings = st.strings := rfl
  have hunit2 : st2.unit = st.unit := rfl
  have hrt2 : PinnedRuntimeInvariant ctx st2 := by
    have hfrNeGlob1 : ∀ g ∈ st1.globals, g.block ≠ fr.block := by
      intro g hg
      exact hfrNeGlob g hg
    have hfrNeStr1 : ∀ p ∈ st1.strings, p.2 ≠ fr.block := by
      intro p hp
      exact hfrNeStr p hp
    exact gmr_runtimeInvariant_store_away hrt1 hstoreM hfrNeErrno
      hfrNeGlob1 hfrNeStr1
  have hfrShape2 : ∃ blkF' : Alloc, st2.obj.mem.blocks fr.block = some blkF' ∧
      blkF'.size = 84 ∧ blkF'.writable = (fun _ => true) :=
    ⟨blkFM, hblkFM, hsizeFM, hwrFM⟩
  have hother2 : ∀ b : Block, b ≠ fr.block →
      st2.obj.mem.blocks b = st.obj.mem.blocks b := by
    intro b hb
    exact (hotherM b hb).trans (hotherI b hb)
  have hnext2 : st2.obj.mem.next = st.obj.mem.next :=
    hnextM.trans hnextI
  have hloadI2 : loadScalar st2.obj { block := fr.block, off := 40 } .i32 =
      .ok (.int (3 * (k : Int) + 3)) := by
    have hstoreLoadI : loadScalar objI { block := fr.block, off := 40 } .i32 =
        .ok (.int (3 * (k : Int) + 3)) :=
      storeScalar_load_canonical hstoreI
        (totality_canonical_i32_of_bounds (3 * (k : Int) + 3)
          h3k3_0 hboundI)
    have h2 : loadScalar st2.obj { block := fr.block, off := 40 } .i32 =
        loadScalar st1.obj { block := fr.block, off := 40 } .i32 := by
      exact loadScalar_store_disjoint (h := hstoreM)
        (r' := { block := fr.block, off := 40 }) (t' := .i32)
        (c' := .i32) (c := .ptr) rfl rfl
        (Or.inr (Or.inr (by simp [Chunk.size])))
    have h1 : loadScalar st1.obj { block := fr.block, off := 40 } .i32 =
        .ok (.int (3 * (k : Int) + 3)) := hstoreLoadI
    exact h2.trans h1
  have hloadM2 : loadScalar st2.obj { block := fr.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) =
      .ok (.ptr mapBlk (mapOff + 24 * k + 24)) := by
    have hloadMCanon : loadScalar st2.obj { block := fr.block, off := 32 }
        (.ptr (.record "map_range" 24 8)) =
        .ok (.ptr mapBlk (mapOff + 24 * k + 24)) :=
      storeScalar_load_canonical hstoreM
        (totality_canonical_ptr (.record "map_range" 24 8)
          mapBlk (mapOff + 24 * k + 24))
    exact hloadMCanon
  have hload8Eq : loadScalar st2.obj { block := fr.block, off := 8 } .i32 =
      loadScalar st.obj { block := fr.block, off := 8 } .i32 := by
    have h1 := loadScalar_store_disjoint (h := hstoreI)
      (r' := { block := fr.block, off := 8 }) (t' := .i32)
      (c' := .i32) (c := .i32) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    have h2 := loadScalar_store_disjoint (h := hstoreM)
      (r' := { block := fr.block, off := 8 }) (t' := .i32)
      (c' := .i32) (c := .ptr) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    exact h2.trans h1
  have hload16Eq : loadScalar st2.obj { block := fr.block, off := 16 }
        (.ptr (.ptr .i8)) =
      loadScalar st.obj { block := fr.block, off := 16 } (.ptr (.ptr .i8)) := by
    have h1 := loadScalar_store_disjoint (h := hstoreI)
      (r' := { block := fr.block, off := 16 }) (t' := (.ptr (.ptr .i8)))
      (c' := .ptr) (c := .i32) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    have h2 := loadScalar_store_disjoint (h := hstoreM)
      (r' := { block := fr.block, off := 16 }) (t' := (.ptr (.ptr .i8)))
      (c' := .ptr) (c := .ptr) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    exact h2.trans h1
  have hload24Eq : loadScalar st2.obj { block := fr.block, off := 24 }
        (.ptr (.record "map_range" 24 8)) =
      loadScalar st.obj { block := fr.block, off := 24 }
        (.ptr (.record "map_range" 24 8)) := by
    have h1 := loadScalar_store_disjoint (h := hstoreI)
      (r' := { block := fr.block, off := 24 })
      (t' := (.ptr (.record "map_range" 24 8)))
      (c' := .ptr) (c := .i32) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    have h2 := loadScalar_store_disjoint (h := hstoreM)
      (r' := { block := fr.block, off := 24 })
      (t' := (.ptr (.record "map_range" 24 8)))
      (c' := .ptr) (c := .ptr) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    exact h2.trans h1
  exact ⟨st2, hcomma, hframes2, hglobals2, hstrings2, hunit2, hrt2,
    hfrShape2, hother2, hnext2, hloadI2, hloadM2, hload8Eq, hload16Eq, hload24Eq⟩

private theorem gmr_cstringAt_exists_block {m : Mem} {b : Block} {o : Offset}
    {s : List UInt8} (h : CStringAt m b o s) :
    ∃ blk : Alloc, m.blocks b = some blk ∧ s.length < blk.size := by
  unfold CStringAt CStringAtB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, hcell⟩ := h
  unfold Mem.cell? at hcell
  cases hb : m.blocks b with
  | none => simp [hb] at hcell
  | some blk =>
      rw [hb] at hcell
      by_cases hlt : o + s.length < blk.size
      · exact ⟨blk, rfl, Nat.lt_of_le_of_lt (Nat.le_add_left s.length o) hlt⟩
      · simp [hlt] at hcell

private theorem gmr_currentUnit_congr {st st' : WState}
    (hf : st'.frames = st.frames) (hu : st'.unit = st.unit) :
    st'.currentUnit = st.currentUnit := by
  unfold WState.currentUnit
  rw [hf]
  cases st.frames with
  | nil => exact hu
  | cons f fs => rfl

private theorem gmr_preserves_block {st st' : WState} {unit entry : String}
    {args : List Val}
    (hpres : PinnedHelperPreserves unit entry args st st')
    (hnotStatus : ¬ (unit = "idmapping" ∧ entry = "strtou_noneg"))
    {b : Block} (hb : b < st.obj.mem.next)
    (hbErrno : b ≠ Sealean.Extern.errnoBlock) :
    st'.obj.mem.blocks b = st.obj.mem.blocks b := by
  rcases hpres with ⟨_, _, _, _, _, _, hblocks⟩
  rcases hblocks b hb with hstat | herr | heq
  · exact absurd ⟨hstat.1, hstat.2.1⟩ hnotStatus
  · exact absurd herr hbErrno
  · exact heq

private theorem s0_evalExpr_unary_indirection_rfl
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (e : TExpr) (ty : CTy) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1)
      (.unary .indirection e ty) =
      (do
        let p ← Sealean.C.Source.Admission.evalExpr ctx h fuel e
        match p with
        | .ptr b o => readRef { block := b, off := o } ty
        | _ => EvalM.fail .undefinedValue : EvalM Val) := rfl

private theorem s0_eval_unary_indirection_apply
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (e : TExpr) (ty : CTy) (st st1 st2 : WState)
    (b : Block) (o : Offset) (v : Val)
    (he : Sealean.C.Source.Admission.evalExpr ctx h fuel e st =
      .ok (st1, .normal, some (.ptr b o)))
    (hread : readRef { block := b, off := o } ty st1 =
      .ok (st2, .normal, some v)) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1)
      (.unary .indirection e ty) st = .ok (st2, .normal, some v) := by
  rw [s0_evalExpr_unary_indirection_rfl ctx h fuel e ty]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [he]
  dsimp only
  exact hread

private theorem gmr_applyBin_eq_i32_signed (obj : ObjMem) (a b : Int)
    (ha0 : -((2 : Int) ^ 31) ≤ a) (ha1 : a < (2 : Int) ^ 31)
    (hb0 : -((2 : Int) ^ 31) ≤ b) (hb1 : b < (2 : Int) ^ 31) :
    applyBin obj .eq .i32 .i32 .i32 (.int a) (.int b) =
      .ok (.int (if a = b then 1 else 0)) := by
  have hca : CTy.commonArith .i32 .i32 = .i32 := by
    simp [CTy.commonArith, CTy.promote, CTy.rank, CTy.isInteger, CTy.isUnsigned, CTy.intLike]
  have hcfa := gmr_convertFrom_i32_i32 ha0 ha1
  have hcfb := gmr_convertFrom_i32_i32 hb0 hb1
  simp only [applyBin, CTy.isPointer, Bool.false_eq_true, false_or, or_self, ite_false,
    cmpOpOf, CTy.decay, hca, hcfa, hcfb]
  simp only [Val.compare, CTy.toTy]
  have hnorm : ∀ x y : Int, -((2 : Int) ^ 31) ≤ x → x < (2 : Int) ^ 31 →
      -((2 : Int) ^ 31) ≤ y → y < (2 : Int) ^ 31 →
      Val.normalize 32 x = Val.normalize 32 y → x = y := by
    intro x y hx0 hx1 hy0 hy1 heq
    have hx := probe_signedValue_32 hx0 hx1
    have hy := probe_signedValue_32 hy0 hy1
    rw [← hx, ← hy, heq]
  have hif : (if decide (Val.normalize 32 a = Val.normalize 32 b) = true then
      (1 : Int) else 0) = (if a = b then (1 : Int) else 0) := by
    by_cases hab : a = b
    · subst hab; simp
    · have hne : Val.normalize 32 a ≠ Val.normalize 32 b := by
        intro heq; exact hab (hnorm a b ha0 ha1 hb0 hb1 heq)
      simp [hab, hne]
  simp only [hif]

private theorem s0_applyBin_eq_i32_signed (obj : ObjMem) (a b : Int)
    (ha0 : -((2 : Int) ^ 31) ≤ a) (ha1 : a < (2 : Int) ^ 31)
    (hb0 : -((2 : Int) ^ 31) ≤ b) (hb1 : b < (2 : Int) ^ 31) :
    applyBin obj .eq .i32 .i32 .i32 (.int a) (.int b) =
      .ok (.int (if a = b then 1 else 0)) :=
  gmr_applyBin_eq_i32_signed obj a b ha0 ha1 hb0 hb1

private theorem gmr_loadScalar_errno {obj : ObjMem} (hm : PinnedMemProfile obj.mem) :
    ∃ x : Int, loadScalar obj { block := Sealean.Extern.errnoBlock, off := 0 } .i32 =
      .ok (.int x) := by
  obtain ⟨x, hx⟩ := gmr_errno_load hm
  refine ⟨x, ?_⟩
  simpa [loadScalar, chunkOf?] using hx

private theorem gmr_eval_errno_eq34
    (ctx : ExecCtx) (o : ExternOracle) (d M : Nat) (st : WState)
    (hext : PinnedExternContract o)
    (hrt : PinnedRuntimeInvariant ctx st) :
    ∃ (st1 : WState) (x : Int),
      Sealean.C.Source.Admission.evalExpr ctx
        (machineHooks (machineAt ctx o (d + 3))) (M + 7) gmrErrnoEq34 st =
        .ok (st1, .normal, some (.int (if x = 34 then 1 else 0))) ∧
      PinnedRuntimeInvariant ctx st1 ∧
      st1.frames = st.frames ∧
      st1.unit = st.unit ∧
      st1.globals = st.globals ∧
      st1.strings = st.strings ∧
      st1.obj.mem.next = st.obj.mem.next ∧
      (∀ b : Block, b ≠ Sealean.Extern.errnoBlock →
        st1.obj.mem.blocks b = st.obj.mem.blocks b) := by
  let hk : Hooks := machineHooks (machineAt ctx o (d + 3))
  have hargsNil : Sealean.C.Source.Admission.evalArgs ctx hk (M + 4) [] st =
      .ok (st, .normal, some []) :=
    s0_evalArgs_nil_apply ctx hk (M + 3) st
  let m2 : Machine := machineAt ctx o (d + 2)
  have hcallHook : hk.call (M + 4) (.direct "__errno_location" true) [] (.ptr .i32) st =
      externCall o st "__errno_location" [] (.ptr .i32) st := by
    have h := s0_callWith_lib_apply ctx o m2 (M + 3) "__errno_location" [] (.ptr .i32) st
    simpa [hk, m2, machineHooks, machineAt] using h
  obtain ⟨stE, hExtCall, hmE, hwmE, hblocksE, hnextE, hframesE, hunitE, hglobalsE,
    hstringsE, hwfE, hshapeE⟩ :=
    gmr_externCall_errno_location (ctx := ctx) (o := o) (st := st) (vs := []) hext hrt rfl
  have hrtE : PinnedRuntimeInvariant ctx stE :=
    gmr_runtimeInvariant_errno_update hrt hmE hwfE hwmE hblocksE hshapeE
      hnextE hframesE hunitE hglobalsE hstringsE
  have hcallEval : Sealean.C.Source.Admission.evalExpr ctx hk (M + 5)
      gmrErrnoCallExpr st = .ok (stE, .normal, some (.ptr Sealean.Extern.errnoBlock 0)) := by
    unfold gmrErrnoCallExpr
    have hbeq : (IdentKind.libFunc == IdentKind.libFunc) = true := by decide
    exact s0_eval_call_direct_apply ctx hk (M + 4) "__errno_location" .libFunc
      (.func (.ptr .i32) [] false) [] (.ptr .i32) st st stE [] .normal
      (.ptr Sealean.Extern.errnoBlock 0) hargsNil
      (by
        rw [hbeq]
        rw [hcallHook]
        exact hExtCall)
  obtain ⟨x, hloadErr⟩ := gmr_loadScalar_errno hmE
  have hbounds := gmr_loadScalar_i32_bounds hloadErr
  have hreadErr : readRef { block := Sealean.Extern.errnoBlock, off := 0 } .i32 stE =
      .ok (stE, .normal, some (.int x)) := by
    unfold readRef
    exact readLValue_scalar stE
      { ref := { block := Sealean.Extern.errnoBlock, off := 0 }, ty := .i32, bit := none }
      .i32 (.int x) rfl rfl rfl hloadErr
  have hderefEval : Sealean.C.Source.Admission.evalExpr ctx hk (M + 6)
      gmrErrnoDeref st = .ok (stE, .normal, some (.int x)) := by
    unfold gmrErrnoDeref
    exact s0_eval_unary_indirection_apply ctx hk (M + 5) gmrErrnoCallExpr .i32
      st stE stE Sealean.Extern.errnoBlock 0 (.int x) hcallEval hreadErr
  have h34 : Sealean.C.Source.Admission.evalExpr ctx hk (M + 6)
      (.intConst 34 .i32) stE = .ok (stE, .normal, some (.int 34)) := by
    have h34n : Val.normalize 32 (34 : Int) = 34 := by decide
    simpa [h34n] using gmr_eval_intConst_i32_apply ctx hk (M + 5) 34 stE
  have hbin0 := s0_applyBin_eq_i32_signed stE.obj x 34 hbounds.1 hbounds.2
    (by decide : -((2 : Int) ^ 31) ≤ 34) (by decide : (34 : Int) < (2 : Int) ^ 31)
  have htyL : TExpr.ty gmrErrnoDeref = CTy.i32 := rfl
  have htyR : TExpr.ty (TExpr.intConst 34 CTy.i32) = CTy.i32 := rfl
  have hbin : applyBin stE.obj .eq CTy.i32 (TExpr.ty gmrErrnoDeref)
      (TExpr.ty (TExpr.intConst 34 CTy.i32)) (Val.int x) (Val.int 34) =
      .ok (Val.int (if x = 34 then 1 else 0)) := by
    rw [htyL, htyR]
    exact hbin0
  have heqEval : Sealean.C.Source.Admission.evalExpr ctx hk (M + 7)
      gmrErrnoEq34 st = .ok (stE, .normal, some (.int (if x = 34 then 1 else 0))) := by
    unfold gmrErrnoEq34
    exact s0_evalExpr_binary_apply ctx hk (M + 6) .eq gmrErrnoDeref
      (.intConst 34 .i32) .i32 st stE stE (.int x) (.int 34)
      (.int (if x = 34 then 1 else 0)) (by decide) hderefEval h34 hbin
  refine ⟨stE, x, ?_, hrtE, hframesE, hunitE, hglobalsE, hstringsE, hnextE, hblocksE⟩
  simpa [hk] using heqEval

private theorem gmr_eval_fprintf_errno
    (ctx : ExecCtx) (o : ExternOracle) (d ranges M : Nat) (st : WState)
    (hsel : SelectedBodiesPinned ctx) (hext : PinnedExternContract o)
    (hprof : PinnedProfileContract ctx o ranges) (hd : 2 ≤ d)
    (hcur : st.currentUnit = some "idmapping")
    (hrt : PinnedRuntimeInvariant ctx st)
    (hfuel : pinnedProfileFuel ranges ≤ M + 8) :
    ∃ (st' : WState) (z : Int),
      Sealean.C.Source.Admission.evalExpr ctx
        (machineHooks (machineAt ctx o (d + 3))) (M + 14) gmrFprintfErrnoExpr st =
        .ok (st', .normal, some (.int (Val.normalize 32 z))) ∧
      PinnedRuntimeInvariant ctx st' ∧
      st'.frames = st.frames ∧
      st'.unit = st.unit ∧
      st'.globals = st.globals ∧
      st'.strings = st.strings ∧
      (∀ b : Block, b < st.obj.mem.next → b ≠ Sealean.Extern.errnoBlock →
        st'.obj.mem.blocks b = st.obj.mem.blocks b) := by
  let hk : Hooks := machineHooks (machineAt ctx o (d + 3))
  let A0 : TExpr :=
    .call (.ident "log_get_logfd" .func
      (.func (.ptr (.opaque "_IO_FILE")) [] false)) [] .direct
      (.ptr (.opaque "_IO_FILE"))
  let A1 : TExpr := .strLit 7 (.array .i8 31)
  let A2 : TExpr :=
    .call (.ident "log_get_progname" .func (.func (.ptr .i8) [] false)) [] .direct
      (.ptr .i8)
  have hbytes : ctx.stringBytes? (some "idmapping") 7 = some
      [37, 115, 58, 32, 115, 117, 98, 117, 105, 100, 32, 111, 118, 101, 114, 102, 108,
       111, 119, 32, 100, 101, 116, 101, 99, 116, 101, 100, 46, 10] := by
    rw [gmr_ctx_stringBytes hsel 7, gmr_stringBytes_7]
  obtain ⟨sb, hsbSome, hsbNe, hcs⟩ :=
    gmr_pinnedLiteral_of_stringBytes hrt.2.2.2.2.1 hbytes
  obtain ⟨blk0, hblk0, hlen0⟩ := gmr_cstringAt_exists_block hcs
  have hm : PinnedMemProfile st.obj.mem := hrt.1
  have hsbLt : sb < st.obj.mem.next :=
    gmr_block_lt_next hm (by rw [hblk0]; simp)
  -- A0: log_get_logfd()
  have hres0 : ∃ f : FuncRef,
      ctx.funcOf? "idmapping" "log_get_logfd" = some f ∧
        f.name = "log_get_logfd" ∧ f.unit = "shadowlog" :=
    s0_resolve_log_get_logfd hsel
  obtain ⟨st1, v0, hcall0, -, hrt1, hpres1, hpost0⟩ :=
    gmr_helper_log_get_logfd (ctx := ctx) (o := o) (ranges := ranges)
      (currentUnit := "idmapping") (ret := .ptr (.opaque "_IO_FILE"))
      (depth := d + 2) (fuel := M + 10) (st := st) (args := [])
      hprof hcur hres0 hrt (by omega) (by omega) (by simp [PinnedHelperPre])
  have hcallHook0 : hk.call (M + 11) (.direct "log_get_logfd" false) [] 
      (.ptr (.opaque "_IO_FILE")) st = .ok (st1, .normal, some v0) := by
    simpa [hk, machineHooks, machineAt] using hcall0
  have hargs0 : Sealean.C.Source.Admission.evalArgs ctx hk (M + 11) [] st =
      .ok (st, .normal, some []) :=
    s0_evalArgs_nil_apply ctx hk (M + 10) st
  have hA0 : Sealean.C.Source.Admission.evalExpr ctx hk (M + 12) A0 st =
      .ok (st1, .normal, some v0) := by
    unfold A0
    exact s0_eval_call_direct_apply ctx hk (M + 11) "log_get_logfd" .func
      (.func (.ptr (.opaque "_IO_FILE")) [] false) [] (.ptr (.opaque "_IO_FILE"))
      st st st1 [] .normal v0 hargs0 hcallHook0
  have hframes1 : st1.frames = st.frames := hpres1.1
  have hunit1 : st1.unit = st.unit := hpres1.2.1
  have hstrings1 : st1.strings = st.strings := hpres1.2.2.2.1
  have hcur1 : st1.currentUnit = some "idmapping" :=
    (gmr_currentUnit_congr hframes1 hunit1).trans hcur
  have hblockSb1 : st1.obj.mem.blocks sb = st.obj.mem.blocks sb :=
    gmr_preserves_block hpres1 (by decide) hsbLt hsbNe
  have hsbSome1 : st1.stringBlock? [37, 115, 58, 32, 115, 117, 98, 117, 105, 100, 32,
      111, 118, 101, 114, 102, 108, 111, 119, 32, 100, 101, 116, 101, 99, 116, 101, 100,
      46, 10] = some sb := by
    unfold WState.stringBlock? at hsbSome ⊢
    rw [hstrings1]
    exact hsbSome
  have hbytes1 : ctx.stringBytes? st1.currentUnit 7 = some
      [37, 115, 58, 32, 115, 117, 98, 117, 105, 100, 32, 111, 118, 101, 114, 102, 108,
       111, 119, 32, 100, 101, 116, 101, 99, 116, 101, 100, 46, 10] := by
    rw [hcur1]; exact hbytes
  have hA1 : Sealean.C.Source.Admission.evalExpr ctx hk (M + 11) A1 st1 =
      .ok (st1, .normal, some (.ptr sb 0)) := by
    unfold A1
    exact gmr_eval_strLit ctx hk (M + 10) 7 (.array .i8 31) st1
      [37, 115, 58, 32, 115, 117, 98, 117, 105, 100, 32, 111, 118, 101, 114, 102, 108,
       111, 119, 32, 100, 101, 116, 101, 99, 116, 101, 100, 46, 10]
      sb hbytes1 hsbSome1
  -- A2: log_get_progname()
  have hres2 : ∃ f : FuncRef,
      ctx.funcOf? "idmapping" "log_get_progname" = some f ∧
        f.name = "log_get_progname" ∧ f.unit = "shadowlog" :=
    s0_resolve_log_get_progname hsel
  obtain ⟨st2, v2, hcall2, -, hrt2, hpres2, hpost2⟩ :=
    gmr_helper_log_get_progname (ctx := ctx) (o := o) (ranges := ranges)
      (currentUnit := "idmapping") (ret := .ptr .i8)
      (depth := d + 2) (fuel := M + 8) (st := st1) (args := [])
      hprof hcur1 hres2 hrt1 (by omega) hfuel (by simp [PinnedHelperPre])
  have hcallHook2 : hk.call (M + 9) (.direct "log_get_progname" false) []
      (.ptr .i8) st1 = .ok (st2, .normal, some v2) := by
    simpa [hk, machineHooks, machineAt] using hcall2
  have hargs2 : Sealean.C.Source.Admission.evalArgs ctx hk (M + 9) [] st1 =
      .ok (st1, .normal, some []) :=
    s0_evalArgs_nil_apply ctx hk (M + 8) st1
  have hA2 : Sealean.C.Source.Admission.evalExpr ctx hk (M + 10) A2 st1 =
      .ok (st2, .normal, some v2) := by
    unfold A2
    exact s0_eval_call_direct_apply ctx hk (M + 9) "log_get_progname" .func
      (.func (.ptr .i8) [] false) [] (.ptr .i8)
      st1 st1 st2 [] .normal v2 hargs2 hcallHook2
  have hframes2 : st2.frames = st.frames := hpres2.1.trans hframes1
  have hunit2 : st2.unit = st.unit := hpres2.2.1.trans hunit1
  have hglobals2 : st2.globals = st.globals :=
    hpres2.2.2.1.trans hpres1.2.2.1
  have hstrings2 : st2.strings = st.strings :=
    hpres2.2.2.2.1.trans hstrings1
  have hblockSb2 : st2.obj.mem.blocks sb = st.obj.mem.blocks sb := by
    have hsbLt1 : sb < st1.obj.mem.next :=
      Nat.lt_of_lt_of_le hsbLt hpres1.2.2.2.2.2.1
    exact (gmr_preserves_block hpres2 (by decide) hsbLt1 hsbNe).trans hblockSb1
  -- assemble argument list
  have hnilArgs : Sealean.C.Source.Admission.evalArgs ctx hk (M + 10) [] st2 =
      .ok (st2, .normal, some []) :=
    s0_evalArgs_nil_apply ctx hk (M + 9) st2
  have hargsRest2 : Sealean.C.Source.Admission.evalArgs ctx hk (M + 11) [A2] st1 =
      .ok (st2, .normal, some [v2]) :=
    s0_evalArgs_cons_apply ctx hk (M + 10) A2 [] st1 st2 st2 v2 [] hA2 hnilArgs
  have hargsRest1 : Sealean.C.Source.Admission.evalArgs ctx hk (M + 12) [A1, A2] st1 =
      .ok (st2, .normal, some [.ptr sb 0, v2]) :=
    s0_evalArgs_cons_apply ctx hk (M + 11) A1 [A2] st1 st1 st2 (.ptr sb 0) [v2]
      hA1 hargsRest2
  have hargsF : Sealean.C.Source.Admission.evalArgs ctx hk (M + 13) [A0, A1, A2] st =
      .ok (st2, .normal, some [v0, .ptr sb 0, v2]) :=
    s0_evalArgs_cons_apply ctx hk (M + 12) A0 [A1, A2] st st1 st2 v0
      [.ptr sb 0, v2] hA0 hargsRest1
  rcases hpost0 with ⟨hb, ho, -, hv0⟩
  rcases hpost2 with ⟨pb, po, -, hv2⟩
  have hpre : PinnedErrorReportPre "fprintf" { st2.world with mem := st2.obj.mem }
      [v0, .ptr sb 0, v2] := by
    refine ⟨rfl, hb, ho, sb, 0, [.ptr pb po], blk0, ?_, ?_, ?_⟩
    · rw [hv0, hv2]
    · show st2.obj.mem.blocks sb = some blk0
      rw [hblockSb2]; exact hblk0
    · exact Nat.lt_of_le_of_lt (Nat.zero_le _) hlen0
  obtain ⟨stF, z, hExtF, hmF, hwfF, hwmF, hframesF2, hunitF2, hglobalsF2,
    hstringsF2, hblocksF2, hnextF2, hshapeF⟩ :=
    gmr_externCall_fprintf (ctx := ctx) (o := o) (st := st2)
      (vs := [v0, .ptr sb 0, v2]) hext hrt2 hpre
  have hrtF : PinnedRuntimeInvariant ctx stF :=
    gmr_runtimeInvariant_errno_update hrt2 hmF hwfF hwmF hblocksF2 hshapeF
      hnextF2 hframesF2 hunitF2 hglobalsF2 hstringsF2
  let m2 : Machine := machineAt ctx o (d + 2)
  have hcallHookF : hk.call (M + 13) (.direct "fprintf" true)
      [v0, .ptr sb 0, v2] .i32 st2 =
      externCall o st2 "fprintf" [v0, .ptr sb 0, v2] .i32 st2 := by
    have h := s0_callWith_lib_apply ctx o m2 (M + 12) "fprintf"
      [v0, .ptr sb 0, v2] .i32 st2
    simpa [hk, m2, machineHooks, machineAt] using h
  have hevalF : Sealean.C.Source.Admission.evalExpr ctx hk (M + 14)
      gmrFprintfErrnoExpr st = .ok (stF, .normal, some (.int (Val.normalize 32 z))) := by
    unfold gmrFprintfErrnoExpr
    exact s0_eval_call_direct_apply ctx hk (M + 13) "fprintf" .libFunc
      (.func .i32 [(.ptr .void), (.ptr .void)] true) [A0, A1, A2] .i32
      st st2 stF [v0, .ptr sb 0, v2] .normal (.int (Val.normalize 32 z))
      hargsF
      (by
        have hbeq : (IdentKind.libFunc == IdentKind.libFunc) = true := by decide
        rw [hbeq, hcallHookF]
        exact hExtF)
  have hblocksBelow : ∀ b : Block, b < st.obj.mem.next →
      b ≠ Sealean.Extern.errnoBlock →
      stF.obj.mem.blocks b = st.obj.mem.blocks b := by
    intro b hb hbne
    have hb1 : b < st1.obj.mem.next :=
      Nat.lt_of_lt_of_le hb hpres1.2.2.2.2.2.1
    have hb2 : b < st2.obj.mem.next :=
      Nat.lt_of_lt_of_le hb1 hpres2.2.2.2.2.2.1
    have h1 := gmr_preserves_block hpres1 (by decide) hb hbne
    have h2 := gmr_preserves_block hpres2 (by decide) hb1 hbne
    have hF := hblocksF2 b hbne
    exact hF.trans (h2.trans h1)
  refine ⟨stF, z, ?_, hrtF, ?_, ?_, ?_, ?_, hblocksBelow⟩
  · simpa [hk] using hevalF
  · exact hframesF2.trans hframes2
  · exact hunitF2.trans hunit2
  · exact hglobalsF2.trans hglobals2
  · exact hstringsF2.trans hstrings2

private theorem gmr_eval_free_mappings
    (ctx : ExecCtx) (o : ExternOracle) (d M : Nat) (st : WState)
    (fr : Frame) (mapBlk : Block)
    (hext : PinnedExternContract o) (hrt : PinnedRuntimeInvariant ctx st)
    (hframe : st.frames.head? = some fr)
    (hlocM : fr.local? "mappings" =
      some { off := 24, ty := .ptr (.record "map_range" 24 8) })
    (hloadMappings : loadScalar st.obj { block := fr.block, off := 24 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk 0))
    (hmapSome : ∃ blk : Alloc, st.obj.mem.blocks mapBlk = some blk)
    (hmapNeErrno : mapBlk ≠ Sealean.Extern.errnoBlock) :
    ∃ stF : WState,
      Sealean.C.Source.Admission.evalExpr ctx
        (machineHooks (machineAt ctx o (d + 3))) (M + 12) gmrFreeMappingsExpr st =
        .ok (stF, .normal, some .undef) ∧
      stF.frames = st.frames ∧
      (∀ x : Block, x ≠ mapBlk → x ≠ Sealean.Extern.errnoBlock →
        stF.obj.mem.blocks x = st.obj.mem.blocks x) := by
  let hk : Hooks := machineHooks (machineAt ctx o (d + 3))
  have hlocal : Sealean.C.Source.Admission.evalExpr ctx hk (M + 10)
      (.ident "mappings" .local (.ptr (.record "map_range" 24 8))) st =
      .ok (st, .normal, some (.ptr mapBlk 0)) :=
    gmr_eval_local_scalar ctx hk (M + 9) "mappings"
      (.ptr (.record "map_range" 24 8)) st fr
      { off := 24, ty := .ptr (.record "map_range" 24 8) } (.ptr mapBlk 0)
      (.ptr (.record "map_range" 24 8)) hframe hlocM rfl rfl hloadMappings
  have hm : PinnedMemProfile st.obj.mem := hrt.1
  have hwf : st.world.wellFormedB = true := hrt.2.2.1
  have hwm : st.world.mem = st.obj.mem := hrt.2.1
  rcases hmapSome with ⟨blk, hblk⟩
  have hmapBlkNe0 : mapBlk ≠ 0 := by
    intro h0
    have hmem0 : st.obj.mem.blocks 0 = none := hm.1
    rw [h0] at hblk
    rw [hmem0] at hblk
    simp at hblk
  have htarget : freeTarget (.ptr mapBlk 0) = some mapBlk := by
    simp [freeTarget, hmapBlkNe0]
  have hwfW : ({ st.world with mem := st.obj.mem } : Sealean.Extern.World).wellFormedB = true := by
    simpa [Sealean.Extern.World.wellFormedB, hwm] using hwf
  have hpre : Sealean.Extern.freePreW { st.world with mem := st.obj.mem }
      [.ptr mapBlk 0] = true := by
    simp [Sealean.Extern.freePreW, freePre, htarget, hblk, hwfW]
  have hnotErrno : ∀ (a : Val), [.ptr mapBlk 0] = [a] → ∀ b : Block,
      freeTarget a = some b → b ≠ Sealean.Extern.errnoBlock := by
    intro a ha b hb
    have ha' : a = .ptr mapBlk 0 := by
      have h := ha
      simp only [List.cons.injEq, List.nil_eq, and_true] at h
      exact h.symm
    subst a
    have hsome : freeTarget (.ptr mapBlk 0) = some b := hb
    rw [htarget] at hsome
    injection hsome with hbEq
    subst b
    exact hmapNeErrno
  obtain ⟨stF, hcall, -, -, hframesF, hblockEqF⟩ :=
    gmr_externCall_free (ctx := ctx) (o := o) (st := st) (vs := [.ptr mapBlk 0])
      hext hrt hpre hnotErrno
  have hnil : Sealean.C.Source.Admission.evalArgs ctx hk (M + 10) [] st =
      .ok (st, .normal, some []) :=
    s0_evalArgs_nil_apply ctx hk (M + 9) st
  have hargs : Sealean.C.Source.Admission.evalArgs ctx hk (M + 11)
      [(.ident "mappings" .local (.ptr (.record "map_range" 24 8)))] st =
      .ok (st, .normal, some [.ptr mapBlk 0]) :=
    s0_evalArgs_cons_apply ctx hk (M + 10)
      (.ident "mappings" .local (.ptr (.record "map_range" 24 8))) []
      st st st (.ptr mapBlk 0) [] hlocal hnil
  let m2 : Machine := machineAt ctx o (d + 2)
  have hcallHook : hk.call (M + 11) (.direct "free" true)
      [.ptr mapBlk 0] .void st =
      externCall o st "free" [.ptr mapBlk 0] .void st := by
    have h := s0_callWith_lib_apply ctx o m2 (M + 10) "free"
      [.ptr mapBlk 0] .void st
    simpa [hk, m2, machineHooks, machineAt] using h
  have heval : Sealean.C.Source.Admission.evalExpr ctx hk (M + 12)
      gmrFreeMappingsExpr st = .ok (stF, .normal, some .undef) := by
    unfold gmrFreeMappingsExpr
    exact s0_eval_call_direct_apply ctx hk (M + 11) "free" .libFunc
      (.func .void [(.ptr .void)] false)
      [(.ident "mappings" .local (.ptr (.record "map_range" 24 8)))] .void
      st st stF [.ptr mapBlk 0] .normal .undef hargs
      (by
        have hbeq : (IdentKind.libFunc == IdentKind.libFunc) = true := by decide
        rw [hbeq, hcallHook]
        exact hcall)
  refine ⟨stF, ?_, hframesF, ?_⟩
  · simpa [hk] using heval
  · intro x hxMap hxErr
    exact hblockEqF (.ptr mapBlk 0) rfl mapBlk htarget x hxMap hxErr

private theorem gmr_runtimeInvariant_pushScope {ctx : ExecCtx} {st : WState}
    (hrt : PinnedRuntimeInvariant ctx st) :
    PinnedRuntimeInvariant ctx
      (updateTop st (fun f => { f with scopes := (f.locals, f.cursor) :: f.scopes })) := by
  cases hfr : st.frames with
  | nil =>
      simpa [updateTop, hfr] using hrt
  | cons f rest =>
      rcases hrt with ⟨hmem, hwmem, hwf, hptr, hstr, hframeInv, hstrlt, hgloblt⟩
      let fn : Frame := { f with scopes := (f.locals, f.cursor) :: f.scopes }
      have hst : updateTop st (fun f => { f with scopes := (f.locals, f.cursor) :: f.scopes })
          = { st with frames := fn :: rest } := by
        simp [updateTop, hfr, fn]
      rw [hst]
      refine ⟨hmem, hwmem, hwf, hptr, hstr, ?_, hstrlt, hgloblt⟩
      intro f' hf'
      simp only [List.mem_cons] at hf'
      rcases hf' with hEq | hrest
      · subst hEq
        obtain ⟨blk, hblk, hcan, hcur, hret, hloc, hsc⟩ :=
          hframeInv f (by rw [hfr]; exact List.mem_cons_self)
        refine ⟨blk, hblk, hcan, hcur, hret, ?_, ?_⟩
        · intro p hp
          exact hloc p hp
        · intro sc hscm p hp
          change sc ∈ (f.locals, f.cursor) :: f.scopes at hscm
          simp only [List.mem_cons] at hscm
          rcases hscm with hscEq | hscMem
          · cases hscEq
            exact hloc p hp
          · exact hsc sc hscMem p hp
      · exact hframeInv f' (by rw [hfr]; exact List.mem_cons_of_mem f hrest)

private theorem GmrLoopInv.pushScope
    {ctx : ExecCtx} {ranges : Nat}
    {fr : Frame} {rest : List Frame} {blk0 : Alloc}
    {mapBlk argvBlk : Block} {mapOff : Offset}
    {mapAlloc argvAlloc : Alloc} {k : Nat} {st : WState}
    (hinv : GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc k st) :
    GmrLoopInv ctx ranges
      { fr with scopes := (fr.locals, fr.cursor) :: fr.scopes } rest blk0
      mapBlk argvBlk mapOff mapAlloc argvAlloc k
      (updateTop st (fun f => { f with scopes := (f.locals, f.cursor) :: f.scopes })) := by
  let frS : Frame := { fr with scopes := (fr.locals, fr.cursor) :: fr.scopes }
  let stS : WState := updateTop st (fun f => { f with scopes := (f.locals, f.cursor) :: f.scopes })
  change GmrLoopInv ctx ranges frS rest blk0 mapBlk argvBlk mapOff
    mapAlloc argvAlloc k stS
  have hframesS : stS.frames = frS :: rest := by
    simp [stS, frS, updateTop, hinv.frames]
  have hobjS : stS.obj = st.obj := by
    simp [stS, updateTop, hinv.frames]
  have hglobalsS : stS.globals = st.globals := by
    simp [stS, updateTop, hinv.frames]
  have hstringsS : stS.strings = st.strings := by
    simp [stS, updateTop, hinv.frames]
  have hrtS : PinnedRuntimeInvariant ctx stS :=
    gmr_runtimeInvariant_pushScope hinv.runtime
  exact {
    frames := hframesS
    unit := hinv.unit
    cursor := hinv.cursor
    frameShape := by simpa [hobjS, frS] using hinv.frameShape
    runtime := hrtS
    frameNeErrno := hinv.frameNeErrno
    frameNeGlob := by
      intro g hg
      rw [hglobalsS] at hg
      exact hinv.frameNeGlob g hg
    frameNeStr := by
      intro p hp
      rw [hstringsS] at hp
      exact hinv.frameNeStr p hp
    locM := hinv.locM
    locArgv := hinv.locArgv
    locI := hinv.locI
    locMappings := hinv.locMappings
    locRanges := hinv.locRanges
    loadM := by rw [hobjS]; exact hinv.loadM
    loadArgv := by rw [hobjS]; exact hinv.loadArgv
    loadI := by rw [hobjS]; exact hinv.loadI
    loadMappings := by rw [hobjS]; exact hinv.loadMappings
    loadRanges := by rw [hobjS]; exact hinv.loadRanges
    kLe := hinv.kLe
    mapOffZero := hinv.mapOffZero
    overflowBound := hinv.overflowBound
    mapShape := by simpa [hobjS] using hinv.mapShape
    curBound8 := hinv.curBound8
    curBound16 := hinv.curBound16
    curBound24 := hinv.curBound24
    curAlign0 := hinv.curAlign0
    curAlign8 := hinv.curAlign8
    curAlign16 := hinv.curAlign16
    mapNeErrno := hinv.mapNeErrno
    mapNeFrame := hinv.mapNeFrame
    mapNeGlob := by
      intro g hg
      rw [hglobalsS] at hg
      exact hinv.mapNeGlob g hg
    mapNeStr := by
      intro p hp
      rw [hstringsS] at hp
      exact hinv.mapNeStr p hp
    mapBlkNeArgv := hinv.mapBlkNeArgv
    argvShape := by simpa [hobjS] using hinv.argvShape
    argvNeErrno := hinv.argvNeErrno
    argvNeFrame := hinv.argvNeFrame
    argvNeMap := hinv.argvNeMap
    argvRows := by
      intro j hkj hjr
      simpa [hobjS] using hinv.argvRows j hkj hjr
    zeroFrom := by
      intro j hkj hjr
      simpa [hobjS] using hinv.zeroFrom j hkj hjr
    exitMappings := by
      refine ⟨fr.locals, fr.cursor, fr.scopes, rfl, ?_⟩
      simpa [frS] using hinv.locMappings }

private theorem gmr_mod8_24 (x r : Nat) (hr : r = 0 ∨ r = 8 ∨ r = 16) :
    (24 * x + r) % 8 = 0 := by
  rcases hr with rfl | rfl | rfl
  · refine Nat.mod_eq_zero_of_dvd ⟨3 * x, ?_⟩
    rw [Nat.add_zero, show (24 : Nat) = 8 * 3 by decide, Nat.mul_assoc]
  · refine Nat.mod_eq_zero_of_dvd ⟨3 * x + 1, ?_⟩
    rw [Nat.mul_add, Nat.mul_one, show (24 : Nat) = 8 * 3 by decide, Nat.mul_assoc]
  · refine Nat.mod_eq_zero_of_dvd ⟨3 * x + 2, ?_⟩
    rw [Nat.mul_add, show (8 : Nat) * 2 = 16 by decide,
      show (24 : Nat) = 8 * 3 by decide, Nat.mul_assoc]

private theorem gmr_next_bound (mapOff k ranges r : Nat) (hoff : mapOff = 0)
    (hr : r ≤ 24) (hk : k + 1 < ranges) :
    mapOff + 24 * (k + 1) + r ≤ 24 * ranges := by
  subst hoff
  rw [Nat.zero_add]
  have hk2 : k + 2 ≤ ranges := by omega
  have hm := Nat.mul_le_mul_left 24 hk2
  have heq : 24 * (k + 2) = 24 * (k + 1) + 24 := by
    rw [show k + 2 = (k + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
  have hm' : 24 * (k + 1) + 24 ≤ 24 * ranges := by
    rw [← heq]
    exact hm
  exact Nat.le_trans (Nat.add_le_add_left hr (24 * (k + 1))) hm'

private theorem GmrLoopInv.popPushed
    {ctx : ExecCtx} {ranges : Nat}
    {fr : Frame} {rest : List Frame} {blk0 : Alloc}
    {mapBlk argvBlk : Block} {mapOff : Offset}
    {mapAlloc argvAlloc : Alloc} {k : Nat} {st : WState}
    (hinvS : GmrLoopInv ctx ranges
      { fr with scopes := (fr.locals, fr.cursor) :: fr.scopes } rest
      blk0 mapBlk argvBlk mapOff mapAlloc argvAlloc k st)
    (hExit : ∃ (ls : List (String × LocalVal)) (cur : Offset)
      (scRest : List (List (String × LocalVal) × Offset)),
      fr.scopes = (ls, cur) :: scRest ∧
      ({ fr with scopes := scRest, locals := ls, cursor := cur } : Frame).local? "mappings" =
        some { off := 24, ty := .ptr (.record "map_range" 24 8) }) :
    GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc k { st with frames := fr :: rest } := by
  let frS : Frame := { fr with scopes := (fr.locals, fr.cursor) :: fr.scopes }
  have hfrInvS := hinvS.runtime
  obtain ⟨_, _, _, _, _, hframeInvS, _, _⟩ := hinvS.runtime
  obtain ⟨blk, hblkS, hcanS, hcurS, hretS, hlocS, hscS⟩ :=
    hframeInvS frS (by rw [hinvS.frames]; exact List.mem_cons_self)
  have hblk : st.obj.mem.blocks fr.block = some blk := by
    simpa [frS] using hblkS
  have hcur : fr.cursor ≤ blk.size := hcurS
  have hret : fr.retSlot + 8 ≤ blk.size := hretS
  have hloc : ∀ p ∈ fr.locals, p.2.off + p.2.ty.sizeOf ≤ blk.size := hlocS
  have hsc : ∀ sc ∈ fr.scopes, ∀ p ∈ sc.1, p.2.off + p.2.ty.sizeOf ≤ blk.size := by
    intro sc hscm p hp
    exact hscS sc (by
      change sc ∈ (fr.locals, fr.cursor) :: fr.scopes
      exact List.mem_cons_of_mem _ hscm) p hp
  have hrtE : PinnedRuntimeInvariant ctx { st with frames := fr :: rest } :=
    gmr_restoreTop_runtimeInvariant hinvS.runtime hinvS.frames
      ⟨blk, hblk, hcanS, hcur, hret, hloc, hsc⟩
  exact {
    frames := rfl
    unit := hinvS.unit
    cursor := hinvS.cursor
    frameShape := by simpa [frS] using hinvS.frameShape
    runtime := hrtE
    frameNeErrno := by simpa [frS] using hinvS.frameNeErrno
    frameNeGlob := by simpa [frS] using hinvS.frameNeGlob
    frameNeStr := by simpa [frS] using hinvS.frameNeStr
    locM := hinvS.locM
    locArgv := hinvS.locArgv
    locI := hinvS.locI
    locMappings := hinvS.locMappings
    locRanges := hinvS.locRanges
    loadM := hinvS.loadM
    loadArgv := hinvS.loadArgv
    loadI := hinvS.loadI
    loadMappings := hinvS.loadMappings
    loadRanges := hinvS.loadRanges
    kLe := hinvS.kLe
    mapOffZero := hinvS.mapOffZero
    overflowBound := hinvS.overflowBound
    mapShape := hinvS.mapShape
    curBound8 := hinvS.curBound8
    curBound16 := hinvS.curBound16
    curBound24 := hinvS.curBound24
    curAlign0 := hinvS.curAlign0
    curAlign8 := hinvS.curAlign8
    curAlign16 := hinvS.curAlign16
    mapNeErrno := hinvS.mapNeErrno
    mapNeFrame := by simpa [frS] using hinvS.mapNeFrame
    mapNeGlob := hinvS.mapNeGlob
    mapNeStr := hinvS.mapNeStr
    mapBlkNeArgv := hinvS.mapBlkNeArgv
    argvShape := hinvS.argvShape
    argvNeErrno := hinvS.argvNeErrno
    argvNeFrame := by simpa [frS] using hinvS.argvNeFrame
    argvNeMap := hinvS.argvNeMap
    argvRows := by simpa [frS] using hinvS.argvRows
    zeroFrom := hinvS.zeroFrom
    exitMappings := hExit }

private theorem GmrLoopInv.after_eval57
    {ctx : ExecCtx} {ranges : Nat}
    {fr : Frame} {rest : List Frame} {blk0 : Alloc}
    {mapBlk argvBlk : Block} {mapOff : Offset}
    {mapAlloc argvAlloc : Alloc} {k : Nat} {st st' : WState}
    (hinv : GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc k st)
    (hk : k < ranges)
    (hframes : st'.frames = st.frames)
    (hglobals : st'.globals = st.globals)
    (hstrings : st'.strings = st.strings)
    (hrt : PinnedRuntimeInvariant ctx st')
    (hfrShape : ∃ blkF' : Alloc, st'.obj.mem.blocks fr.block = some blkF' ∧
      blkF'.size = 84 ∧ blkF'.writable = (fun _ => true))
    (hother : ∀ b : Block, b ≠ fr.block → st'.obj.mem.blocks b = st.obj.mem.blocks b)
    (hloadI : loadScalar st'.obj { block := fr.block, off := 40 } .i32 =
      .ok (.int (3 * (k : Int) + 3)))
    (hloadM : loadScalar st'.obj { block := fr.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) =
      .ok (.ptr mapBlk (mapOff + 24 * k + 24)))
    (hload8 : loadScalar st'.obj { block := fr.block, off := 8 } .i32 =
      loadScalar st.obj { block := fr.block, off := 8 } .i32)
    (hload16 : loadScalar st'.obj { block := fr.block, off := 16 } (.ptr (.ptr .i8)) =
      loadScalar st.obj { block := fr.block, off := 16 } (.ptr (.ptr .i8)))
    (hload24 : loadScalar st'.obj { block := fr.block, off := 24 }
        (.ptr (.record "map_range" 24 8)) =
      loadScalar st.obj { block := fr.block, off := 24 }
        (.ptr (.record "map_range" 24 8))) :
    GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc (k + 1) st' := by
  have h3k : (3 : Int) * ((k + 1 : Nat) : Int) = 3 * (k : Int) + 3 := by
    rw [Int.natCast_add, Int.mul_add]
    rfl
  have hmul : mapOff + 24 * (k + 1) = mapOff + 24 * k + 24 := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
  have hmapShape : ∃ blkM : Alloc, st'.obj.mem.blocks mapBlk = some blkM ∧
      blkM.size = 24 * ranges ∧ blkM.canWrite 0 (24 * ranges) = true := by
    rcases hinv.mapShape with ⟨blkM, hblkM, hszM, hcanM⟩
    exact ⟨blkM, (hother mapBlk hinv.mapNeFrame).trans hblkM, hszM, hcanM⟩
  have hargvShape : ∃ blkA : Alloc, st'.obj.mem.blocks argvBlk = some blkA ∧
      8 * (3 * ranges) ≤ blkA.size := by
    rcases hinv.argvShape with ⟨blkA, hblkA, hboundA⟩
    exact ⟨blkA, (hother argvBlk hinv.argvNeFrame).trans hblkA, hboundA⟩
  have hkeep : ∀ (sb : Block) (so : Offset) (sbytes : List UInt8) (off : Offset),
      loadScalar st.obj { block := argvBlk, off := off } (.ptr .i8) =
        .ok (.ptr sb so) →
      CStringAt st.obj.mem sb so sbytes →
      sb ≠ fr.block → sb ≠ Sealean.Extern.errnoBlock → sb ≠ mapBlk →
      loadScalar st'.obj { block := argvBlk, off := off } (.ptr .i8) =
        .ok (.ptr sb so) ∧
      CStringAt st'.obj.mem sb so sbytes ∧
      sb ≠ fr.block ∧ sb ≠ Sealean.Extern.errnoBlock ∧ sb ≠ mapBlk := by
    intro sb so sbytes off hload hcs hneF hneE hneM
    have hbArgv : st'.obj.mem.blocks argvBlk = st.obj.mem.blocks argvBlk :=
      hother argvBlk hinv.argvNeFrame
    have hbSb : st'.obj.mem.blocks sb = st.obj.mem.blocks sb :=
      hother sb hneF
    refine ⟨?_, ?_, hneF, hneE, hneM⟩
    · rw [totality_loadScalar_congr_blocks (obj := st'.obj) (obj' := st.obj)
        (r := { block := argvBlk, off := off }) (t := .ptr .i8) hbArgv]
      exact hload
    · rw [totality_cstringAt_congr_blocks (m := st'.obj.mem) (m' := st.obj.mem)
        (b := sb) (o := so) (s := sbytes) hbSb]
      exact hcs
  have hzero : ∀ j : Nat, k + 1 < j → j < ranges →
      loadScalar st'.obj { block := mapBlk, off := mapOff + 24 * j } .u64 =
        .ok (.int 0) ∧
      loadScalar st'.obj { block := mapBlk, off := mapOff + 24 * j + 8 } .u64 =
        .ok (.int 0) ∧
      loadScalar st'.obj { block := mapBlk, off := mapOff + 24 * j + 16 } .u64 =
        .ok (.int 0) := by
    intro j hkj hjr
    have hkj0 : k < j := Nat.lt_trans (Nat.lt_succ_self k) hkj
    obtain ⟨hU, hL, hC⟩ := hinv.zeroFrom j hkj0 hjr
    have hbMap : st'.obj.mem.blocks mapBlk = st.obj.mem.blocks mapBlk :=
      hother mapBlk hinv.mapNeFrame
    refine ⟨?_, ?_, ?_⟩
    · rw [totality_loadScalar_congr_blocks (obj := st'.obj) (obj' := st.obj)
        (r := { block := mapBlk, off := mapOff + 24 * j }) (t := .u64) hbMap]
      exact hU
    · rw [totality_loadScalar_congr_blocks (obj := st'.obj) (obj' := st.obj)
        (r := { block := mapBlk, off := mapOff + 24 * j + 8 }) (t := .u64) hbMap]
      exact hL
    · rw [totality_loadScalar_congr_blocks (obj := st'.obj) (obj' := st.obj)
        (r := { block := mapBlk, off := mapOff + 24 * j + 16 }) (t := .u64) hbMap]
      exact hC
  exact {
    frames := by rw [hframes]; exact hinv.frames
    unit := hinv.unit
    cursor := hinv.cursor
    frameShape := hfrShape
    runtime := hrt
    frameNeErrno := hinv.frameNeErrno
    frameNeGlob := by
      intro g hg
      rw [hglobals] at hg
      exact hinv.frameNeGlob g hg
    frameNeStr := by
      intro p hp
      rw [hstrings] at hp
      exact hinv.frameNeStr p hp
    locM := hinv.locM
    locArgv := hinv.locArgv
    locI := hinv.locI
    locMappings := hinv.locMappings
    locRanges := hinv.locRanges
    loadM := by rw [hmul]; exact hloadM
    loadArgv := hload16.trans hinv.loadArgv
    loadI := by rw [h3k]; exact hloadI
    loadMappings := hload24.trans hinv.loadMappings
    loadRanges := hload8.trans hinv.loadRanges
    kLe := Nat.succ_le_of_lt hk
    mapOffZero := hinv.mapOffZero
    overflowBound := hinv.overflowBound
    mapShape := hmapShape
    curBound8 := by
      intro hlt
      exact gmr_next_bound mapOff k ranges 8 hinv.mapOffZero (by decide) hlt
    curBound16 := by
      intro hlt
      exact gmr_next_bound mapOff k ranges 16 hinv.mapOffZero (by decide) hlt
    curBound24 := by
      intro hlt
      exact gmr_next_bound mapOff k ranges 24 hinv.mapOffZero (by decide) hlt
    curAlign0 := by
      rw [hinv.mapOffZero, Nat.zero_add]
      exact gmr_mod8_24 (k + 1) 0 (Or.inl rfl)
    curAlign8 := by
      rw [hinv.mapOffZero, Nat.zero_add]
      exact gmr_mod8_24 (k + 1) 8 (Or.inr (Or.inl rfl))
    curAlign16 := by
      rw [hinv.mapOffZero, Nat.zero_add]
      exact gmr_mod8_24 (k + 1) 16 (Or.inr (Or.inr rfl))
    mapNeErrno := hinv.mapNeErrno
    mapNeFrame := hinv.mapNeFrame
    mapNeGlob := by
      intro g hg
      rw [hglobals] at hg
      exact hinv.mapNeGlob g hg
    mapNeStr := by
      intro p hp
      rw [hstrings] at hp
      exact hinv.mapNeStr p hp
    mapBlkNeArgv := hinv.mapBlkNeArgv
    argvShape := hargvShape
    argvNeErrno := hinv.argvNeErrno
    argvNeFrame := hinv.argvNeFrame
    argvNeMap := hinv.argvNeMap
    argvRows := by
      intro j hkj hjr
      have hkj0 : k ≤ j := Nat.le_trans (Nat.le_succ k) hkj
      obtain ⟨p0, p1, p2⟩ := hinv.argvRows j hkj0 hjr
      obtain ⟨sb0, so0, sb0b, hload0, hcs0, hneF0, hneE0, hneM0⟩ := p0
      obtain ⟨sb1, so1, sb1b, hload1, hcs1, hneF1, hneE1, hneM1⟩ := p1
      obtain ⟨sb2, so2, sb2b, hload2, hcs2, hneF2, hneE2, hneM2⟩ := p2
      refine ⟨⟨sb0, so0, sb0b, ?_⟩, ⟨sb1, so1, sb1b, ?_⟩,
        ⟨sb2, so2, sb2b, ?_⟩⟩
      · exact hkeep sb0 so0 sb0b (8 * (3 * j)) hload0 hcs0
          hneF0 hneE0 hneM0
      · exact hkeep sb1 so1 sb1b (8 * (3 * j + 1)) hload1 hcs1
          hneF1 hneE1 hneM1
      · exact hkeep sb2 so2 sb2b (8 * (3 * j + 2)) hload2 hcs2
          hneF2 hneE2 hneM2
    zeroFrom := hzero
    exitMappings := hinv.exitMappings }

private theorem gmr_run_parse_fail
    (ctx : ExecCtx) (o : ExternOracle) (d ranges p : Nat)
    (fr : Frame) (rest : List Frame) (blk0 : Alloc)
    (mapBlk argvBlk : Block) (mapOff : Offset)
    (mapAlloc argvAlloc : Alloc) (k : Nat) (st : WState) (last : Option Val)
    (hinv : GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc k st)
    (hsel : SelectedBodiesPinned ctx) (hext : PinnedExternContract o)
    (hprof : PinnedProfileContract ctx o ranges) (hd : 2 ≤ d)
    (hpEnter : gmrCode[p]? = some .enterScope)
    (hpJf : gmrCode[p + 1]? = some (.jumpIfFalse gmrErrnoEq34 (p + 3)))
    (hpEval31 : gmrCode[p + 2]? = some (.eval gmrFprintfErrnoExpr))
    (hpNop32 : gmrCode[p + 3]? = some .nop)
    (hpEval33 : gmrCode[p + 4]? = some (.eval gmrFreeMappingsExpr))
    (hpRet34 : gmrCode[p + 5]? = some (.ret (some gmrRetNullExpr)))
    (M : Nat) (hfuel : pinnedProfileFuel ranges ≤ M) :
    ∃ (st' : WState) (fr' : Frame) (blkF' : Alloc),
      runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 9) gmrCode p last st =
        .ok (st', .ret (some (.ptr 0 0)), none) ∧
      st'.frames = fr' :: rest ∧ fr'.block = fr.block ∧
      st'.obj.mem.blocks fr.block = some blkF' ∧
      blkF'.size = 84 ∧ blkF'.writable = (fun _ => true) := by
  let m : Machine := machineAt ctx o (d + 3)
  let hk : Hooks := machineHooks m
  let pushFun : Frame → Frame := fun f =>
    { f with scopes := (f.locals, f.cursor) :: f.scopes }
  let stS : WState := updateTop st pushFun
  have hstep1 : runInstrsWith ctx o m (M + 9) gmrCode p last st =
      runInstrsWith ctx o m (M + 8) gmrCode (p + 1) last stS := by
    have h := gmr_run_enterScope ctx o m (M + 8) gmrCode p last st hpEnter
    simpa [stS, pushFun] using h
  let frS : Frame := { fr with scopes := (fr.locals, fr.cursor) :: fr.scopes }
  have hinvS : GmrLoopInv ctx ranges frS rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc k stS := by
    simpa [frS, stS, pushFun] using hinv.pushScope
  have hcurS : stS.currentUnit = some "idmapping" := by
    simp [WState.currentUnit, hinvS.frames, hinvS.unit]
  have hPge8 : 8 ≤ pinnedProfileFuel ranges := by
    unfold pinnedProfileFuel; omega
  have hM8 : 8 ≤ M := Nat.le_trans hPge8 hfuel
  obtain ⟨stE, x, herrEval, hrtE, hframesE, hunitE, hglobalsE, hstringsE,
    hnextE, hblocksE⟩ :=
    gmr_eval_errno_eq34 ctx o d M stS hext hinvS.runtime
  have herrEval' : Sealean.C.Source.Admission.evalExpr ctx hk (M + 7)
      gmrErrnoEq34 stS =
      .ok (stE, .normal, some (.int (if x = 34 then 1 else 0))) := by
    simpa [hk, m] using herrEval
  have hbTruth : truthyM (.int (if x = 34 then (1 : Int) else 0)) stE =
      .ok (stE, .normal, some (decide (x = 34))) := by
    rw [gmr_truthy_int]
    have hd : decide ((if x = 34 then (1 : Int) else 0) ≠ 0) = decide (x = 34) := by
      by_cases hx : x = 34 <;> simp [hx]
    rw [hd]
    exact totality_evalM_pure_apply (decide (x = 34)) stE
  have hstep2 : runInstrsWith ctx o m (M + 8) gmrCode (p + 1) last stS =
      runInstrsWith ctx o m (M + 7) gmrCode
        (if decide (x = 34) then p + 2 else p + 3) last stE := by
    exact gmr_run_jumpIfFalse ctx o m (M + 7) gmrCode (p + 1) last stS stE
      gmrErrnoEq34 (p + 3) (.int (if x = 34 then 1 else 0)) (decide (x = 34))
      hpJf herrEval' hbTruth
  have hframeS : stS.frames.head? = some frS := by
    rw [hinvS.frames]; rfl
  have hmS : PinnedMemProfile stS.obj.mem := hinvS.runtime.1
  obtain ⟨blkF, hblkF, hsizeF, hwrF⟩ := hinvS.frameShape
  have hfrLt : frS.block < stS.obj.mem.next :=
    gmr_block_lt_next hmS (by rw [hblkF]; simp)
  have hstSframes : stS.frames = frS :: rest := hinvS.frames
  have hblkE : stE.obj.mem.blocks frS.block = some blkF := by
    have hbe := hblocksE frS.block hinvS.frameNeErrno
    rw [hbe]
    exact hblkF
  have hfrLtE : frS.block < stE.obj.mem.next := by rw [hnextE]; exact hfrLt
  have hframeE : stE.frames.head? = some frS := by
    rw [hframesE, hinvS.frames]; rfl
  have hlocM : frS.local? "mappings" =
      some { off := 24, ty := .ptr (.record "map_range" 24 8) } := by
    simpa [frS] using hinvS.locMappings
  have hloadMappingsE : loadScalar stE.obj { block := frS.block, off := 24 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk 0) := by
    have hbeq : stE.obj.mem.blocks frS.block = stS.obj.mem.blocks frS.block :=
      hblocksE frS.block hinvS.frameNeErrno
    have hloadEq := totality_loadScalar_congr_blocks (obj := stE.obj) (obj' := stS.obj)
      (r := { block := frS.block, off := 24 })
      (t := (.ptr (.record "map_range" 24 8))) hbeq
    rw [hloadEq]
    simpa [hinvS.mapOffZero] using hinvS.loadMappings
  obtain ⟨blkM, hblkM, hsizeM, _⟩ := hinvS.mapShape
  have hmapLt : mapBlk < stS.obj.mem.next :=
    gmr_block_lt_next hmS (by rw [hblkM]; simp)
  have hmapLtE : mapBlk < stE.obj.mem.next := by rw [hnextE]; exact hmapLt
  have hmapSomeE : ∃ blk : Alloc, stE.obj.mem.blocks mapBlk = some blk :=
    ⟨blkM, by rw [hblocksE mapBlk hinvS.mapNeErrno]; exact hblkM⟩
  by_cases hx : x = 34
  · have hdec : decide (x = 34) = true := by simp [hx]
    have hstep2T : runInstrsWith ctx o m (M + 8) gmrCode (p + 1) last stS =
        runInstrsWith ctx o m (M + 7) gmrCode (p + 2) last stE := by
      simpa [hdec] using hstep2
    have hcurE : stE.currentUnit = some "idmapping" :=
      (gmr_currentUnit_congr hframesE hunitE).trans hcurS
    have hPg : pinnedProfileFuel ranges ≤ (M - 8) + 8 := by omega
    obtain ⟨stF1, z, hevalPrintf, hrtF1, hframesF1, hunitF1, hglobalsF1,
      hstringsF1, hblocksF1⟩ :=
      gmr_eval_fprintf_errno ctx o d ranges (M - 8) stE hsel hext hprof hd
        hcurE hrtE hPg
    have hevalPrintf' : Sealean.C.Source.Admission.evalExpr ctx hk (M + 6)
        gmrFprintfErrnoExpr stE =
        .ok (stF1, .normal, some (.int (Val.normalize 32 z))) := by
      have hEq : M - 8 + 14 = M + 6 := by omega
      simpa [hk, m, hEq] using hevalPrintf
    let l3 : Option Val := some (.int (Val.normalize 32 z))
    have hstep3T : runInstrsWith ctx o m (M + 7) gmrCode (p + 2) last stE =
        runInstrsWith ctx o m (M + 6) gmrCode (p + 3) l3 stF1 := by
      have h := gmr_run_eval ctx o m (M + 6) gmrCode (p + 2) last stE stF1
        gmrFprintfErrnoExpr (.int (Val.normalize 32 z)) hpEval31 hevalPrintf'
      simpa [l3] using h
    have hstep4T : runInstrsWith ctx o m (M + 6) gmrCode (p + 3) l3 stF1 =
        runInstrsWith ctx o m (M + 5) gmrCode (p + 4) l3 stF1 := by
      have h := gmr_run_nop ctx o m (M + 5) gmrCode (p + 3) l3 stF1 hpNop32
      simpa using h
    have hframeF1 : stF1.frames.head? = some frS := by
      rw [hframesF1, hframesE, hinvS.frames]; rfl
    have hloadF1 : loadScalar stF1.obj { block := frS.block, off := 24 }
        (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk 0) := by
      have hbeq1 : stF1.obj.mem.blocks frS.block = stE.obj.mem.blocks frS.block :=
        hblocksF1 frS.block hfrLtE hinvS.frameNeErrno
      have hloadEq1 := totality_loadScalar_congr_blocks (obj := stF1.obj)
        (obj' := stE.obj) (r := { block := frS.block, off := 24 })
        (t := (.ptr (.record "map_range" 24 8))) hbeq1
      rw [hloadEq1]
      exact hloadMappingsE
    have hmapSomeF1 : ∃ blk : Alloc, stF1.obj.mem.blocks mapBlk = some blk :=
      ⟨blkM, (hblocksF1 mapBlk hmapLtE hinvS.mapNeErrno).trans
        (by rw [hblocksE mapBlk hinvS.mapNeErrno]; exact hblkM)⟩
    have hfreeEq : M - 8 + 12 = M + 4 := by omega
    have hblkF1 : stF1.obj.mem.blocks frS.block = some blkF := by
      have hbe := hblocksF1 frS.block hfrLtE hinvS.frameNeErrno
      rw [hbe]
      exact hblkE
    obtain ⟨stFree, hevalFree, hframesFreeT, hblockFreeT⟩ :=
      gmr_eval_free_mappings ctx o d (M - 8) stF1 frS mapBlk hext hrtF1
        hframeF1 hlocM hloadF1 hmapSomeF1 hinvS.mapNeErrno
    have hblkFreeT : stFree.obj.mem.blocks frS.block = some blkF := by
      have hbe := hblockFreeT frS.block (Ne.symm hinvS.mapNeFrame)
        hinvS.frameNeErrno
      rw [hbe]
      exact hblkF1
    have hframesFreeT' : stFree.frames = frS :: rest :=
      hframesFreeT.trans (hframesF1.trans (hframesE.trans hstSframes))
    have hevalFree' : Sealean.C.Source.Admission.evalExpr ctx hk (M + 4)
        gmrFreeMappingsExpr stF1 = .ok (stFree, .normal, some .undef) := by
      simpa [hk, m, hfreeEq] using hevalFree
    have hstep5T : runInstrsWith ctx o m (M + 5) gmrCode (p + 4) l3 stF1 =
        runInstrsWith ctx o m (M + 4) gmrCode (p + 5) (some .undef) stFree := by
      have h := gmr_run_eval ctx o m (M + 4) gmrCode (p + 4) l3 stF1 stFree
        gmrFreeMappingsExpr .undef hpEval33 hevalFree'
      simpa using h
    have hretEval : Sealean.C.Source.Admission.evalExpr ctx hk (M + 3)
        gmrRetNullExpr stFree = .ok (stFree, .normal, some (.ptr 0 0)) := by
      have h := gmr_ret_null_rfl ctx hk (M + 1) stFree
      have hEq : M + 1 + 2 = M + 3 := by omega
      simpa [hEq] using h
    have hstep6T : runInstrsWith ctx o m (M + 4) gmrCode (p + 5)
        (some .undef) stFree =
        .ok (stFree, .ret (some (.ptr 0 0)), none) := by
      rw [show M + 4 = (M + 3) + 1 by omega]
      rw [totality_runInstrsWith_ret_some ctx o m (M + 3) gmrCode (p + 5)
        (some .undef) gmrRetNullExpr hpRet34]
      rw [totality_evalM_bind_apply]
      unfold EvalM.bind
      rw [hretEval]
      dsimp only
      exact totality_evalM_ret_apply (some (.ptr 0 0)) stFree
    refine ⟨stFree, frS, blkF, ?_, hframesFreeT', rfl, hblkFreeT, hsizeF, hwrF⟩
    rw [hstep1, hstep2T, hstep3T, hstep4T, hstep5T, hstep6T]
  · have hdec : decide (x = 34) = false := by simp [hx]
    have hstep2F : runInstrsWith ctx o m (M + 8) gmrCode (p + 1) last stS =
        runInstrsWith ctx o m (M + 7) gmrCode (p + 3) last stE := by
      simpa [hdec] using hstep2
    have hstep3F : runInstrsWith ctx o m (M + 7) gmrCode (p + 3) last stE =
        runInstrsWith ctx o m (M + 6) gmrCode (p + 4) last stE := by
      have h := gmr_run_nop ctx o m (M + 6) gmrCode (p + 3) last stE hpNop32
      simpa using h
    have hPge7 : 7 ≤ pinnedProfileFuel ranges := by
      unfold pinnedProfileFuel; omega
    have hM7 : 7 ≤ M := Nat.le_trans hPge7 hfuel
    have hfreeEq2 : M - 7 + 12 = M + 5 := by omega
    obtain ⟨stFree, hevalFree, hframesFreeF, hblockFreeF⟩ :=
      gmr_eval_free_mappings ctx o d (M - 7) stE frS mapBlk hext hrtE
        hframeE hlocM hloadMappingsE hmapSomeE hinvS.mapNeErrno
    have hblkFreeF : stFree.obj.mem.blocks frS.block = some blkF := by
      have hbe := hblockFreeF frS.block (Ne.symm hinvS.mapNeFrame)
        hinvS.frameNeErrno
      rw [hbe]
      exact hblkE
    have hframesFreeF' : stFree.frames = frS :: rest :=
      hframesFreeF.trans (hframesE.trans hstSframes)
    have hevalFree' : Sealean.C.Source.Admission.evalExpr ctx hk (M + 5)
        gmrFreeMappingsExpr stE = .ok (stFree, .normal, some .undef) := by
      simpa [hk, m, hfreeEq2] using hevalFree
    have hstep4F : runInstrsWith ctx o m (M + 6) gmrCode (p + 4) last stE =
        runInstrsWith ctx o m (M + 5) gmrCode (p + 5) (some .undef) stFree := by
      have h := gmr_run_eval ctx o m (M + 5) gmrCode (p + 4) last stE stFree
        gmrFreeMappingsExpr .undef hpEval33 hevalFree'
      simpa using h
    have hretEval2 : Sealean.C.Source.Admission.evalExpr ctx hk (M + 4)
        gmrRetNullExpr stFree = .ok (stFree, .normal, some (.ptr 0 0)) := by
      have h := gmr_ret_null_rfl ctx hk (M + 2) stFree
      have hEq : M + 2 + 2 = M + 4 := by omega
      simpa [hEq] using h
    have hstep5F : runInstrsWith ctx o m (M + 5) gmrCode (p + 5)
        (some .undef) stFree =
        .ok (stFree, .ret (some (.ptr 0 0)), none) := by
      rw [show M + 5 = (M + 4) + 1 by omega]
      rw [totality_runInstrsWith_ret_some ctx o m (M + 4) gmrCode (p + 5)
        (some .undef) gmrRetNullExpr hpRet34]
      rw [totality_evalM_bind_apply]
      unfold EvalM.bind
      rw [hretEval2]
      dsimp only
      exact totality_evalM_ret_apply (some (.ptr 0 0)) stFree
    refine ⟨stFree, frS, blkF, ?_, hframesFreeF', rfl, hblkFreeF, hsizeF, hwrF⟩
    rw [hstep1, hstep2F, hstep3F, hstep4F, hstep5F]

private def GmrLoopBodyDisj
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (d ranges : Nat)
    (fr : Frame) (rest : List Frame) (blk0 : Alloc)
    (mapBlk argvBlk : Block) (mapOff : Offset)
    (mapAlloc argvAlloc : Alloc) : Prop :=
  ∀ (hm : m = machineAt ctx o (d + 3)),
    ∀ (hsel : SelectedBodiesPinned ctx) (hext : PinnedExternContract o)
      (hprof : PinnedProfileContract ctx o ranges) (hd : 2 ≤ d)
      (st : WState) (k fuel : Nat) (last : Option Val),
    GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc k st →
    k < ranges → fr.scopes.length = 2 →
    pinnedProfileFuel ranges + 21 ≤ fuel →
    (∃ (st' : WState) (last' : Option Val),
      runInstrsWith ctx o m fuel gmrCode 25 last st =
        runInstrsWith ctx o m (fuel - 13) gmrCode 25 last' st' ∧
      GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
        mapAlloc argvAlloc (k + 1) st') ∨
    (∃ (st' : WState) (fr' : Frame) (blkF' : Alloc),
      runInstrsWith ctx o m fuel gmrCode 25 last st =
        .ok (st', .ret (some (.ptr 0 0)), none) ∧
      st'.frames = fr' :: rest ∧ fr'.block = fr.block ∧
      st'.obj.mem.blocks fr.block = some blkF' ∧
      blkF'.size = 84 ∧ blkF'.writable = (fun _ => true))

private theorem gmr_loop_body_disj
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (d ranges : Nat)
    (fr : Frame) (rest : List Frame) (blk0 : Alloc)
    (mapBlk argvBlk : Block) (mapOff : Offset)
    (mapAlloc argvAlloc : Alloc) :
    GmrLoopBodyDisj ctx o m d ranges fr rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc := by
  unfold GmrLoopBodyDisj
  intro hm hsel hext hprof hd st k fuel last hinv hk hscope hfuel
  subst m
  let M : Nat := fuel - 13
  have hFM : fuel = M + 13 := by omega
  have hPge8 : 8 ≤ pinnedProfileFuel ranges := by
    unfold pinnedProfileFuel; omega
  have hP512 : 512 ≤ pinnedProfileFuel ranges := by
    unfold pinnedProfileFuel; omega
  have hM520 : 520 ≤ M := by
    unfold M; omega
  have hP_M8 : pinnedProfileFuel ranges ≤ M - 8 := by
    unfold M; omega
  have hP_M6 : pinnedProfileFuel ranges ≤ M - 6 := by omega
  have hP_M4 : pinnedProfileFuel ranges ≤ M - 4 := by omega
  have hP_M : pinnedProfileFuel ranges ≤ M := by omega
  have hMsub : M + 13 - 13 = M := by omega
  rw [hFM, hMsub]
  have hcondFormula := gmr_loop_cond_step ctx o (machineAt ctx o (d + 3)) ranges
    fr rest blk0 mapBlk argvBlk mapOff mapAlloc argvAlloc k st hinv (M + 4) last
  have hlt3 : 3 * (k : Int) < 3 * (ranges : Int) := by
    have hk' : (k : Int) < (ranges : Int) := Int.ofNat_lt.mpr hk
    omega
  have hdec3cond : decide (3 * (k : Int) < 3 * (ranges : Int)) = true := by
    rw [decide_eq_true_iff]; exact hlt3
  have hstepCond : runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 13)
      gmrCode 25 last st =
      runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 11)
        gmrCode 27 last st := by
    have h1 : M + 4 + 9 = M + 13 := by omega
    have h2 : M + 4 + 7 = M + 11 := by omega
    rw [h1, h2] at hcondFormula
    rw [hcondFormula]
    rw [if_pos hdec3cond]
  let frS : Frame := { fr with scopes := (fr.locals, fr.cursor) :: fr.scopes }
  let stS : WState := updateTop st (fun f =>
    { f with scopes := (f.locals, f.cursor) :: f.scopes })
  have hinvS : GmrLoopInv ctx ranges frS rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc k stS := by
    simpa [frS, stS] using hinv.pushScope
  have hstepEnter : runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 11)
      gmrCode 27 last st =
      runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 10)
        gmrCode 28 last stS := by
    have h := gmr_run_enterScope ctx o (machineAt ctx o (d + 3)) (M + 10)
      gmrCode 27 last st gmr_at_27
    simpa [stS] using h
  obtain ⟨⟨sb0, so0, sbytes0, hargvLoad0, hcs0, hsb0NeF0, hsb0NeE0, _⟩, _, _⟩ :=
    hinvS.argvRows k (Nat.le_refl k) hk
  have hf28 : pinnedProfileFuel ranges ≤ (M - 34) + 30 := by omega
  obtain ⟨st1, zs1, mapCur1, hrun28, hframes1, hstatus1, hrt1, hmapCur1,
    hmapCur1Size, hmapCur1Write, hshapeMap1, hpostMap1, hpres1⟩ :=
    gmr_loop_a2i28_step ctx o d ranges (M - 34) frS rest blk0 mapBlk argvBlk
      mapOff mapAlloc argvAlloc k stS hinvS hk hd hsel hext hprof hf28
      sb0 so0 sbytes0 hargvLoad0 hcs0 hsb0NeF0 last
  have hM10Eq : M + 10 = (M - 34) + 44 := by omega
  have hM9Eq : M + 9 = (M - 34) + 43 := by omega
  have hrun28' : runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 10)
      gmrCode 28 last stS =
      runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 9)
        gmrCode (if decide (zs1 ≠ 0) then 29 else 36) last st1 := by
    rw [hM10Eq, hM9Eq]
    exact hrun28
  have hinv1 : GmrLoopInv ctx ranges frS rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc k st1 :=
    GmrLoopInv.after_a2i hinvS 0 (by decide) hframes1 hrt1 hpres1 hshapeMap1
  by_cases hz1 : zs1 = 0
  · have hdec1 : decide (zs1 ≠ 0) = false := by simp [hz1]
    have hrun28S : runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 10)
        gmrCode 28 last stS =
        runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 9)
          gmrCode 36 last st1 := by
      simpa [hdec1] using hrun28'
    have hstep36 : runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 9)
        gmrCode 36 last st1 =
        runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 8)
          gmrCode 37 last st1 := by
      have h := gmr_run_nop ctx o (machineAt ctx o (d + 3)) (M + 8)
        gmrCode 36 last st1 gmr_at_36
      simpa using h
    obtain ⟨_, ⟨sb1, so1, sbytes1, hargvLoad1, hcs1, hsb1NeF1, hsb1NeE1, _⟩, _⟩ :=
      hinv1.argvRows k (Nat.le_refl k) hk
    have hf37 : pinnedProfileFuel ranges ≤ (M - 36) + 30 := by omega
    obtain ⟨st2, zs2, mapCur2, hrun37, hframes2, hstatus2, hrt2, hmapCur2,
      hmapCur2Size, hmapCur2Write, hshapeMap2, hpostMap2, hpres2⟩ :=
      gmr_loop_a2i37_step ctx o d ranges (M - 36) frS rest blk0 mapBlk argvBlk
        mapOff mapAlloc argvAlloc k st1 hinv1 hk hd hsel hext hprof hf37
        sb1 so1 sbytes1 hargvLoad1 hcs1 hsb1NeF1 last
    have hM8Eq : M + 8 = (M - 36) + 44 := by omega
    have hM7Eq : M + 7 = (M - 36) + 43 := by omega
    have hrun37' : runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 8)
        gmrCode 37 last st1 =
        runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 7)
          gmrCode (if decide (zs2 ≠ 0) then 38 else 45) last st2 := by
      rw [hM8Eq, hM7Eq]
      exact hrun37
    have hinv2 : GmrLoopInv ctx ranges frS rest blk0 mapBlk argvBlk mapOff
        mapAlloc argvAlloc k st2 :=
      GmrLoopInv.after_a2i hinv1 8 (by decide) hframes2 hrt2 hpres2 hshapeMap2
    by_cases hz2 : zs2 = 0
    · have hdec2 : decide (zs2 ≠ 0) = false := by simp [hz2]
      have hrun37S : runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 8)
          gmrCode 37 last st1 =
          runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 7)
            gmrCode 45 last st2 := by
        simpa [hdec2] using hrun37'
      have hstep45 : runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 7)
          gmrCode 45 last st2 =
          runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 6)
            gmrCode 46 last st2 := by
        have h := gmr_run_nop ctx o (machineAt ctx o (d + 3)) (M + 6)
          gmrCode 45 last st2 gmr_at_45
        simpa using h
      obtain ⟨u46, l46, hloadU46, hu0, hu1, hloadL46, hl0, hl1, _⟩ :=
        gmr_map_fields_after_upper_lower stS st1 st2 frS.block mapBlk
          (mapOff + 24 * k) mapCur1 mapCur2 hpres1 hpostMap1 hpres2 hpostMap2
      obtain ⟨_, _, ⟨sb2, so2, sbytes2, hargvLoad2, hcs2, hsb2NeF2,
        hsb2NeE2, _⟩⟩ :=
        hinv2.argvRows k (Nat.le_refl k) hk
      have hf46 : pinnedProfileFuel ranges ≤ (M - 38) + 30 := by omega
      obtain ⟨st3, zs3, mapCur3, hrun46, hframes3, hstatus3, hrt3, hmapCur3,
        hmapCur3Size, hmapCur3Write, hshapeMap3, hpostMap3, hpres3⟩ :=
        gmr_loop_a2i46_step ctx o d ranges (M - 38) frS rest blk0 mapBlk argvBlk
          mapOff mapAlloc argvAlloc k st2 hinv2 hk hd hsel hext hprof hf46
          sb2 so2 sbytes2 hargvLoad2 hcs2 hsb2NeF2 l46 u46 hloadL46 hloadU46
          hl0 hl1 hu0 hu1 last
      have hM6Eq : M + 6 = (M - 38) + 44 := by omega
      have hM5Eq : M + 5 = (M - 38) + 43 := by omega
      have hrun46' : runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 6)
          gmrCode 46 last st2 =
          runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 5)
            gmrCode (if decide (zs3 ≠ 0) then 47 else 54) last st3 := by
        rw [hM6Eq, hM5Eq]
        exact hrun46
      have hinv3 : GmrLoopInv ctx ranges frS rest blk0 mapBlk argvBlk mapOff
          mapAlloc argvAlloc k st3 :=
        GmrLoopInv.after_a2i hinv2 16 (by decide) hframes3 hrt3 hpres3 hshapeMap3
      by_cases hz3 : zs3 = 0
      · have hdec3 : decide (zs3 ≠ 0) = false := by simp [hz3]
        have hrun46S : runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 6)
            gmrCode 46 last st2 =
            runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 5)
              gmrCode 54 last st3 := by
          simpa [hdec3] using hrun46'
        have hstep54 : runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 5)
            gmrCode 54 last st3 =
            runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 4)
              gmrCode 55 last st3 := by
          have h := gmr_run_nop ctx o (machineAt ctx o (d + 3)) (M + 4)
            gmrCode 54 last st3 gmr_at_54
          simpa using h
        let popF : Frame → Frame := fun f =>
          match f.scopes with
          | [] => f
          | (ls, cur) :: rest => { f with scopes := rest, locals := ls, cursor := cur }
        let stPop : WState := updateTop st3 popF
        have hstep55 : runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 4)
            gmrCode 55 last st3 =
            runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 3)
              gmrCode 56 last stPop := by
          have h := gmr_run_exitScope ctx o (machineAt ctx o (d + 3)) (M + 3)
            gmrCode 55 last st3 gmr_at_55
          simpa [stPop, popF] using h
        have hpopFr : popF frS = fr := by
          simp [popF, frS]
        have hstPopEq : stPop = { st3 with frames := fr :: rest } := by
          simp [stPop, updateTop, hinv3.frames, hpopFr]
        have hinv4 : GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
            mapAlloc argvAlloc k stPop := by
          have hinv4' : GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
              mapAlloc argvAlloc k { st3 with frames := fr :: rest } := by
            simpa [frS] using hinv3.popPushed hinv.exitMappings
          rw [hstPopEq]
          exact hinv4'
        have hstep56 : runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 3)
            gmrCode 56 last stPop =
            runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 2)
              gmrCode 57 last stPop := by
          have h := gmr_run_nop ctx o (machineAt ctx o (d + 3)) (M + 2)
            gmrCode 56 last stPop gmr_at_56
          simpa using h
        have hframe4 : stPop.frames.head? = some fr := by
          rw [hinv4.frames]; rfl
        have hboundI : 3 * (k : Int) + 3 < (2 : Int) ^ 31 := by
          have hk1 : (k : Int) + 1 ≤ (ranges : Int) := by
            exact_mod_cast Nat.succ_le_of_lt hk
          have hb := hinv4.overflowBound
          omega
        have hboundM : mapOff + 24 * k + 24 ≤ 24 * ranges :=
          hinv4.curBound24 hk
        obtain ⟨st5, heval57, hframes5, hglobals5, hstrings5, hunit5, hrt5,
          hfrShape5, hother5, hnext5, hloadI5, hloadM5, hload8, hload16,
          hload24⟩ :=
          gmr_evalAt57_apply ctx (machineHooks (machineAt ctx o (d + 3)))
            (M - 4) stPop fr mapBlk mapOff k ranges hframe4 hinv4.locM
            hinv4.locI hinv4.loadM hinv4.loadI hinv4.frameShape hinv4.mapShape
            hboundI hboundM hinv4.runtime hinv4.frameNeErrno hinv4.frameNeGlob
            hinv4.frameNeStr hinv4.mapNeFrame
        have heval57' : Sealean.C.Source.Admission.evalExpr ctx
            (machineHooks (machineAt ctx o (d + 3))) (M + 1)
            gmrLoopIncExpr stPop =
            .ok (st5, .normal, some (.ptr mapBlk (mapOff + 24 * k))) := by
          have hEq57 : M - 4 + 5 = M + 1 := by omega
          simpa [hEq57] using heval57
        have hstep57 : runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 2)
            gmrCode 57 last stPop =
            runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 1)
              gmrCode 58 (some (.ptr mapBlk (mapOff + 24 * k))) st5 := by
          have h := gmr_run_eval ctx o (machineAt ctx o (d + 3)) (M + 1)
            gmrCode 57 last stPop st5 gmrLoopIncExpr
            (.ptr mapBlk (mapOff + 24 * k)) gmr_at_57_exact heval57'
          simpa using h
        have hinv5 : GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
            mapAlloc argvAlloc (k + 1) st5 :=
          hinv4.after_eval57 hk hframes5 hglobals5 hstrings5 hrt5 hfrShape5
            hother5 hloadI5 hloadM5 hload8 hload16 hload24
        have hst5frames : st5.frames = fr :: rest := by
          have hPopFrames : stPop.frames = fr :: rest := by
            rw [hstPopEq]
          exact hframes5.trans hPopFrames
        have hgotoState : updateTop st5 (fun f => setScopeTo f 2) = st5 := by
          unfold updateTop
          rw [hst5frames]
          dsimp only
          rw [gmr_setScopeTo_two fr hscope]
          have hEq : ({ st5 with frames := fr :: rest } : WState) = st5 := by
            rw [← hst5frames]
          exact hEq
        have hstep58 : runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 1)
            gmrCode 58 (some (.ptr mapBlk (mapOff + 24 * k))) st5 =
            runInstrsWith ctx o (machineAt ctx o (d + 3)) M gmrCode 25
              (some (.ptr mapBlk (mapOff + 24 * k)))
              (updateTop st5 (fun f => setScopeTo f 2)) := by
          have h := gmr_run_goto ctx o (machineAt ctx o (d + 3)) M gmrCode 58
            (some (.ptr mapBlk (mapOff + 24 * k))) st5 2 25 gmr_at_58
          simpa using h
        refine Or.inl ⟨st5, some (.ptr mapBlk (mapOff + 24 * k)), ?_, ?_⟩
        · rw [hstepCond, hstepEnter, hrun28S, hstep36, hrun37S, hstep45,
            hrun46S, hstep54, hstep55, hstep56, hstep57, hstep58, hgotoState]
        · exact hinv5
      · have hdec3 : decide (zs3 ≠ 0) = true := by simp [hz3]
        have hrun46F : runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 6)
            gmrCode 46 last st2 =
            runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 5)
              gmrCode 47 last st3 := by
          simpa [hdec3] using hrun46'
        obtain ⟨stF, frF, blkF, hfailRaw, hframesF, hfrBlockF, hblkF, hsizeF,
          hwrF⟩ :=
          gmr_run_parse_fail ctx o d ranges 47 frS rest blk0 mapBlk argvBlk
            mapOff mapAlloc argvAlloc k st3 last hinv3 hsel hext hprof hd
            gmr_at_47 gmr_at_48_exact gmr_at_49_exact gmr_at_50
            gmr_at_51_exact gmr_at_52_exact (M - 4) hP_M4
        have hfail : runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 5)
            gmrCode 47 last st3 =
            .ok (stF, .ret (some (.ptr 0 0)), none) := by
          rw [show M + 5 = (M - 4) + 9 by omega]
          exact hfailRaw
        refine Or.inr ⟨stF, frF, blkF, ?_, hframesF, hfrBlockF, hblkF, hsizeF, hwrF⟩
        rw [hstepCond, hstepEnter, hrun28S, hstep36, hrun37S, hstep45,
          hrun46F, hfail]
    · have hdec2 : decide (zs2 ≠ 0) = true := by simp [hz2]
      have hrun37F : runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 8)
          gmrCode 37 last st1 =
          runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 7)
            gmrCode 38 last st2 := by
        simpa [hdec2] using hrun37'
      have hP_M2 : pinnedProfileFuel ranges ≤ M - 2 := by omega
      obtain ⟨stF, frF, blkF, hfailRaw, hframesF, hfrBlockF, hblkF, hsizeF,
        hwrF⟩ :=
        gmr_run_parse_fail ctx o d ranges 38 frS rest blk0 mapBlk argvBlk
          mapOff mapAlloc argvAlloc k st2 last hinv2 hsel hext hprof hd
          gmr_at_38 gmr_at_39_exact gmr_at_40_exact gmr_at_41
          gmr_at_42_exact gmr_at_43_exact (M - 2) hP_M2
      have hfail : runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 7)
          gmrCode 38 last st2 =
          .ok (stF, .ret (some (.ptr 0 0)), none) := by
        rw [show M + 7 = (M - 2) + 9 by omega]
        exact hfailRaw
      refine Or.inr ⟨stF, frF, blkF, ?_, hframesF, hfrBlockF, hblkF, hsizeF, hwrF⟩
      rw [hstepCond, hstepEnter, hrun28S, hstep36, hrun37F, hfail]
  · have hdec1 : decide (zs1 ≠ 0) = true := by simp [hz1]
    have hrun28F : runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 10)
        gmrCode 28 last stS =
        runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 9)
          gmrCode 29 last st1 := by
      simpa [hdec1] using hrun28'
    obtain ⟨stF, frF, blkF, hfail, hframesF, hfrBlockF, hblkF, hsizeF, hwrF⟩ :=
      gmr_run_parse_fail ctx o d ranges 29 frS rest blk0 mapBlk argvBlk
        mapOff mapAlloc argvAlloc k st1 last hinv1 hsel hext hprof hd
        gmr_at_29 gmr_at_30_exact gmr_at_31_exact gmr_at_32
        gmr_at_33_exact gmr_at_34_exact M hP_M
    refine Or.inr ⟨stF, frF, blkF, ?_, hframesF, hfrBlockF, hblkF, hsizeF, hwrF⟩
    rw [hstepCond, hstepEnter, hrun28F, hfail]

private theorem gmr_loop_fuel_base (ranges k : Nat) (hk : k < ranges) :
    pinnedProfileFuel ranges + 21 ≤ getMapRangesFuel ranges - 13 * k := by
  unfold pinnedProfileFuel getMapRangesFuel
  omega

private theorem gmr_loop_induction_disj
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (d ranges : Nat)
    (fr : Frame) (rest : List Frame) (blk0 : Alloc)
    (mapBlk argvBlk : Block) (mapOff : Offset)
    (mapAlloc argvAlloc : Alloc)
    (hbody : GmrLoopBodyDisj ctx o m d ranges fr rest blk0 mapBlk argvBlk
      mapOff mapAlloc argvAlloc)
    (hm : m = machineAt ctx o (d + 3))
    (hsel : SelectedBodiesPinned ctx) (hext : PinnedExternContract o)
    (hprof : PinnedProfileContract ctx o ranges) (hd : 2 ≤ d)
    (st : WState) (last : Option Val) (k : Nat)
    (hk : k ≤ ranges) (hscope : fr.scopes.length = 2)
    (hinv : GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc k st) :
    ∃ (st' : WState) (fl : Flow) (last' : Option (Option Val)),
      runInstrsWith ctx o m (getMapRangesFuel ranges - 13 * k) gmrCode 25 last st =
        .ok (st', fl, last') := by
  let P : Nat → WState → Prop := fun n st =>
    n ≤ ranges ∧ fr.scopes.length = 2 ∧
      GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
        mapAlloc argvAlloc (ranges - n) st
  let fuelAt : Nat → Nat := fun n => getMapRangesFuel ranges - 13 * (ranges - n)
  have hmain : ∀ n st last, P n st →
      ∃ st' fl last', runInstrsWith ctx o m (fuelAt n) gmrCode 25 last st =
        .ok (st', fl, last') := by
    intro n
    induction n with
    | zero =>
        intro st last hP
        obtain ⟨_, _, hinv0⟩ := hP
        have hsub0 : ranges - 0 = ranges := by omega
        have hinvR : GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
            mapAlloc argvAlloc ranges st := by
          simpa [hsub0] using hinv0
        have hFge : 9 ≤ fuelAt 0 := by
          unfold fuelAt
          rw [hsub0]
          unfold getMapRangesFuel
          omega
        obtain ⟨st60, hrun, _⟩ :=
          gmr_loop_exit_run ctx o m ranges fr rest blk0 mapBlk argvBlk mapOff
            mapAlloc argvAlloc ranges st hinvR rfl (fuelAt 0 - 9) last
        have hfEq : fuelAt 0 = fuelAt 0 - 9 + 9 := by omega
        refine ⟨st60, .ret (some (.ptr mapBlk mapOff)), none, ?_⟩
        rw [hfEq]
        exact hrun
    | succ n ih =>
        intro st last hP
        obtain ⟨hnle, hscopeN, hinvN⟩ := hP
        have hklt : ranges - (n + 1) < ranges := by omega
        have hFge : pinnedProfileFuel ranges + 21 ≤ fuelAt (n + 1) := by
          have h := gmr_loop_fuel_base ranges (ranges - (n + 1)) hklt
          unfold fuelAt
          simpa using h
        have hbodyRes := hbody hm hsel hext hprof hd st (ranges - (n + 1))
          (fuelAt (n + 1)) last hinvN hklt hscopeN hFge
        rcases hbodyRes with ⟨st1, last1, hred, hinv1⟩ |
          ⟨st1, fr1, blk1, hret, -, -, -, -, -⟩
        · have hP1 : P n st1 := by
            refine ⟨by omega, hscopeN, ?_⟩
            have hsubk : ranges - n = ranges - (n + 1) + 1 := by omega
            rw [hsubk]
            exact hinv1
          obtain ⟨st2, fl, last2, hrest⟩ := ih st1 last1 hP1
          have hfuelSub : fuelAt (n + 1) - 13 = fuelAt n := by
            unfold fuelAt
            have hsub : ranges - n = ranges - (n + 1) + 1 := by omega
            have hmul : 13 * (ranges - (n + 1) + 1) =
                13 * (ranges - (n + 1)) + 13 := by
              rw [Nat.mul_add, Nat.mul_one]
            rw [hsub, hmul, Nat.sub_sub]
          refine ⟨st2, fl, last2, ?_⟩
          rw [hred, hfuelSub]
          exact hrest
        · exact ⟨st1, .ret (some (.ptr 0 0)), none, hret⟩
  have hP0 : P (ranges - k) st := by
    refine ⟨by omega, hscope, ?_⟩
    have hsub : ranges - (ranges - k) = k := by omega
    simpa [hsub] using hinv
  obtain ⟨st', fl, last', hrun⟩ := hmain (ranges - k) st last hP0
  refine ⟨st', fl, last', ?_⟩
  have hkn : ranges - (ranges - k) = k := by omega
  have hF : fuelAt (ranges - k) = getMapRangesFuel ranges - 13 * k := by
    unfold fuelAt
    rw [hkn]
  rw [hF] at hrun
  exact hrun

private theorem gmr_loop_from_zero_disj
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (d ranges : Nat)
    (fr : Frame) (rest : List Frame) (blk0 : Alloc)
    (mapBlk argvBlk : Block) (mapOff : Offset)
    (mapAlloc argvAlloc : Alloc)
    (hbody : GmrLoopBodyDisj ctx o m d ranges fr rest blk0 mapBlk argvBlk
      mapOff mapAlloc argvAlloc)
    (hm : m = machineAt ctx o (d + 3))
    (hsel : SelectedBodiesPinned ctx) (hext : PinnedExternContract o)
    (hprof : PinnedProfileContract ctx o ranges) (hd : 2 ≤ d)
    (st : WState) (last : Option Val)
    (hscope : fr.scopes.length = 2)
    (hinv : GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc 0 st) :
    ∃ (st' : WState) (fl : Flow) (last' : Option (Option Val)),
      runInstrsWith ctx o m (getMapRangesFuel ranges) gmrCode 25 last st =
        .ok (st', fl, last') := by
  have h := gmr_loop_induction_disj ctx o m d ranges fr rest blk0 mapBlk argvBlk
    mapOff mapAlloc argvAlloc hbody hm hsel hext hprof hd st last 0
    (Nat.zero_le _) hscope hinv
  have h0 : getMapRangesFuel ranges - 13 * 0 = getMapRangesFuel ranges := by omega
  simpa [h0] using h

/-! ## C9 — entry prefix, early branches, calloc and loop packaging -/

private theorem gmr_loop_fuel_base_gen (ranges k F : Nat) (hk : k < ranges)
    (hF : pinnedProfileFuel ranges + 21 + 13 * ranges ≤ F) :
    pinnedProfileFuel ranges + 21 ≤ F - 13 * k := by
  unfold pinnedProfileFuel at hF ⊢
  omega

private theorem gmr_loop_induction_disj_fuel
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (d ranges : Nat)
    (fr : Frame) (rest : List Frame) (blk0 : Alloc)
    (mapBlk argvBlk : Block) (mapOff : Offset)
    (mapAlloc argvAlloc : Alloc)
    (hbody : GmrLoopBodyDisj ctx o m d ranges fr rest blk0 mapBlk argvBlk
      mapOff mapAlloc argvAlloc)
    (hm : m = machineAt ctx o (d + 3))
    (hsel : SelectedBodiesPinned ctx) (hext : PinnedExternContract o)
    (hprof : PinnedProfileContract ctx o ranges) (hd : 2 ≤ d)
    (F : Nat) (hF : pinnedProfileFuel ranges + 21 + 13 * ranges ≤ F)
    (st : WState) (last : Option Val) (k : Nat)
    (hk : k ≤ ranges) (hscope : fr.scopes.length = 2)
    (hinv : GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc k st) :
    ∃ (st' : WState) (fl : Flow) (last' : Option (Option Val))
      (fr' : Frame) (blkF' : Alloc),
      runInstrsWith ctx o m (F - 13 * k) gmrCode 25 last st =
        .ok (st', fl, last') ∧
      (fl = .ret (some (.ptr mapBlk mapOff)) ∨
        fl = .ret (some (.ptr 0 0))) ∧
      last' = none ∧
      st'.frames = fr' :: rest ∧ fr'.block = fr.block ∧
      st'.obj.mem.blocks fr.block = some blkF' ∧
      blkF'.size = 84 ∧ blkF'.writable = (fun _ => true) := by
  let P : Nat → WState → Prop := fun n st =>
    n ≤ ranges ∧ fr.scopes.length = 2 ∧
      GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
        mapAlloc argvAlloc (ranges - n) st
  let fuelAt : Nat → Nat := fun n => F - 13 * (ranges - n)
  have hmain : ∀ n st last, P n st →
      ∃ st' fl last' fr' blkF', runInstrsWith ctx o m (fuelAt n) gmrCode 25 last st =
        .ok (st', fl, last') ∧
        (fl = .ret (some (.ptr mapBlk mapOff)) ∨
          fl = .ret (some (.ptr 0 0))) ∧
        last' = none ∧
        st'.frames = fr' :: rest ∧ fr'.block = fr.block ∧
        st'.obj.mem.blocks fr.block = some blkF' ∧
        blkF'.size = 84 ∧ blkF'.writable = (fun _ => true) := by
    intro n
    induction n with
    | zero =>
        intro st last hP
        obtain ⟨_, _, hinv0⟩ := hP
        have hsub0 : ranges - 0 = ranges := by omega
        have hinvR : GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
            mapAlloc argvAlloc ranges st := by
          simpa [hsub0] using hinv0
        have hFge : 9 ≤ fuelAt 0 := by
          unfold fuelAt
          rw [hsub0]
          unfold pinnedProfileFuel at hF
          omega
        obtain ⟨st60, hrun, -, hobj60, fr60, hframes60, hfrBlk60, -⟩ :=
          gmr_loop_exit_run ctx o m ranges fr rest blk0 mapBlk argvBlk mapOff
            mapAlloc argvAlloc ranges st hinvR rfl (fuelAt 0 - 9) last
        obtain ⟨blkF, hblkF, hsizeF, hwrF⟩ := hinvR.frameShape
        have hblk60 : st60.obj.mem.blocks fr.block = some blkF := by
          rw [hobj60]
          exact hblkF
        have hfEq : fuelAt 0 = fuelAt 0 - 9 + 9 := by omega
        refine ⟨st60, .ret (some (.ptr mapBlk mapOff)), none, fr60, blkF, ?_,
          Or.inl rfl, rfl, hframes60, hfrBlk60, hblk60, hsizeF, hwrF⟩
        rw [hfEq]
        exact hrun
    | succ n ih =>
        intro st last hP
        obtain ⟨hnle, hscopeN, hinvN⟩ := hP
        have hklt : ranges - (n + 1) < ranges := by omega
        have hFge : pinnedProfileFuel ranges + 21 ≤ fuelAt (n + 1) := by
          have h := gmr_loop_fuel_base_gen ranges (ranges - (n + 1)) F hklt hF
          unfold fuelAt
          exact h
        have hbodyRes := hbody hm hsel hext hprof hd st (ranges - (n + 1))
          (fuelAt (n + 1)) last hinvN hklt hscopeN hFge
        rcases hbodyRes with ⟨st1, last1, hred, hinv1⟩ |
          ⟨st1, fr1, blk1, hret, hframes1, hfrBlk1, hblk1, hsize1, hwr1⟩
        · have hP1 : P n st1 := by
            refine ⟨by omega, hscopeN, ?_⟩
            have hsubk : ranges - n = ranges - (n + 1) + 1 := by omega
            rw [hsubk]
            exact hinv1
          obtain ⟨st2, fl, last2, fr2, blk2, hrest, hfl, hlast, hframes2, hfrBlk2,
            hblk2, hsize2, hwr2⟩ := ih st1 last1 hP1
          have hfuelSub : fuelAt (n + 1) - 13 = fuelAt n := by
            unfold fuelAt
            have hsub : ranges - n = ranges - (n + 1) + 1 := by omega
            have hmul : 13 * (ranges - (n + 1) + 1) =
                13 * (ranges - (n + 1)) + 13 := by
              rw [Nat.mul_add, Nat.mul_one]
            rw [hsub, hmul, Nat.sub_sub]
          refine ⟨st2, fl, last2, fr2, blk2, ?_, hfl, hlast, hframes2, hfrBlk2,
            hblk2, hsize2, hwr2⟩
          rw [hred, hfuelSub]
          exact hrest
        · refine ⟨st1, .ret (some (.ptr 0 0)), none, fr1, blk1, hret, Or.inr rfl,
            rfl, hframes1, hfrBlk1, hblk1, hsize1, hwr1⟩
  have hP0 : P (ranges - k) st := by
    refine ⟨by omega, hscope, ?_⟩
    have hsub : ranges - (ranges - k) = k := by omega
    simpa [hsub] using hinv
  obtain ⟨st', fl, last', fr', blkF', hrun, hfl, hlast, hframes', hfrBlk', hblk',
    hsize', hwr'⟩ := hmain (ranges - k) st last hP0
  refine ⟨st', fl, last', fr', blkF', ?_, hfl, hlast, hframes', hfrBlk', hblk',
    hsize', hwr'⟩
  have hkn : ranges - (ranges - k) = k := by omega
  have hF' : fuelAt (ranges - k) = F - 13 * k := by
    unfold fuelAt
    rw [hkn]
  rw [hF'] at hrun
  exact hrun

private theorem gmr_loop_from_zero_disj_fuel
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (d ranges : Nat)
    (fr : Frame) (rest : List Frame) (blk0 : Alloc)
    (mapBlk argvBlk : Block) (mapOff : Offset)
    (mapAlloc argvAlloc : Alloc)
    (hbody : GmrLoopBodyDisj ctx o m d ranges fr rest blk0 mapBlk argvBlk
      mapOff mapAlloc argvAlloc)
    (hm : m = machineAt ctx o (d + 3))
    (hsel : SelectedBodiesPinned ctx) (hext : PinnedExternContract o)
    (hprof : PinnedProfileContract ctx o ranges) (hd : 2 ≤ d)
    (F : Nat) (hF : pinnedProfileFuel ranges + 21 + 13 * ranges ≤ F)
    (st : WState) (last : Option Val)
    (hscope : fr.scopes.length = 2)
    (hinv : GmrLoopInv ctx ranges fr rest blk0 mapBlk argvBlk mapOff
      mapAlloc argvAlloc 0 st) :
    ∃ (st' : WState) (fl : Flow) (last' : Option (Option Val))
      (fr' : Frame) (blkF' : Alloc),
      runInstrsWith ctx o m F gmrCode 25 last st =
        .ok (st', fl, last') ∧
      (fl = .ret (some (.ptr mapBlk mapOff)) ∨
        fl = .ret (some (.ptr 0 0))) ∧
      last' = none ∧
      st'.frames = fr' :: rest ∧ fr'.block = fr.block ∧
      st'.obj.mem.blocks fr.block = some blkF' ∧
      blkF'.size = 84 ∧ blkF'.writable = (fun _ => true) := by
  have h := gmr_loop_induction_disj_fuel ctx o m d ranges fr rest blk0 mapBlk argvBlk
    mapOff mapAlloc argvAlloc hbody hm hsel hext hprof hd F hF st last 0
    (Nat.zero_le _) hscope hinv
  have h0 : F - 13 * 0 = F := by omega
  simpa [h0] using h

private theorem gmr_runtimeInvariant_above_next
    {ctx : ExecCtx} {st st' : WState}
    (hrt : PinnedRuntimeInvariant ctx st)
    (hm' : PinnedMemProfile st'.obj.mem)
    (hwf : st'.world.wellFormedB = true)
    (hwm : st'.world.mem = st'.obj.mem)
    (hframes : st'.frames = st.frames)
    (hunit : st'.unit = st.unit)
    (hglobals : st'.globals = st.globals)
    (hstrings : st'.strings = st.strings)
    (hnextLe : st.obj.mem.next ≤ st'.obj.mem.next)
    (hold : ∀ b : Block, b < st.obj.mem.next →
      st'.obj.mem.blocks b = st.obj.mem.blocks b) :
    PinnedRuntimeInvariant ctx st' := by
  rcases hrt with ⟨hmem0, hwmem0, hwf0, hptr0, hstr0, hframe0, hstrlt0, hgloblt0⟩
  have hptr' : PinnedOptionalPointerGlobals st' := by
    unfold PinnedOptionalPointerGlobals at hptr0 ⊢
    rcases hptr0 with ⟨hA, hB, hC, hD⟩
    have lift : ∀ (unit name : String), PinnedPointerGlobal st unit name →
        PinnedPointerGlobal st' unit name := by
      intro unit name hG g hg
      unfold PinnedPointerGlobal at hG
      have hg0 : st.globalOf? unit name = some g := by
        simpa [WState.globalOf?, hglobals] using hg
      obtain ⟨hne, b, o, hload⟩ := hG g hg0
      refine ⟨hne, b, o, ?_⟩
      have hgmem : g ∈ st.globals := totality_globalOf?_mem hg0
      have hglt : g.block < st.obj.mem.next := hgloblt0 g hgmem
      have heq : st'.obj.mem.blocks g.block = st.obj.mem.blocks g.block :=
        hold g.block hglt
      show loadScalar st'.obj { block := g.block, off := g.off } (.ptr .void) =
        .ok (.ptr b o)
      rw [totality_loadScalar_congr_blocks (obj := st'.obj) (obj' := st.obj)
        (r := { block := g.block, off := g.off }) (t := .ptr .void) heq]
      exact hload
    exact ⟨lift _ _ hA, lift _ _ hB, lift _ _ hC, lift _ _ hD⟩
  have hstr' : PinnedStringsProfile ctx st' := by
    unfold PinnedStringsProfile at hstr0 ⊢
    rcases hstr0 with ⟨h1, h2⟩
    have lift : ∀ bytes : List Nat, PinnedLiteralReady st bytes →
        PinnedLiteralReady st' bytes := by
      intro bytes hready
      obtain ⟨b, hsome, hne, hcs⟩ := hready
      have hblkne : st.obj.mem.blocks b ≠ none := totality_cstringAt_blocks_ne hcs
      have hlt : b < st.obj.mem.next := gmr_block_lt_next hmem0 hblkne
      have heq : st'.obj.mem.blocks b = st.obj.mem.blocks b := hold b hlt
      refine ⟨b, ?_, hne, ?_⟩
      · show st'.stringBlock? bytes = some b
        simpa [WState.stringBlock?, hstrings] using hsome
      · show CStringAt st'.obj.mem b 0 (bytes.map (fun n => UInt8.ofNat n))
        rw [totality_cstringAt_congr_blocks (m := st'.obj.mem) (m' := st.obj.mem)
          (b := b) heq]
        exact hcs
    exact ⟨fun u hu bytes hb => lift bytes (h1 u hu bytes hb),
      fun u hu hc bytes hb => lift bytes (h2 u hu hc bytes hb)⟩
  have hframe' : PinnedFrameInvariant st' := by
    intro f hf
    have hfmem : f ∈ st.frames := by simpa [hframes] using hf
    obtain ⟨b0, hb0, hcan, hcur, hret, hloc, hsc⟩ := hframe0 f hfmem
    have hblkne : st.obj.mem.blocks f.block ≠ none := by rw [hb0]; simp
    have hflt : f.block < st.obj.mem.next := gmr_block_lt_next hmem0 hblkne
    have heq : st'.obj.mem.blocks f.block = st.obj.mem.blocks f.block := hold f.block hflt
    exact ⟨b0, by rw [heq]; exact hb0, hcan, hcur, hret, hloc, hsc⟩
  refine ⟨hm', hwm, hwf, hptr', hstr', hframe', ?_, ?_⟩
  · intro p hp
    have hp' : p ∈ st.strings := by simpa [hstrings] using hp
    exact Nat.lt_of_lt_of_le (hstrlt0 p hp') hnextLe
  · intro g hg
    have hg' : g ∈ st.globals := by simpa [hglobals] using hg
    exact Nat.lt_of_lt_of_le (hgloblt0 g hg') hnextLe

private theorem gmr_memProfile_next_succ {m m' : Mem}
    (hm : PinnedMemProfile m)
    (hnext : m'.next = m.next + 1)
    (hold : ∀ b : Block, b < m.next → m'.blocks b = m.blocks b)
    (hhigh : ∀ b : Block, m.next + 1 ≤ b → m'.blocks b = m.blocks b) :
    PinnedMemProfile m' := by
  rcases hm with ⟨h0, hpos, hneqE, hlt, hnone, hhigh0, blk, herrBlk, herrSize,
    herrWrite, herrCells⟩
  have herrLt : Sealean.Extern.errnoBlock < m.next := by
    by_cases h : Sealean.Extern.errnoBlock < m.next
    · exact h
    · have hb_le : m.next ≤ Sealean.Extern.errnoBlock := Nat.le_of_not_lt h
      have hnone' := hhigh0 Sealean.Extern.errnoBlock hb_le
      rw [hnone'] at herrBlk
      cases herrBlk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, blk, ?_, ?_, ?_, ?_⟩
  · rw [hold 0 (by simpa using hpos)]
    exact h0
  · rw [hnext]
    exact Nat.succ_pos _
  · rw [hnext]
    intro hEq
    have hlt1 : m.next < m.next + 1 := Nat.lt_succ_self _
    rw [hEq] at hlt1
    exact Nat.lt_asymm hlt1 herrLt
  · rw [hnext]
    exact Nat.lt_trans hlt (Nat.lt_succ_self _)
  · rw [hold exitBoundaryBlock hlt]
    exact hnone
  · intro b hb
    rw [hnext] at hb
    rw [hhigh b hb]
    exact hhigh0 b (Nat.le_of_succ_le hb)
  · rw [hold Sealean.Extern.errnoBlock herrLt]
    exact herrBlk
  · exact herrSize
  · exact herrWrite
  · intro i hi
    obtain ⟨u, hu⟩ := herrCells i hi
    refine ⟨u, ?_⟩
    unfold Mem.cell? at hu ⊢
    rw [hold Sealean.Extern.errnoBlock herrLt]
    exact hu

private theorem gmr_memProfile_alloc_fresh {m : Mem} (hm : PinnedMemProfile m)
    (size : Nat) :
    PinnedMemProfile (Mem.alloc m size).1 ∧
    (∀ b : Block, b < m.next → (Mem.alloc m size).1.blocks b = m.blocks b) ∧
    (Mem.alloc m size).1.next = m.next + 1 := by
  refine ⟨gmr_memProfile_next_succ hm rfl ?_ ?_, ?_, rfl⟩
  · intro b hb
    have hne : b ≠ m.next := Nat.ne_of_lt hb
    simp [Mem.alloc, hne]
  · intro b hb
    have hne : b ≠ m.next := by
      intro hEq
      rw [hEq] at hb
      exact Nat.not_succ_le_self m.next hb
    simp [Mem.alloc, hne]
  · intro b hb
    have hne : b ≠ m.next := Nat.ne_of_lt hb
    simp [Mem.alloc, hne]

private theorem gmr_storeBytes_shape {obj obj' : ObjMem} {r : Ref} {vals : List MemVal}
    (h : storeBytes obj r vals = .ok obj') :
    obj'.mem.next = obj.mem.next ∧
    (∀ b : Block, b ≠ r.block → obj'.mem.blocks b = obj.mem.blocks b) ∧
    ∃ blk blk', obj.mem.blocks r.block = some blk ∧
      obj'.mem.blocks r.block = some blk' ∧ blk'.size = blk.size ∧
      blk'.writable = blk.writable := by
  unfold storeBytes at h
  cases hb : obj.mem.blocks r.block with
  | none => simp [hb] at h
  | some blk =>
      simp only [hb] at h
      split at h
      · simp at h
      · split at h
        · simp at h
        · simp only [Except.ok.injEq] at h
          subst obj'
          refine ⟨rfl, ?_, blk, blk.writeRange r.off vals, by simp [hb], ?_,
            Alloc.writeRange_size _ _ _, rfl⟩
          · intro b hbne
            simp [hbne]
          · simp

private theorem gmr_memProfile_update_other {m m' : Mem}
    (hm : PinnedMemProfile m) {r : Block}
    (hr0 : r ≠ 0) (hre : r ≠ Sealean.Extern.errnoBlock)
    (hrexit : r ≠ exitBoundaryBlock)
    (hnext : m'.next = m.next)
    (hother : ∀ b : Block, b ≠ r → m'.blocks b = m.blocks b)
    (hrlive : m.blocks r ≠ none) :
    PinnedMemProfile m' := by
  rcases hm with ⟨h0, hpos, hneqE, hlt, hnone, hhigh, blk, herrBlk, herrSize,
    herrWrite, herrCells⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, blk, ?_, ?_, ?_, ?_⟩
  · rw [hother 0 (Ne.symm hr0)]; exact h0
  · rw [hnext]; exact hpos
  · rw [hnext]; exact hneqE
  · rw [hnext]; exact hlt
  · rw [hother exitBoundaryBlock (Ne.symm hrexit)]; exact hnone
  · intro b hb
    rw [hnext] at hb
    have hbr : b ≠ r := by
      intro hEq; rw [hEq] at hb
      have hltR : r < m.next :=
        gmr_block_lt_next ⟨h0, hpos, hneqE, hlt, hnone, hhigh, blk, herrBlk,
          herrSize, herrWrite, herrCells⟩ hrlive
      exact Nat.not_le_of_gt hltR hb
    rw [hother b hbr]
    exact hhigh b hb
  · rw [hother Sealean.Extern.errnoBlock (Ne.symm hre)]
    exact herrBlk
  · exact herrSize
  · exact herrWrite
  · intro i hi
    obtain ⟨u, hu⟩ := herrCells i hi
    refine ⟨u, ?_⟩
    unfold Mem.cell? at hu ⊢
    rw [hother Sealean.Extern.errnoBlock (Ne.symm hre)]
    exact hu

private def gmrCallocCallExpr : TExpr :=
  .call (.ident "calloc" .libFunc (.func (.ptr .void) [.u64, .u64] false))
    [.ident "ranges" .local .i32, .sizeofType (.record "map_range" 24 8)]
    .direct (.ptr .void)

private def gmrMappingsInitCompound : TExpr :=
  .compound (.ptr (.record "map_range" 24 8)) [.expr gmrCallocCallExpr]

private def gmrMappingsStmtExpr : TExpr :=
  .stmtExpr [.expr gmrMappingsInitCompound] (some gmrMappingsInitCompound)
    (.ptr (.record "map_range" 24 8))

private def gmrMappingsAssignExpr : TExpr :=
  .assign .assign (.ident "mappings" .local (.ptr (.record "map_range" 24 8)))
    gmrMappingsStmtExpr (.ptr (.record "map_range" 24 8))

private def gmrMAssignExpr : TExpr :=
  .assign .assign (.ident "m" .local (.ptr (.record "map_range" 24 8)))
    (.ident "mappings" .local (.ptr (.record "map_range" 24 8)))
    (.ptr (.record "map_range" 24 8))

private def gmrCond3Expr : TExpr :=
  .binary .or
    (.binary .lt (.ident "ranges" .local .i32) (.intConst 0 .i32) .i32)
    (.binary .lt (.ident "argc" .local .i32) (.intConst 0 .i32) .i32) .i32

private def gmrCond9Expr : TExpr :=
  .binary .ne
    (.binary .mul (.ident "ranges" .local .i32) (.intConst 3 .i32) .i32)
    (.ident "argc" .local .i32) .i32

private def gmrCond16Expr : TExpr :=
  .unary .not (.ident "mappings" .local (.ptr (.record "map_range" 24 8))) .i32

private def gmrFprintfLitExpr (idx len : Nat) (extra : List TExpr) : TExpr :=
  .call (.ident "fprintf" .libFunc (.func .i32 [(.ptr .void), (.ptr .void)] true))
    ([.call (.ident "log_get_logfd" .func
        (.func (.ptr (.opaque "_IO_FILE")) [] false))
        [] .direct (.ptr (.opaque "_IO_FILE")),
      .strLit idx (.array .i8 len),
      .call (.ident "log_get_progname" .func (.func (.ptr .i8) [] false))
        [] .direct (.ptr .i8)] ++ extra)
    .direct .i32

private theorem gmr_jf3_cond : gmrJfCond 3 = gmrCond3Expr := by rfl
private theorem gmr_jf3_next : gmrJfNext 3 = 8 := by rfl
private theorem gmr_jf9_cond : gmrJfCond 9 = gmrCond9Expr := by rfl
private theorem gmr_jf9_next : gmrJfNext 9 = 14 := by rfl
private theorem gmr_jf16_cond : gmrJfCond 16 = gmrCond16Expr := by rfl
private theorem gmr_jf16_next : gmrJfNext 16 = 21 := by rfl
private theorem gmr_eval5_exact : gmrEvalAt 5 = gmrFprintfLitExpr 4 43 [] := by rfl
private theorem gmr_eval11_exact :
    gmrEvalAt 11 = gmrFprintfLitExpr 5 38
      [.ident "ranges" .local .i32, .ident "argc" .local .i32] := by rfl
private theorem gmr_eval15_exact : gmrEvalAt 15 = gmrMappingsAssignExpr := by rfl
private theorem gmr_eval18_exact : gmrEvalAt 18 = gmrFprintfLitExpr 6 31 [] := by rfl
private theorem gmr_eval22_exact : gmrEvalAt 22 = gmrMAssignExpr := by rfl

private theorem gmr_eval_cond3
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (st : WState) (f : Frame)
    (rangesArg argcArg : Int)
    (hframe : st.frames.head? = some f)
    (hlocR : f.local? "ranges" = some { off := 8, ty := .i32 })
    (hlocA : f.local? "argc" = some { off := 12, ty := .i32 })
    (hloadR : loadScalar st.obj { block := f.block, off := 8 } .i32 =
      .ok (.int rangesArg))
    (hloadA : loadScalar st.obj { block := f.block, off := 12 } .i32 =
      .ok (.int argcArg))
    (hloR : -((2 : Int) ^ 31) ≤ rangesArg) (hhiR : rangesArg < (2 : Int) ^ 31)
    (hloA : -((2 : Int) ^ 31) ≤ argcArg) (hhiA : argcArg < (2 : Int) ^ 31) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 4) gmrCond3Expr st =
      .ok (st, .normal,
        some (.int (if rangesArg < 0 ∨ argcArg < 0 then 1 else 0))) := by
  let lhs : TExpr := .binary .lt (.ident "ranges" .local .i32)
    (.intConst 0 .i32) .i32
  let rhs : TExpr := .binary .lt (.ident "argc" .local .i32)
    (.intConst 0 .i32) .i32
  have hR : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 2)
      (.ident "ranges" .local .i32) st = .ok (st, .normal, some (.int rangesArg)) :=
    gmr_eval_local_i32 ctx h (fuel + 1) "ranges" st f { off := 8, ty := .i32 }
      rangesArg hframe hlocR hloadR
  have hC0 : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 2)
      (.intConst 0 .i32) st = .ok (st, .normal, some (.int 0)) := by
    have h0 := gmr_eval_intConst_i32_apply ctx h (fuel + 1) 0 st
    have hn : Val.normalize 32 (0 : Int) = 0 := by decide
    simpa [hn] using h0
  have hltR : applyBin st.obj .lt .i32 .i32 .i32 (.int rangesArg) (.int 0) =
      .ok (.int (if rangesArg < 0 then 1 else 0)) :=
    gmr_applyBin_lt_i32 st.obj rangesArg 0 hloR hhiR
      (by decide : -((2 : Int) ^ 31) ≤ 0) (by decide : (0 : Int) < (2 : Int) ^ 31)
  have hltL : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 3) lhs st =
      .ok (st, .normal, some (.int (if rangesArg < 0 then 1 else 0))) :=
    s0_evalExpr_binary_apply ctx h (fuel + 2) .lt
      (.ident "ranges" .local .i32) (.intConst 0 .i32) .i32 st st st
      (.int rangesArg) (.int 0) _ (by decide) hR hC0 hltR
  let ty : CTy := .i32
  rw [show gmrCond3Expr = .binary .or lhs rhs ty from rfl]
  rw [totality_evalExpr_binary ctx h (fuel + 3) .or lhs rhs ty]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hltL]
  dsimp only
  have hbL : truthyM (.int (if rangesArg < 0 then (1 : Int) else 0)) st =
      .ok (st, .normal, some (decide (rangesArg < 0))) := by
    rw [gmr_truthy_int]
    have hd : decide ((if rangesArg < 0 then (1 : Int) else 0) ≠ 0) =
        decide (rangesArg < 0) := by by_cases hr : rangesArg < 0 <;> simp [hr]
    rw [hd]
    exact totality_evalM_pure_apply (decide (rangesArg < 0)) st
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hbL]
  dsimp only
  by_cases hr : rangesArg < 0
  · have hdec : decide (rangesArg < 0) = true := by simp [hr]
    rw [hdec]
    simp only [if_true]
    have hconv : convertM ty (.int 1) = EvalM.pure (.int 1) := by
      unfold convertM
      rw [show CTy.convert ty (.int 1) = .ok (.int 1) from by
        unfold ty
        rw [show (1 : Int) = Val.normalize 32 1 from by decide]
        rfl]
    rw [hconv, totality_evalM_pure_apply]
    simp [hr]
  · have hdec : decide (rangesArg < 0) = false := by simp [hr]
    rw [hdec]
    simp only [Bool.false_eq_true, if_false]
    rw [totality_evalM_bind_apply]
    unfold EvalM.bind
    have hA : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 2)
        (.ident "argc" .local .i32) st = .ok (st, .normal, some (.int argcArg)) :=
      gmr_eval_local_i32 ctx h (fuel + 1) "argc" st f { off := 12, ty := .i32 }
        argcArg hframe hlocA hloadA
    have hltA : applyBin st.obj .lt .i32 .i32 .i32 (.int argcArg) (.int 0) =
        .ok (.int (if argcArg < 0 then 1 else 0)) :=
      gmr_applyBin_lt_i32 st.obj argcArg 0 hloA hhiA
        (by decide : -((2 : Int) ^ 31) ≤ 0) (by decide : (0 : Int) < (2 : Int) ^ 31)
    have hltR' : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 3) rhs st =
        .ok (st, .normal, some (.int (if argcArg < 0 then 1 else 0))) :=
      s0_evalExpr_binary_apply ctx h (fuel + 2) .lt
        (.ident "argc" .local .i32) (.intConst 0 .i32) .i32 st st st
        (.int argcArg) (.int 0) _ (by decide) hA hC0 hltA
    rw [hltR']
    dsimp only
    rw [totality_evalM_bind_apply]
    unfold EvalM.bind
    have hbA : truthyM (.int (if argcArg < 0 then (1 : Int) else 0)) st =
        .ok (st, .normal, some (decide (argcArg < 0))) := by
      rw [gmr_truthy_int]
      have hd : decide ((if argcArg < 0 then (1 : Int) else 0) ≠ 0) =
          decide (argcArg < 0) := by by_cases ha : argcArg < 0 <;> simp [ha]
      rw [hd]
      exact totality_evalM_pure_apply (decide (argcArg < 0)) st
    rw [hbA]
    dsimp only
    by_cases ha : argcArg < 0
    · have hdeca : decide (argcArg < 0) = true := by simp [ha]
      rw [hdeca]
      simp only [if_true]
      have hconv : convertM ty (.int 1) = EvalM.pure (.int 1) := by
        unfold convertM
        rw [show CTy.convert ty (.int 1) = .ok (.int 1) from by
          unfold ty
          rw [show (1 : Int) = Val.normalize 32 1 from by decide]
          rfl]
      rw [hconv, totality_evalM_pure_apply]
      simp [hr, ha]
    · have hdeca : decide (argcArg < 0) = false := by simp [ha]
      rw [hdeca]
      simp only [Bool.false_eq_true, ite_false]
      have hconv : convertM ty (.int 0) = EvalM.pure (.int 0) := by
        unfold convertM
        rw [show CTy.convert ty (.int 0) = .ok (.int 0) from by
          unfold ty
          rw [show (0 : Int) = Val.normalize 32 0 from by decide]
          rfl]
      rw [hconv, totality_evalM_pure_apply]
      simp [hr, ha]

private theorem gmr_eval_cond9
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (st : WState) (f : Frame)
    (rangesArg argcArg : Int)
    (hframe : st.frames.head? = some f)
    (hlocR : f.local? "ranges" = some { off := 8, ty := .i32 })
    (hlocA : f.local? "argc" = some { off := 12, ty := .i32 })
    (hloadR : loadScalar st.obj { block := f.block, off := 8 } .i32 =
      .ok (.int rangesArg))
    (hloadA : loadScalar st.obj { block := f.block, off := 12 } .i32 =
      .ok (.int argcArg))
    (hloR : -((2 : Int) ^ 31) ≤ rangesArg) (hhiR : rangesArg < (2 : Int) ^ 31)
    (hloA : -((2 : Int) ^ 31) ≤ argcArg) (hhiA : argcArg < (2 : Int) ^ 31)
    (hR0 : 0 ≤ rangesArg)
    (hov : 3 * rangesArg ≤ (2 : Int) ^ 31 - 1) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 4) gmrCond9Expr st =
      .ok (st, .normal,
        some (.int (if 3 * rangesArg ≠ argcArg then 1 else 0))) := by
  let mulE : TExpr := (.binary .mul (.ident "ranges" .local .i32)
    (.intConst 3 .i32) .i32)
  let lhs : TExpr := .binary .ne mulE (.ident "argc" .local .i32) .i32
  have hR : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 2)
      (.ident "ranges" .local .i32) st = .ok (st, .normal, some (.int rangesArg)) :=
    gmr_eval_local_i32 ctx h (fuel + 1) "ranges" st f { off := 8, ty := .i32 }
      rangesArg hframe hlocR hloadR
  have hC3 : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 2)
      (.intConst 3 .i32) st = .ok (st, .normal, some (.int 3)) := by
    have h3 := gmr_eval_intConst_i32_apply ctx h (fuel + 1) 3 st
    have hn : Val.normalize 32 (3 : Int) = 3 := by decide
    simpa [hn] using h3
  have hprod0 : -((2 : Int) ^ 31) ≤ rangesArg * 3 := by
    have h0 : 0 ≤ rangesArg * 3 := Int.mul_nonneg hR0 (by decide)
    omega
  have hprod1 : rangesArg * 3 < (2 : Int) ^ 31 := by
    have hcomm : rangesArg * 3 = 3 * rangesArg := Int.mul_comm _ _
    rw [hcomm]
    omega
  have hmulNorm : Val.normalize 32 (rangesArg * 3) = 3 * rangesArg := by
    have hcomm : rangesArg * 3 = 3 * rangesArg := Int.mul_comm _ _
    rw [hcomm]
    exact probe_val_normalize_i32_of_nonneg (by omega) (by omega)
  have hmulBin : applyBin st.obj .mul .i32 .i32 .i32 (.int rangesArg) (.int 3) =
      .ok (.int (3 * rangesArg)) := by
    have h := gmr_applyBin_mul_i32 st.obj rangesArg 3 hloR hhiR
      (by decide : -((2 : Int) ^ 31) ≤ 3) (by decide : (3 : Int) < (2 : Int) ^ 31)
      hprod0 hprod1
    simpa [hmulNorm] using h
  have hmulE : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 3) mulE st =
      .ok (st, .normal, some (.int (3 * rangesArg))) :=
    s0_evalExpr_binary_apply ctx h (fuel + 2) .mul
      (.ident "ranges" .local .i32) (.intConst 3 .i32) .i32 st st st
      (.int rangesArg) (.int 3) _ (by decide) hR hC3 hmulBin
  have hA : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 3)
      (.ident "argc" .local .i32) st = .ok (st, .normal, some (.int argcArg)) :=
    gmr_eval_local_i32 ctx h (fuel + 2) "argc" st f { off := 12, ty := .i32 }
      argcArg hframe hlocA hloadA
  have h3lo : -((2 : Int) ^ 31) ≤ 3 * rangesArg := by omega
  have h3hi : 3 * rangesArg < (2 : Int) ^ 31 := by omega
  have hne : applyBin st.obj .ne .i32 .i32 .i32 (.int (3 * rangesArg))
      (.int argcArg) = .ok (.int (if 3 * rangesArg ≠ argcArg then 1 else 0)) :=
    gmr_applyBin_ne_i32_signed st.obj (3 * rangesArg) argcArg h3lo h3hi hloA hhiA
  rw [show gmrCond9Expr = .binary .ne mulE (.ident "argc" .local .i32) .i32 from rfl]
  exact s0_evalExpr_binary_apply ctx h (fuel + 3) .ne mulE
    (.ident "argc" .local .i32) .i32 st st st (.int (3 * rangesArg))
    (.int argcArg) _ (by decide) hmulE hA hne

private theorem gmr_eval_unary_not_val
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (e : TExpr)
    (st : WState) (v : Val) (b : Bool)
    (he : Sealean.C.Source.Admission.evalExpr ctx h fuel e st =
      .ok (st, .normal, some v))
    (hb : truthyM v st = .ok (st, .normal, some b)) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.unary .not e .i32) st =
      .ok (st, .normal, some (.int (if b then 0 else 1))) := by
  rw [gmr_evalExpr_unary_not_rfl]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [he]
  dsimp only
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hb]
  dsimp only
  cases b
  · simp only [Bool.false_eq_true, if_false]
    have hconv : convertM .i32 (.int 1) = EvalM.pure (.int 1) := by
      unfold convertM CTy.convert CTy.intWidth?
      rfl
    rw [hconv, totality_evalM_pure_apply]
  · simp only [if_true]
    have hconv : convertM .i32 (.int 0) = EvalM.pure (.int 0) := by
      unfold convertM CTy.convert CTy.intWidth?
      rfl
    rw [hconv, totality_evalM_pure_apply]

private theorem gmr_eval_not_mappings
    (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (st : WState) (f : Frame)
    (p : Block) (o : Offset)
    (hframe : st.frames.head? = some f)
    (hloc : f.local? "mappings" =
      some { off := 24, ty := .ptr (.record "map_range" 24 8) })
    (hload : loadScalar st.obj { block := f.block, off := 24 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr p o)) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 2) gmrCond16Expr st =
      .ok (st, .normal, some (.int (if p = 0 then 1 else 0))) := by
  have hscalar : (CTy.ptr (.record "map_range" 24 8)).isScalar = true := by decide
  have hcty : ctyToOTy? (CTy.ptr (.record "map_range" 24 8)) =
      some (.ptr (.record "map_range" 24 8)) := by rfl
  have hinner : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1)
      (.ident "mappings" .local (.ptr (.record "map_range" 24 8))) st =
      .ok (st, .normal, some (.ptr p o)) :=
    gmr_eval_local_scalar ctx h fuel "mappings" (.ptr (.record "map_range" 24 8))
      st f { off := 24, ty := .ptr (.record "map_range" 24 8) }
      (.ptr p o) (.ptr (.record "map_range" 24 8))
      hframe hloc hscalar hcty hload
  have hb : truthyM (.ptr p o) st = .ok (st, .normal, some (decide (p ≠ 0))) := by
    unfold truthyM Val.truthy
    exact totality_evalM_pure_apply (decide (p ≠ 0)) st
  have h := gmr_eval_unary_not_val ctx h (fuel + 1)
    (.ident "mappings" .local (.ptr (.record "map_range" 24 8))) st
    (.ptr p o) (decide (p ≠ 0)) hinner hb
  simpa [gmrCond16Expr] using h

private theorem gmr_runtimeInvariant_pushFrame {ctx : ExecCtx} {st : WState} {fr : Frame}
    (hrt : PinnedRuntimeInvariant ctx st)
    (hfr : ∃ blk : Alloc, st.obj.mem.blocks fr.block = some blk ∧
      blk.canWrite 0 blk.size = true ∧ fr.cursor ≤ blk.size ∧
      fr.retSlot + 8 ≤ blk.size ∧
      (∀ p ∈ fr.locals, p.2.off + p.2.ty.sizeOf ≤ blk.size) ∧
      (∀ sc ∈ fr.scopes, ∀ p ∈ sc.1, p.2.off + p.2.ty.sizeOf ≤ blk.size)) :
    PinnedRuntimeInvariant ctx { st with frames := fr :: st.frames } := by
  rcases hrt with ⟨hmem, hwm, hwf, hptr, hstr, hfi, hstrlt, hgloblt⟩
  refine ⟨hmem, hwm, hwf, hptr, hstr, ?_, hstrlt, hgloblt⟩
  intro f hf
  simp only [List.mem_cons] at hf
  rcases hf with rfl | hrest
  · exact hfr
  · exact hfi f hrest

private theorem gmrFrame_witness (st : WState) (b : Block) (blk : Alloc)
    (hblk : st.obj.mem.blocks b = some blk)
    (hsize : blk.size = 84) (hwr : blk.writable = fun _ => true) :
    ∃ blk' : Alloc, st.obj.mem.blocks (gmrFrame b).block = some blk' ∧
      blk'.canWrite 0 blk'.size = true ∧ (gmrFrame b).cursor ≤ blk'.size ∧
      (gmrFrame b).retSlot + 8 ≤ blk'.size ∧
      (∀ p ∈ (gmrFrame b).locals, p.2.off + p.2.ty.sizeOf ≤ blk'.size) ∧
      (∀ sc ∈ (gmrFrame b).scopes, ∀ p ∈ sc.1,
        p.2.off + p.2.ty.sizeOf ≤ blk'.size) := by
  refine ⟨blk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [gmrFrame] using hblk
  · unfold Alloc.canWrite
    simp [hsize, hwr]
  · show (24 : Nat) ≤ blk.size
    rw [hsize]
    decide
  · show (0 : Nat) + 8 ≤ blk.size
    rw [hsize]
    decide
  · intro p hp
    simp [gmrFrame] at hp
    rcases hp with rfl | rfl | rfl
    · rw [hsize]; simp [CTy.sizeOf]
    · rw [hsize]; simp [CTy.sizeOf]
    · rw [hsize]; simp [CTy.sizeOf]
  · intro sc hs
    simp [gmrFrame] at hs

private theorem gmr_runtimeStart
    (ctx : ExecCtx) (st0 st1 : WState) (blk : Alloc)
    (hrt0 : PinnedRuntimeInvariant ctx st0)
    (hframes0 : st0.frames = [])
    (hshape : TotalityShape st0 st1)
    (hblk : st1.obj.mem.blocks st0.obj.mem.next = some blk)
    (hsize84 : blk.size = 84)
    (hwr84 : blk.writable = fun _ => true) :
    PinnedRuntimeInvariant ctx
      { st1 with frames := gmrFrame st0.obj.mem.next :: st1.frames } := by
  rcases hshape with ⟨hframes1, hunit1, hglobals1, hstrings1, hworld1, hnext1,
    hold1, hhigh1⟩
  have hmem1 : PinnedMemProfile st1.obj.mem := by
    refine gmr_memProfile_next_succ hrt0.1 hnext1 ?_ ?_
    · intro b hb
      exact hold1 b hb
    · intro b hb
      exact hhigh1 b (by rw [hnext1]; exact hb)
  have hwf0 : st0.world.wellFormedB = true := hrt0.2.2.1
  have hpos1 : 0 < st1.obj.mem.next := hmem1.2.1
  have hfresh1 : st1.obj.mem.blocks st1.obj.mem.next = none := by
    rcases hmem1 with ⟨_, _, _, _, _, hhigh, _⟩
    exact hhigh st1.obj.mem.next (Nat.le_refl _)
  have hwf1 : st1.world.wellFormedB = true := by
    have hw : st1.world = { st0.world with mem := st1.obj.mem } := hworld1
    rw [hw]
    exact totality_wellFormedB_update_mem hwf0 hpos1 hfresh1
  have hwm1 : st1.world.mem = st1.obj.mem := by
    have hw : st1.world = { st0.world with mem := st1.obj.mem } := hworld1
    simpa [hw]
  have hrt1 : PinnedRuntimeInvariant ctx st1 :=
    gmr_runtimeInvariant_above_next hrt0 hmem1 hwf1 hwm1
      hframes1 hunit1 hglobals1 hstrings1
      (by rw [hnext1]; exact Nat.le_add_right _ 1)
      (fun b hb => hold1 b hb)
  refine gmr_runtimeInvariant_pushFrame hrt1 ?_
  exact gmrFrame_witness st1 st0.obj.mem.next blk hblk hsize84 hwr84

private structure GmrEntry2 (ctx : ExecCtx) (rangesArg argcArg : Int)
    (argvBlk : Block) (fr : Frame) (rest : List Frame) (st : WState) : Prop where
  frames : st.frames = fr :: rest
  unit : fr.unit = "idmapping"
  cursor : fr.cursor = 40
  scopes : fr.scopes.length = 1
  runtime : PinnedRuntimeInvariant ctx st
  frameShape : ∃ blk : Alloc, st.obj.mem.blocks fr.block = some blk ∧
    blk.size = 84 ∧ blk.writable = (fun _ => true)
  frameNeErrno : fr.block ≠ Sealean.Extern.errnoBlock
  frameNeGlob : ∀ g ∈ st.globals, g.block ≠ fr.block
  frameNeStr : ∀ p ∈ st.strings, p.2 ≠ fr.block
  locRanges : fr.local? "ranges" = some { off := 8, ty := .i32 }
  locArgc : fr.local? "argc" = some { off := 12, ty := .i32 }
  locArgv : fr.local? "argv" = some { off := 16, ty := .ptr (.ptr .i8) }
  locMappings : fr.local? "mappings" =
    some { off := 24, ty := .ptr (.record "map_range" 24 8) }
  locM : fr.local? "m" =
    some { off := 32, ty := .ptr (.record "map_range" 24 8) }
  loadR : loadScalar st.obj { block := fr.block, off := 8 } .i32 =
    .ok (.int rangesArg)
  loadA : loadScalar st.obj { block := fr.block, off := 12 } .i32 =
    .ok (.int argcArg)
  loadArgv : loadScalar st.obj { block := fr.block, off := 16 } (.ptr (.ptr .i8)) =
    .ok (.ptr argvBlk 0)

private theorem gmr_prefix3
    (ctx : ExecCtx) (o : ExternOracle) (rangesArg argcArg : Int)
    (argvBlk : Block) (st0 st1 : WState) (blk : Alloc) (D F : Nat)
    (hopen : openFrame ctx gmrFunc [.int rangesArg, .int argcArg, .ptr argvBlk 0] st0 =
      .ok (st1, gmrFrame st0.obj.mem.next))
    (hrt0 : PinnedRuntimeInvariant ctx st0)
    (hframes0 : st0.frames = [])
    (hshape : TotalityShape st0 st1)
    (hblk : st1.obj.mem.blocks st0.obj.mem.next = some blk)
    (hsize84 : blk.size = 84)
    (hwr84 : blk.writable = fun _ => true)
    (hloadR1 : loadScalar st1.obj
      { block := st0.obj.mem.next, off := 8 } .i32 = .ok (.int rangesArg))
    (hloadA1 : loadScalar st1.obj
      { block := st0.obj.mem.next, off := 12 } .i32 = .ok (.int argcArg))
    (hloadArgv1 : loadScalar st1.obj
      { block := st0.obj.mem.next, off := 16 } (.ptr (.ptr .i8)) =
        .ok (.ptr argvBlk 0)) :
    ∃ (st2 : WState) (fr2 : Frame),
      GmrEntry2 ctx rangesArg argcArg argvBlk fr2 st1.frames st2 ∧
      fr2.block = st0.obj.mem.next ∧ st2.obj = st1.obj ∧
      runInstrsWith ctx o (machineAt ctx o D) (F + 3) gmrCode 0 none
          { st1 with frames := gmrFrame st0.obj.mem.next :: st1.frames } =
        runInstrsWith ctx o (machineAt ctx o D) F gmrCode 3 none st2 := by
  let b := st0.obj.mem.next
  let ptrTy : CTy := CTy.ptr (CTy.record "map_range" 24 8)
  let fr0 := gmrFrame b
  let stS : WState := { st1 with frames := fr0 :: st1.frames }
  let pushFun : Frame → Frame := fun f =>
    { f with scopes := (f.locals, f.cursor) :: f.scopes }
  let fr1 : Frame := pushFun fr0
  let st1' : WState := updateTop stS pushFun
  have hframe1' : st1'.frames.head? = some fr1 := by
    simp [st1', updateTop, stS, fr0, fr1, pushFun]
  have hcur1' : st1'.currentUnit = some "idmapping" := by
    simp [WState.currentUnit, st1', updateTop, stS, fr0, fr1, pushFun, gmrFrame]
  have hblk1' : st1'.obj.mem.block? fr1.block = some blk := by
    show st1'.obj.mem.blocks fr1.block = some blk
    simpa [st1', updateTop, stS, fr0, fr1, pushFun, gmrFrame, b] using hblk
  let lvMap : LocalVal := { off := 24, ty := ptrTy }
  let fr2 : Frame := { fr1 with cursor := 32, locals := ("mappings", lvMap) :: fr1.locals }
  have hstep1 : runInstrsWith ctx o (machineAt ctx o D) (F + 2)
      gmrCode 1 none st1' =
      runInstrsWith ctx o (machineAt ctx o D) (F + 1) gmrCode 2 none
        (st1'.setTop fr2) := by
    have hbound1 : alignTo fr1.cursor ptrTy.alignOf +
        ctx.initExtent st1'.currentUnit ptrTy none ≤ blk.size := by
      rw [hsize84]
      simp [hcur1', fr1, fr0, pushFun, gmrFrame, alignTo, CTy.alignOf,
        ExecCtx.initExtent, CTy.sizeOf, alignUp, ptrTy]
    have h := gmr_run_decl_none ctx o (machineAt ctx o D) (F + 1)
      gmrCode 1 none st1' "mappings" ptrTy
      fr1 blk gmr_at_1 hframe1' hblk1' hbound1
    have hfrEq : { fr1 with cursor := alignTo fr1.cursor ptrTy.alignOf + ctx.initExtent st1'.currentUnit ptrTy none, locals := ("mappings", ({ off := alignTo fr1.cursor ptrTy.alignOf, ty := ptrTy } : LocalVal)) :: fr1.locals } = fr2 := by
      simp [hcur1', fr2, lvMap, fr1, fr0, pushFun, gmrFrame, alignTo, CTy.alignOf,
        ExecCtx.initExtent, CTy.sizeOf, alignUp, ptrTy]
    rw [hfrEq] at h
    exact h
  let st2' : WState := st1'.setTop fr2
  let lvM : LocalVal := { off := 32, ty := ptrTy }
  let fr3 : Frame := { fr2 with cursor := alignTo fr2.cursor ptrTy.alignOf + ctx.initExtent st1'.currentUnit ptrTy none, locals := ("m", lvM) :: fr2.locals }
  have hframe2' : st2'.frames.head? = some fr2 := by
    simp [st2', WState.setTop, st1', updateTop, stS, fr0, fr1, fr2, pushFun]
  have hblk2' : st2'.obj.mem.block? fr2.block = some blk := by
    show st2'.obj.mem.blocks fr2.block = some blk
    simpa [st2', WState.setTop, st1', updateTop, stS, fr0, fr1, fr2, pushFun, gmrFrame, b]
      using hblk
  have hstep2 : runInstrsWith ctx o (machineAt ctx o D) (F + 1)
      gmrCode 2 none st2' =
      runInstrsWith ctx o (machineAt ctx o D) F gmrCode 3 none
        (st2'.setTop fr3) := by
    have hcur2' : st2'.currentUnit = some "idmapping" := by
      simp [WState.currentUnit, st2', WState.setTop, st1', updateTop, stS,
        fr0, fr1, fr2, pushFun, gmrFrame]
    have hbound2 : alignTo fr2.cursor ptrTy.alignOf +
        ctx.initExtent st2'.currentUnit ptrTy none ≤ blk.size := by
      rw [hsize84]
      simp [hcur2', fr2, fr1, fr0, pushFun, gmrFrame, alignTo, CTy.alignOf,
        ExecCtx.initExtent, CTy.sizeOf, alignUp, ptrTy]
    have h := gmr_run_decl_none ctx o (machineAt ctx o D) F
      gmrCode 2 none st2' "m" ptrTy
      fr2 blk gmr_at_2 hframe2' hblk2' hbound2
    have hfrEq : { fr2 with cursor := alignTo fr2.cursor ptrTy.alignOf + ctx.initExtent st2'.currentUnit ptrTy none, locals := ("m", ({ off := alignTo fr2.cursor ptrTy.alignOf, ty := ptrTy } : LocalVal)) :: fr2.locals } = fr3 := by
      simp [hcur2', fr3, lvM, fr2, fr1, fr0, pushFun, gmrFrame, alignTo, CTy.alignOf,
        ExecCtx.initExtent, CTy.sizeOf, alignUp, ptrTy]
    rw [hfrEq] at h
    exact h
  let st3 : WState := st2'.setTop fr3
  have hstep0 : runInstrsWith ctx o (machineAt ctx o D) (F + 3)
      gmrCode 0 none stS =
      runInstrsWith ctx o (machineAt ctx o D) (F + 2) gmrCode 1 none st1' := by
    have h := gmr_run_enterScope ctx o (machineAt ctx o D) (F + 2)
      gmrCode 0 none stS gmr_at_0
    simpa [st1', pushFun] using h
  have hst3Obj : st3.obj = st1.obj := by
    simp [st3, st2', st1', WState.setTop, updateTop, stS]
  rcases hshape with ⟨hframes1, hunit1, hglobals1, hstrings1, hworld1, hnext1,
    hold1, hhigh1⟩
  have hmem1 : PinnedMemProfile st1.obj.mem := by
    refine gmr_memProfile_next_succ hrt0.1 hnext1 ?_ ?_
    · intro x hx; exact hold1 x hx
    · intro x hx; exact hhigh1 x (by rw [hnext1]; exact hx)
  have hwf0 : st0.world.wellFormedB = true := hrt0.2.2.1
  have hpos1 : 0 < st1.obj.mem.next := hmem1.2.1
  have hfresh1 : st1.obj.mem.blocks st1.obj.mem.next = none := by
    rcases hmem1 with ⟨_, _, _, _, _, hhigh, _⟩
    exact hhigh st1.obj.mem.next (Nat.le_refl _)
  have hwf1 : st1.world.wellFormedB = true := by
    have hw : st1.world = { st0.world with mem := st1.obj.mem } := hworld1
    rw [hw]
    exact totality_wellFormedB_update_mem hwf0 hpos1 hfresh1
  have hwm1 : st1.world.mem = st1.obj.mem := by
    have hw : st1.world = { st0.world with mem := st1.obj.mem } := hworld1
    simpa [hw]
  have hrt1 : PinnedRuntimeInvariant ctx st1 :=
    gmr_runtimeInvariant_above_next hrt0 hmem1 hwf1 hwm1
      hframes1 hunit1 hglobals1 hstrings1
      (by rw [hnext1]; exact Nat.le_add_right _ 1)
      (fun x hx => hold1 x hx)
  have hfr3w : ∃ blkW : Alloc, st3.obj.mem.blocks fr3.block = some blkW ∧
      blkW.canWrite 0 blkW.size = true ∧ fr3.cursor ≤ blkW.size ∧
      fr3.retSlot + 8 ≤ blkW.size ∧
      (∀ p ∈ fr3.locals, p.2.off + p.2.ty.sizeOf ≤ blkW.size) ∧
      (∀ sc ∈ fr3.scopes, ∀ p ∈ sc.1, p.2.off + p.2.ty.sizeOf ≤ blkW.size) := by
    refine ⟨blk, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show st3.obj.mem.blocks fr3.block = some blk
      rw [hst3Obj]; exact hblk
    · unfold Alloc.canWrite; simp [hsize84, hwr84]
    · show alignTo fr2.cursor ptrTy.alignOf + ctx.initExtent st1'.currentUnit ptrTy none ≤ blk.size
      rw [hsize84]
      simp [hcur1', fr2, fr1, fr0, pushFun, gmrFrame, alignTo, CTy.alignOf,
        ExecCtx.initExtent, CTy.sizeOf, alignUp, ptrTy]
    · show (0 : Nat) + 8 ≤ blk.size
      rw [hsize84]; decide
    · intro p hp
      simp [fr3, fr2, fr1, fr0, pushFun, lvMap, lvM, gmrFrame, ptrTy] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> (rw [hsize84]; simp [CTy.sizeOf])
    · intro sc hs
      simp [fr3, fr2, fr1, fr0, pushFun, gmrFrame] at hs
      rcases hs with rfl
      intro p hp
      simp [fr1, fr0, pushFun, gmrFrame] at hp
      rcases hp with rfl | rfl | rfl <;> (rw [hsize84]; simp [CTy.sizeOf])
  have hrt3 : PinnedRuntimeInvariant ctx st3 := by
    have h := gmr_runtimeInvariant_pushFrame hrt1 hfr3w
    have hEq : st3 = { st1 with frames := fr3 :: st1.frames } := by
      simp [st3, st2', st1', WState.setTop, updateTop, stS, fr0, fr1, fr2, fr3, pushFun]
    rw [hEq]; exact h
  have hshape3 : ∃ blkW : Alloc, st3.obj.mem.blocks fr3.block = some blkW ∧
      blkW.size = 84 ∧ blkW.writable = (fun _ => true) := by
    refine ⟨blk, ?_, hsize84, hwr84⟩
    show st3.obj.mem.blocks fr3.block = some blk
    rw [hst3Obj]; exact hblk
  have herrLtB : Sealean.Extern.errnoBlock < b := by
    rcases hrt0.1 with ⟨_, _, _, _, _, hhigh, _, herrBlk, _, _, _⟩
    by_cases h : Sealean.Extern.errnoBlock < b
    · exact h
    · have hb_le : b ≤ Sealean.Extern.errnoBlock := Nat.le_of_not_lt h
      have hnone := hhigh Sealean.Extern.errnoBlock hb_le
      rw [hnone] at herrBlk
      cases herrBlk
  have hst3Frames : st3.frames = fr3 :: st1.frames := by
    simp [st3, st2', st1', WState.setTop, updateTop, stS, fr0, fr1, fr2, fr3, pushFun]
  have hst3Globals : st3.globals = st0.globals := by
    simp [st3, st2', st1', WState.setTop, updateTop, stS]; exact hglobals1
  have hst3Strings : st3.strings = st0.strings := by
    simp [st3, st2', st1', WState.setTop, updateTop, stS]; exact hstrings1
  refine ⟨st3, fr3, ?_, ?_, hst3Obj, ?_⟩
  · refine {
      frames := hst3Frames
      unit := rfl
      cursor := ?_
      scopes := ?_
      runtime := hrt3
      frameShape := hshape3
      frameNeErrno := ?_
      frameNeGlob := ?_
      frameNeStr := ?_
      locRanges := ?_
      locArgc := ?_
      locArgv := ?_
      locMappings := ?_
      locM := ?_
      loadR := ?_
      loadA := ?_
      loadArgv := ?_ }
    · simp [hcur1', fr3, fr2, fr1, fr0, pushFun, gmrFrame, alignTo, CTy.alignOf,
        ExecCtx.initExtent, CTy.sizeOf, alignUp, ptrTy]
    · simp [fr3, fr2, fr1, fr0, pushFun, gmrFrame]
    · rw [show fr3.block = b from rfl]
      exact (Nat.ne_of_lt herrLtB).symm
    · intro g hg
      have hg0 : g ∈ st0.globals := by rw [hst3Globals] at hg; exact hg
      have hglt := hrt0.2.2.2.2.2.2.2 g hg0
      intro hEq
      have hbEq : g.block = b := hEq
      rw [hbEq] at hglt
      exact Nat.lt_irrefl _ hglt
    · intro p hp
      have hp0 : p ∈ st0.strings := by rw [hst3Strings] at hp; exact hp
      have hplt := hrt0.2.2.2.2.2.2.1 p hp0
      intro hEq
      have hbEq : p.2 = b := hEq
      rw [hbEq] at hplt
      exact Nat.lt_irrefl _ hplt
    · simp [Frame.local?, fr3, fr2, fr1, fr0, pushFun, gmrFrame]
    · simp [Frame.local?, fr3, fr2, fr1, fr0, pushFun, gmrFrame]
    · simp [Frame.local?, fr3, fr2, fr1, fr0, pushFun, gmrFrame]
    · simp [Frame.local?, fr3, fr2, fr1, fr0, pushFun, lvMap, gmrFrame, ptrTy]
    · simp [Frame.local?, fr3, fr2, fr1, fr0, pushFun, lvM, lvMap, gmrFrame, ptrTy]
    · rw [hst3Obj]
      change loadScalar st1.obj { block := b, off := 8 } .i32 = .ok (.int rangesArg)
      exact hloadR1
    · rw [hst3Obj]
      change loadScalar st1.obj { block := b, off := 12 } .i32 = .ok (.int argcArg)
      exact hloadA1
    · rw [hst3Obj]
      change loadScalar st1.obj { block := b, off := 16 } (.ptr (.ptr .i8)) =
        .ok (.ptr argvBlk 0)
      exact hloadArgv1
  · rfl
  · rw [hstep0, hstep1, hstep2]

private theorem gmr_truthy_int_apply (a : Int) (st : WState) :
    truthyM (.int a) st = .ok (st, .normal, some (decide (a ≠ 0))) := by
  rw [gmr_truthy_int]
  exact totality_evalM_pure_apply (decide (a ≠ 0)) st

private theorem gmr_run_ret_null_three
    (ctx : ExecCtx) (o : ExternOracle) (m : Machine) (f : Nat)
    (code : List Instr) (pc : Nat) (last : Option Val) (st : WState)
    (h : code[pc]? = some (.ret (some gmrRetNullExpr))) :
    runInstrsWith ctx o m (f + 3) code pc last st =
      .ok (st, .ret (some (.ptr 0 0)), none) := by
  rw [show f + 3 = (f + 2) + 1 by omega]
  rw [totality_runInstrsWith_ret_some ctx o m (f + 2) code pc last gmrRetNullExpr h]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  have hev := gmr_ret_null_rfl ctx (machineHooks m) f st
  rw [hev]
  dsimp only
  exact totality_evalM_ret_apply (some (.ptr 0 0)) st

private theorem gmr_evalArgs_ranges_argc
    (ctx : ExecCtx) (hk : Hooks) (M : Nat)
    (st : WState) (rangesArg argcArg : Int) (fr : Frame)
    (hframe : st.frames.head? = some fr)
    (hlocR : fr.local? "ranges" = some { off := 8, ty := .i32 })
    (hlocA : fr.local? "argc" = some { off := 12, ty := .i32 })
    (hloadR : loadScalar st.obj { block := fr.block, off := 8 } .i32 =
      .ok (.int rangesArg))
    (hloadA : loadScalar st.obj { block := fr.block, off := 12 } .i32 =
      .ok (.int argcArg)) :
    Sealean.C.Source.Admission.evalArgs ctx hk (M + 10)
      [.ident "ranges" .local .i32, .ident "argc" .local .i32] st =
      .ok (st, .normal, some [.int rangesArg, .int argcArg]) := by
  have hr : Sealean.C.Source.Admission.evalExpr ctx hk (M + 9)
      (.ident "ranges" .local .i32) st =
      .ok (st, .normal, some (.int rangesArg)) :=
    gmr_eval_local_i32 ctx hk (M + 8) "ranges" st fr { off := 8, ty := .i32 }
      rangesArg hframe hlocR hloadR
  have ha : Sealean.C.Source.Admission.evalExpr ctx hk (M + 8)
      (.ident "argc" .local .i32) st =
      .ok (st, .normal, some (.int argcArg)) :=
    gmr_eval_local_i32 ctx hk (M + 7) "argc" st fr { off := 12, ty := .i32 }
      argcArg hframe hlocA hloadA
  have hnil : Sealean.C.Source.Admission.evalArgs ctx hk (M + 8) [] st =
      .ok (st, .normal, some []) :=
    gmr_evalArgs_nil_apply ctx hk (M + 7) st
  have hrest : Sealean.C.Source.Admission.evalArgs ctx hk (M + 9)
      [(.ident "argc" .local .i32)] st =
      .ok (st, .normal, some [.int argcArg]) :=
    gmr_evalArgs_cons_apply ctx hk (M + 8) (.ident "argc" .local .i32) []
      st st st (.int argcArg) [] ha hnil
  exact gmr_evalArgs_cons_apply ctx hk (M + 9) (.ident "ranges" .local .i32)
    [(.ident "argc" .local .i32)] st st st (.int rangesArg) [.int argcArg]
    hr hrest

private theorem gmr_fprintf_extra_nil
    (ctx : ExecCtx) (o : ExternOracle) (d M : Nat) (st : WState) :
    ∀ stA : WState, PinnedRuntimeInvariant ctx stA →
      stA.currentUnit = some "idmapping" → stA.frames = st.frames →
      (∀ b : Block, b < st.obj.mem.next → b ≠ Sealean.Extern.errnoBlock →
        stA.obj.mem.blocks b = st.obj.mem.blocks b) →
      Sealean.C.Source.Admission.evalArgs ctx
        (machineHooks (machineAt ctx o (d + 3))) (M + 10) [] stA =
        .ok (stA, .normal, some []) := by
  intro stA _ _ _ _
  exact gmr_evalArgs_nil_apply ctx (machineHooks (machineAt ctx o (d + 3)))
    (M + 9) stA

private theorem gmr_eval_fprintf_lit_core
    (ctx : ExecCtx) (o : ExternOracle) (d ranges M : Nat) (st : WState)
    (idx len : Nat) (bytes : List Nat) (extra : List TExpr) (extraArgs : List Val)
    (hsel : SelectedBodiesPinned ctx) (hext : PinnedExternContract o)
    (hprof : PinnedProfileContract ctx o ranges) (hd : 2 ≤ d)
    (hcur : st.currentUnit = some "idmapping")
    (hrt : PinnedRuntimeInvariant ctx st)
    (hfuel : pinnedProfileFuel ranges ≤ M + 8)
    (hbytes : ctx.stringBytes? (some "idmapping") idx = some bytes)
    (hExtra : ∀ stA : WState, PinnedRuntimeInvariant ctx stA →
      stA.currentUnit = some "idmapping" → stA.frames = st.frames →
      (∀ b : Block, b < st.obj.mem.next → b ≠ Sealean.Extern.errnoBlock →
        stA.obj.mem.blocks b = st.obj.mem.blocks b) →
      Sealean.C.Source.Admission.evalArgs ctx
        (machineHooks (machineAt ctx o (d + 3))) (M + 10) extra stA =
        .ok (stA, .normal, some extraArgs)) :
    ∃ (st' : WState) (z : Int),
      Sealean.C.Source.Admission.evalExpr ctx
        (machineHooks (machineAt ctx o (d + 3))) (M + 14)
        (gmrFprintfLitExpr idx len extra) st =
        .ok (st', .normal, some (.int (Val.normalize 32 z))) ∧
      PinnedRuntimeInvariant ctx st' ∧
      st'.frames = st.frames ∧
      st'.unit = st.unit ∧
      st'.globals = st.globals ∧
      st'.strings = st.strings ∧
      (∀ b : Block, b < st.obj.mem.next → b ≠ Sealean.Extern.errnoBlock →
        st'.obj.mem.blocks b = st.obj.mem.blocks b) := by
  let hk : Hooks := machineHooks (machineAt ctx o (d + 3))
  let A0 : TExpr :=
    .call (.ident "log_get_logfd" .func
      (.func (.ptr (.opaque "_IO_FILE")) [] false)) [] .direct
      (.ptr (.opaque "_IO_FILE"))
  let A1 : TExpr := .strLit idx (.array .i8 len)
  let A2 : TExpr :=
    .call (.ident "log_get_progname" .func (.func (.ptr .i8) [] false)) [] .direct
      (.ptr .i8)
  obtain ⟨sb, hsbSome, hsbNe, hcs⟩ :=
    gmr_pinnedLiteral_of_stringBytes hrt.2.2.2.2.1 hbytes
  obtain ⟨blk0, hblk0, hlen0⟩ := gmr_cstringAt_exists_block hcs
  have hm : PinnedMemProfile st.obj.mem := hrt.1
  have hsbLt : sb < st.obj.mem.next :=
    gmr_block_lt_next hm (by rw [hblk0]; simp)
  -- A0: log_get_logfd()
  have hres0 : ∃ f : FuncRef,
      ctx.funcOf? "idmapping" "log_get_logfd" = some f ∧
        f.name = "log_get_logfd" ∧ f.unit = "shadowlog" :=
    s0_resolve_log_get_logfd hsel
  obtain ⟨st1, v0, hcall0, -, hrt1, hpres1, hpost0⟩ :=
    gmr_helper_log_get_logfd (ctx := ctx) (o := o) (ranges := ranges)
      (currentUnit := "idmapping") (ret := .ptr (.opaque "_IO_FILE"))
      (depth := d + 2) (fuel := M + 10) (st := st) (args := [])
      hprof hcur hres0 hrt (by omega) (by omega) (by simp [PinnedHelperPre])
  have hcallHook0 : hk.call (M + 11) (.direct "log_get_logfd" false) []
      (.ptr (.opaque "_IO_FILE")) st = .ok (st1, .normal, some v0) := by
    simpa [hk, machineHooks, machineAt] using hcall0
  have hargs0 : Sealean.C.Source.Admission.evalArgs ctx hk (M + 11) [] st =
      .ok (st, .normal, some []) :=
    gmr_evalArgs_nil_apply ctx hk (M + 10) st
  have hA0 : Sealean.C.Source.Admission.evalExpr ctx hk (M + 12) A0 st =
      .ok (st1, .normal, some v0) := by
    unfold A0
    exact s0_eval_call_direct_apply ctx hk (M + 11) "log_get_logfd" .func
      (.func (.ptr (.opaque "_IO_FILE")) [] false) [] (.ptr (.opaque "_IO_FILE"))
      st st st1 [] .normal v0 hargs0 hcallHook0
  have hframes1 : st1.frames = st.frames := hpres1.1
  have hunit1 : st1.unit = st.unit := hpres1.2.1
  have hstrings1 : st1.strings = st.strings := hpres1.2.2.2.1
  have hcur1 : st1.currentUnit = some "idmapping" :=
    (gmr_currentUnit_congr hframes1 hunit1).trans hcur
  have hblockSb1 : st1.obj.mem.blocks sb = st.obj.mem.blocks sb :=
    gmr_preserves_block hpres1 (by decide) hsbLt hsbNe
  have hsbSome1 : st1.stringBlock? bytes = some sb := by
    unfold WState.stringBlock? at hsbSome ⊢
    rw [hstrings1]
    exact hsbSome
  have hbytes1 : ctx.stringBytes? st1.currentUnit idx = some bytes := by
    rw [hcur1]; exact hbytes
  have hA1 : Sealean.C.Source.Admission.evalExpr ctx hk (M + 11) A1 st1 =
      .ok (st1, .normal, some (.ptr sb 0)) := by
    unfold A1
    exact gmr_eval_strLit ctx hk (M + 10) idx (.array .i8 len) st1 bytes sb
      hbytes1 hsbSome1
  -- A2: log_get_progname()
  have hres2 : ∃ f : FuncRef,
      ctx.funcOf? "idmapping" "log_get_progname" = some f ∧
        f.name = "log_get_progname" ∧ f.unit = "shadowlog" :=
    s0_resolve_log_get_progname hsel
  obtain ⟨st2, v2, hcall2, -, hrt2, hpres2, hpost2⟩ :=
    gmr_helper_log_get_progname (ctx := ctx) (o := o) (ranges := ranges)
      (currentUnit := "idmapping") (ret := .ptr .i8)
      (depth := d + 2) (fuel := M + 8) (st := st1) (args := [])
      hprof hcur1 hres2 hrt1 (by omega) hfuel (by simp [PinnedHelperPre])
  have hcallHook2 : hk.call (M + 9) (.direct "log_get_progname" false) []
      (.ptr .i8) st1 = .ok (st2, .normal, some v2) := by
    simpa [hk, machineHooks, machineAt] using hcall2
  have hargs2 : Sealean.C.Source.Admission.evalArgs ctx hk (M + 9) [] st1 =
      .ok (st1, .normal, some []) :=
    gmr_evalArgs_nil_apply ctx hk (M + 8) st1
  have hA2 : Sealean.C.Source.Admission.evalExpr ctx hk (M + 10) A2 st1 =
      .ok (st2, .normal, some v2) := by
    unfold A2
    exact s0_eval_call_direct_apply ctx hk (M + 9) "log_get_progname" .func
      (.func (.ptr .i8) [] false) [] (.ptr .i8)
      st1 st1 st2 [] .normal v2 hargs2 hcallHook2
  have hframes2 : st2.frames = st.frames := hpres2.1.trans hframes1
  have hunit2 : st2.unit = st.unit := hpres2.2.1.trans hunit1
  have hglobals2 : st2.globals = st.globals :=
    hpres2.2.2.1.trans hpres1.2.2.1
  have hstrings2 : st2.strings = st.strings :=
    hpres2.2.2.2.1.trans hstrings1
  have hcur2 : st2.currentUnit = some "idmapping" :=
    (gmr_currentUnit_congr hframes2 hunit2).trans hcur
  have hblockSb2 : st2.obj.mem.blocks sb = st.obj.mem.blocks sb := by
    have hsbLt1 : sb < st1.obj.mem.next :=
      Nat.lt_of_lt_of_le hsbLt hpres1.2.2.2.2.2.1
    exact (gmr_preserves_block hpres2 (by decide) hsbLt1 hsbNe).trans hblockSb1
  have hblocks2 : ∀ b : Block, b < st.obj.mem.next →
      b ≠ Sealean.Extern.errnoBlock →
      st2.obj.mem.blocks b = st.obj.mem.blocks b := by
    intro b hb hbne
    have hb1 : b < st1.obj.mem.next :=
      Nat.lt_of_lt_of_le hb hpres1.2.2.2.2.2.1
    exact (gmr_preserves_block hpres2 (by decide) hb1 hbne).trans
      (gmr_preserves_block hpres1 (by decide) hb hbne)
  have hExtraEv := hExtra st2 hrt2 hcur2 hframes2 hblocks2
  -- assemble argument list: A0, A1, A2, extra...
  have hargsA2 : Sealean.C.Source.Admission.evalArgs ctx hk (M + 11)
      (A2 :: extra) st1 = .ok (st2, .normal, some (v2 :: extraArgs)) :=
    gmr_evalArgs_cons_apply ctx hk (M + 10) A2 extra st1 st2 st2 v2 extraArgs
      hA2 hExtraEv
  have hargsA1 : Sealean.C.Source.Admission.evalArgs ctx hk (M + 12)
      (A1 :: A2 :: extra) st1 =
      .ok (st2, .normal, some (.ptr sb 0 :: v2 :: extraArgs)) :=
    gmr_evalArgs_cons_apply ctx hk (M + 11) A1 (A2 :: extra) st1 st1 st2
      (.ptr sb 0) (v2 :: extraArgs) hA1 hargsA2
  have hargsF : Sealean.C.Source.Admission.evalArgs ctx hk (M + 13)
      (A0 :: A1 :: A2 :: extra) st =
      .ok (st2, .normal, some (v0 :: .ptr sb 0 :: v2 :: extraArgs)) :=
    gmr_evalArgs_cons_apply ctx hk (M + 12) A0 (A1 :: A2 :: extra) st st1 st2
      v0 (.ptr sb 0 :: v2 :: extraArgs) hA0 hargsA1
  rcases hpost0 with ⟨hb, ho, -, hv0⟩
  rcases hpost2 with ⟨pb, po, -, hv2⟩
  have hpre : PinnedErrorReportPre "fprintf" { st2.world with mem := st2.obj.mem }
      (v0 :: .ptr sb 0 :: v2 :: extraArgs) := by
    refine ⟨rfl, hb, ho, sb, 0, [.ptr pb po] ++ extraArgs, blk0, ?_, ?_, ?_⟩
    · rw [hv0, hv2]; rfl
    · show st2.obj.mem.blocks sb = some blk0
      rw [hblockSb2]; exact hblk0
    · exact Nat.lt_of_le_of_lt (Nat.zero_le _) hlen0
  obtain ⟨stF, z, hExtF, hmF, hwfF, hwmF, hframesF2, hunitF2, hglobalsF2,
    hstringsF2, hblocksF2, hnextF2, hshapeF⟩ :=
    gmr_externCall_fprintf (ctx := ctx) (o := o) (st := st2)
      (vs := v0 :: .ptr sb 0 :: v2 :: extraArgs) hext hrt2 hpre
  have hrtF : PinnedRuntimeInvariant ctx stF :=
    gmr_runtimeInvariant_errno_update hrt2 hmF hwfF hwmF hblocksF2 hshapeF
      hnextF2 hframesF2 hunitF2 hglobalsF2 hstringsF2
  let m2 : Machine := machineAt ctx o (d + 2)
  have hcallHookF : hk.call (M + 13) (.direct "fprintf" true)
      (v0 :: .ptr sb 0 :: v2 :: extraArgs) .i32 st2 =
      externCall o st2 "fprintf" (v0 :: .ptr sb 0 :: v2 :: extraArgs) .i32 st2 := by
    have h := s0_callWith_lib_apply ctx o m2 (M + 12) "fprintf"
      (v0 :: .ptr sb 0 :: v2 :: extraArgs) .i32 st2
    simpa [hk, m2, machineHooks, machineAt] using h
  have hevalF : Sealean.C.Source.Admission.evalExpr ctx hk (M + 14)
      (gmrFprintfLitExpr idx len extra) st =
      .ok (stF, .normal, some (.int (Val.normalize 32 z))) := by
    unfold gmrFprintfLitExpr
    exact s0_eval_call_direct_apply ctx hk (M + 13) "fprintf" .libFunc
      (.func .i32 [(.ptr .void), (.ptr .void)] true) (A0 :: A1 :: A2 :: extra) .i32
      st st2 stF (v0 :: .ptr sb 0 :: v2 :: extraArgs) .normal
      (.int (Val.normalize 32 z)) hargsF
      (by
        have hbeq : (IdentKind.libFunc == IdentKind.libFunc) = true := by decide
        rw [hbeq, hcallHookF]
        exact hExtF)
  have hblocksBelow : ∀ b : Block, b < st.obj.mem.next →
      b ≠ Sealean.Extern.errnoBlock →
      stF.obj.mem.blocks b = st.obj.mem.blocks b := by
    intro b hb hbne
    have hb1 : b < st1.obj.mem.next :=
      Nat.lt_of_lt_of_le hb hpres1.2.2.2.2.2.1
    have hb2 : b < st2.obj.mem.next :=
      Nat.lt_of_lt_of_le hb1 hpres2.2.2.2.2.2.1
    have h1 := gmr_preserves_block hpres1 (by decide) hb hbne
    have h2 := gmr_preserves_block hpres2 (by decide) hb1 hbne
    have hF := hblocksF2 b hbne
    exact hF.trans (h2.trans h1)
  refine ⟨stF, z, ?_, hrtF, ?_, ?_, ?_, ?_, hblocksBelow⟩
  · simpa [hk] using hevalF
  · exact hframesF2.trans hframes2
  · exact hunitF2.trans hunit2
  · exact hglobalsF2.trans hglobals2
  · exact hstringsF2.trans hstrings2

private theorem gmr_run_cond3_ret
    (ctx : ExecCtx) (o : ExternOracle) (d ranges M : Nat)
    (st : WState) (fr : Frame) (rest : List Frame)
    (rangesArg argcArg : Int) (argvBlk : Block)
    (hen : GmrEntry2 ctx rangesArg argcArg argvBlk fr rest st)
    (hd : 2 ≤ d) (hsel : SelectedBodiesPinned ctx)
    (hext : PinnedExternContract o)
    (hprof : PinnedProfileContract ctx o ranges)
    (hloR : -((2 : Int) ^ 31) ≤ rangesArg) (hhiR : rangesArg < (2 : Int) ^ 31)
    (hloA : -((2 : Int) ^ 31) ≤ argcArg) (hhiA : argcArg < (2 : Int) ^ 31)
    (hPfuel : pinnedProfileFuel ranges ≤ M - 1)
    (hM9 : 9 ≤ M)
    (hneg : rangesArg < 0 ∨ argcArg < 0) :
    ∃ (stF : WState) (frF : Frame) (blkF : Alloc),
      runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 10) gmrCode 3 none st =
        .ok (stF, .ret (some (.ptr 0 0)), none) ∧
      stF.frames = frF :: rest ∧ frF.block = fr.block ∧
      stF.obj.mem.blocks fr.block = some blkF ∧
      blkF.size = 84 ∧ blkF.writable = (fun _ => true) := by
  let m : Machine := machineAt ctx o (d + 3)
  let hk : Hooks := machineHooks m
  let pushFun : Frame → Frame := fun f =>
    { f with scopes := (f.locals, f.cursor) :: f.scopes }
  let frS : Frame := { fr with scopes := (fr.locals, fr.cursor) :: fr.scopes }
  let stP : WState := updateTop st pushFun
  have hframesP : stP.frames = frS :: rest := by
    simp [stP, updateTop, hen.frames, frS, pushFun]
  have hobjP : stP.obj = st.obj := by
    simp [stP, updateTop, hen.frames]
  have hcurP : stP.currentUnit = some "idmapping" := by
    unfold WState.currentUnit
    rw [hframesP]
    simp [frS, hen.unit]
  have hrtP : PinnedRuntimeInvariant ctx stP := by
    simpa [stP, pushFun] using gmr_runtimeInvariant_pushScope hen.runtime
  have hlenR : frS.local? "ranges" = some { off := 8, ty := .i32 } := hen.locRanges
  have hlenA : frS.local? "argc" = some { off := 12, ty := .i32 } := hen.locArgc
  have hloadRP : loadScalar stP.obj { block := frS.block, off := 8 } .i32 =
      .ok (.int rangesArg) := by
    simpa [stP, updateTop, hen.frames, frS, hobjP] using hen.loadR
  have hloadAP : loadScalar stP.obj { block := frS.block, off := 12 } .i32 =
      .ok (.int argcArg) := by
    simpa [stP, updateTop, hen.frames, frS, hobjP] using hen.loadA
  have hframeSt : st.frames.head? = some fr := by
    rw [hen.frames]; rfl
  have hcond := gmr_eval_cond3 ctx hk (M + 5) st fr rangesArg argcArg
    hframeSt hen.locRanges hen.locArgc hen.loadR hen.loadA
    hloR hhiR hloA hhiA
  have hcond' : Sealean.C.Source.Admission.evalExpr ctx hk (M + 9)
      gmrCond3Expr st =
      .ok (st, .normal,
        some (.int (if rangesArg < 0 ∨ argcArg < 0 then 1 else 0))) := by
    simpa using hcond
  have hval : (if rangesArg < 0 ∨ argcArg < 0 then (1 : Int) else 0) = 1 := by
    simp [hneg]
  have hb : truthyM (.int (if rangesArg < 0 ∨ argcArg < 0 then (1 : Int) else 0)) st =
      .ok (st, .normal, some true) := by
    rw [hval]
    have h := gmr_truthy_int_apply (1 : Int) st
    simpa using h
  have hstep3 : runInstrsWith ctx o m (M + 10) gmrCode 3 none st =
      runInstrsWith ctx o m (M + 9) gmrCode 4 none st := by
    have h := gmr_run_jumpIfFalse ctx o m (M + 9) gmrCode 3 none st st
      gmrCond3Expr 8 _ true
      (by rw [gmr_at_3, gmr_jf3_cond, gmr_jf3_next]) hcond' hb
    simpa using h
  have hstep4 : runInstrsWith ctx o m (M + 9) gmrCode 4 none st =
      runInstrsWith ctx o m (M + 8) gmrCode 5 none stP := by
    have h := gmr_run_enterScope ctx o m (M + 8) gmrCode 4 none st gmr_at_4
    simpa [stP, pushFun] using h
  obtain ⟨bs4, hbs4⟩ : ∃ bs, ctx.stringBytes? (some "idmapping") 4 = some bs :=
    ⟨_, by rw [gmr_ctx_stringBytes hsel 4]; exact gmr_stringBytes_4⟩
  let N : Nat := M - 7
  have hEqP : N + 14 = M + 7 := by dsimp [N]; omega
  have hfuelC : pinnedProfileFuel ranges ≤ N + 8 := by dsimp [N]; omega
  obtain ⟨stF1, z, hevalF0, hrtF1, hframesF1, hunitF1, hglobalsF1, hstringsF1,
    hblocksF1⟩ :=
    gmr_eval_fprintf_lit_core ctx o d ranges N stP 4 43 bs4 [] []
      hsel hext hprof hd hcurP hrtP hfuelC hbs4
      (gmr_fprintf_extra_nil ctx o d N stP)
  have hevalF : Sealean.C.Source.Admission.evalExpr ctx hk (M + 7)
      (gmrFprintfLitExpr 4 43 []) stP =
      .ok (stF1, .normal, some (.int (Val.normalize 32 z))) := by
    simpa [hk, hEqP] using hevalF0
  have hstep5 : runInstrsWith ctx o m (M + 8) gmrCode 5 none stP =
      runInstrsWith ctx o m (M + 7) gmrCode 6
        (some (.int (Val.normalize 32 z))) stF1 := by
    have h := gmr_run_eval ctx o m (M + 7) gmrCode 5 none stP stF1
      (gmrFprintfLitExpr 4 43 []) (.int (Val.normalize 32 z))
      (by rw [gmr_at_5, gmr_eval5_exact]) hevalF
    simpa using h
  have hstep6 : runInstrsWith ctx o m (M + 7) gmrCode 6
      (some (.int (Val.normalize 32 z))) stF1 =
      .ok (stF1, .ret (some (.ptr 0 0)), none) :=
    gmr_run_ret_null_three ctx o m (M + 4) gmrCode 6 _ stF1 gmr_at_6
  obtain ⟨blkF, hblkF, hsizeF, hwrF⟩ := hen.frameShape
  have hfrLtSt : fr.block < st.obj.mem.next :=
    gmr_block_lt_next hen.runtime.1 (by rw [hblkF]; simp)
  have hblkF1 : stF1.obj.mem.blocks fr.block = some blkF := by
    have hb := hblocksF1 fr.block (by rw [hobjP]; exact hfrLtSt) hen.frameNeErrno
    rw [hb, hobjP]
    exact hblkF
  have hframesF1' : stF1.frames = frS :: rest := hframesF1.trans hframesP
  refine ⟨stF1, frS, blkF, ?_, hframesF1', rfl, hblkF1, hsizeF, hwrF⟩
  rw [hstep3, hstep4, hstep5, hstep6]

private theorem gmr_run_cond9_ret
    (ctx : ExecCtx) (o : ExternOracle) (d ranges M : Nat)
    (st : WState) (fr : Frame) (rest : List Frame)
    (rangesArg argcArg : Int) (argvBlk : Block)
    (hen : GmrEntry2 ctx rangesArg argcArg argvBlk fr rest st)
    (hd : 2 ≤ d) (hsel : SelectedBodiesPinned ctx)
    (hext : PinnedExternContract o)
    (hprof : PinnedProfileContract ctx o ranges)
    (hloR : -((2 : Int) ^ 31) ≤ rangesArg) (hhiR : rangesArg < (2 : Int) ^ 31)
    (hloA : -((2 : Int) ^ 31) ≤ argcArg) (hhiA : argcArg < (2 : Int) ^ 31)
    (hPfuel : pinnedProfileFuel ranges ≤ M - 1)
    (hM9 : 9 ≤ M)
    (hnonneg3 : ¬ (rangesArg < 0 ∨ argcArg < 0))
    (hov : 3 * rangesArg ≤ (2 : Int) ^ 31 - 1)
    (hne : 3 * rangesArg ≠ argcArg) :
    ∃ (stF : WState) (frF : Frame) (blkF : Alloc),
      runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 10) gmrCode 3 none st =
        .ok (stF, .ret (some (.ptr 0 0)), none) ∧
      stF.frames = frF :: rest ∧ frF.block = fr.block ∧
      stF.obj.mem.blocks fr.block = some blkF ∧
      blkF.size = 84 ∧ blkF.writable = (fun _ => true) := by
  let m : Machine := machineAt ctx o (d + 3)
  let hk : Hooks := machineHooks m
  let pushFun : Frame → Frame := fun f =>
    { f with scopes := (f.locals, f.cursor) :: f.scopes }
  let frS : Frame := { fr with scopes := (fr.locals, fr.cursor) :: fr.scopes }
  let stP : WState := updateTop st pushFun
  have hframesP : stP.frames = frS :: rest := by
    simp [stP, updateTop, hen.frames, frS, pushFun]
  have hobjP : stP.obj = st.obj := by
    simp [stP, updateTop, hen.frames]
  have hcurP : stP.currentUnit = some "idmapping" := by
    unfold WState.currentUnit
    rw [hframesP]
    simp [frS, hen.unit]
  have hrtP : PinnedRuntimeInvariant ctx stP := by
    simpa [stP, pushFun] using gmr_runtimeInvariant_pushScope hen.runtime
  have hframeSt : st.frames.head? = some fr := by
    rw [hen.frames]; rfl
  have hframeP : stP.frames.head? = some frS := by
    rw [hframesP]; rfl
  have hlenR : frS.local? "ranges" = some { off := 8, ty := .i32 } := hen.locRanges
  have hlenA : frS.local? "argc" = some { off := 12, ty := .i32 } := hen.locArgc
  have hloadRP : loadScalar stP.obj { block := frS.block, off := 8 } .i32 =
      .ok (.int rangesArg) := by
    simpa [stP, updateTop, hen.frames, frS, hobjP] using hen.loadR
  have hloadAP : loadScalar stP.obj { block := frS.block, off := 12 } .i32 =
      .ok (.int argcArg) := by
    simpa [stP, updateTop, hen.frames, frS, hobjP] using hen.loadA
  have hneg3False : ¬ (rangesArg < 0 ∨ argcArg < 0) := hnonneg3
  have hR0 : 0 ≤ rangesArg := by omega
  have hcond3 := gmr_eval_cond3 ctx hk (M + 5) st fr rangesArg argcArg
    hframeSt hen.locRanges hen.locArgc hen.loadR hen.loadA
    hloR hhiR hloA hhiA
  have hcond3' : Sealean.C.Source.Admission.evalExpr ctx hk (M + 9)
      gmrCond3Expr st =
      .ok (st, .normal,
        some (.int (if rangesArg < 0 ∨ argcArg < 0 then 1 else 0))) := by
    simpa using hcond3
  have hval3 : (if rangesArg < 0 ∨ argcArg < 0 then (1 : Int) else 0) = 0 := by
    simp [hneg3False]
  have hb3 : truthyM (.int (if rangesArg < 0 ∨ argcArg < 0 then (1 : Int) else 0)) st =
      .ok (st, .normal, some false) := by
    rw [hval3]
    have h := gmr_truthy_int_apply (0 : Int) st
    simpa using h
  have hstep3 : runInstrsWith ctx o m (M + 10) gmrCode 3 none st =
      runInstrsWith ctx o m (M + 9) gmrCode 8 none st := by
    have h := gmr_run_jumpIfFalse ctx o m (M + 9) gmrCode 3 none st st
      gmrCond3Expr 8 _ false
      (by rw [gmr_at_3, gmr_jf3_cond, gmr_jf3_next]) hcond3' hb3
    simpa using h
  have hstep8 : runInstrsWith ctx o m (M + 9) gmrCode 8 none st =
      runInstrsWith ctx o m (M + 8) gmrCode 9 none st := by
    have h := gmr_run_nop ctx o m (M + 8) gmrCode 8 none st gmr_at_8
    simpa using h
  have hcond9 := gmr_eval_cond9 ctx hk (M + 3) st fr rangesArg argcArg
    hframeSt hen.locRanges hen.locArgc hen.loadR hen.loadA
    hloR hhiR hloA hhiA hR0 hov
  have hcond9' : Sealean.C.Source.Admission.evalExpr ctx hk (M + 7)
      gmrCond9Expr st =
      .ok (st, .normal,
        some (.int (if 3 * rangesArg ≠ argcArg then 1 else 0))) := by
    simpa using hcond9
  have hval9 : (if 3 * rangesArg ≠ argcArg then (1 : Int) else 0) = 1 := by
    simp [hne]
  have hb9 : truthyM (.int (if 3 * rangesArg ≠ argcArg then (1 : Int) else 0)) st =
      .ok (st, .normal, some true) := by
    rw [hval9]
    have h := gmr_truthy_int_apply (1 : Int) st
    simpa using h
  have hstep9 : runInstrsWith ctx o m (M + 8) gmrCode 9 none st =
      runInstrsWith ctx o m (M + 7) gmrCode 10 none st := by
    have h := gmr_run_jumpIfFalse ctx o m (M + 7) gmrCode 9 none st st
      gmrCond9Expr 14 _ true
      (by rw [gmr_at_9, gmr_jf9_cond, gmr_jf9_next]) hcond9' hb9
    simpa using h
  have hstep10 : runInstrsWith ctx o m (M + 7) gmrCode 10 none st =
      runInstrsWith ctx o m (M + 6) gmrCode 11 none stP := by
    have h := gmr_run_enterScope ctx o m (M + 6) gmrCode 10 none st gmr_at_10
    simpa [stP, pushFun] using h
  obtain ⟨bs5, hbs5⟩ : ∃ bs, ctx.stringBytes? (some "idmapping") 5 = some bs :=
    ⟨_, by rw [gmr_ctx_stringBytes hsel 5]; exact gmr_stringBytes_5⟩
  let N : Nat := M - 9
  have hEqP : N + 14 = M + 5 := by dsimp [N]; omega
  have hfuelC : pinnedProfileFuel ranges ≤ N + 8 := by
    dsimp [N]; omega
  have hExtra : ∀ stA : WState, PinnedRuntimeInvariant ctx stA →
      stA.currentUnit = some "idmapping" → stA.frames = stP.frames →
      (∀ b : Block, b < stP.obj.mem.next → b ≠ Sealean.Extern.errnoBlock →
        stA.obj.mem.blocks b = stP.obj.mem.blocks b) →
      Sealean.C.Source.Admission.evalArgs ctx
        (machineHooks (machineAt ctx o (d + 3))) (N + 10)
        [.ident "ranges" .local .i32, .ident "argc" .local .i32] stA =
        .ok (stA, .normal, some [.int rangesArg, .int argcArg]) := by
    intro stA _ _ hframesA hblocksA
    have hframeA : stA.frames.head? = some frS := by
      rw [hframesA, hframesP]; rfl
    obtain ⟨blkF, hblkF, _, _⟩ := hen.frameShape
    have hfrLtP : fr.block < stP.obj.mem.next := by
      rw [hobjP]
      exact gmr_block_lt_next hen.runtime.1 (by rw [hblkF]; simp)
    have hblockA : stA.obj.mem.blocks fr.block = stP.obj.mem.blocks fr.block :=
      hblocksA fr.block hfrLtP hen.frameNeErrno
    have hloadRP' : loadScalar stP.obj { block := fr.block, off := 8 } .i32 =
        .ok (.int rangesArg) := by simpa [frS] using hloadRP
    have hloadAP' : loadScalar stP.obj { block := fr.block, off := 12 } .i32 =
        .ok (.int argcArg) := by simpa [frS] using hloadAP
    have hloadRA : loadScalar stA.obj { block := fr.block, off := 8 } .i32 =
        .ok (.int rangesArg) := by
      rw [totality_loadScalar_congr_blocks (obj := stA.obj) (obj' := stP.obj)
        (r := { block := fr.block, off := 8 }) (t := .i32) hblockA]
      exact hloadRP'
    have hloadAA : loadScalar stA.obj { block := fr.block, off := 12 } .i32 =
        .ok (.int argcArg) := by
      rw [totality_loadScalar_congr_blocks (obj := stA.obj) (obj' := stP.obj)
        (r := { block := fr.block, off := 12 }) (t := .i32) hblockA]
      exact hloadAP'
    exact gmr_evalArgs_ranges_argc ctx
      (machineHooks (machineAt ctx o (d + 3))) N stA rangesArg argcArg frS
      hframeA hlenR hlenA (by simpa [frS] using hloadRA)
      (by simpa [frS] using hloadAA)
  obtain ⟨stF1, z, hevalF0, hrtF1, hframesF1, hunitF1, hglobalsF1, hstringsF1,
    hblocksF1⟩ :=
    gmr_eval_fprintf_lit_core ctx o d ranges N stP 5 38 bs5
      [.ident "ranges" .local .i32, .ident "argc" .local .i32]
      [.int rangesArg, .int argcArg]
      hsel hext hprof hd hcurP hrtP hfuelC hbs5 hExtra
  have hevalF : Sealean.C.Source.Admission.evalExpr ctx hk (M + 5)
      (gmrFprintfLitExpr 5 38
        [.ident "ranges" .local .i32, .ident "argc" .local .i32]) stP =
      .ok (stF1, .normal, some (.int (Val.normalize 32 z))) := by
    simpa [hk, hEqP] using hevalF0
  have hstep11 : runInstrsWith ctx o m (M + 6) gmrCode 11 none stP =
      runInstrsWith ctx o m (M + 5) gmrCode 12
        (some (.int (Val.normalize 32 z))) stF1 := by
    have h := gmr_run_eval ctx o m (M + 5) gmrCode 11 none stP stF1
      (gmrFprintfLitExpr 5 38
        [.ident "ranges" .local .i32, .ident "argc" .local .i32])
      (.int (Val.normalize 32 z))
      (by rw [gmr_at_11, gmr_eval11_exact]) hevalF
    simpa using h
  have hstep12 : runInstrsWith ctx o m (M + 5) gmrCode 12
      (some (.int (Val.normalize 32 z))) stF1 =
      .ok (stF1, .ret (some (.ptr 0 0)), none) :=
    gmr_run_ret_null_three ctx o m (M + 2) gmrCode 12 _ stF1 gmr_at_12
  obtain ⟨blkF, hblkF, hsizeF, hwrF⟩ := hen.frameShape
  have hfrLtSt : fr.block < st.obj.mem.next :=
    gmr_block_lt_next hen.runtime.1 (by rw [hblkF]; simp)
  have hblkF1 : stF1.obj.mem.blocks fr.block = some blkF := by
    have hb := hblocksF1 fr.block (by rw [hobjP]; exact hfrLtSt) hen.frameNeErrno
    rw [hb, hobjP]
    exact hblkF
  have hframesF1' : stF1.frames = frS :: rest := hframesF1.trans hframesP
  refine ⟨stF1, frS, blkF, ?_, hframesF1', rfl, hblkF1, hsizeF, hwrF⟩
  rw [hstep3, hstep8, hstep9, hstep10, hstep11, hstep12]

private theorem gmr_storeBytes_ok {obj : ObjMem} {r : Ref} {vals : List MemVal}
    {blk : Alloc}
    (hblk : obj.mem.blocks r.block = some blk)
    (hbound : r.off + vals.length ≤ blk.size)
    (hcan : blk.canWrite r.off vals.length = true) :
    ∃ obj', storeBytes obj r vals = .ok obj' ∧
      obj'.mem.next = obj.mem.next ∧
      (∀ b, b ≠ r.block → obj'.mem.blocks b = obj.mem.blocks b) ∧
      obj'.mem.blocks r.block = some (blk.writeRange r.off vals) := by
  unfold storeBytes
  rw [hblk]
  have hgt : ¬ r.off + vals.length > blk.size := Nat.not_lt.mpr hbound
  have hcw : (!blk.canWrite r.off vals.length) = false := by simp [hcan]
  simp only [hgt, ite_false, hcw]
  let obj' : ObjMem :=
    { mem := { blocks := fun x =>
        if x = r.block then some (blk.writeRange r.off vals)
        else obj.mem.blocks x, next := obj.mem.next },
      eff := fun b o =>
        if b = r.block ∧ r.off ≤ o ∧ o < r.off + vals.length then none
        else obj.eff b o }
  refine ⟨obj', rfl, rfl, ?_, ?_⟩
  · intro b hb; simp [obj', hb]
  · simp [obj']

private theorem gmr_decode_u64_zero_bytes :
    Chunk.decode .u64
      [MemVal.byte 0, MemVal.byte 0, MemVal.byte 0, MemVal.byte 0,
       MemVal.byte 0, MemVal.byte 0, MemVal.byte 0, MemVal.byte 0] = .int 0 := by
  simp [Chunk.decode, Chunk.decodeBytes, Chunk.interpret, Chunk.signed, Val.normalize]

private theorem gmr_loadScalar_u64_zero {obj : ObjMem} {b : Block} {o : Offset}
    {blk : Alloc}
    (hblk : obj.mem.blocks b = some blk)
    (hbound : o + 8 ≤ blk.size) (halign : o % 8 = 0)
    (hcells : ∀ i : Offset, i < 8 →
      obj.mem.cell? b (o + i) = some (.byte 0)) :
    loadScalar obj { block := b, off := o } .u64 = .ok (.int 0) := by
  have hdata : ∀ i : Nat, i < 8 → blk.data (o + i) = .byte 0 := by
    intro i hi
    have hc := hcells i hi
    unfold Mem.cell? at hc
    rw [hblk] at hc
    have hlt : o + i < blk.size :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi o) hbound
    simp [hlt] at hc
    exact hc
  unfold loadScalar
  simp only [chunkOf?]
  unfold Mem.load
  rw [hblk]
  have hnot : ¬ o + Chunk.size .u64 > blk.size := by
    show ¬ o + 8 > blk.size
    exact Nat.not_lt.mpr hbound
  simp only [hnot, ite_false]
  have hmod : ¬ (o % Chunk.align .u64 ≠ 0) := by
    show ¬ (o % 8 ≠ 0)
    rw [halign]
    decide
  simp only [hmod, ite_false]
  have hrange : List.range (Chunk.size .u64) = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
  have hcells' : (List.range (Chunk.size .u64)).map (fun i => blk.data (o + i)) =
      [MemVal.byte 0, MemVal.byte 0, MemVal.byte 0, MemVal.byte 0,
       MemVal.byte 0, MemVal.byte 0, MemVal.byte 0, MemVal.byte 0] := by
    rw [hrange]
    simp only [List.map_cons, List.map_nil]
    rw [hdata 0 (by decide), hdata 1 (by decide), hdata 2 (by decide),
      hdata 3 (by decide), hdata 4 (by decide), hdata 5 (by decide),
      hdata 6 (by decide), hdata 7 (by decide)]
  rw [hcells']
  have hne : List.any
      [MemVal.byte 0, MemVal.byte 0, MemVal.byte 0, MemVal.byte 0,
       MemVal.byte 0, MemVal.byte 0, MemVal.byte 0, MemVal.byte 0]
      (fun cell => cell == MemVal.undef) = false := by decide
  simp only [hne, Bool.false_eq_true, ite_false]
  rw [gmr_decode_u64_zero_bytes]

private theorem gmr_runtimeInvariant_grow_nonerrno
    {ctx : ExecCtx} {st st' : WState}
    (hrt : PinnedRuntimeInvariant ctx st)
    (hm : PinnedMemProfile st'.obj.mem)
    (hwf : st'.world.wellFormedB = true)
    (hwm : st'.world.mem = st'.obj.mem)
    (hblocks : ∀ b : Block, b < st.obj.mem.next →
      b ≠ Sealean.Extern.errnoBlock →
      st'.obj.mem.blocks b = st.obj.mem.blocks b)
    (hnextLe : st.obj.mem.next ≤ st'.obj.mem.next)
    (hframes : st'.frames = st.frames)
    (hunit : st'.unit = st.unit)
    (hglobals : st'.globals = st.globals)
    (hstrings : st'.strings = st.strings)
    (hframesNeErrno : ∀ f ∈ st.frames, f.block ≠ Sealean.Extern.errnoBlock) :
    PinnedRuntimeInvariant ctx st' := by
  rcases hrt with ⟨hmem, hwmem, hwf0, hptr, hstr, hframeInv, hstrlt, hgloblt⟩
  have hptr' : PinnedOptionalPointerGlobals st' := by
    unfold PinnedOptionalPointerGlobals at hptr ⊢
    rcases hptr with ⟨hA, hB, hC, hD⟩
    have lift : ∀ (unit name : String), PinnedPointerGlobal st unit name →
        PinnedPointerGlobal st' unit name := by
      intro unit name hG g hg
      unfold PinnedPointerGlobal at hG
      have hg0 : st.globalOf? unit name = some g := by
        simpa [WState.globalOf?, hglobals] using hg
      obtain ⟨hne, b, o, hload⟩ := hG g hg0
      refine ⟨hne, b, o, ?_⟩
      have hmemg : g ∈ st.globals := totality_globalOf?_mem hg0
      have hglt : g.block < st.obj.mem.next := hgloblt g hmemg
      have heq : st'.obj.mem.blocks g.block = st.obj.mem.blocks g.block :=
        hblocks g.block hglt hne
      show loadScalar st'.obj { block := g.block, off := g.off } (.ptr .void) =
        .ok (.ptr b o)
      rw [totality_loadScalar_congr_blocks (obj := st'.obj) (obj' := st.obj)
        (r := { block := g.block, off := g.off }) (t := .ptr .void) heq]
      exact hload
    exact ⟨lift _ _ hA, lift _ _ hB, lift _ _ hC, lift _ _ hD⟩
  have hstr' : PinnedStringsProfile ctx st' := by
    unfold PinnedStringsProfile at hstr ⊢
    rcases hstr with ⟨h1, h2⟩
    have lift : ∀ bytes : List Nat, PinnedLiteralReady st bytes →
        PinnedLiteralReady st' bytes := by
      intro bytes hready
      obtain ⟨b, hsome, hne, hcs⟩ := hready
      have hblt : b < st.obj.mem.next :=
        gmr_block_lt_next hmem (totality_cstringAt_blocks_ne hcs)
      refine ⟨b, ?_, hne, ?_⟩
      · show st'.stringBlock? bytes = some b
        simpa [WState.stringBlock?, hstrings] using hsome
      · have heq : st'.obj.mem.blocks b = st.obj.mem.blocks b :=
          hblocks b hblt hne
        show CStringAt st'.obj.mem b 0 (bytes.map (fun n => UInt8.ofNat n))
        rw [totality_cstringAt_congr_blocks (m := st'.obj.mem) (m' := st.obj.mem)
          (b := b) heq]
        exact hcs
    exact ⟨fun u hu bytes hb => lift bytes (h1 u hu bytes hb),
      fun u hu hc bytes hb => lift bytes (h2 u hu hc bytes hb)⟩
  have hframe' : PinnedFrameInvariant st' := by
    intro f hf
    have hfmem : f ∈ st.frames := by simpa [hframes] using hf
    obtain ⟨b0, hb0, hcan, hcur, hret, hloc, hsc⟩ := hframeInv f hfmem
    have hflt : f.block < st.obj.mem.next :=
      gmr_block_lt_next hmem (by rw [hb0]; simp)
    have hfne := hframesNeErrno f hfmem
    have heq : st'.obj.mem.blocks f.block = st.obj.mem.blocks f.block :=
      hblocks f.block hflt hfne
    refine ⟨b0, ?_, hcan, hcur, hret, hloc, hsc⟩
    change st'.obj.mem.blocks f.block = some b0
    rw [heq]
    exact hb0
  refine ⟨hm, hwm, hwf, hptr', hstr', hframe', ?_, ?_⟩
  · intro p hp
    have hp' : p ∈ st.strings := by simpa [hstrings] using hp
    exact Nat.lt_of_lt_of_le (hstrlt p hp') hnextLe
  · intro g hg
    have hg' : g ∈ st.globals := by simpa [hglobals] using hg
    exact Nat.lt_of_lt_of_le (hgloblt g hg') hnextLe

private theorem gmr_evalExpr_compound_rfl (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (ty : CTy) (inits : List TInit) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1) (.compound ty inits) =
      (do
        let st ← EvalM.get
        let extent := match ty with
          | .array elem 0 => max 1 (inits.length * elem.sizeOf)
          | _ => max 1 ty.sizeOf
        let r := Mem.alloc st.obj.mem extent
        EvalM.set (st.setObj { st.obj with mem := r.1 })
        Sealean.C.Source.Admission.initInto ctx h fuel { block := r.2, off := 0 } ty (.list inits)
        if ty.isScalar then
          readRef { block := r.2, off := 0 } ty
        else
          EvalM.pure (.ptr r.2 0) : EvalM Val) := rfl

private theorem initInto_list_rfl (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (r : Ref) (ty : CTy) (items : List TInit) :
    Sealean.C.Source.Admission.initInto ctx h (fuel + 1) r ty (.list items) =
      (do
        let st ← EvalM.get
        let extent := match ty with
          | .array elem 0 => max 1 (items.length * elem.sizeOf)
          | _ => ty.sizeOf
        match zeroRefObj st.obj r extent with
        | .error f => EvalM.fail f
        | .ok obj => do
            EvalM.set (st.setObj obj)
            Sealean.C.Source.Admission.initItems ctx h fuel r ty items
        : EvalM _root_.Unit) := by
  rfl

private theorem initItems_mapping_single_rfl (ctx : ExecCtx) (h : Hooks)
    (fuel : Nat) (r : Ref) (i : TInit) :
    Sealean.C.Source.Admission.initItems ctx h (fuel + 1) r
        (.ptr (.record "map_range" 24 8)) [i] =
      Sealean.C.Source.Admission.initInto ctx h fuel r
        (.ptr (.record "map_range" 24 8)) i := by
  rfl

private theorem gmr_initInto_mappings_list
    (ctx : ExecCtx) (hk : Hooks) (M : Nat) (stA stZ stOut : WState)
    (tBlk : Block) (objZ : ObjMem) (hM9 : 9 ≤ M)
    (hzero : zeroRefObj stA.obj { block := tBlk, off := 0 } 8 = .ok objZ)
    (hstZ : stA.setObj objZ = stZ)
    (hrest : Sealean.C.Source.Admission.initItems ctx hk (M - 2)
        { block := tBlk, off := 0 } (.ptr (.record "map_range" 24 8))
        [.expr gmrCallocCallExpr] stZ = .ok (stOut, .normal, some ())) :
    Sealean.C.Source.Admission.initInto ctx hk (M - 1)
        { block := tBlk, off := 0 } (.ptr (.record "map_range" 24 8))
        (.list [.expr gmrCallocCallExpr]) stA =
      .ok (stOut, .normal, some ()) := by
  rw [show M - 1 = (M - 2) + 1 by omega]
  rw [initInto_list_rfl ctx hk (M - 2) _ _ _]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [totality_evalM_get_apply]
  dsimp only
  have hzero' : zeroRefObj stA.obj { block := tBlk, off := 0 }
      (match (CTy.ptr (CTy.record "map_range" 24 8)) with
        | CTy.array elem 0 => max 1 (1 * elem.sizeOf)
        | _ => (CTy.ptr (CTy.record "map_range" 24 8)).sizeOf) = .ok objZ := by
    simpa [CTy.sizeOf] using hzero
  rw [hzero']
  dsimp only
  rw [hstZ]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [totality_evalM_set_apply]
  dsimp only
  exact hrest

private theorem gmr_eval_calloc_expr
    (ctx : ExecCtx) (o : ExternOracle) (d ranges M : Nat)
    (st : WState) (fr : Frame) (rangesArg : Int)
    (hframe : st.frames.head? = some fr)
    (hcur : st.currentUnit = some "idmapping")
    (hlocR : fr.local? "ranges" = some { off := 8, ty := .i32 })
    (hloadR : loadScalar st.obj { block := fr.block, off := 8 } .i32 =
      .ok (.int rangesArg))
    (hrt : PinnedRuntimeInvariant ctx st)
    (hext : PinnedExternContract o)
    (hR0 : 0 ≤ rangesArg) (hRhi : rangesArg < (2 : Int) ^ 31)
    (hranges : ranges = rangesArg.toNat) (hM9 : 9 ≤ M) :
    ∃ (stC : WState) (v : Val),
      Sealean.C.Source.Admission.evalExpr ctx
        (machineHooks (machineAt ctx o (d + 1))) (M - 4) gmrCallocCallExpr st =
        .ok (stC, .normal, some v) ∧
      PinnedMemProfile stC.obj.mem ∧
      stC.world.mem = stC.obj.mem ∧
      stC.world.wellFormedB = true ∧
      stC.frames = st.frames ∧ stC.unit = st.unit ∧
      stC.globals = st.globals ∧ stC.strings = st.strings ∧
      (∀ x : Block, x < st.obj.mem.next → x ≠ Sealean.Extern.errnoBlock →
        stC.obj.mem.blocks x = st.obj.mem.blocks x) ∧
      ((v = .ptr 0 0 ∧ stC.obj.mem.next = st.obj.mem.next) ∨
        ∃ (mapBlk : Block) (blkMap : Alloc),
          v = .ptr mapBlk 0 ∧ mapBlk = st.obj.mem.next ∧
          stC.obj.mem.next = st.obj.mem.next + 1 ∧
          stC.obj.mem.blocks mapBlk = some blkMap ∧
          blkMap.size = 24 * ranges ∧
          blkMap.canWrite 0 (24 * ranges) = true ∧
          (∀ oo : Offset, oo < 24 * ranges →
            stC.obj.mem.cell? mapBlk oo = some (.byte 0))) := by
  let hk : Hooks := machineHooks (machineAt ctx o (d + 1))
  have hRval : Sealean.C.Source.Admission.evalExpr ctx hk (M - 6)
      (.ident "ranges" .local .i32) st =
      .ok (st, .normal, some (.int rangesArg)) := by
    have hEq : M - 7 + 1 = M - 6 := by omega
    simpa [hEq] using
      gmr_eval_local_i32 ctx hk (M - 7) "ranges" st fr { off := 8, ty := .i32 }
        rangesArg hframe hlocR hloadR
  have hSize : Sealean.C.Source.Admission.evalExpr ctx hk (M - 7)
      (.sizeofType (.record "map_range" 24 8)) st =
      .ok (st, .normal, some (.int 24)) := by
    have h := gmr_eval_sizeofType ctx hk (M - 8) (.record "map_range" 24 8)
    have hEq : M - 8 + 1 = M - 7 := by omega
    rw [hEq] at h
    rw [h]
    have hp := totality_evalM_pure_apply
      (Val.int (CTy.sizeOf (.record "map_range" 24 8) : Int)) st
    simpa [CTy.sizeOf] using hp
  have hnil : Sealean.C.Source.Admission.evalArgs ctx hk (M - 7) [] st =
      .ok (st, .normal, some []) := by
    have hEq : M - 8 + 1 = M - 7 := by omega
    simpa [hEq] using gmr_evalArgs_nil_apply ctx hk (M - 8) st
  have hargsSize : Sealean.C.Source.Admission.evalArgs ctx hk (M - 6)
      [.sizeofType (.record "map_range" 24 8)] st =
      .ok (st, .normal, some [.int 24]) := by
    have hEq : M - 7 + 1 = M - 6 := by omega
    simpa [hEq] using
      gmr_evalArgs_cons_apply ctx hk (M - 7)
        (.sizeofType (.record "map_range" 24 8)) [] st st st (.int 24) []
        hSize hnil
  have hargsFull : Sealean.C.Source.Admission.evalArgs ctx hk (M - 5)
      [.ident "ranges" .local .i32, .sizeofType (.record "map_range" 24 8)] st =
      .ok (st, .normal, some [.int rangesArg, .int 24]) := by
    have hEq : M - 6 + 1 = M - 5 := by omega
    simpa [hEq] using
      gmr_evalArgs_cons_apply ctx hk (M - 6)
        (.ident "ranges" .local .i32) [.sizeofType (.record "map_range" 24 8)]
        st st st (.int rangesArg) [.int 24] hRval hargsSize
  have hpow : rangesArg < (2 : Int) ^ 64 := by
    have hp31 : (2 : Int) ^ 31 = 2147483648 := by decide
    have hp64 : (2 : Int) ^ 64 = 18446744073709551616 := by decide
    omega
  have hnormR : Val.normalize 64 rangesArg = (rangesArg.toNat : Int) := by
    rw [probe_normalize_64_of_lt hR0 hpow]
    exact (int_toNat_eq_of_nonneg hR0).symm
  have hnorm24 : Val.normalize 64 (24 : Int) = 24 := by decide
  have hconvU64 : ∀ z : Int, CTy.convert .u64 (.int z) =
      .ok (.int (Val.normalize 64 z)) := fun z => rfl
  have hadapt : adaptLibVals [.int rangesArg, .int 24] [.size, .size] =
      .ok [.int (rangesArg.toNat : Int), .int 24] := by
    unfold adaptLibVals
    rw [hconvU64, hnormR]
    dsimp only
    unfold adaptLibVals
    rw [hconvU64, hnorm24]
    rfl
  have hpre : PinnedCallocPre { st.world with mem := st.obj.mem }
      [.int (rangesArg.toNat : Int), .int 24] := by
    refine ⟨rangesArg.toNat, 24, rfl, Nat.zero_le _, by decide⟩
  obtain ⟨stC, n, s, v, hvs', hn, hs, hcall, hmC, hwmC, hwfC, hframesC, hunitC,
    hglobalsC, hstringsC, hvC, hwoldC⟩ :=
    gmr_externCall_calloc (ctx := ctx) (o := o) (st := st)
      (vs := [.int rangesArg, .int 24])
      (vs' := [.int (rangesArg.toNat : Int), .int 24])
      hext hrt hadapt hpre
  have hvs1 := hvs'
  simp only [List.cons.injEq, List.nil_eq, and_true] at hvs1
  rcases hvs1 with ⟨h1, h2⟩
  have hns : (rangesArg.toNat : Int) = (n : Int) := by injection h1
  have hss : (24 : Int) = (s : Int) := by injection h2
  have hnEq : n = rangesArg.toNat := Int.ofNat_inj.mp hns.symm
  have hsEq : s = 24 := Int.ofNat_inj.mp hss.symm
  subst n
  subst s
  let m2 : Machine := machineAt ctx o d
  have hcallHook : hk.call (M - 5) (.direct "calloc" true)
      [.int rangesArg, .int 24] (.ptr .void) st =
      externCall o st "calloc" [.int rangesArg, .int 24] (.ptr .void) st := by
    have h := s0_callWith_lib_apply ctx o m2 (M - 6) "calloc"
      [.int rangesArg, .int 24] (.ptr .void) st
    rw [show M - 6 + 1 = M - 5 by omega] at h
    simpa [hk, m2, machineHooks, machineAt] using h
  have heval : Sealean.C.Source.Admission.evalExpr ctx hk (M - 4)
      gmrCallocCallExpr st = .ok (stC, .normal, some v) := by
    unfold gmrCallocCallExpr
    have hEq : M - 5 + 1 = M - 4 := by omega
    have hraw :=
      s0_eval_call_direct_apply ctx hk (M - 5) "calloc" .libFunc
        (.func (.ptr .void) [.u64, .u64] false)
        [.ident "ranges" .local .i32, .sizeofType (.record "map_range" 24 8)]
        (.ptr .void) st st stC [.int rangesArg, .int 24] .normal v hargsFull
        (by
          have hbeq : (IdentKind.libFunc == IdentKind.libFunc) = true := by decide
          rw [hbeq, hcallHook]
          exact hcall)
    simpa [hEq] using hraw
  have hvres : ((v = .ptr 0 0 ∧ stC.obj.mem.next = st.obj.mem.next) ∨
      ∃ (mapBlk : Block) (blkMap : Alloc),
        v = .ptr mapBlk 0 ∧ mapBlk = st.obj.mem.next ∧
        stC.obj.mem.next = st.obj.mem.next + 1 ∧
        stC.obj.mem.blocks mapBlk = some blkMap ∧
        blkMap.size = 24 * ranges ∧
        blkMap.canWrite 0 (24 * ranges) = true ∧
        (∀ oo : Offset, oo < 24 * ranges →
          stC.obj.mem.cell? mapBlk oo = some (.byte 0))) := by
    rcases hvC with ⟨hv0, hnext0⟩ |
      ⟨b, blk, hv0, hbNext, hnext1, hbExit, hbErrno, hblk, hsize, hcan, hcells⟩
    · exact Or.inl ⟨hv0, hnext0⟩
    · refine Or.inr ⟨b, blk, hv0, hbNext, hnext1, hblk, ?_, ?_, ?_⟩
      · rw [hsize, ← hranges, Nat.mul_comm]
      · have hmul : rangesArg.toNat * 24 = 24 * ranges := by
          rw [← hranges, Nat.mul_comm]
        rw [hmul] at hcan
        exact hcan
      · intro oo hoo
        have hoo' : oo < rangesArg.toNat * 24 := by
          rw [Nat.mul_comm, ← hranges]
          exact hoo
        exact hcells oo hoo'
  refine ⟨stC, v, ?_, hmC, hwmC, hwfC, hframesC, hunitC, hglobalsC, hstringsC,
    hwoldC, hvres⟩
  simpa [hk] using heval

private theorem gmr_eval_compound_calloc
    (ctx : ExecCtx) (o : ExternOracle) (d ranges M : Nat)
    (st : WState) (fr : Frame)
    (rangesArg : Int)
    (hd : 2 ≤ d) (hext : PinnedExternContract o)
    (hrt : PinnedRuntimeInvariant ctx st)
    (hframe : st.frames.head? = some fr)
    (hcur : st.currentUnit = some "idmapping")
    (hlocR : fr.local? "ranges" = some { off := 8, ty := .i32 })
    (hloadR : loadScalar st.obj { block := fr.block, off := 8 } .i32 =
      .ok (.int rangesArg))
    (hframeShape : ∃ blk : Alloc, st.obj.mem.blocks fr.block = some blk ∧
      blk.size = 84 ∧ blk.writable = (fun _ => true))
    (hframeNeErrno : fr.block ≠ Sealean.Extern.errnoBlock)
    (hR0 : 0 ≤ rangesArg) (hRhi : rangesArg < (2 : Int) ^ 31)
    (hranges : ranges = rangesArg.toNat) (hM9 : 9 ≤ M)
    (hframesNeErrno : ∀ f ∈ st.frames, f.block ≠ Sealean.Extern.errnoBlock) :
    ∃ (stF : WState) (v : Val),
      Sealean.C.Source.Admission.evalExpr ctx
        (machineHooks (machineAt ctx o (d + 1))) M
        gmrMappingsInitCompound st =
        .ok (stF, .normal, some v) ∧
      PinnedRuntimeInvariant ctx stF ∧
      stF.frames = st.frames ∧ stF.unit = st.unit ∧
      stF.globals = st.globals ∧ stF.strings = st.strings ∧
      (∃ blkF : Alloc, stF.obj.mem.blocks fr.block = some blkF ∧
        blkF.size = 84 ∧ blkF.writable = (fun _ => true)) ∧
      (∀ b : Block, b < st.obj.mem.next → b ≠ Sealean.Extern.errnoBlock →
        stF.obj.mem.blocks b = st.obj.mem.blocks b) ∧
      ((v = .ptr 0 0 ∧ stF.obj.mem.next = st.obj.mem.next + 1) ∨
        ∃ (mapBlk : Block) (blkMap : Alloc),
          v = .ptr mapBlk 0 ∧ mapBlk = st.obj.mem.next + 1 ∧
          stF.obj.mem.next = st.obj.mem.next + 2 ∧
          stF.obj.mem.blocks mapBlk = some blkMap ∧
          blkMap.size = 24 * ranges ∧
          blkMap.canWrite 0 (24 * ranges) = true ∧
          (∀ oo : Offset, oo < 24 * ranges →
            stF.obj.mem.cell? mapBlk oo = some (.byte 0))) := by
  let hk : Hooks := machineHooks (machineAt ctx o (d + 1))
  let tBlk : Block := st.obj.mem.next
  let valsZero : List MemVal := List.replicate 8 (.byte 0)
  let memA : Mem := (Mem.alloc st.obj.mem 8).1
  let stA : WState := st.setObj { st.obj with mem := memA }
  have have0 : PinnedMemProfile st.obj.mem := hrt.1
  obtain ⟨hmA0, hholdA0, hnextA0⟩ := gmr_memProfile_alloc_fresh have0 8
  have hmA : PinnedMemProfile stA.obj.mem := by
    simpa [stA, memA, WState.setObj] using hmA0
  have hholdA : ∀ b : Block, b < st.obj.mem.next →
      stA.obj.mem.blocks b = st.obj.mem.blocks b := by
    simpa [stA, memA, WState.setObj] using hholdA0
  have hnextA : stA.obj.mem.next = st.obj.mem.next + 1 := by
    simpa [stA, memA, WState.setObj] using hnextA0
  have hblkT_A : stA.obj.mem.blocks tBlk = some (Alloc.fresh 8) := by
    simp [stA, WState.setObj, memA, tBlk, Mem.alloc]
  have hvalsLen : valsZero.length = 8 := by simp [valsZero]
  have hfresh8 : (Alloc.fresh 8).canWrite 0 valsZero.length = true := by
    rw [hvalsLen]
    exact totality_fresh_canWrite 8 0 8
  obtain ⟨objZ, hzeroStore, hnextZsameA, hotherZ, hblkZ⟩ :=
    gmr_storeBytes_ok (obj := stA.obj) (r := { block := tBlk, off := 0 })
      (vals := valsZero) (blk := Alloc.fresh 8) hblkT_A
      (by rw [hvalsLen]; simp [Alloc.fresh]) hfresh8
  let stZ : WState := stA.setObj objZ
  have hzeroRef : zeroRefObj stA.obj { block := tBlk, off := 0 } 8 = .ok objZ := by
    simpa [zeroRefObj, valsZero] using hzeroStore
  have herrLt : Sealean.Extern.errnoBlock < st.obj.mem.next := by
    rcases have0 with ⟨_, _, _, _, _, hhigh, _, herrBlk, _, _, _⟩
    by_cases h : Sealean.Extern.errnoBlock < st.obj.mem.next
    · exact h
    · have hle : st.obj.mem.next ≤ Sealean.Extern.errnoBlock := Nat.le_of_not_gt h
      have hnone := hhigh _ hle
      rw [hnone] at herrBlk
      cases herrBlk
  have hexitLt : exitBoundaryBlock < st.obj.mem.next := have0.2.2.2.1
  have hr0 : tBlk ≠ 0 := by
    show st.obj.mem.next ≠ 0
    exact Nat.ne_of_gt have0.2.1
  have hre : tBlk ≠ Sealean.Extern.errnoBlock := by
    show st.obj.mem.next ≠ Sealean.Extern.errnoBlock
    exact Nat.ne_of_gt herrLt
  have hrexit : tBlk ≠ exitBoundaryBlock := by
    show st.obj.mem.next ≠ exitBoundaryBlock
    exact Nat.ne_of_gt hexitLt
  have hmZ : PinnedMemProfile stZ.obj.mem := by
    have hupd := gmr_memProfile_update_other (m := stA.obj.mem) (m' := objZ.mem) hmA
      (r := tBlk) hr0 hre hrexit hnextZsameA
      (by intro b hb; exact hotherZ b hb) (by rw [hblkT_A]; simp)
    simpa [stZ, WState.setObj] using hupd
  have hnextZ : stZ.obj.mem.next = st.obj.mem.next + 1 := by
    show objZ.mem.next = st.obj.mem.next + 1
    rw [hnextZsameA, hnextA]
  have hframesZ : stZ.frames = st.frames := by simp [stZ, stA, WState.setObj]
  have hunitZ : stZ.unit = st.unit := by simp [stZ, stA, WState.setObj]
  have hglobalsZ : stZ.globals = st.globals := by simp [stZ, stA, WState.setObj]
  have hstringsZ : stZ.strings = st.strings := by simp [stZ, stA, WState.setObj]
  have hwmZ : stZ.world.mem = stZ.obj.mem := by simp [stZ, stA, WState.setObj]
  have hwfZ : stZ.world.wellFormedB = true := by
    have hw : stZ.world = { st.world with mem := stZ.obj.mem } := by
      simp [stZ, stA, WState.setObj]
    rw [hw]
    rcases hmZ with ⟨_, hpos, _, _, _, hhigh, _, _, _, _, _⟩
    exact totality_wellFormedB_update_mem hrt.2.2.1 hpos
      (hhigh _ (Nat.le_refl _))
  have hblocksZold : ∀ b : Block, b < st.obj.mem.next →
      b ≠ Sealean.Extern.errnoBlock →
      stZ.obj.mem.blocks b = st.obj.mem.blocks b := by
    intro b hb hbe
    have hbT : b ≠ tBlk := by
      show b ≠ st.obj.mem.next
      exact Nat.ne_of_lt hb
    show objZ.mem.blocks b = st.obj.mem.blocks b
    rw [hotherZ b hbT, hholdA b hb]
  have hrtZ : PinnedRuntimeInvariant ctx stZ :=
    gmr_runtimeInvariant_grow_nonerrno hrt hmZ hwfZ hwmZ hblocksZold
      (by rw [hnextZ]; exact Nat.le_succ _) hframesZ hunitZ hglobalsZ hstringsZ
      hframesNeErrno
  have hframeZ : stZ.frames.head? = some fr := by
    rw [hframesZ, hframe]
  have hcurZ : stZ.currentUnit = some "idmapping" :=
    (gmr_currentUnit_congr hframesZ hunitZ).trans hcur
  obtain ⟨blkF0, hblkF0, hsizeF0, hwrF0⟩ := hframeShape
  have hfrLt : fr.block < st.obj.mem.next :=
    gmr_block_lt_next have0 (by rw [hblkF0]; simp)
  have hblkFZ : stZ.obj.mem.blocks fr.block = st.obj.mem.blocks fr.block := by
    show objZ.mem.blocks fr.block = st.obj.mem.blocks fr.block
    have hbT : fr.block ≠ tBlk := by
      show fr.block ≠ st.obj.mem.next
      exact Nat.ne_of_lt hfrLt
    rw [hotherZ fr.block hbT, hholdA fr.block hfrLt]
  have hloadRZ : loadScalar stZ.obj { block := fr.block, off := 8 } .i32 =
      .ok (.int rangesArg) := by
    rw [totality_loadScalar_congr_blocks (obj := stZ.obj) (obj' := st.obj)
      (r := { block := fr.block, off := 8 }) (t := .i32) hblkFZ]
    exact hloadR
  obtain ⟨stC, v, hcallEv, hmC, hwmC, hwfC, hframesC, hunitC, hglobalsC,
    hstringsC, hwoldC, hvC⟩ :=
    gmr_eval_calloc_expr ctx o d ranges M stZ fr rangesArg hframeZ hcurZ
      hlocR hloadRZ hrtZ hext hR0 hRhi hranges hM9
  have hvC1 := hvC
  have hvC2 := hvC
  have hvC3 := hvC
  have hvC4 := hvC
  have hconvV : CTy.convert (.ptr (.record "map_range" 24 8)) v = .ok v := by
    rcases hvC1 with ⟨hv0, _⟩ |
      ⟨b, blk, hv, -, -, -, -, -, -⟩
    · rw [hv0]; rfl
    · rw [hv]; rfl
  have hcanonV : Canonical (.ptr (.record "map_range" 24 8)) v := by
    rcases hvC2 with ⟨hv0, _⟩ |
      ⟨b, blk, hv, -, -, -, -, -, -⟩
    · rw [hv0]; exact totality_canonical_ptr (.record "map_range" 24 8) 0 0
    · rw [hv]; exact totality_canonical_ptr (.record "map_range" 24 8) b 0
  let blkTempZ : Alloc := (Alloc.fresh 8).writeRange 0 valsZero
  have hblkTempZ : stZ.obj.mem.blocks tBlk = some blkTempZ := by
    show objZ.mem.blocks tBlk = some blkTempZ
    exact hblkZ
  have hsizeTempZ : blkTempZ.size = 8 := by
    simp [blkTempZ, Alloc.writeRange, Alloc.fresh]
  have hwrTempZ : blkTempZ.writable = (fun _ => true) := by
    simp [blkTempZ, Alloc.writeRange, Alloc.fresh]
  have hltZ : tBlk < stZ.obj.mem.next := by
    show st.obj.mem.next < stZ.obj.mem.next
    rw [hnextZ]
    exact Nat.lt_succ_self _
  have hblkTempC : stC.obj.mem.blocks tBlk = some blkTempZ := by
    rw [hwoldC tBlk hltZ hre, hblkTempZ]
  have hcanTempC : blkTempZ.canWrite 0 (Chunk.size .ptr) = true := by
    unfold Alloc.canWrite
    simp [hwrTempZ]
  have hboundTempC : (0 : Nat) + Chunk.size .ptr ≤ blkTempZ.size := by
    rw [hsizeTempZ]
    decide
  have halignTempC : (0 : Nat) % Chunk.align .ptr = 0 := by decide
  have hcanTempC' : blkTempZ.canWrite (0 : Nat) (Chunk.size .ptr) = true :=
    hcanTempC
  obtain ⟨objStore, hstoreTemp, hotherStore, hnextStore⟩ :=
    totality_storeScalar_ok_of (m := stC.obj) (r := { block := tBlk, off := 0 })
      (t := .ptr (.record "map_range" 24 8)) (v := v) (c := .ptr)
      (hc := rfl) (hblk := hblkTempC) (hbound := hboundTempC)
      (halign := halignTempC) (hw := hcanTempC')
  let stStore : WState := stC.setObj objStore
  have hloadTemp : loadScalar stStore.obj { block := tBlk, off := 0 }
      (.ptr (.record "map_range" 24 8)) = .ok v :=
    storeScalar_load_canonical hstoreTemp hcanonV
  have hread : readRef { block := tBlk, off := 0 }
      (.ptr (.record "map_range" 24 8)) stStore =
      .ok (stStore, .normal, some v) := by
    unfold readRef
    exact readLValue_scalar stStore
      { ref := { block := tBlk, off := 0 },
        ty := .ptr (.record "map_range" 24 8), bit := none }
      (.ptr (.record "map_range" 24 8)) v rfl rfl rfl hloadTemp
  have hintoExpr : Sealean.C.Source.Admission.initInto ctx hk (M - 3)
      { block := tBlk, off := 0 } (.ptr (.record "map_range" 24 8))
      (.expr gmrCallocCallExpr) stZ =
      .ok (stStore, .normal, some ()) := by
    have h := gmr_initInto_expr_do ctx hk (M - 4)
      { block := tBlk, off := 0 } (.ptr (.record "map_range" 24 8))
      gmrCallocCallExpr stZ stC v v objStore (.ptr (.record "map_range" 24 8))
      (by rw [initInto_expr_rfl]; try rfl) hcallEv hconvV rfl rfl hstoreTemp
    have hEq : M - 4 + 1 = M - 3 := by omega
    rw [hEq] at h
    simpa [stStore] using h
  have hitems : Sealean.C.Source.Admission.initItems ctx hk (M - 2)
      { block := tBlk, off := 0 } (.ptr (.record "map_range" 24 8))
      [.expr gmrCallocCallExpr] stZ =
      .ok (stStore, .normal, some ()) := by
    rw [show M - 2 = (M - 3) + 1 by omega]
    rw [initItems_mapping_single_rfl ctx hk (M - 3) _ (.expr gmrCallocCallExpr)]
    exact hintoExpr
  have hintoList : Sealean.C.Source.Admission.initInto ctx hk (M - 1)
      { block := tBlk, off := 0 } (.ptr (.record "map_range" 24 8))
      (.list [.expr gmrCallocCallExpr]) stA =
      .ok (stStore, .normal, some ()) :=
    gmr_initInto_mappings_list ctx hk M stA stZ stStore tBlk objZ hM9 hzeroRef rfl hitems
  have hevalComp : Sealean.C.Source.Admission.evalExpr ctx hk M
      gmrMappingsInitCompound st = .ok (stStore, .normal, some v) := by
    have hMstep : M = (M - 1) + 1 := by omega
    rw [show gmrMappingsInitCompound = .compound (.ptr (.record "map_range" 24 8))
      [.expr gmrCallocCallExpr] from rfl]
    rw [hMstep]
    have hcompEq := gmr_evalExpr_compound_rfl ctx hk (M - 1)
      (.ptr (.record "map_range" 24 8)) [.expr gmrCallocCallExpr]
    rw [hcompEq]
    rw [totality_evalM_bind_apply]
    unfold EvalM.bind
    rw [totality_evalM_get_apply]
    dsimp only
    have hmax : max 1 (CTy.sizeOf (.ptr (.record "map_range" 24 8))) = 8 := rfl
    simp only [hmax]
    change (EvalM.set stA >>= fun _ =>
      (Sealean.C.Source.Admission.initInto ctx hk (M - 1)
        { block := tBlk, off := 0 } (.ptr (.record "map_range" 24 8))
        (.list [.expr gmrCallocCallExpr])) >>= fun _ =>
        if (CTy.ptr (.record "map_range" 24 8)).isScalar then
          readRef { block := tBlk, off := 0 } (.ptr (.record "map_range" 24 8))
        else EvalM.pure (Val.ptr tBlk 0)) st =
      .ok (stStore, .normal, some v)
    rw [totality_evalM_bind_apply]
    unfold EvalM.bind
    rw [totality_evalM_set_apply]
    dsimp only
    rw [totality_evalM_bind_apply]
    unfold EvalM.bind
    rw [hintoList]
    dsimp only
    simpa [CTy.isScalar, CTy.isInteger, CTy.isPointer] using hread
  have hfrLt' : fr.block < st.obj.mem.next :=
    gmr_block_lt_next have0 (by rw [hblkF0]; simp)
  have hr0' : tBlk ≠ 0 := hr0
  have hnextStore' : stStore.obj.mem.next = stC.obj.mem.next := by
    show objStore.mem.next = stC.obj.mem.next
    exact hnextStore
  have hmStore : PinnedMemProfile stStore.obj.mem := by
    have hupd := gmr_memProfile_update_other (m := stC.obj.mem)
      (m' := objStore.mem) hmC (r := tBlk) hr0' hre hrexit hnextStore'
      (by intro b hb; exact hotherStore b hb) (by rw [hblkTempC]; simp)
    simpa [stStore, WState.setObj] using hupd
  have hwmStore : stStore.world.mem = stStore.obj.mem := by
    simp [stStore, WState.setObj]
  have hwfStore : stStore.world.wellFormedB = true := by
    have hw : stStore.world = { stC.world with mem := stStore.obj.mem } := by
      simp [stStore, WState.setObj]
    rw [hw]
    rcases hmStore with ⟨_, hpos, _, _, _, hhigh, _, _, _, _, _⟩
    exact totality_wellFormedB_update_mem hwfC hpos (hhigh _ (Nat.le_refl _))
  have hframesStore : stStore.frames = st.frames := by
    simp [stStore, WState.setObj]
    exact hframesC.trans hframesZ
  have hunitStore : stStore.unit = st.unit := by
    simp [stStore, WState.setObj]
    exact hunitC.trans hunitZ
  have hglobalsStore : stStore.globals = st.globals := by
    simp [stStore, WState.setObj]
    exact hglobalsC.trans hglobalsZ
  have hstringsStore : stStore.strings = st.strings := by
    simp [stStore, WState.setObj]
    exact hstringsC.trans hstringsZ
  have hblocksStoreOld : ∀ b : Block, b < st.obj.mem.next →
      b ≠ Sealean.Extern.errnoBlock →
      stStore.obj.mem.blocks b = st.obj.mem.blocks b := by
    intro b hb hbe
    have hbT : b ≠ tBlk := by
      show b ≠ st.obj.mem.next
      exact Nat.ne_of_lt hb
    have h1 : stStore.obj.mem.blocks b = stC.obj.mem.blocks b := by
      show objStore.mem.blocks b = stC.obj.mem.blocks b
      exact hotherStore b hbT
    have hltZb : b < stZ.obj.mem.next := by
      rw [hnextZ]
      exact Nat.lt_trans hb (Nat.lt_succ_self _)
    have h2 : stC.obj.mem.blocks b = stZ.obj.mem.blocks b :=
      hwoldC b hltZb hbe
    exact h1.trans (h2.trans (hblocksZold b hb hbe))
  have hnextLeFinal : st.obj.mem.next ≤ stStore.obj.mem.next := by
    rw [hnextStore']
    rcases hvC3 with ⟨_, hnextC0⟩ |
      ⟨b, blk, hv, -, hnextC1, -, -, -, -⟩
    · rw [hnextC0, hnextZ]
      exact Nat.le_succ _
    · rw [hnextC1, hnextZ]
      exact Nat.le_add_right _ 2
  have hrtFinal : PinnedRuntimeInvariant ctx stStore :=
    gmr_runtimeInvariant_grow_nonerrno hrt hmStore hwfStore hwmStore
      hblocksStoreOld hnextLeFinal hframesStore hunitStore hglobalsStore
      hstringsStore hframesNeErrno
  have hframeShapeFinal : ∃ blkF' : Alloc,
      stStore.obj.mem.blocks fr.block = some blkF' ∧
      blkF'.size = 84 ∧ blkF'.writable = (fun _ => true) := by
    refine ⟨blkF0, ?_, hsizeF0, hwrF0⟩
    rw [hblocksStoreOld fr.block hfrLt' hframeNeErrno]
    exact hblkF0
  have hvFinal : ((v = .ptr 0 0 ∧
        stStore.obj.mem.next = st.obj.mem.next + 1) ∨
      ∃ (mapBlk : Block) (blkMap : Alloc),
        v = .ptr mapBlk 0 ∧ mapBlk = st.obj.mem.next + 1 ∧
        stStore.obj.mem.next = st.obj.mem.next + 2 ∧
        stStore.obj.mem.blocks mapBlk = some blkMap ∧
        blkMap.size = 24 * ranges ∧
        blkMap.canWrite 0 (24 * ranges) = true ∧
        (∀ oo : Offset, oo < 24 * ranges →
          stStore.obj.mem.cell? mapBlk oo = some (.byte 0))) := by
    rcases hvC4 with ⟨hv0, hnextC0⟩ |
      ⟨mapBlk, blkMap, hv0, hmBlk, hnextC1, hblkMap, hsizeMap, hcanMap,
        hcellsMap⟩
    · refine Or.inl ⟨hv0, ?_⟩
      rw [hnextStore', hnextC0, hnextZ]
    · have hmapNeT : mapBlk ≠ tBlk := by
        rw [hmBlk, hnextZ]
        show st.obj.mem.next + 1 ≠ st.obj.mem.next
        exact Nat.succ_ne_self _
      have hblkMapStore : stStore.obj.mem.blocks mapBlk = some blkMap := by
        show objStore.mem.blocks mapBlk = some blkMap
        rw [hotherStore mapBlk hmapNeT, hblkMap]
      have hcellsStore : ∀ oo : Offset, oo < 24 * ranges →
          stStore.obj.mem.cell? mapBlk oo = some (.byte 0) := by
        intro oo hoo
        show objStore.mem.cell? mapBlk oo = some (.byte 0)
        have hblkEq : objStore.mem.blocks mapBlk = stC.obj.mem.blocks mapBlk :=
          hotherStore mapBlk hmapNeT
        rw [show objStore.mem.cell? mapBlk oo = stC.obj.mem.cell? mapBlk oo from by
          simp [Mem.cell?, hblkEq]]
        exact hcellsMap oo hoo
      refine Or.inr ⟨mapBlk, blkMap, hv0, ?_, ?_, hblkMapStore, hsizeMap,
        hcanMap, hcellsStore⟩
      · rw [hmBlk, hnextZ]
      · rw [hnextStore', hnextC1, hnextZ]
  refine ⟨stStore, v, ?_, hrtFinal, hframesStore, hunitStore, hglobalsStore,
    hstringsStore, hframeShapeFinal, hblocksStoreOld, hvFinal⟩
  simpa [hk] using hevalComp

private theorem gmr_compile_mappings_body :
    compileBody [TStmt.expr gmrMappingsInitCompound] =
      .ok [Instr.eval gmrMappingsInitCompound] := by rfl

private def gmrMappingsBlockCode : List Instr :=
  .enterScope :: ([.eval gmrMappingsInitCompound] ++ [.exitScope])

private theorem gmr_mappings_block_0 :
    gmrMappingsBlockCode[0]? = some .enterScope := by rfl

private theorem gmr_mappings_block_1 :
    gmrMappingsBlockCode[1]? = some (.eval gmrMappingsInitCompound) := by rfl

private theorem gmr_mappings_block_2 :
    gmrMappingsBlockCode[2]? = some .exitScope := by rfl

private theorem gmr_mappings_block_3 :
    gmrMappingsBlockCode[3]? = none := by rfl

private theorem gmr_eval_mappings_assign
    (ctx : ExecCtx) (o : ExternOracle) (d ranges M : Nat)
    (st : WState) (fr : Frame) (rest : List Frame)
    (rangesArg : Int)
    (hframes : st.frames = fr :: rest)
    (hcur : st.currentUnit = some "idmapping")
    (hlocR : fr.local? "ranges" = some { off := 8, ty := .i32 })
    (hlocMappings : fr.local? "mappings" =
      some { off := 24, ty := .ptr (.record "map_range" 24 8) })
    (hloadR : loadScalar st.obj { block := fr.block, off := 8 } .i32 =
      .ok (.int rangesArg))
    (hrt : PinnedRuntimeInvariant ctx st)
    (hext : PinnedExternContract o)
    (hd : 2 ≤ d)
    (hframeShape : ∃ blk : Alloc, st.obj.mem.blocks fr.block = some blk ∧
      blk.size = 84 ∧ blk.writable = (fun _ => true))
    (hframeNeErrno : fr.block ≠ Sealean.Extern.errnoBlock)
    (hframeNeGlob : ∀ g ∈ st.globals, g.block ≠ fr.block)
    (hframeNeStr : ∀ p ∈ st.strings, p.2 ≠ fr.block)
    (hR0 : 0 ≤ rangesArg) (hRhi : rangesArg < (2 : Int) ^ 31)
    (hranges : ranges = rangesArg.toNat) (hM9 : 9 ≤ M)
    (hframesNeErrno : ∀ f ∈ st.frames, f.block ≠ Sealean.Extern.errnoBlock) :
    ∃ (stF : WState) (v : Val),
      Sealean.C.Source.Admission.evalExpr ctx
        (machineHooks (machineAt ctx o (d + 3))) (M + 5)
        gmrMappingsAssignExpr st =
        .ok (stF, .normal, some v) ∧
      PinnedRuntimeInvariant ctx stF ∧
      stF.frames = st.frames ∧ stF.unit = st.unit ∧
      stF.globals = st.globals ∧ stF.strings = st.strings ∧
      (∃ blkF : Alloc, stF.obj.mem.blocks fr.block = some blkF ∧
        blkF.size = 84 ∧ blkF.writable = (fun _ => true)) ∧
      loadScalar stF.obj { block := fr.block, off := 24 }
        (.ptr (.record "map_range" 24 8)) = .ok v ∧
      loadScalar stF.obj { block := fr.block, off := 8 } .i32 =
        loadScalar st.obj { block := fr.block, off := 8 } .i32 ∧
      loadScalar stF.obj { block := fr.block, off := 16 } (.ptr (.ptr .i8)) =
        loadScalar st.obj { block := fr.block, off := 16 } (.ptr (.ptr .i8)) ∧
      (∀ b : Block, b < st.obj.mem.next → b ≠ fr.block →
        b ≠ Sealean.Extern.errnoBlock →
        stF.obj.mem.blocks b = st.obj.mem.blocks b) ∧
      ((v = .ptr 0 0 ∧ stF.obj.mem.next = st.obj.mem.next + 1) ∨
        ∃ (mapBlk : Block) (blkMap : Alloc),
          v = .ptr mapBlk 0 ∧ mapBlk = st.obj.mem.next + 1 ∧
          stF.obj.mem.next = st.obj.mem.next + 2 ∧
          stF.obj.mem.blocks mapBlk = some blkMap ∧
          blkMap.size = 24 * ranges ∧
          blkMap.canWrite 0 (24 * ranges) = true ∧
          (∀ oo : Offset, oo < 24 * ranges →
            stF.obj.mem.cell? mapBlk oo = some (.byte 0))) := by
  let ptrTy : CTy := .ptr (.record "map_range" 24 8)
  let pushFun : Frame → Frame := fun f =>
    { f with scopes := (f.locals, f.cursor) :: f.scopes }
  let frS : Frame := pushFun fr
  let stP : WState := updateTop st pushFun
  have hfrBlkSome : st.obj.mem.blocks fr.block ≠ none := by
    rcases hframeShape with ⟨blkF, hblkF, _, _⟩
    rw [hblkF]
    simp
  have hfrLt : fr.block < st.obj.mem.next := gmr_block_lt_next hrt.1 hfrBlkSome
  have hunitFr : fr.unit = "idmapping" := by
    have h := hcur
    unfold WState.currentUnit at h
    rw [hframes] at h
    simpa using h
  have hframesP : stP.frames = frS :: rest := by
    simp [stP, updateTop, hframes, frS, pushFun]
  have hframeP : stP.frames.head? = some frS := by rw [hframesP]; rfl
  have hobjP : stP.obj = st.obj := by
    simp [stP, updateTop, hframes]
  have hglobalsP : stP.globals = st.globals := by
    simp [stP, updateTop, hframes]
  have hstringsP : stP.strings = st.strings := by
    simp [stP, updateTop, hframes]
  have hunitP : stP.unit = st.unit := by
    simp [stP, updateTop, hframes]
  have hcurP : stP.currentUnit = some "idmapping" := by
    unfold WState.currentUnit
    rw [hframesP]
    simp [frS, pushFun, hunitFr]
  have hrtP : PinnedRuntimeInvariant ctx stP := by
    simpa [stP, pushFun] using gmr_runtimeInvariant_pushScope hrt
  have hlocRP : frS.local? "ranges" = some { off := 8, ty := .i32 } :=
    hlocR
  have hloadRP : loadScalar stP.obj { block := frS.block, off := 8 } .i32 =
      .ok (.int rangesArg) := by
    rw [hobjP]
    exact hloadR
  have hframeShapeP : ∃ blk : Alloc, stP.obj.mem.blocks frS.block = some blk ∧
      blk.size = 84 ∧ blk.writable = (fun _ => true) := by
    simpa [hobjP, frS, pushFun] using hframeShape
  have hframesNeErrnoP : ∀ f ∈ stP.frames,
      f.block ≠ Sealean.Extern.errnoBlock := by
    intro f hf
    rw [hframesP] at hf
    rcases List.mem_cons.mp hf with rfl | hfrest
    · exact hframeNeErrno
    · exact hframesNeErrno f (by
        rw [hframes]
        exact List.mem_cons_of_mem fr hfrest)
  obtain ⟨stC, v, hcomp, hrtC, hframesC, hunitC, hglobalsC, hstringsC,
    hfrShapeC, hblocksC, hvC⟩ :=
    gmr_eval_compound_calloc ctx o d ranges M stP frS rangesArg hd hext hrtP
      hframeP hcurP hlocRP hloadRP hframeShapeP hframeNeErrno hR0 hRhi
      hranges hM9 hframesNeErrnoP
  let m1 : Machine := machineAt ctx o (d + 1)
  let m2 : Machine := machineAt ctx o (d + 2)
  have hstep0 : runInstrsWith ctx o m1 (M + 2) gmrMappingsBlockCode 0 none st =
      runInstrsWith ctx o m1 (M + 1) gmrMappingsBlockCode 1 none stP := by
    have h := gmr_run_enterScope ctx o m1 (M + 1) gmrMappingsBlockCode 0 none st
      gmr_mappings_block_0
    simpa [stP, pushFun] using h
  have hstep1 : runInstrsWith ctx o m1 (M + 1) gmrMappingsBlockCode 1 none stP =
      runInstrsWith ctx o m1 M gmrMappingsBlockCode 2 (some v) stC := by
    have h := gmr_run_eval ctx o m1 M gmrMappingsBlockCode 1 none stP stC
      gmrMappingsInitCompound v gmr_mappings_block_1 hcomp
    simpa using h
  let popFun : Frame → Frame := fun f =>
    match f.scopes with
    | [] => f
    | (ls, cur) :: rest =>
        { f with scopes := rest, locals := ls, cursor := cur }
  let stPop : WState := updateTop stC popFun
  have hframesC' : stC.frames = frS :: rest := hframesC.trans hframesP
  have hpopFr : popFun frS = fr := by
    simp [popFun, frS, pushFun]
  have hstPop : stPop = { stC with frames := fr :: rest } := by
    simp [stPop, updateTop, hframesC', hpopFr]
  have hstep2 : runInstrsWith ctx o m1 M gmrMappingsBlockCode 2 (some v) stC =
      runInstrsWith ctx o m1 (M - 1) gmrMappingsBlockCode 3 (some v) stPop := by
    have h := gmr_run_exitScope ctx o m1 (M - 1) gmrMappingsBlockCode 2 (some v)
      stC gmr_mappings_block_2
    rw [show M = (M - 1) + 1 by omega]
    simpa [stPop, popFun] using h
  have hstep3 : runInstrsWith ctx o m1 (M - 1) gmrMappingsBlockCode 3 (some v) stPop =
      .ok (stPop, .normal, some (some v)) := by
    have h := s0_run_none ctx o m1 (M - 2) gmrMappingsBlockCode 3 (some v)
      gmr_mappings_block_3
    rw [show M - 1 = (M - 2) + 1 by omega]
    rw [h]
    rfl
  have hrunBlock : runInstrsWith ctx o m1 (M + 2) gmrMappingsBlockCode 0 none st =
      .ok (stPop, .normal, some (some v)) := by
    rw [hstep0, hstep1, hstep2, hstep3]
  have hrunEq : m2.run (M + 2)
      (.enterScope :: ([Instr.eval gmrMappingsInitCompound] ++ [.exitScope]))
      0 none st = .ok (stPop, .normal, some (some v)) := by
    change runInstrsWith ctx o (machineAt ctx o (d + 1)) (M + 2)
      gmrMappingsBlockCode 0 none st = .ok (stPop, .normal, some (some v))
    exact hrunBlock
  have hblockWith : blockWith ctx o m2 (M + 3)
      [TStmt.expr gmrMappingsInitCompound] st =
      .ok (stPop, .normal, some (some v)) :=
    gmr_blockWith_some ctx o m2 (M + 2)
      [TStmt.expr gmrMappingsInitCompound] [Instr.eval gmrMappingsInitCompound]
      st stPop (some v) gmr_compile_mappings_body hrunEq
  have hblockOuter : (machineHooks (machineAt ctx o (d + 3))).block (M + 3)
      [TStmt.expr gmrMappingsInitCompound] st =
      .ok (stPop, .normal, some (some v)) := by
    change blockWith ctx o (machineAt ctx o (d + 2)) (M + 3)
      [TStmt.expr gmrMappingsInitCompound] st = .ok (stPop, .normal, some (some v))
    exact hblockWith
  have hvC1 := hvC
  have hvC2 := hvC
  have hvC3 := hvC
  have hcv : CTy.convert ptrTy v = .ok v := by
    rcases hvC1 with ⟨hv0, _⟩ | ⟨b, blk, hv, _, _, _, _, _, _⟩
    · rw [hv0]; rfl
    · rw [hv]; rfl
  have hconvV : convertM ptrTy v stPop = .ok (stPop, .normal, some v) := by
    unfold convertM
    rw [hcv]
    rfl
  have hrhs : Sealean.C.Source.Admission.evalExpr ctx
      (machineHooks (machineAt ctx o (d + 3))) (M + 4)
      gmrMappingsStmtExpr st = .ok (stPop, .normal, some v) := by
    unfold gmrMappingsStmtExpr
    exact gmr_eval_stmtExpr_some ctx (machineHooks (machineAt ctx o (d + 3)))
      (M + 3) [TStmt.expr gmrMappingsInitCompound] gmrMappingsInitCompound
      ptrTy st stPop stPop v v hblockOuter hconvV
  have hlv : evalLValue ctx (machineHooks (machineAt ctx o (d + 3))) (M + 4)
      (.ident "mappings" .local ptrTy) st =
      .ok (st, .normal, some { ref := { block := fr.block, off := 24 }, ty := ptrTy, bit := none }) := by
    have hframeSt : st.frames.head? = some fr := by rw [hframes]; rfl
    exact gmr_evalLValue_local ctx (machineHooks (machineAt ctx o (d + 3)))
      (M + 3) "mappings" ptrTy st fr { off := 24, ty := ptrTy }
      hframeSt hlocMappings
  rcases hfrShapeC with ⟨blkC, hblkC, hsizeC, hwrC⟩
  have hblkPop : stPop.obj.mem.blocks fr.block = some blkC := by
    rw [hstPop]
    exact hblkC
  obtain ⟨objOut, hstore, hnextOut, hotherOut, blkOut, hblkOut, hsizeOut,
    hwrOut⟩ :=
    gmr_storeSlot_shape stPop fr.block 24 (.ptr (.record "map_range" 24 8)) .ptr
      v blkC hsizeC hwrC rfl hblkPop (by decide) (by decide)
  have hwrite : writeLValue
      { ref := { block := fr.block, off := 24 }, ty := ptrTy, bit := none }
      v stPop = .ok (stPop.setObj objOut, .normal, some ()) :=
    gmr_writeLValue_scalar stPop { block := fr.block, off := 24 } ptrTy
      (.ptr (.record "map_range" 24 8)) v objOut rfl rfl hstore
  let stF : WState := stPop.setObj objOut
  have hassign : Sealean.C.Source.Admission.evalExpr ctx
      (machineHooks (machineAt ctx o (d + 3))) (M + 5)
      gmrMappingsAssignExpr st = .ok (stF, .normal, some v) := by
    unfold gmrMappingsAssignExpr
    exact s0_eval_assign_apply ctx (machineHooks (machineAt ctx o (d + 3)))
      (M + 4) (.ident "mappings" .local ptrTy) gmrMappingsStmtExpr ptrTy
      st st stPop stF
      { ref := { block := fr.block, off := 24 }, ty := ptrTy, bit := none } v v v hlv hrhs hcv hwrite hcv
  have hrtPop : PinnedRuntimeInvariant ctx stPop := by
    rw [hstPop]
    refine gmr_restoreTop_runtimeInvariant hrtC hframesC' ?_
    obtain ⟨hmemC, hwmemC, hwfC, hptrC, hstrC, hframeInvC, hstrltC, hglobltC⟩ :=
      hrtC
    obtain ⟨blkCr, hblkCr, hcanCr, hcurCr, hretCr, hlocCr, hscCr⟩ :=
      hframeInvC frS (by rw [hframesC']; exact List.mem_cons_self)
    refine ⟨blkCr, hblkCr, hcanCr, hcurCr, hretCr, ?_, ?_⟩
    · intro p hp
      exact hlocCr p (by simpa [frS, pushFun] using hp)
    · intro sc hs p hp
      exact hscCr sc (by
        change sc ∈ (fr.locals, fr.cursor) :: fr.scopes
        exact List.mem_cons_of_mem _ (by simpa [frS, pushFun] using hs)) p hp
  have hglobalsPop : stPop.globals = st.globals := by
    rw [hstPop]
    exact hglobalsC.trans hglobalsP
  have hstringsPop : stPop.strings = st.strings := by
    rw [hstPop]
    exact hstringsC.trans hstringsP
  have hunitPop : stPop.unit = st.unit := by
    rw [hstPop]
    exact hunitC.trans hunitP
  have hframesPop : stPop.frames = st.frames := by
    rw [hstPop, hframes]
  have hframeNeGlobPop : ∀ g ∈ stPop.globals, g.block ≠ fr.block := by
    intro g hg
    rw [hglobalsPop] at hg
    exact hframeNeGlob g hg
  have hframeNeStrPop : ∀ p ∈ stPop.strings, p.2 ≠ fr.block := by
    intro p hp
    rw [hstringsPop] at hp
    exact hframeNeStr p hp
  have hrtF : PinnedRuntimeInvariant ctx stF :=
    gmr_runtimeInvariant_store_away hrtPop hstore hframeNeErrno
      hframeNeGlobPop hframeNeStrPop
  have hcanonv : Canonical (.ptr (.record "map_range" 24 8)) v := by
    rcases hvC2 with ⟨hv0, _⟩ | ⟨b, blk, hv, _, _, _, _, _, _⟩
    · rw [hv0]
      exact totality_canonical_ptr (.record "map_range" 24 8) 0 0
    · rw [hv]
      exact totality_canonical_ptr (.record "map_range" 24 8) b 0
  have hloadF24 : loadScalar stF.obj { block := fr.block, off := 24 }
      (.ptr (.record "map_range" 24 8)) = .ok v :=
    storeScalar_load_canonical hstore hcanonv
  have hblkPopEq : stPop.obj.mem.blocks fr.block = st.obj.mem.blocks fr.block := by
    have h1 : stPop.obj.mem.blocks fr.block = stC.obj.mem.blocks fr.block := by
      rw [hstPop]
    have h2 : stC.obj.mem.blocks fr.block = stP.obj.mem.blocks fr.block :=
      hblocksC fr.block (by rw [hobjP]; exact hfrLt) hframeNeErrno
    exact h1.trans (h2.trans (by rw [hobjP]))
  have hloadPop8 : loadScalar stPop.obj { block := fr.block, off := 8 } .i32 =
      loadScalar st.obj { block := fr.block, off := 8 } .i32 :=
    totality_loadScalar_congr_blocks (obj := stPop.obj) (obj' := st.obj)
      (r := { block := fr.block, off := 8 }) (t := .i32) hblkPopEq
  have hloadPop16 : loadScalar stPop.obj { block := fr.block, off := 16 }
      (.ptr (.ptr .i8)) =
      loadScalar st.obj { block := fr.block, off := 16 } (.ptr (.ptr .i8)) :=
    totality_loadScalar_congr_blocks (obj := stPop.obj) (obj' := st.obj)
      (r := { block := fr.block, off := 16 }) (t := .ptr (.ptr .i8)) hblkPopEq
  have hload8F : loadScalar stF.obj { block := fr.block, off := 8 } .i32 =
      loadScalar st.obj { block := fr.block, off := 8 } .i32 := by
    have h := loadScalar_store_disjoint (h := hstore)
      (r' := { block := fr.block, off := 8 }) (t' := .i32)
      (c' := .i32) (c := .ptr) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    exact h.trans hloadPop8
  have hload16F : loadScalar stF.obj { block := fr.block, off := 16 }
      (.ptr (.ptr .i8)) =
      loadScalar st.obj { block := fr.block, off := 16 } (.ptr (.ptr .i8)) := by
    have h := loadScalar_store_disjoint (h := hstore)
      (r' := { block := fr.block, off := 16 }) (t' := .ptr (.ptr .i8))
      (c' := .ptr) (c := .ptr) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    exact h.trans hloadPop16
  have hblocksF : ∀ b : Block, b < st.obj.mem.next → b ≠ fr.block →
      b ≠ Sealean.Extern.errnoBlock →
      stF.obj.mem.blocks b = st.obj.mem.blocks b := by
    intro b hb hbf hbe
    have h1 : objOut.mem.blocks b = stPop.obj.mem.blocks b := hotherOut b hbf
    have h2 : stPop.obj.mem.blocks b = stC.obj.mem.blocks b := by
      rw [hstPop]
    have h3 : stC.obj.mem.blocks b = stP.obj.mem.blocks b :=
      hblocksC b (by rw [hobjP]; exact hb) hbe
    have h4 : stP.obj.mem.blocks b = st.obj.mem.blocks b := by rw [hobjP]
    exact h1.trans (h2.trans (h3.trans h4))
  have hvF : ((v = .ptr 0 0 ∧ stF.obj.mem.next = st.obj.mem.next + 1) ∨
      ∃ (mapBlk : Block) (blkMap : Alloc),
        v = .ptr mapBlk 0 ∧ mapBlk = st.obj.mem.next + 1 ∧
        stF.obj.mem.next = st.obj.mem.next + 2 ∧
        stF.obj.mem.blocks mapBlk = some blkMap ∧
        blkMap.size = 24 * ranges ∧
        blkMap.canWrite 0 (24 * ranges) = true ∧
        (∀ oo : Offset, oo < 24 * ranges →
          stF.obj.mem.cell? mapBlk oo = some (.byte 0))) := by
    rcases hvC3 with ⟨hv0, hnextC⟩ |
      ⟨mapBlk, blkMap, hv0, hmapNext, hnextC, hblkMap, hsizeMap, hcanMap,
        hcellsMap⟩
    · refine Or.inl ⟨hv0, ?_⟩
      calc stF.obj.mem.next = stPop.obj.mem.next := hnextOut
        _ = stC.obj.mem.next := by rw [hstPop]
        _ = stP.obj.mem.next + 1 := hnextC
        _ = st.obj.mem.next + 1 := by rw [hobjP]
    · have hmapNext' : mapBlk = st.obj.mem.next + 1 := by
        rw [hmapNext, hobjP]
      have hmapNeFr : mapBlk ≠ fr.block := by
        have hlt : fr.block < mapBlk := by
          rw [hmapNext']
          exact Nat.lt_succ_of_lt hfrLt
        exact (Nat.ne_of_lt hlt).symm
      have hnextC' : stC.obj.mem.next = st.obj.mem.next + 2 := by
        rw [hnextC, hobjP]
      have hblkMapF : stF.obj.mem.blocks mapBlk = some blkMap := by
        have h := hotherOut mapBlk hmapNeFr
        show objOut.mem.blocks mapBlk = some blkMap
        rw [h]
        rw [hstPop]
        exact hblkMap
      refine Or.inr ⟨mapBlk, blkMap, hv0, hmapNext', ?_, hblkMapF, hsizeMap,
        hcanMap, ?_⟩
      · calc stF.obj.mem.next = stPop.obj.mem.next := hnextOut
          _ = stC.obj.mem.next := by rw [hstPop]
          _ = st.obj.mem.next + 2 := hnextC'
      · intro oo hoo
        have hblockEq : objOut.mem.blocks mapBlk = stC.obj.mem.blocks mapBlk := by
          have h := hotherOut mapBlk hmapNeFr
          rw [h]
          rw [hstPop]
        show objOut.mem.cell? mapBlk oo = some (.byte 0)
        have hc : objOut.mem.cell? mapBlk oo = stC.obj.mem.cell? mapBlk oo := by
          simp [Mem.cell?, hblockEq]
        rw [hc]
        exact hcellsMap oo hoo
  refine ⟨stF, v, hassign, hrtF, ?_, ?_, ?_, ?_, ?_, hloadF24, hload8F,
    hload16F, hblocksF, hvF⟩
  · simpa [stF, WState.setObj] using hframesPop
  · simpa [stF, WState.setObj] using hunitPop
  · simpa [stF, WState.setObj] using hglobalsPop
  · simpa [stF, WState.setObj] using hstringsPop
  · exact ⟨blkOut, hblkOut, hsizeOut, hwrOut⟩

private theorem gmr_eval_m_assign
    (ctx : ExecCtx) (o : ExternOracle) (d M : Nat)
    (st : WState) (fr : Frame) (rest : List Frame) (mapBlk : Block)
    (hframes : st.frames = fr :: rest)
    (hlocM : fr.local? "m" = some { off := 32, ty := .ptr (.record "map_range" 24 8) })
    (hlocMappings : fr.local? "mappings" =
      some { off := 24, ty := .ptr (.record "map_range" 24 8) })
    (hloadMappings : loadScalar st.obj { block := fr.block, off := 24 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk 0))
    (hrt : PinnedRuntimeInvariant ctx st)
    (hframeShape : ∃ blk : Alloc, st.obj.mem.blocks fr.block = some blk ∧
      blk.size = 84 ∧ blk.writable = (fun _ => true))
    (hframeNeErrno : fr.block ≠ Sealean.Extern.errnoBlock)
    (hframeNeGlob : ∀ g ∈ st.globals, g.block ≠ fr.block)
    (hframeNeStr : ∀ p ∈ st.strings, p.2 ≠ fr.block) :
    ∃ stF : WState,
      Sealean.C.Source.Admission.evalExpr ctx
        (machineHooks (machineAt ctx o (d + 3))) (M + 2) gmrMAssignExpr st =
        .ok (stF, .normal, some (.ptr mapBlk 0)) ∧
      PinnedRuntimeInvariant ctx stF ∧
      stF.frames = st.frames ∧ stF.unit = st.unit ∧
      stF.globals = st.globals ∧ stF.strings = st.strings ∧
      (∃ blkF : Alloc, stF.obj.mem.blocks fr.block = some blkF ∧
        blkF.size = 84 ∧ blkF.writable = (fun _ => true)) ∧
      loadScalar stF.obj { block := fr.block, off := 32 }
        (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk 0) ∧
      loadScalar stF.obj { block := fr.block, off := 24 }
        (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk 0) ∧
      loadScalar stF.obj { block := fr.block, off := 8 } .i32 =
        loadScalar st.obj { block := fr.block, off := 8 } .i32 ∧
      loadScalar stF.obj { block := fr.block, off := 16 } (.ptr (.ptr .i8)) =
        loadScalar st.obj { block := fr.block, off := 16 } (.ptr (.ptr .i8)) ∧
      (∀ b : Block, b < st.obj.mem.next → b ≠ fr.block →
        b ≠ Sealean.Extern.errnoBlock →
        stF.obj.mem.blocks b = st.obj.mem.blocks b) ∧
      stF.obj.mem.next = st.obj.mem.next := by
  let ptrTy : CTy := .ptr (.record "map_range" 24 8)
  let hk : Hooks := machineHooks (machineAt ctx o (d + 3))
  have hframeSt : st.frames.head? = some fr := by rw [hframes]; rfl
  have hlv : evalLValue ctx hk (M + 1) (.ident "m" .local ptrTy) st =
      .ok (st, .normal, some { ref := { block := fr.block, off := 32 }, ty := ptrTy, bit := none }) :=
    gmr_evalLValue_local ctx hk M "m" ptrTy st fr { off := 32, ty := ptrTy }
      hframeSt hlocM
  have hscalar : ptrTy.isScalar = true := by decide
  have hcty : ctyToOTy? ptrTy = some (.ptr (.record "map_range" 24 8)) := by rfl
  have hrhs : Sealean.C.Source.Admission.evalExpr ctx hk (M + 1)
      (.ident "mappings" .local ptrTy) st = .ok (st, .normal, some (.ptr mapBlk 0)) :=
    gmr_eval_local_scalar ctx hk M "mappings" ptrTy st fr { off := 24, ty := ptrTy }
      (.ptr mapBlk 0) (.ptr (.record "map_range" 24 8)) hframeSt hlocMappings
      hscalar hcty hloadMappings
  have hconv : CTy.convert ptrTy (.ptr mapBlk 0) = .ok (.ptr mapBlk 0) := rfl
  rcases hframeShape with ⟨blkF, hblkF, hsizeF, hwrF⟩
  obtain ⟨objM, hstoreM, hnextM, hotherM, blkM, hblkM, hsizeM, hwrM⟩ :=
    gmr_storeSlot_shape st fr.block 32 (.ptr (.record "map_range" 24 8)) .ptr
      (.ptr mapBlk 0) blkF hsizeF hwrF rfl hblkF (by decide) (by decide)
  have hwrite : writeLValue
      { ref := { block := fr.block, off := 32 }, ty := ptrTy, bit := none }
      (.ptr mapBlk 0) st = .ok (st.setObj objM, .normal, some ()) :=
    gmr_writeLValue_scalar st { block := fr.block, off := 32 } ptrTy
      (.ptr (.record "map_range" 24 8)) (.ptr mapBlk 0) objM rfl rfl hstoreM
  let stF : WState := st.setObj objM
  have heval : Sealean.C.Source.Admission.evalExpr ctx hk (M + 2)
      gmrMAssignExpr st = .ok (stF, .normal, some (.ptr mapBlk 0)) := by
    unfold gmrMAssignExpr
    exact s0_eval_assign_apply ctx hk (M + 1) (.ident "m" .local ptrTy)
      (.ident "mappings" .local ptrTy) ptrTy st st st stF
      { ref := { block := fr.block, off := 32 }, ty := ptrTy, bit := none }
      (.ptr mapBlk 0) (.ptr mapBlk 0) (.ptr mapBlk 0) hlv hrhs hconv hwrite hconv
  have hrtF : PinnedRuntimeInvariant ctx stF :=
    gmr_runtimeInvariant_store_away hrt hstoreM hframeNeErrno hframeNeGlob
      hframeNeStr
  have hloadMF : loadScalar stF.obj { block := fr.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk 0) :=
    storeScalar_load_canonical hstoreM
      (totality_canonical_ptr (.record "map_range" 24 8) mapBlk 0)
  have hloadMapF : loadScalar stF.obj { block := fr.block, off := 24 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk 0) := by
    have h := loadScalar_store_disjoint (h := hstoreM)
      (r' := { block := fr.block, off := 24 })
      (t' := .ptr (.record "map_range" 24 8))
      (c' := .ptr) (c := .ptr) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    exact h.trans hloadMappings
  have hload8F : loadScalar stF.obj { block := fr.block, off := 8 } .i32 =
      loadScalar st.obj { block := fr.block, off := 8 } .i32 := by
    have h := loadScalar_store_disjoint (h := hstoreM)
      (r' := { block := fr.block, off := 8 }) (t' := .i32)
      (c' := .i32) (c := .ptr) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    exact h
  have hload16F : loadScalar stF.obj { block := fr.block, off := 16 }
      (.ptr (.ptr .i8)) =
      loadScalar st.obj { block := fr.block, off := 16 } (.ptr (.ptr .i8)) := by
    have h := loadScalar_store_disjoint (h := hstoreM)
      (r' := { block := fr.block, off := 16 }) (t' := .ptr (.ptr .i8))
      (c' := .ptr) (c := .ptr) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    exact h
  have hblocksF : ∀ b : Block, b < st.obj.mem.next → b ≠ fr.block →
      b ≠ Sealean.Extern.errnoBlock →
      stF.obj.mem.blocks b = st.obj.mem.blocks b := by
    intro b _ hbf _
    exact hotherM b hbf
  refine ⟨stF, heval, hrtF, ?_, ?_, ?_, ?_,
    ⟨blkM, hblkM, hsizeM, hwrM⟩, hloadMF, hloadMapF, hload8F, hload16F,
    hblocksF, hnextM⟩
  · simp [stF, WState.setObj]
  · simp [stF, WState.setObj]
  · simp [stF, WState.setObj]
  · simp [stF, WState.setObj]

private theorem gmr_run_cond16_null
    (ctx : ExecCtx) (o : ExternOracle) (d ranges M : Nat)
    (st : WState) (fr : Frame) (rest : List Frame)
    (v : Val)
    (hframes : st.frames = fr :: rest)
    (hcur : st.currentUnit = some "idmapping")
    (hloc : fr.local? "mappings" =
      some { off := 24, ty := .ptr (.record "map_range" 24 8) })
    (hload : loadScalar st.obj { block := fr.block, off := 24 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr 0 0))
    (hv : v = .ptr 0 0)
    (hrt : PinnedRuntimeInvariant ctx st)
    (hd : 2 ≤ d) (hsel : SelectedBodiesPinned ctx)
    (hext : PinnedExternContract o)
    (hprof : PinnedProfileContract ctx o ranges)
    (hframeShape : ∃ blk : Alloc, st.obj.mem.blocks fr.block = some blk ∧
      blk.size = 84 ∧ blk.writable = (fun _ => true))
    (hframeNeErrno : fr.block ≠ Sealean.Extern.errnoBlock)
    (hfuel : pinnedProfileFuel ranges ≤ M - 4)
    (hM12 : 12 ≤ M) :
    ∃ (stF : WState) (frF : Frame) (blkF : Alloc),
      runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 5) gmrCode 16
        (some v) st = .ok (stF, .ret (some (.ptr 0 0)), none) ∧
      stF.frames = frF :: rest ∧ frF.block = fr.block ∧
      stF.obj.mem.blocks fr.block = some blkF ∧
      blkF.size = 84 ∧ blkF.writable = (fun _ => true) := by
  let m : Machine := machineAt ctx o (d + 3)
  let hk : Hooks := machineHooks m
  let pushFun : Frame → Frame := fun f =>
    { f with scopes := (f.locals, f.cursor) :: f.scopes }
  let frS : Frame := pushFun fr
  let stP : WState := updateTop st pushFun
  have hunitFr : fr.unit = "idmapping" := by
    have h := hcur
    unfold WState.currentUnit at h
    rw [hframes] at h
    simpa using h
  have hframesP : stP.frames = frS :: rest := by
    simp [stP, updateTop, hframes, frS, pushFun]
  have hobjP : stP.obj = st.obj := by
    simp [stP, updateTop, hframes]
  have hcurP : stP.currentUnit = some "idmapping" := by
    unfold WState.currentUnit
    rw [hframesP]
    simp [frS, pushFun, hunitFr]
  have hrtP : PinnedRuntimeInvariant ctx stP := by
    simpa [stP, pushFun] using gmr_runtimeInvariant_pushScope hrt
  have hcond0 := gmr_eval_not_mappings ctx hk (M + 2) st fr 0 0
    (by rw [hframes]; rfl) hloc hload
  have hcond : Sealean.C.Source.Admission.evalExpr ctx hk (M + 4)
      gmrCond16Expr st = .ok (st, .normal, some (.int 1)) := by
    simpa using hcond0
  have hb : truthyM (.int 1) st = .ok (st, .normal, some true) := by
    have h := gmr_truthy_int_apply (1 : Int) st
    simpa using h
  have hstep16 : runInstrsWith ctx o m (M + 5) gmrCode 16 (some v) st =
      runInstrsWith ctx o m (M + 4) gmrCode 17 (some v) st := by
    have h := gmr_run_jumpIfFalse ctx o m (M + 4) gmrCode 16 (some v) st st
      gmrCond16Expr 21 _ true
      (by rw [gmr_at_16, gmr_jf16_cond, gmr_jf16_next]) hcond hb
    simpa using h
  have hstep17 : runInstrsWith ctx o m (M + 4) gmrCode 17 (some v) st =
      runInstrsWith ctx o m (M + 3) gmrCode 18 (some v) stP := by
    have h := gmr_run_enterScope ctx o m (M + 3) gmrCode 17 (some v) st gmr_at_17
    simpa [stP, pushFun] using h
  let N : Nat := M - 12
  have hEqP : N + 14 = M + 2 := by dsimp [N]; omega
  have hfuelC : pinnedProfileFuel ranges ≤ N + 8 := by
    dsimp [N]; omega
  obtain ⟨bs6, hbs6⟩ : ∃ bs, ctx.stringBytes? (some "idmapping") 6 = some bs :=
    ⟨_, by rw [gmr_ctx_stringBytes hsel 6]; exact gmr_stringBytes_6⟩
  obtain ⟨stF1, z, hevalF0, hrtF1, hframesF1, hunitF1, hglobalsF1, hstringsF1,
    hblocksF1⟩ :=
    gmr_eval_fprintf_lit_core ctx o d ranges N stP 6 31 bs6 [] []
      hsel hext hprof hd hcurP hrtP hfuelC hbs6
      (gmr_fprintf_extra_nil ctx o d N stP)
  have hevalF : Sealean.C.Source.Admission.evalExpr ctx hk (M + 2)
      (gmrFprintfLitExpr 6 31 []) stP =
      .ok (stF1, .normal, some (.int (Val.normalize 32 z))) := by
    simpa [hk, hEqP] using hevalF0
  have hstep18 : runInstrsWith ctx o m (M + 3) gmrCode 18 (some v) stP =
      runInstrsWith ctx o m (M + 2) gmrCode 19
        (some (.int (Val.normalize 32 z))) stF1 := by
    have h := gmr_run_eval ctx o m (M + 2) gmrCode 18 (some v) stP stF1
      (gmrFprintfLitExpr 6 31 []) (.int (Val.normalize 32 z))
      (by rw [gmr_at_18, gmr_eval18_exact]) hevalF
    simpa using h
  have hstep19 : runInstrsWith ctx o m (M + 2) gmrCode 19
      (some (.int (Val.normalize 32 z))) stF1 =
      .ok (stF1, .ret (some (.ptr 0 0)), none) := by
    have h := gmr_run_ret_null_three ctx o m (M - 1) gmrCode 19
      (some (.int (Val.normalize 32 z))) stF1 gmr_at_19
    rw [show (M - 1) + 3 = M + 2 by omega] at h
    exact h
  obtain ⟨blk0, hblk0, hsize0, hwr0⟩ := hframeShape
  have hfrLt : fr.block < st.obj.mem.next :=
    gmr_block_lt_next hrt.1 (by rw [hblk0]; simp)
  have hblkF1 : stF1.obj.mem.blocks fr.block = some blk0 := by
    have h := hblocksF1 fr.block (by rw [hobjP]; exact hfrLt) hframeNeErrno
    exact h.trans (by rw [hobjP]; exact hblk0)
  have hframesF1' : stF1.frames = frS :: rest := hframesF1.trans hframesP
  refine ⟨stF1, frS, blk0, ?_, hframesF1', rfl, hblkF1, hsize0, hwr0⟩
  rw [hstep16, hstep17, hstep18, hstep19]

private theorem gmr_decl_i_zero
    (ctx : ExecCtx) (o : ExternOracle) (d ranges M : Nat)
    (st : WState) (fr : Frame) (rest : List Frame)
    (last : Option Val) (argvBlk mapBlk : Block)
    (hframes : st.frames = fr :: rest)
    (hunit : fr.unit = "idmapping")
    (hcursor : fr.cursor = 40)
    (hlocR : fr.local? "ranges" = some { off := 8, ty := .i32 })
    (hlocArgv : fr.local? "argv" = some { off := 16, ty := .ptr (.ptr .i8) })
    (hlocMappings : fr.local? "mappings" =
      some { off := 24, ty := .ptr (.record "map_range" 24 8) })
    (hlocM : fr.local? "m" =
      some { off := 32, ty := .ptr (.record "map_range" 24 8) })
    (hloadR : loadScalar st.obj { block := fr.block, off := 8 } .i32 =
      .ok (.int (ranges : Int)))
    (hloadArgv : loadScalar st.obj { block := fr.block, off := 16 }
      (.ptr (.ptr .i8)) = .ok (.ptr argvBlk 0))
    (hloadMappings : loadScalar st.obj { block := fr.block, off := 24 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk 0))
    (hloadM : loadScalar st.obj { block := fr.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk 0))
    (hrt : PinnedRuntimeInvariant ctx st)
    (hframeShape : ∃ blk : Alloc, st.obj.mem.blocks fr.block = some blk ∧
      blk.size = 84 ∧ blk.writable = (fun _ => true))
    (hframeNeErrno : fr.block ≠ Sealean.Extern.errnoBlock)
    (hframeNeGlob : ∀ g ∈ st.globals, g.block ≠ fr.block)
    (hframeNeStr : ∀ p ∈ st.strings, p.2 ≠ fr.block)
    (hM2 : 2 ≤ M) :
    ∃ (stF : WState) (frF : Frame) (blkF : Alloc),
      runInstrsWith ctx o (machineAt ctx o (d + 3)) (M + 1) gmrCode 24 last st =
        runInstrsWith ctx o (machineAt ctx o (d + 3)) M gmrCode 25 last stF ∧
      PinnedRuntimeInvariant ctx stF ∧
      stF.frames = frF :: rest ∧ frF.block = fr.block ∧
      frF.unit = fr.unit ∧ frF.cursor = 44 ∧ frF.scopes = fr.scopes ∧
      frF.local? "i" = some { off := 40, ty := .i32 } ∧
      frF.local? "m" = some { off := 32, ty := .ptr (.record "map_range" 24 8) } ∧
      frF.local? "mappings" =
        some { off := 24, ty := .ptr (.record "map_range" 24 8) } ∧
      frF.local? "argv" = some { off := 16, ty := .ptr (.ptr .i8) } ∧
      frF.local? "ranges" = some { off := 8, ty := .i32 } ∧
      stF.obj.mem.blocks fr.block = some blkF ∧ blkF.size = 84 ∧
        blkF.writable = (fun _ => true) ∧
      stF.obj.mem.next = st.obj.mem.next ∧
      loadScalar stF.obj { block := fr.block, off := 40 } .i32 = .ok (.int 0) ∧
      loadScalar stF.obj { block := fr.block, off := 8 } .i32 =
        .ok (.int (ranges : Int)) ∧
      loadScalar stF.obj { block := fr.block, off := 16 } (.ptr (.ptr .i8)) =
        .ok (.ptr argvBlk 0) ∧
      loadScalar stF.obj { block := fr.block, off := 24 }
        (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk 0) ∧
      loadScalar stF.obj { block := fr.block, off := 32 }
        (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk 0) ∧
      (∀ b : Block, b ≠ fr.block →
        stF.obj.mem.blocks b = st.obj.mem.blocks b) ∧
      stF.globals = st.globals ∧ stF.strings = st.strings ∧
      stF.unit = st.unit := by
  let m : Machine := machineAt ctx o (d + 3)
  let hk : Hooks := machineHooks m
  rcases hframeShape with ⟨blk0, hblk0, hsize0, hwr0⟩
  have hcur : st.currentUnit = some "idmapping" := by
    unfold WState.currentUnit
    rw [hframes]
    simp [hunit]
  have hcurAlign : alignTo fr.cursor (CTy.alignOf .i32) = 40 := by
    rw [hcursor]
    decide
  have hext : ctx.initExtent st.currentUnit .i32
      (some (.expr (.intConst 0 .i32))) = 4 := by
    simp [ExecCtx.initExtent, CTy.sizeOf]
  let lvI : LocalVal := { off := 40, ty := .i32 }
  let frC : Frame := { fr with cursor := 44 }
  let frF : Frame := { frC with locals := ("i", lvI) :: frC.locals }
  let stSet : WState := st.setTop frF
  have hset : st.setTop { fr with
        cursor := alignTo fr.cursor (CTy.alignOf .i32) +
          ctx.initExtent st.currentUnit .i32 (some (.expr (.intConst 0 .i32))),
        locals := ("i", { off := alignTo fr.cursor (CTy.alignOf .i32), ty := .i32 }) ::
          fr.locals } = stSet := by
    rw [hcurAlign, hext]
  have hsetObj : stSet.obj = st.obj := by
    simp [stSet, WState.setTop, hframes]
  have hblkSet : stSet.obj.mem.blocks fr.block = some blk0 := by
    rw [hsetObj]
    exact hblk0
  obtain ⟨objI, hstoreI, hnextI, hotherI, blkI, hblkI, hsizeI, hwrI⟩ :=
    gmr_storeSlot_shape stSet fr.block 40 .i32 .i32 (.int 0) blk0 hsize0 hwr0
      rfl hblkSet (by decide) (by decide)
  have hev0 : Sealean.C.Source.Admission.evalExpr ctx hk (M - 1)
      (.intConst 0 .i32) stSet = .ok (stSet, .normal, some (.int 0)) := by
    have h := gmr_eval_intConst_zero_i32 ctx hk (M - 2) stSet
    have hEq : M - 1 = (M - 2) + 1 := by omega
    rw [hEq]
    exact h
  have hconv0 : CTy.convert .i32 (.int 0) = .ok (.int 0) := by
    unfold CTy.convert CTy.intWidth?
    show Except.ok (Val.int (Val.normalize 32 0)) = Except.ok (Val.int 0)
    decide
  have hinit40 : Sealean.C.Source.Admission.initInto ctx hk M
      { block := fr.block, off := 40 } .i32 (.expr (.intConst 0 .i32)) stSet =
      .ok (stSet.setObj objI, .normal, some ()) := by
    have h := gmr_initInto_expr_do ctx hk (M - 1)
      { block := fr.block, off := 40 } .i32 (.intConst 0 .i32)
      stSet stSet (.int 0) (.int 0) objI .i32
      (by rw [initInto_expr_rfl]; try rfl)
      hev0 hconv0 rfl rfl hstoreI
    rw [show M = (M - 1) + 1 by omega]
    exact h
  have hinit : Sealean.C.Source.Admission.initInto ctx hk M
      { block := fr.block, off := alignTo fr.cursor (CTy.alignOf .i32) } .i32
      (.expr (.intConst 0 .i32)) stSet =
      .ok (stSet.setObj objI, .normal, some ()) := by
    rw [hcurAlign]
    exact hinit40
  have hbound : alignTo fr.cursor (CTy.alignOf .i32) +
      ctx.initExtent st.currentUnit .i32 (some (.expr (.intConst 0 .i32))) ≤
      blk0.size := by
    rw [hcurAlign, hext, hsize0]
    decide
  have hframeHead : st.frames.head? = some fr := by rw [hframes]; rfl
  have hblkStruct : st.obj.mem.block? fr.block = some blk0 := by
    simpa [Mem.block?] using hblk0
  let stI : WState := stSet.setObj objI
  have hdecl : runInstrsWith ctx o m (M + 1) gmrCode 24 last st =
      runInstrsWith ctx o m M gmrCode 25 last stI :=
    gmr_run_decl_expr ctx o m M gmrCode 24 last st "i" .i32
      (.expr (.intConst 0 .i32)) fr blk0 stSet stI gmr_at_24 hframeHead
      hblkStruct hbound hset hinit
  have hlocI : frF.local? "i" = some { off := 40, ty := .i32 } := by
    have h := gmr_local?_cons_eq frC "i" lvI
    exact h
  have hlocM' : frF.local? "m" =
      some { off := 32, ty := .ptr (.record "map_range" 24 8) } := by
    have h := gmr_local?_cons_ne frC "i" lvI "m" (by decide)
    exact h.trans hlocM
  have hlocMaps' : frF.local? "mappings" =
      some { off := 24, ty := .ptr (.record "map_range" 24 8) } := by
    have h := gmr_local?_cons_ne frC "i" lvI "mappings" (by decide)
    exact h.trans hlocMappings
  have hlocArgv' : frF.local? "argv" =
      some { off := 16, ty := .ptr (.ptr .i8) } := by
    have h := gmr_local?_cons_ne frC "i" lvI "argv" (by decide)
    exact h.trans hlocArgv
  have hlocR' : frF.local? "ranges" = some { off := 8, ty := .i32 } := by
    have h := gmr_local?_cons_ne frC "i" lvI "ranges" (by decide)
    exact h.trans hlocR
  have hframesI : stI.frames = frF :: rest := by
    simp [stI, stSet, WState.setObj, WState.setTop, hframes, frF]
  have hnextI' : stI.obj.mem.next = st.obj.mem.next := by
    calc stI.obj.mem.next = stSet.obj.mem.next := hnextI
      _ = st.obj.mem.next := by rw [hsetObj]
  have hloadI0 : loadScalar stI.obj { block := fr.block, off := 40 } .i32 =
      .ok (.int 0) :=
    storeScalar_load_canonical hstoreI totality_canonical_i32_zero
  have hloadR' : loadScalar stI.obj { block := fr.block, off := 8 } .i32 =
      .ok (.int (ranges : Int)) := by
    have h := loadScalar_store_disjoint (h := hstoreI)
      (r' := { block := fr.block, off := 8 }) (t' := .i32)
      (c' := .i32) (c := .i32) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    rw [hsetObj] at h
    exact h.trans hloadR
  have hloadArgv' : loadScalar stI.obj { block := fr.block, off := 16 }
      (.ptr (.ptr .i8)) = .ok (.ptr argvBlk 0) := by
    have h := loadScalar_store_disjoint (h := hstoreI)
      (r' := { block := fr.block, off := 16 }) (t' := .ptr (.ptr .i8))
      (c' := .ptr) (c := .i32) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    rw [hsetObj] at h
    exact h.trans hloadArgv
  have hloadMaps' : loadScalar stI.obj { block := fr.block, off := 24 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk 0) := by
    have h := loadScalar_store_disjoint (h := hstoreI)
      (r' := { block := fr.block, off := 24 })
      (t' := .ptr (.record "map_range" 24 8))
      (c' := .ptr) (c := .i32) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    rw [hsetObj] at h
    exact h.trans hloadMappings
  have hloadM' : loadScalar stI.obj { block := fr.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk 0) := by
    have h := loadScalar_store_disjoint (h := hstoreI)
      (r' := { block := fr.block, off := 32 })
      (t' := .ptr (.record "map_range" 24 8))
      (c' := .ptr) (c := .i32) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    rw [hsetObj] at h
    exact h.trans hloadM
  have hblocksI : ∀ b : Block, b ≠ fr.block →
      stI.obj.mem.blocks b = st.obj.mem.blocks b := by
    intro b hb
    have h := hotherI b hb
    rw [hsetObj] at h
    exact h
  have hglobalsI : stI.globals = st.globals := by
    simp [stI, stSet, WState.setObj, WState.setTop, hframes]
  have hstringsI : stI.strings = st.strings := by
    simp [stI, stSet, WState.setObj, WState.setTop, hframes]
  have hunitI : stI.unit = st.unit := by
    simp [stI, stSet, WState.setObj, WState.setTop, hframes]
  have hstSetEq : stSet = { st with frames := frF :: rest } := by
    simp [stSet, WState.setTop, hframes]
  have hrtSet : PinnedRuntimeInvariant ctx stSet := by
    rw [hstSetEq]
    refine gmr_restoreTop_runtimeInvariant hrt hframes ?_
    rcases hrt with ⟨hmem, hwmem, hwf, hptr, hstr, hframeInv, hstrlt, hgloblt⟩
    obtain ⟨blkF0, hblkF0, hcan0, hcur0, hret0, hloc0, hsc0⟩ :=
      hframeInv fr (by rw [hframes]; exact List.mem_cons_self)
    have hblkEq : blkF0 = blk0 := Option.some.inj (hblkF0.symm.trans hblk0)
    have hblkF0b : st.obj.mem.blocks fr.block = some blk0 := by
      rw [hblkF0, hblkEq]
    have hcan0b : blk0.canWrite 0 blk0.size = true := by
      simpa [hblkEq] using hcan0
    have hcur0b : (44 : Nat) ≤ blk0.size := by
      rw [hsize0]
      decide
    have hret0b : frF.retSlot + 8 ≤ blk0.size := by
      simpa [frF, hblkEq] using hret0
    have hloc0b : ∀ p ∈ frF.locals, p.2.off + p.2.ty.sizeOf ≤ blk0.size := by
      intro p hp
      have hp' : p ∈ ("i", lvI) :: fr.locals := by simpa [frF] using hp
      rcases List.mem_cons.mp hp' with hpeq | hpRest
      · rw [hpeq]
        simp [lvI, CTy.sizeOf, hsize0]
      · have hb := hloc0 p hpRest
        have hEqSize : blkF0.size = blk0.size := by rw [hblkEq]
        rwa [hEqSize] at hb
    have hsc0b : ∀ sc ∈ frF.scopes, ∀ p ∈ sc.1,
        p.2.off + p.2.ty.sizeOf ≤ blk0.size := by
      intro sc hs p hp
      simpa [hblkEq] using hsc0 sc hs p hp
    refine ⟨blk0, ?_, hcan0b, hcur0b, hret0b, hloc0b, hsc0b⟩
    simpa [frF] using hblkF0b
  have hframeNeGlobSet : ∀ g ∈ stSet.globals, g.block ≠ frF.block := by
    intro g hg
    have hg' : g ∈ st.globals := by
      simpa [stSet, WState.setTop, hframes] using hg
    exact hframeNeGlob g hg'
  have hframeNeStrSet : ∀ p ∈ stSet.strings, p.2 ≠ frF.block := by
    intro p hp
    have hp' : p ∈ st.strings := by
      simpa [stSet, WState.setTop, hframes] using hp
    exact hframeNeStr p hp'
  have hrtI : PinnedRuntimeInvariant ctx stI :=
    gmr_runtimeInvariant_store_away hrtSet hstoreI hframeNeErrno
      hframeNeGlobSet hframeNeStrSet
  refine ⟨stI, frF, blkI, hdecl, hrtI, hframesI, rfl, rfl, rfl, rfl, hlocI,
    hlocM', hlocMaps', hlocArgv', hlocR', hblkI, hsizeI, hwrI, hnextI',
    hloadI0, hloadR', hloadArgv', hloadMaps', hloadM', hblocksI, hglobalsI,
    hstringsI, hunitI⟩

private theorem gmr_G_facts (ranges : Nat) :
    1024 ≤ getMapRangesFuel ranges ∧
    pinnedProfileFuel ranges + 15 ≤ getMapRangesFuel ranges ∧
    pinnedProfileFuel ranges + 21 + 13 * ranges ≤
      getMapRangesFuel ranges - 14 := by
  unfold getMapRangesFuel pinnedProfileFuel
  refine ⟨?_, ?_, ?_⟩ <;> omega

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
  obtain ⟨hAdm0, hloR, hhiR, hloA, hhiA, hOv, hEqCond⟩ := hadm
  obtain ⟨hrt0, hframes0, hunit0⟩ := hAdm0
  let ranges : Nat := if 0 ≤ rangesArg then rangesArg.toNat else 0
  let G : Nat := getMapRangesFuel ranges
  have hprofR : PinnedProfileContract ctx o ranges := hprof
  obtain ⟨hGge0, hP15, hFcond0⟩ := gmr_G_facts ranges
  have hGge : 1024 ≤ G := by simpa [G] using hGge0
  have hP15' : pinnedProfileFuel ranges + 15 ≤ G := by
    simpa [G] using hP15
  have hFcond : pinnedProfileFuel ranges + 21 + 13 * ranges ≤ G - 14 := by
    simpa [G] using hFcond0
  have hexitLt0 : exitBoundaryBlock < st.obj.mem.next := by
    rcases hrt0.1 with ⟨_, _, _, h, _, _, _, _, _, _, _⟩
    exact h
  have herrLt0 : Sealean.Extern.errnoBlock < st.obj.mem.next := by
    rcases hrt0.1 with ⟨_, _, _, _, _, _, blkE, hbk, _, _, _⟩
    exact gmr_block_lt_next hrt0.1 (by rw [hbk]; simp)
  obtain ⟨stO, hopen, hshapeO, hblkShapeO, hloadRO, hloadAO, hloadArgvO⟩ :=
    gmr_openFrame ctx st rangesArg argcArg argvBlk hloR hhiR hloA hhiA
  have hshapeOkeep := hshapeO
  rcases hshapeO with ⟨hframesO, hunitO, hglobO, hstrO, hworldO, hnextO,
    holdO, hhighO⟩
  rcases hblkShapeO with ⟨blk0O, hblk0O, hsize0O, hwr0O⟩
  obtain ⟨st2, fr2, hen2, hfr2blk, hst2Obj, hprefix⟩ :=
    gmr_prefix3 ctx o rangesArg argcArg argvBlk st stO blk0O (G - 1) (G - 4)
      hopen hrt0 hframes0 hshapeOkeep hblk0O hsize0O hwr0O hloadRO hloadAO
      hloadArgvO
  have hcur2 : st2.currentUnit = some "idmapping" := by
    unfold WState.currentUnit
    rw [hen2.frames]
    simp [hen2.unit]
  have hframeShape2 : ∃ blk : Alloc, st2.obj.mem.blocks fr2.block = some blk ∧
      blk.size = 84 ∧ blk.writable = (fun _ => true) := hen2.frameShape
  have hframesNeErrno2 : ∀ f ∈ st2.frames,
      f.block ≠ Sealean.Extern.errnoBlock := by
    intro f hf
    rw [hen2.frames] at hf
    rcases List.mem_cons.mp hf with rfl | hrest
    · exact hen2.frameNeErrno
    · rw [hframesO, hframes0] at hrest
      simp at hrest
  have hst2next : st2.obj.mem.next = st.obj.mem.next + 1 := by
    rw [hst2Obj]
    exact hnextO
  have hd2 : 2 ≤ G - 4 := by omega
  have hM9 : 9 ≤ G - 14 := by omega
  have hM12 : 12 ≤ G - 14 := by omega
  have hPfuelM : pinnedProfileFuel ranges ≤ (G - 14) - 1 := by omega
  by_cases hneg : rangesArg < 0 ∨ argcArg < 0
  · obtain ⟨stF, frF, blkF, hrun3, hframesF, hfrFblk, hblkF, hsizeF,
      hwrF⟩ :=
      gmr_run_cond3_ret ctx o (G - 4) ranges (G - 14) st2 fr2 stO.frames
        rangesArg argcArg argvBlk hen2 hd2 hsel hext hprofR hloR hhiR hloA hhiA
        hPfuelM hM9 hneg
    have hrun3' : runInstrsWith ctx o (machineAt ctx o (G - 1))
        ((G - 14) + 10) gmrCode 3 none st2 =
        .ok (stF, .ret (some (.ptr 0 0)), none) := by
      have h := hrun3
      rw [show (G - 4) + 3 = G - 1 by omega] at h
      exact h
    have hrunFull : runInstrsWith ctx o (machineAt ctx o (G - 1))
        (G - 1) gmrCode 0 none
        { stO with frames := gmrFrame st.obj.mem.next :: stO.frames } =
        .ok (stF, .ret (some (.ptr 0 0)), none) := by
      have hp := hprefix
      rw [show (G - 4) + 3 = G - 1 by omega] at hp
      have hfuel : G - 4 = (G - 14) + 10 := by omega
      rw [hp, hfuel, hrun3']
    have hframesF' : stF.frames = frF :: stO.frames := hframesF
    have hfrFnext : frF.block = st.obj.mem.next := by
      rw [hfrFblk, hfr2blk]
    have hblkF' : stF.obj.mem.blocks st.obj.mem.next = some blkF := by
      rw [← hfr2blk]
      exact hblkF
    have hnotExit : (0 : Block) ≠ exitBoundaryBlock := by decide
    obtain ⟨stFinal, hdef⟩ :=
      gmr_runDef_ret_ptr ctx o (G - 1)
        [.int rangesArg, .int argcArg, .ptr argvBlk 0] st stO
        (st.obj.mem.next) blkF stF frF stO.frames 0 0 hopen hrunFull
        hframesF' rfl hnotExit hblkF' (by rw [hsizeF]; decide) hwrF
    have hdefG : runDef ctx o G gmrFunc
        [.int rangesArg, .int argcArg, .ptr argvBlk 0] st =
        .ok (stFinal, .ptr 0 0) := by
      have h := hdef
      rw [show (G - 1) + 1 = G by omega] at h
      exact h
    have hunitRun : runUnit ctx o "idmapping" "get_map_ranges" G st
        [.int rangesArg, .int argcArg, .ptr argvBlk 0] =
        .ok (stFinal, .ptr 0 0) := by
      rw [gmr_runUnit_eq_runDef (rangesArg := rangesArg)
        (argcArg := argcArg) (argvBlk := argvBlk) hsel hframes0]
      exact hdefG
    exact ⟨stFinal, .ptr 0 0, hunitRun, ⟨0, 0, rfl⟩⟩
  · have hR0 : 0 ≤ rangesArg := by omega
    have hA0 : 0 ≤ argcArg := by omega
    have hrangesEq : ranges = rangesArg.toNat := by simp [ranges, hR0]
    have hcast : (ranges : Int) = rangesArg := by
      rw [hrangesEq]
      exact int_toNat_eq_of_nonneg hR0
    have hov : 3 * rangesArg ≤ (2 : Int) ^ 31 - 1 := hOv hR0
    by_cases hEq3 : 3 * rangesArg = argcArg
    · have hc9 := hEqCond ⟨hR0, hEq3⟩
      rcases hc9 with ⟨hargLen0, hargvAdm⟩
      have hargLen : argStrings.length = 3 * ranges := by
        rw [hrangesEq]
        exact hargLen0
      obtain ⟨stA, v, hassign15, hrtA, hframesA, hunitA, hglobalsA, hstringsA,
        hframeShapeA, hloadMapsA, hload8A, hload16A, hblocksA, hvA⟩ :=
        gmr_eval_mappings_assign ctx o (G - 4) ranges (G - 14) st2 fr2
          stO.frames rangesArg hen2.frames hcur2 hen2.locRanges
          hen2.locMappings hen2.loadR hen2.runtime hext hd2 hframeShape2
          hen2.frameNeErrno hen2.frameNeGlob hen2.frameNeStr hR0 hhiR
          hrangesEq hM9 hframesNeErrno2
      have hcond3_0 := gmr_eval_cond3 ctx
        (machineHooks (machineAt ctx o ((G - 4) + 3))) ((G - 14) + 5) st2 fr2
        rangesArg argcArg (by rw [hen2.frames]; rfl) hen2.locRanges hen2.locArgc
        hen2.loadR hen2.loadA hloR hhiR hloA hhiA
      have hcond3 : Sealean.C.Source.Admission.evalExpr ctx
          (machineHooks (machineAt ctx o ((G - 4) + 3))) ((G - 14) + 9)
          gmrCond3Expr st2 = .ok (st2, .normal, some (.int 0)) := by
        simpa [hneg] using hcond3_0
      have hb3 : truthyM (.int 0) st2 = .ok (st2, .normal, some false) := by
        have h := gmr_truthy_int_apply (0 : Int) st2
        simpa using h
      have hstep3 : runInstrsWith ctx o
          (machineAt ctx o ((G - 4) + 3)) ((G - 14) + 10) gmrCode 3 none st2 =
          runInstrsWith ctx o (machineAt ctx o ((G - 4) + 3))
            ((G - 14) + 9) gmrCode 8 none st2 := by
        have h := gmr_run_jumpIfFalse ctx o
          (machineAt ctx o ((G - 4) + 3)) ((G - 14) + 9) gmrCode 3 none st2
          st2 gmrCond3Expr 8 (.int 0) false
          (by rw [gmr_at_3, gmr_jf3_cond, gmr_jf3_next]) hcond3 hb3
        simpa using h
      have hstep8 : runInstrsWith ctx o
          (machineAt ctx o ((G - 4) + 3)) ((G - 14) + 9) gmrCode 8 none st2 =
          runInstrsWith ctx o (machineAt ctx o ((G - 4) + 3))
            ((G - 14) + 8) gmrCode 9 none st2 := by
        have h := gmr_run_nop ctx o (machineAt ctx o ((G - 4) + 3))
          ((G - 14) + 8) gmrCode 8 none st2 gmr_at_8
        simpa using h
      have hcond9_0 := gmr_eval_cond9 ctx
        (machineHooks (machineAt ctx o ((G - 4) + 3))) ((G - 14) + 3) st2 fr2
        rangesArg argcArg (by rw [hen2.frames]; rfl) hen2.locRanges hen2.locArgc
        hen2.loadR hen2.loadA hloR hhiR hloA hhiA hR0 hov
      have hcond9 : Sealean.C.Source.Admission.evalExpr ctx
          (machineHooks (machineAt ctx o ((G - 4) + 3))) ((G - 14) + 7)
          gmrCond9Expr st2 = .ok (st2, .normal, some (.int 0)) := by
        have hval : (if 3 * rangesArg ≠ argcArg then (1 : Int) else 0) = 0 := by
          simp [hEq3]
        simpa [hval] using hcond9_0
      have hb9 : truthyM (.int 0) st2 = .ok (st2, .normal, some false) := by
        have h := gmr_truthy_int_apply (0 : Int) st2
        simpa using h
      have hstep9 : runInstrsWith ctx o
          (machineAt ctx o ((G - 4) + 3)) ((G - 14) + 8) gmrCode 9 none st2 =
          runInstrsWith ctx o (machineAt ctx o ((G - 4) + 3))
            ((G - 14) + 7) gmrCode 14 none st2 := by
        have h := gmr_run_jumpIfFalse ctx o
          (machineAt ctx o ((G - 4) + 3)) ((G - 14) + 7) gmrCode 9 none st2
          st2 gmrCond9Expr 14 (.int 0) false
          (by rw [gmr_at_9, gmr_jf9_cond, gmr_jf9_next]) hcond9 hb9
        simpa using h
      have hstep14 : runInstrsWith ctx o
          (machineAt ctx o ((G - 4) + 3)) ((G - 14) + 7) gmrCode 14 none st2 =
          runInstrsWith ctx o (machineAt ctx o ((G - 4) + 3))
            ((G - 14) + 6) gmrCode 15 none st2 := by
        have h := gmr_run_nop ctx o (machineAt ctx o ((G - 4) + 3))
          ((G - 14) + 6) gmrCode 14 none st2 gmr_at_14
        simpa using h
      have hstep15 : runInstrsWith ctx o
          (machineAt ctx o ((G - 4) + 3)) ((G - 14) + 6) gmrCode 15 none st2 =
          runInstrsWith ctx o (machineAt ctx o ((G - 4) + 3))
            ((G - 14) + 5) gmrCode 16 (some v) stA := by
        have h := gmr_run_eval ctx o (machineAt ctx o ((G - 4) + 3))
          ((G - 14) + 5) gmrCode 15 none st2 stA gmrMappingsAssignExpr v
          (by rw [gmr_at_15, gmr_eval15_exact]) hassign15
        simpa using h
      have hchain3to16 : runInstrsWith ctx o
          (machineAt ctx o ((G - 4) + 3)) ((G - 14) + 10) gmrCode 3 none st2 =
          runInstrsWith ctx o (machineAt ctx o ((G - 4) + 3))
            ((G - 14) + 5) gmrCode 16 (some v) stA := by
        rw [hstep3, hstep8, hstep9, hstep14, hstep15]
      have hframesA' : stA.frames = fr2 :: stO.frames := by
        rw [hframesA, hen2.frames]
      rcases hvA with ⟨hvNull, hnextNull⟩ |
        ⟨mapBlk, blkMap, hvNon, hmapNext, hnextA, hblkMapA, hsizeMapA,
          hcanMapA, hcellsMapA⟩
      · obtain ⟨stF, frF, blkF, hrun16, hframesF, hfrFblk, hblkF, hsizeF,
          hwrF⟩ :=
          gmr_run_cond16_null ctx o (G - 4) ranges (G - 14) stA fr2
            stO.frames v hframesA' (by
              have h := gmr_currentUnit_congr hframesA hunitA
              exact h.trans hcur2) hen2.locMappings
            (by simpa [hvNull] using hloadMapsA) hvNull hrtA hd2 hsel hext
            hprofR hframeShapeA hen2.frameNeErrno (by omega) hM12
        have hrun16' : runInstrsWith ctx o (machineAt ctx o (G - 1))
            ((G - 14) + 5) gmrCode 16 (some v) stA =
            .ok (stF, .ret (some (.ptr 0 0)), none) := by
          have h := hrun16
          rw [show (G - 4) + 3 = G - 1 by omega] at h
          exact h
        have hchain3to16' : runInstrsWith ctx o (machineAt ctx o (G - 1))
            ((G - 14) + 10) gmrCode 3 none st2 =
            runInstrsWith ctx o (machineAt ctx o (G - 1))
              ((G - 14) + 5) gmrCode 16 (some v) stA := by
          have h := hchain3to16
          rw [show (G - 4) + 3 = G - 1 by omega] at h
          exact h
        have hrunFull : runInstrsWith ctx o
            (machineAt ctx o (G - 1)) (G - 1) gmrCode 0 none
            { stO with frames := gmrFrame st.obj.mem.next :: stO.frames } =
            .ok (stF, .ret (some (.ptr 0 0)), none) := by
          have hp := hprefix
          rw [show (G - 4) + 3 = G - 1 by omega] at hp
          have hfuel : G - 4 = (G - 14) + 10 := by omega
          rw [hp, hfuel, hchain3to16', hrun16']
        have hframesF' : stF.frames = frF :: stO.frames := hframesF
        have hfrFnext : frF.block = st.obj.mem.next := by
          rw [hfrFblk, hfr2blk]
        have hblkF' : stF.obj.mem.blocks st.obj.mem.next = some blkF := by
          rw [← hfr2blk]
          exact hblkF
        have hnotExit : (0 : Block) ≠ exitBoundaryBlock := by decide
        obtain ⟨stFinal, hdef⟩ :=
          gmr_runDef_ret_ptr ctx o (G - 1)
            [.int rangesArg, .int argcArg, .ptr argvBlk 0] st stO
            (st.obj.mem.next) blkF stF frF stO.frames 0 0 hopen hrunFull
            hframesF' rfl hnotExit hblkF' (by rw [hsizeF]; decide) hwrF
        have hdefG : runDef ctx o G gmrFunc
            [.int rangesArg, .int argcArg, .ptr argvBlk 0] st =
            .ok (stFinal, .ptr 0 0) := by
          have h := hdef
          rw [show (G - 1) + 1 = G by omega] at h
          exact h
        have hunitRun : runUnit ctx o "idmapping" "get_map_ranges" G st
            [.int rangesArg, .int argcArg, .ptr argvBlk 0] =
            .ok (stFinal, .ptr 0 0) := by
          rw [gmr_runUnit_eq_runDef (rangesArg := rangesArg)
            (argcArg := argcArg) (argvBlk := argvBlk) hsel hframes0]
          exact hdefG
        exact ⟨stFinal, .ptr 0 0, hunitRun, ⟨0, 0, rfl⟩⟩
      · have hmapNeFr2 : mapBlk ≠ fr2.block := by
          have hfrLt : fr2.block < st2.obj.mem.next := by
            have hblkSome : st2.obj.mem.blocks fr2.block ≠ none := by
              rcases hen2.frameShape with ⟨blkF, hblkF, _, _⟩
              rw [hblkF]; simp
            exact gmr_block_lt_next hen2.runtime.1 hblkSome
          have hlt : fr2.block < mapBlk := by
            rw [hmapNext]
            exact Nat.lt_succ_of_lt hfrLt
          exact (Nat.ne_of_lt hlt).symm
        have hframesB' : stA.frames = fr2 :: stO.frames := hframesA'
        obtain ⟨stB, hevalM, hrtB, hframesB, hunitB, hglobalsB, hstringsB,
          hframeShapeB, hloadMB, hloadMapB, hload8B, hload16B, hblocksB,
          hnextB⟩ :=
          gmr_eval_m_assign ctx o (G - 4) (G - 14) stA fr2 stO.frames mapBlk
            hframesB' hen2.locM hen2.locMappings
            (by simpa [hvNon] using hloadMapsA) hrtA hframeShapeA
            hen2.frameNeErrno (by
              intro g hg
              rw [hglobalsA] at hg
              exact hen2.frameNeGlob g hg) (by
              intro p hp
              rw [hstringsA] at hp
              exact hen2.frameNeStr p hp)
        have hmapNe0 : mapBlk ≠ 0 := by
          have hpos : 0 < st2.obj.mem.next := hen2.runtime.1.2.1
          have hlt : (0 : Nat) < mapBlk := by
            rw [hmapNext]
            exact Nat.succ_pos _
          exact (Nat.ne_of_lt hlt).symm
        have hcond16_0 := gmr_eval_not_mappings ctx
          (machineHooks (machineAt ctx o ((G - 4) + 3))) ((G - 14) + 2) stA
          fr2 mapBlk 0 (by rw [hframesA']; rfl) hen2.locMappings
          (by simpa [hvNon] using hloadMapsA)
        have hcond16 : Sealean.C.Source.Admission.evalExpr ctx
            (machineHooks (machineAt ctx o ((G - 4) + 3))) ((G - 14) + 4)
            gmrCond16Expr stA = .ok (stA, .normal, some (.int 0)) := by
          have hval : (if mapBlk = 0 then (1 : Int) else 0) = 0 := by
            simp [hmapNe0]
          simpa [hval] using hcond16_0
        have hb16 : truthyM (.int 0) stA = .ok (stA, .normal, some false) := by
          have h := gmr_truthy_int_apply (0 : Int) stA
          simpa using h
        have hstep16 : runInstrsWith ctx o
            (machineAt ctx o ((G - 4) + 3)) ((G - 14) + 5) gmrCode 16
            (some v) stA = runInstrsWith ctx o
            (machineAt ctx o ((G - 4) + 3)) ((G - 14) + 4) gmrCode 21
            (some v) stA := by
          have h := gmr_run_jumpIfFalse ctx o
            (machineAt ctx o ((G - 4) + 3)) ((G - 14) + 4) gmrCode 16
            (some v) stA stA gmrCond16Expr 21 (.int 0) false
            (by rw [gmr_at_16, gmr_jf16_cond, gmr_jf16_next]) hcond16 hb16
          simpa using h
        have hstep21 : runInstrsWith ctx o
            (machineAt ctx o ((G - 4) + 3)) ((G - 14) + 4) gmrCode 21
            (some v) stA = runInstrsWith ctx o
            (machineAt ctx o ((G - 4) + 3)) ((G - 14) + 3) gmrCode 22
            (some v) stA := by
          have h := gmr_run_nop ctx o (machineAt ctx o ((G - 4) + 3))
            ((G - 14) + 3) gmrCode 21 (some v) stA gmr_at_21
          simpa using h
        have hstep22 : runInstrsWith ctx o
            (machineAt ctx o ((G - 4) + 3)) ((G - 14) + 3) gmrCode 22
            (some v) stA = runInstrsWith ctx o
            (machineAt ctx o ((G - 4) + 3)) ((G - 14) + 2) gmrCode 23
            (some (.ptr mapBlk 0)) stB := by
          have h := gmr_run_eval ctx o (machineAt ctx o ((G - 4) + 3))
            ((G - 14) + 2) gmrCode 22 (some v) stA stB gmrMAssignExpr
            (.ptr mapBlk 0) (by rw [gmr_at_22, gmr_eval22_exact]) hevalM
          simpa using h
        let pushFun : Frame → Frame := fun f =>
          { f with scopes := (f.locals, f.cursor) :: f.scopes }
        let frS3 : Frame := { fr2 with scopes := (fr2.locals, fr2.cursor) :: fr2.scopes }
        let stC : WState := updateTop stB pushFun
        have hstep23 : runInstrsWith ctx o
            (machineAt ctx o ((G - 4) + 3)) ((G - 14) + 2) gmrCode 23
            (some (.ptr mapBlk 0)) stB = runInstrsWith ctx o
            (machineAt ctx o ((G - 4) + 3)) ((G - 14) + 1) gmrCode 24
            (some (.ptr mapBlk 0)) stC := by
          have h := gmr_run_enterScope ctx o (machineAt ctx o ((G - 4) + 3))
            ((G - 14) + 1) gmrCode 23 (some (.ptr mapBlk 0)) stB gmr_at_23
          simpa [stC, pushFun] using h
        have hB : stB.frames = fr2 :: stO.frames := hframesB.trans hframesB'
        have hframesC : stC.frames = frS3 :: stO.frames := by
          simp [stC, updateTop, pushFun, frS3, hB]
        have hobjC : stC.obj = stB.obj := by
          simp [stC, updateTop, pushFun, hB]
        have hloadR_B : loadScalar stB.obj { block := fr2.block, off := 8 } .i32 =
            .ok (.int (ranges : Int)) := by
          have h := (hload8B.trans hload8A).trans hen2.loadR
          rw [← hcast] at h
          exact h
        have hloadArgv_B : loadScalar stB.obj { block := fr2.block, off := 16 }
            (.ptr (.ptr .i8)) = .ok (.ptr argvBlk 0) :=
          (hload16B.trans hload16A).trans hen2.loadArgv
        have hloadR_C : loadScalar stC.obj { block := frS3.block, off := 8 } .i32 =
            .ok (.int (ranges : Int)) := by
          rw [hobjC]
          simpa [frS3] using hloadR_B
        have hloadArgv_C : loadScalar stC.obj { block := frS3.block, off := 16 }
            (.ptr (.ptr .i8)) = .ok (.ptr argvBlk 0) := by
          rw [hobjC]
          simpa [frS3] using hloadArgv_B
        have hloadMaps_C : loadScalar stC.obj { block := frS3.block, off := 24 }
            (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk 0) := by
          rw [hobjC]
          simpa [frS3] using hloadMapB
        have hloadM_C : loadScalar stC.obj { block := frS3.block, off := 32 }
            (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapBlk 0) := by
          rw [hobjC]
          simpa [frS3] using hloadMB
        have hrtC : PinnedRuntimeInvariant ctx stC := by
          simpa [stC, pushFun] using gmr_runtimeInvariant_pushScope hrtB
        have hframeShapeC : ∃ blk : Alloc, stC.obj.mem.blocks frS3.block = some blk ∧
            blk.size = 84 ∧ blk.writable = (fun _ => true) := by
          rcases hframeShapeB with ⟨blkFB, hblkFB, hsizeFB, hwrFB⟩
          refine ⟨blkFB, ?_, hsizeFB, hwrFB⟩
          rw [hobjC]
          simpa [frS3] using hblkFB
        have hglobalsC : stC.globals = st2.globals := by
          have h1 : stC.globals = stB.globals := by
            simp [stC, updateTop, pushFun, hB]
          exact h1.trans (hglobalsB.trans hglobalsA)
        have hstringsC : stC.strings = st2.strings := by
          have h1 : stC.strings = stB.strings := by
            simp [stC, updateTop, pushFun, hB]
          exact h1.trans (hstringsB.trans hstringsA)
        have hframeNeGlobC : ∀ g ∈ stC.globals, g.block ≠ frS3.block := by
          intro g hg
          rw [hglobalsC] at hg
          exact hen2.frameNeGlob g hg
        have hframeNeStrC : ∀ p ∈ stC.strings, p.2 ≠ frS3.block := by
          intro p hp
          rw [hstringsC] at hp
          exact hen2.frameNeStr p hp
        obtain ⟨stI, frL, blkI, hdecl, hrtI, hframesI, hfrLblock, hfrLunit,
          hfrLcursor, hfrLscopes, hlocI', hlocM'', hlocMaps'', hlocArgv'',
          hlocR'', hblkI, hsizeI, hwrI, hnextI, hloadI, hloadR_I,
          hloadArgv_I, hloadMaps_I, hloadM_I, hblocksI, hglobalsI, hstringsI,
          hunitI⟩ :=
          gmr_decl_i_zero ctx o (G - 4) ranges (G - 14) stC frS3 stO.frames
            (some (.ptr mapBlk 0)) argvBlk mapBlk hframesC hen2.unit
            hen2.cursor hen2.locRanges hen2.locArgv hen2.locMappings hen2.locM
            hloadR_C hloadArgv_C hloadMaps_C hloadM_C hrtC hframeShapeC
            hen2.frameNeErrno hframeNeGlobC hframeNeStrC (by omega)
        have hscopeLoop : frL.scopes.length = 2 := by
          rw [hfrLscopes]
          simp [frS3, hen2.scopes]
        have hmapBlkNext : mapBlk = st.obj.mem.next + 2 := by
          rw [hmapNext, hst2next]
        have hfrLblockEq : frL.block = st.obj.mem.next := by
          rw [hfrLblock, hfr2blk]
        have hmapNeFrL : mapBlk ≠ frL.block := by
          simpa [hfrLblock, frS3] using hmapNeFr2
        have hmapNeErrno : mapBlk ≠ Sealean.Extern.errnoBlock := by
          have hlt : Sealean.Extern.errnoBlock < mapBlk := by
            rw [hmapBlkNext]
            exact Nat.lt_of_lt_of_le herrLt0 (Nat.le_add_right _ 2)
          exact (Nat.ne_of_lt hlt).symm
        have hstAnext : stA.obj.mem.next = st.obj.mem.next + 3 := by
          rw [hnextA, hst2next]
        have hmapLtA : mapBlk < stA.obj.mem.next := by
          rw [hmapNext, hnextA]
          exact Nat.lt_succ_self _
        have hblkMapB : stB.obj.mem.blocks mapBlk = some blkMap :=
          (hblocksB mapBlk hmapLtA hmapNeFr2 hmapNeErrno).trans hblkMapA
        have hblkMapLoop : stI.obj.mem.blocks mapBlk = some blkMap := by
          have h1 : stI.obj.mem.blocks mapBlk = stC.obj.mem.blocks mapBlk :=
            hblocksI mapBlk hmapNeFr2
          have h2 : stC.obj.mem.blocks mapBlk = stB.obj.mem.blocks mapBlk := by
            rw [hobjC]
          exact h1.trans (h2.trans hblkMapB)
        have hpresAll : ∀ b : Block, b < st.obj.mem.next →
            b ≠ Sealean.Extern.errnoBlock →
            stI.obj.mem.blocks b = st.obj.mem.blocks b := by
          intro b hb hbe
          have hbneF : b ≠ fr2.block := by
            intro hEq
            rw [hEq, hfr2blk] at hb
            exact Nat.lt_irrefl _ hb
          have hb2 : b < st2.obj.mem.next := by
            rw [hst2next]
            exact Nat.lt_succ_of_lt hb
          have hbA : b < stA.obj.mem.next := by
            rw [hstAnext]
            exact Nat.lt_of_lt_of_le hb (Nat.le_add_right _ 3)
          have h1 : stI.obj.mem.blocks b = stC.obj.mem.blocks b :=
            hblocksI b hbneF
          have h2 : stC.obj.mem.blocks b = stB.obj.mem.blocks b := by rw [hobjC]
          have h3 : stB.obj.mem.blocks b = stA.obj.mem.blocks b :=
            hblocksB b hbA hbneF hbe
          have h4 : stA.obj.mem.blocks b = st2.obj.mem.blocks b :=
            hblocksA b hb2 hbneF hbe
          have h5 : st2.obj.mem.blocks b = stO.obj.mem.blocks b := by rw [hst2Obj]
          have h6 : stO.obj.mem.blocks b = st.obj.mem.blocks b := holdO b hb
          exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))
        have hcellsLoop : ∀ oo : Offset, oo < 24 * ranges →
            stI.obj.mem.cell? mapBlk oo = some (.byte 0) := by
          intro oo hoo
          have hc : stI.obj.mem.cell? mapBlk oo = stA.obj.mem.cell? mapBlk oo := by
            simp [Mem.cell?, hblkMapLoop, hblkMapA]
          rw [hc]
          exact hcellsMapA oo hoo
        have hzeroLoop : ∀ j : Nat, 0 < j → j < ranges →
            loadScalar stI.obj { block := mapBlk, off := 0 + 24 * j } .u64 =
              .ok (.int 0) ∧
            loadScalar stI.obj { block := mapBlk, off := 0 + 24 * j + 8 } .u64 =
              .ok (.int 0) ∧
            loadScalar stI.obj { block := mapBlk, off := 0 + 24 * j + 16 } .u64 =
              .ok (.int 0) := by
          intro j hj0 hjr
          have haux : ∀ (o : Offset), o + 8 ≤ 24 * ranges → o % 8 = 0 →
              loadScalar stI.obj { block := mapBlk, off := o } .u64 =
                .ok (.int 0) := by
            intro o hbound hal
            have hbound' : o + 8 ≤ blkMap.size := by
              rw [hsizeMapA]
              exact hbound
            exact gmr_loadScalar_u64_zero (obj := stI.obj) (b := mapBlk)
              (o := o) (blk := blkMap) hblkMapLoop hbound' hal
              (fun i hi =>
                hcellsLoop (o + i)
                  (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi o) hbound))
          have hjlt : j + 1 ≤ ranges := Nat.succ_le_of_lt hjr
          have hbase : ∀ r : Nat, r ≤ 24 → 24 * j + r ≤ 24 * ranges := by
            intro r hr
            have h1 : 24 * (j + 1) ≤ 24 * ranges := Nat.mul_le_mul_left 24 hjlt
            have h2 : 24 * (j + 1) = 24 * j + 24 := by
              rw [Nat.mul_add, Nat.mul_one]
            rw [h2] at h1
            exact Nat.le_trans (Nat.add_le_add_left hr (24 * j)) h1
          refine ⟨?_, ?_, ?_⟩
          · apply haux (0 + 24 * j)
            · simpa using hbase 8 (by decide)
            · have hmod := gmr_mod8_24 j 0 (Or.inl rfl)
              simpa using hmod
          · apply haux (0 + 24 * j + 8)
            · simpa [Nat.zero_add] using hbase 16 (by decide)
            · have hmod := gmr_mod8_24 j 8 (Or.inr (Or.inl rfl))
              simpa using hmod
          · apply haux (0 + 24 * j + 16)
            · simpa [Nat.zero_add] using hbase 24 (by decide)
            · have hmod := gmr_mod8_24 j 16 (Or.inr (Or.inr rfl))
              simpa using hmod
        rcases hargvAdm with ⟨argvNe0, argvNeErr, blkArg, hblkArg0, hsizeArg0,
          hrows⟩
        have hargvLt : argvBlk < st.obj.mem.next :=
          gmr_block_lt_next hrt0.1 (by rw [hblkArg0]; simp)
        have hblkArgEq : stI.obj.mem.blocks argvBlk = st.obj.mem.blocks argvBlk :=
          hpresAll argvBlk hargvLt argvNeErr
        have hblkArgLoop : stI.obj.mem.blocks argvBlk = some blkArg := by
          rw [hblkArgEq]
          exact hblkArg0
        have hargvRows : ∀ j : Nat, 0 ≤ j → j < ranges →
            (∃ (sb : Block) (so : Offset) (sbytes : List UInt8),
              loadScalar stI.obj { block := argvBlk, off := 8 * (3 * j) } (.ptr .i8) =
                .ok (.ptr sb so) ∧
              CStringAt stI.obj.mem sb so sbytes ∧
              sb ≠ frL.block ∧ sb ≠ Sealean.Extern.errnoBlock ∧ sb ≠ mapBlk) ∧
            (∃ (sb : Block) (so : Offset) (sbytes : List UInt8),
              loadScalar stI.obj { block := argvBlk, off := 8 * (3 * j + 1) } (.ptr .i8) =
                .ok (.ptr sb so) ∧
              CStringAt stI.obj.mem sb so sbytes ∧
              sb ≠ frL.block ∧ sb ≠ Sealean.Extern.errnoBlock ∧ sb ≠ mapBlk) ∧
            (∃ (sb : Block) (so : Offset) (sbytes : List UInt8),
              loadScalar stI.obj { block := argvBlk, off := 8 * (3 * j + 2) } (.ptr .i8) =
                .ok (.ptr sb so) ∧
              CStringAt stI.obj.mem sb so sbytes ∧
              sb ≠ frL.block ∧ sb ≠ Sealean.Extern.errnoBlock ∧ sb ≠ mapBlk) := by
          intro j _ hjr
          have hi0 : 3 * j < argStrings.length := by
            rw [hargLen]; omega
          have hi1 : 3 * j + 1 < argStrings.length := by
            rw [hargLen]; omega
          have hi2 : 3 * j + 2 < argStrings.length := by
            rw [hargLen]; omega
          have rowAt : ∀ i, i < argStrings.length →
              ∃ (sb : Block) (so : Offset) (sbytes : List UInt8),
                loadScalar stI.obj { block := argvBlk, off := 8 * i } (.ptr .i8) =
                  .ok (.ptr sb so) ∧
                CStringAt stI.obj.mem sb so sbytes ∧
                sb ≠ frL.block ∧ sb ≠ Sealean.Extern.errnoBlock ∧
                sb ≠ mapBlk := by
            intro i hi
            obtain ⟨sb, so, hload0, hsbErr, hcs0⟩ := hrows i hi
            have hsbLt : sb < st.obj.mem.next :=
              gmr_block_lt_next hrt0.1 (totality_cstringAt_blocks_ne hcs0)
            have hblocksb : stI.obj.mem.blocks sb = st.obj.mem.blocks sb :=
              hpresAll sb hsbLt hsbErr
            have hloadI : loadScalar stI.obj { block := argvBlk, off := 8 * i }
                (.ptr .i8) = .ok (.ptr sb so) := by
              rw [totality_loadScalar_congr_blocks (obj := stI.obj) (obj' := st.obj)
                (r := { block := argvBlk, off := 8 * i }) (t := .ptr .i8) hblkArgEq]
              exact hload0
            have hcsI : CStringAt stI.obj.mem sb so (argStrings.getD i []) := by
              rw [totality_cstringAt_congr_blocks (m := stI.obj.mem) (m' := st.obj.mem)
                (b := sb) (o := so) (s := argStrings.getD i []) hblocksb]
              exact hcs0
            have hsbNeFr : sb ≠ frL.block := by
              intro hEq
              rw [hEq, hfrLblockEq] at hsbLt
              exact Nat.lt_irrefl _ hsbLt
            have hsbNeMap : sb ≠ mapBlk := by
              have hlt : sb < mapBlk := by
                rw [hmapBlkNext]
                exact Nat.lt_of_lt_of_le hsbLt (Nat.le_add_right _ 2)
              exact Nat.ne_of_lt hlt
            exact ⟨sb, so, argStrings.getD i [], hloadI, hcsI, hsbNeFr, hsbErr,
              hsbNeMap⟩
          obtain ⟨sb0, so0, s0, h0, c0, nf0, ne0, nm0⟩ := rowAt (3 * j) hi0
          obtain ⟨sb1, so1, s1, h1, c1, nf1, ne1, nm1⟩ := rowAt (3 * j + 1) hi1
          obtain ⟨sb2, so2, s2, h2, c2, nf2, ne2, nm2⟩ := rowAt (3 * j + 2) hi2
          refine ⟨⟨sb0, so0, s0, ?_, c0, nf0, ne0, nm0⟩,
            ⟨sb1, so1, s1, ?_, c1, nf1, ne1, nm1⟩,
            ⟨sb2, so2, s2, ?_, c2, nf2, ne2, nm2⟩⟩
          · simpa using h0
          · simpa using h1
          · simpa using h2
        have hglobalsLoop : stI.globals = st2.globals := by
          have h1 : stI.globals = stC.globals := hglobalsI
          have h2 : stC.globals = stB.globals := by
            simp [stC, updateTop, pushFun, hB]
          exact h1.trans (h2.trans (hglobalsB.trans hglobalsA))
        have hstringsLoop : stI.strings = st2.strings := by
          have h1 : stI.strings = stC.strings := hstringsI
          have h2 : stC.strings = stB.strings := by
            simp [stC, updateTop, pushFun, hB]
          exact h1.trans (h2.trans (hstringsB.trans hstringsA))
        have hframeNeGlobLoop : ∀ g ∈ stI.globals, g.block ≠ frL.block := by
          intro g hg
          rw [hglobalsLoop] at hg
          simpa [hfrLblock, frS3] using hen2.frameNeGlob g hg
        have hframeNeStrLoop : ∀ p ∈ stI.strings, p.2 ≠ frL.block := by
          intro p hp
          rw [hstringsLoop] at hp
          simpa [hfrLblock, frS3] using hen2.frameNeStr p hp
        have hmapNeGlobLoop : ∀ g ∈ stI.globals, g.block ≠ mapBlk := by
          intro g hg
          rw [hglobalsLoop] at hg
          have hglt : g.block < st2.obj.mem.next := hen2.runtime.2.2.2.2.2.2.2 g hg
          have hlt : g.block < mapBlk := by
            rw [hmapNext]
            exact Nat.lt_succ_of_lt hglt
          exact Nat.ne_of_lt hlt
        have hmapNeStrLoop : ∀ p ∈ stI.strings, p.2 ≠ mapBlk := by
          intro p hp
          rw [hstringsLoop] at hp
          have hplt : p.2 < st2.obj.mem.next := hen2.runtime.2.2.2.2.2.2.1 p hp
          have hlt : p.2 < mapBlk := by
            rw [hmapNext]
            exact Nat.lt_succ_of_lt hplt
          exact Nat.ne_of_lt hlt
        have hargvNeFrame : argvBlk ≠ frL.block := by
          intro hEq
          rw [hEq, hfrLblockEq] at hargvLt
          exact Nat.lt_irrefl _ hargvLt
        have hargvNeMap : argvBlk ≠ mapBlk := by
          have hlt : argvBlk < mapBlk := by
            rw [hmapBlkNext]
            exact Nat.lt_of_lt_of_le hargvLt (Nat.le_add_right _ 2)
          exact Nat.ne_of_lt hlt
        have hmapBlkNeArgv : mapBlk ≠ argvBlk := hargvNeMap.symm
        have hmapShapeLoop : ∃ blk : Alloc, stI.obj.mem.blocks mapBlk = some blk ∧
            blk.size = 24 * ranges ∧ blk.canWrite 0 (24 * ranges) = true :=
          ⟨blkMap, hblkMapLoop, hsizeMapA, hcanMapA⟩
        have hargvShapeLoop : ∃ blk : Alloc, stI.obj.mem.blocks argvBlk = some blk ∧
            8 * (3 * ranges) ≤ blk.size := by
          refine ⟨blkArg, hblkArgLoop, ?_⟩
          rw [← hargLen]
          exact hsizeArg0
        have hoverLoop : 3 * (ranges : Int) < (2 : Int) ^ 31 := by
          have hp31 : (2 : Int) ^ 31 = 2147483648 := by decide
          have h3 : 3 * (ranges : Int) ≤ (2 : Int) ^ 31 - 1 := by
            rw [hcast]
            exact hov
          omega
        have hcellsLoop' : ∀ oo : Offset, oo < 24 * ranges →
            stI.obj.mem.cell? mapBlk oo = some (.byte 0) := hcellsLoop
        let hinv : GmrLoopInv ctx ranges frL stO.frames blkI mapBlk argvBlk 0
            blkMap blkArg 0 stI := {
          frames := hframesI
          unit := by rw [hfrLunit]; exact hen2.unit
          cursor := hfrLcursor
          frameShape := ⟨blkI, by simpa [hfrLblock] using hblkI, hsizeI, hwrI⟩
          runtime := hrtI
          frameNeErrno := by rw [hfrLblock]; exact hen2.frameNeErrno
          frameNeGlob := hframeNeGlobLoop
          frameNeStr := hframeNeStrLoop
          locM := hlocM''
          locArgv := hlocArgv''
          locI := hlocI'
          locMappings := hlocMaps''
          locRanges := hlocR''
          loadM := by rw [hfrLblock]; simpa using hloadM_I
          loadArgv := by rw [hfrLblock]; simpa using hloadArgv_I
          loadI := by rw [hfrLblock]; simpa using hloadI
          loadMappings := by rw [hfrLblock]; simpa using hloadMaps_I
          loadRanges := by rw [hfrLblock]; simpa using hloadR_I
          kLe := Nat.zero_le ranges
          mapOffZero := rfl
          overflowBound := hoverLoop
          mapShape := hmapShapeLoop
          curBound8 := by
            intro hk
            exact Nat.le_trans (by decide : 8 ≤ 24)
              (Nat.mul_le_mul_left 24 (Nat.succ_le_of_lt hk))
          curBound16 := by
            intro hk
            exact Nat.le_trans (by decide : 16 ≤ 24)
              (Nat.mul_le_mul_left 24 (Nat.succ_le_of_lt hk))
          curBound24 := by
            intro hk
            exact Nat.mul_le_mul_left 24 (Nat.succ_le_of_lt hk)
          curAlign0 := by decide
          curAlign8 := by decide
          curAlign16 := by decide
          mapNeErrno := hmapNeErrno
          mapNeFrame := by rw [hfrLblock]; exact hmapNeFr2
          mapNeGlob := hmapNeGlobLoop
          mapNeStr := hmapNeStrLoop
          mapBlkNeArgv := hmapBlkNeArgv
          argvShape := hargvShapeLoop
          argvNeErrno := argvNeErr
          argvNeFrame := hargvNeFrame
          argvNeMap := hargvNeMap
          argvRows := hargvRows
          zeroFrom := by
            intro j hj0 hjr
            exact hzeroLoop j hj0 hjr
          exitMappings := by
            refine ⟨fr2.locals, fr2.cursor, fr2.scopes, ?_, ?_⟩
            · exact hfrLscopes
            · simpa [Frame.local?] using hen2.locMappings }
        have hdecl' : runInstrsWith ctx o
            (machineAt ctx o ((G - 4) + 3)) ((G - 14) + 1) gmrCode 24
            (some (.ptr mapBlk 0)) stC = runInstrsWith ctx o
            (machineAt ctx o ((G - 4) + 3)) (G - 14) gmrCode 25
            (some (.ptr mapBlk 0)) stI := hdecl
        have hchain3to25 : runInstrsWith ctx o
            (machineAt ctx o ((G - 4) + 3)) ((G - 14) + 10) gmrCode 3 none st2 =
            runInstrsWith ctx o (machineAt ctx o ((G - 4) + 3)) (G - 14)
              gmrCode 25 (some (.ptr mapBlk 0)) stI := by
          rw [hchain3to16, hstep16, hstep21, hstep22, hstep23, hdecl']
        obtain ⟨stFinal, fl, last', frF, blkF, hrunLoop, hfl, hlast,
          hframesF, hfrBlockF, hblkF, hsizeF, hwrF⟩ :=
          gmr_loop_from_zero_disj_fuel ctx o
            (machineAt ctx o ((G - 4) + 3)) (G - 4) ranges frL stO.frames blkI
            mapBlk argvBlk 0 blkMap blkArg
            (gmr_loop_body_disj ctx o (machineAt ctx o ((G - 4) + 3))
              (G - 4) ranges frL stO.frames blkI mapBlk argvBlk 0 blkMap blkArg)
            rfl
            hsel hext hprofR hd2 (G - 14) hFcond stI
            (some (.ptr mapBlk 0)) hscopeLoop hinv
        have hframesF' : stFinal.frames = frF :: stO.frames := hframesF
        have hfrFnext : frF.block = st.obj.mem.next := by
          rw [hfrBlockF, hfrLblockEq]
        have hblkF' : stFinal.obj.mem.blocks st.obj.mem.next = some blkF := by
          rw [← hfrLblockEq]
          exact hblkF
        have hchain3to25' : runInstrsWith ctx o (machineAt ctx o (G - 1))
            ((G - 14) + 10) gmrCode 3 none st2 =
            runInstrsWith ctx o (machineAt ctx o (G - 1)) (G - 14)
              gmrCode 25 (some (.ptr mapBlk 0)) stI := by
          have h := hchain3to25
          rw [show (G - 4) + 3 = G - 1 by omega] at h
          exact h
        have hrunLoopN : runInstrsWith ctx o (machineAt ctx o (G - 1))
            (G - 14) gmrCode 25 (some (.ptr mapBlk 0)) stI =
            .ok (stFinal, fl, none) := by
          have h := hrunLoop
          rw [hlast] at h
          rw [show (G - 4) + 3 = G - 1 by omega] at h
          exact h
        have hrunLoopBase : runInstrsWith ctx o
            (machineAt ctx o (G - 1)) (G - 1) gmrCode 0 none
            { stO with frames := gmrFrame st.obj.mem.next :: stO.frames } =
            .ok (stFinal, fl, none) := by
          have hp := hprefix
          rw [show (G - 4) + 3 = G - 1 by omega] at hp
          have hfuel : G - 4 = (G - 14) + 10 := by omega
          rw [hp, hfuel, hchain3to25', hrunLoopN]
        rcases hfl with hflMap | hflNull
        · have hrunFull : runInstrsWith ctx o
              (machineAt ctx o (G - 1)) (G - 1) gmrCode 0 none
              { stO with frames := gmrFrame st.obj.mem.next :: stO.frames } =
              .ok (stFinal, .ret (some (.ptr mapBlk 0)), none) := by
            have h := hrunLoopBase
            rw [hflMap] at h
            exact h
          have hnotExit : mapBlk ≠ exitBoundaryBlock := by
            have hlt : exitBoundaryBlock < mapBlk := by
              rw [hmapBlkNext]
              exact Nat.lt_of_lt_of_le hexitLt0 (Nat.le_add_right _ 2)
            exact (Nat.ne_of_lt hlt).symm
          obtain ⟨stOut, hdef⟩ :=
            gmr_runDef_ret_ptr ctx o (G - 1)
              [.int rangesArg, .int argcArg, .ptr argvBlk 0] st stO
              (st.obj.mem.next) blkF stFinal frF stO.frames mapBlk 0
              hopen hrunFull hframesF' rfl hnotExit hblkF'
              (by rw [hsizeF]; decide) hwrF
          have hdefG : runDef ctx o G gmrFunc
              [.int rangesArg, .int argcArg, .ptr argvBlk 0] st =
              .ok (stOut, .ptr mapBlk 0) := by
            have h := hdef
            rw [show (G - 1) + 1 = G by omega] at h
            exact h
          have hunitRun : runUnit ctx o "idmapping" "get_map_ranges" G st
              [.int rangesArg, .int argcArg, .ptr argvBlk 0] =
              .ok (stOut, .ptr mapBlk 0) := by
            rw [gmr_runUnit_eq_runDef (rangesArg := rangesArg)
              (argcArg := argcArg) (argvBlk := argvBlk) hsel hframes0]
            exact hdefG
          exact ⟨stOut, .ptr mapBlk 0, hunitRun, ⟨mapBlk, 0, rfl⟩⟩
        · have hrunFull : runInstrsWith ctx o
              (machineAt ctx o (G - 1)) (G - 1) gmrCode 0 none
              { stO with frames := gmrFrame st.obj.mem.next :: stO.frames } =
              .ok (stFinal, .ret (some (.ptr 0 0)), none) := by
            have h := hrunLoopBase
            rw [hflNull] at h
            exact h
          have hnotExit : (0 : Block) ≠ exitBoundaryBlock := by decide
          obtain ⟨stOut, hdef⟩ :=
            gmr_runDef_ret_ptr ctx o (G - 1)
              [.int rangesArg, .int argcArg, .ptr argvBlk 0] st stO
              (st.obj.mem.next) blkF stFinal frF stO.frames 0 0
              hopen hrunFull hframesF' rfl hnotExit hblkF'
              (by rw [hsizeF]; decide) hwrF
          have hdefG : runDef ctx o G gmrFunc
              [.int rangesArg, .int argcArg, .ptr argvBlk 0] st =
              .ok (stOut, .ptr 0 0) := by
            have h := hdef
            rw [show (G - 1) + 1 = G by omega] at h
            exact h
          have hunitRun : runUnit ctx o "idmapping" "get_map_ranges" G st
              [.int rangesArg, .int argcArg, .ptr argvBlk 0] =
              .ok (stOut, .ptr 0 0) := by
            rw [gmr_runUnit_eq_runDef (rangesArg := rangesArg)
              (argcArg := argcArg) (argvBlk := argvBlk) hsel hframes0]
            exact hdefG
          exact ⟨stOut, .ptr 0 0, hunitRun, ⟨0, 0, rfl⟩⟩
    · obtain ⟨stF, frF, blkF, hrun9, hframesF, hfrFblk, hblkF, hsizeF,
        hwrF⟩ :=
        gmr_run_cond9_ret ctx o (G - 4) ranges (G - 14) st2 fr2 stO.frames
          rangesArg argcArg argvBlk hen2 hd2 hsel hext hprofR hloR hhiR hloA hhiA
          hPfuelM hM9 (by omega) hov hEq3
      have hrun9' : runInstrsWith ctx o (machineAt ctx o (G - 1))
          ((G - 14) + 10) gmrCode 3 none st2 =
          .ok (stF, .ret (some (.ptr 0 0)), none) := by
        have h := hrun9
        rw [show (G - 4) + 3 = G - 1 by omega] at h
        exact h
      have hrunFull : runInstrsWith ctx o (machineAt ctx o (G - 1))
          (G - 1) gmrCode 0 none
          { stO with frames := gmrFrame st.obj.mem.next :: stO.frames } =
          .ok (stF, .ret (some (.ptr 0 0)), none) := by
        have hp := hprefix
        rw [show (G - 4) + 3 = G - 1 by omega] at hp
        have hfuel : G - 4 = (G - 14) + 10 := by omega
        rw [hp, hfuel, hrun9']
      have hframesF' : stF.frames = frF :: stO.frames := hframesF
      have hfrFnext : frF.block = st.obj.mem.next := by
        rw [hfrFblk, hfr2blk]
      have hblkF' : stF.obj.mem.blocks st.obj.mem.next = some blkF := by
        rw [← hfr2blk]
        exact hblkF
      have hnotExit : (0 : Block) ≠ exitBoundaryBlock := by decide
      obtain ⟨stFinal, hdef⟩ :=
        gmr_runDef_ret_ptr ctx o (G - 1)
          [.int rangesArg, .int argcArg, .ptr argvBlk 0] st stO
          (st.obj.mem.next) blkF stF frF stO.frames 0 0 hopen hrunFull
          hframesF' rfl hnotExit hblkF' (by rw [hsizeF]; decide) hwrF
      have hdefG : runDef ctx o G gmrFunc
          [.int rangesArg, .int argcArg, .ptr argvBlk 0] st =
          .ok (stFinal, .ptr 0 0) := by
        have h := hdef
        rw [show (G - 1) + 1 = G by omega] at h
        exact h
      have hunitRun : runUnit ctx o "idmapping" "get_map_ranges" G st
          [.int rangesArg, .int argcArg, .ptr argvBlk 0] =
          .ok (stFinal, .ptr 0 0) := by
        rw [gmr_runUnit_eq_runDef (rangesArg := rangesArg)
          (argcArg := argcArg) (argvBlk := argvBlk) hsel hframes0]
        exact hdefG
      exact ⟨stFinal, .ptr 0 0, hunitRun, ⟨0, 0, rfl⟩⟩


/-! ## `verify_ranges` all-input totality -/

private def vrfBody : TStmt :=
(.block [(.decl [("mapping", (.ptr (.record "map_range" 24 8)), (none : Option TInit))]), (.decl [("idx", .i32, (none : Option TInit))]), (.expr (.assign .assign (.ident "mapping" .local (.ptr (.record "map_range" 24 8))) (.ident "mappings" .local (.ptr (.record "map_range" 24 8))) (.ptr (.record "map_range" 24 8)))), (.forLoop (some (.expr (.assign .assign (.ident "idx" .local .i32) (.intConst (0) .i32) .i32))) (some (.binary .lt (.ident "idx" .local .i32) (.ident "ranges" .local .i32) .i32)) (some (.comma (.postIncr (.ident "idx" .local .i32) .i32) (.postIncr (.ident "mapping" .local (.ptr (.record "map_range" 24 8))) (.ptr (.record "map_range" 24 8))) (.ptr (.record "map_range" 24 8)))) (.block [(.ifThen (.unary .not (.call (.ident "verify_range" .func (.func .u8 [(.ptr (.record "passwd" 48 8)), (.ptr (.record "map_range" 24 8))] false)) [(.ident "pw" .local (.ptr (.record "passwd" 48 8))), (.ident "mapping" .local (.ptr (.record "map_range" 24 8)))] .direct .u8) .i32) (.block [(.expr (.call (.ident "fprintf" .libFunc (.func .i32 [(.ptr .void), (.ptr .void)] true)) [(.ident "stderr" .global (.ptr (.opaque "_IO_FILE"))), (.strLit 4 (.array .i8 50)), (.ident "Prog" .global (.array .i8 10)), (.memberPtr (.ident "mapping" .local (.ptr (.record "map_range" 24 8))) "map_range" "upper" 0 none none .u64), (.binary .add (.memberPtr (.ident "mapping" .local (.ptr (.record "map_range" 24 8))) "map_range" "upper" 0 none none .u64) (.memberPtr (.ident "mapping" .local (.ptr (.record "map_range" 24 8))) "map_range" "count" 16 none none .u64) .u64), (.memberPtr (.ident "mapping" .local (.ptr (.record "map_range" 24 8))) "map_range" "lower" 8 none none .u64), (.binary .add (.memberPtr (.ident "mapping" .local (.ptr (.record "map_range" 24 8))) "map_range" "lower" 8 none none .u64) (.memberPtr (.ident "mapping" .local (.ptr (.record "map_range" 24 8))) "map_range" "count" 16 none none .u64) .u64)] .direct .i32)), (.expr (.call (.ident "exit" .libFunc (.func .void [.u64] false)) [(.intConst (1) .i32)] .direct .void))]) (none : Option TStmt))]))])

private def vrfFunc : FuncRef where
  name := "verify_ranges"
  unit := "newuidmap"
  ret := .void
  params := [("pw", .ptr (.record "passwd" 48 8)), ("ranges", .i32),
    ("mappings", .ptr (.record "map_range" 24 8))]
  variadic := false
  body := vrfBody
  static := true
  addr := .ptr (funcBlockBase + 3) 0

private def vrfFrame (b : Block) : Frame where
  func := "verify_ranges"
  unit := "newuidmap"
  block := b
  retSlot := 0
  retTy := .void
  locals := [("pw", { off := 8, ty := .ptr (.record "passwd" 48 8) }),
    ("ranges", { off := 16, ty := .i32 }),
    ("mappings", { off := 24, ty := .ptr (.record "map_range" 24 8) })]
  variadic := []
  scopes := []
  cursor := 32

private theorem vrf_pinned_lookup :
    pinnedCtx.funcOf? "newuidmap" "verify_ranges" = some vrfFunc := by rfl

private theorem vrf_pinned_entry :
    PinnedEntry pinnedCtx "newuidmap" "verify_ranges" = some vrfFunc := by rfl

private def vrfCode : List Instr :=
  match compileBody [vrfBody] with
  | .ok c => c
  | .error _ => []

private theorem vrf_compile : compileBody [vrfBody] = .ok vrfCode := by rfl
private theorem vrf_code_length : vrfCode.length = 22 := by rfl

private theorem vrf_slot_layout :
    slotLayout 8 vrfFunc.params =
      ([("pw", { off := 8, ty := .ptr (.record "passwd" 48 8) }),
        ("ranges", { off := 16, ty := .i32 }),
        ("mappings", { off := 24, ty := .ptr (.record "map_range" 24 8) })], 32) := by rfl

private theorem vrf_frame_size (ctx : ExecCtx) :
    frameSizeWith (fun ty init => ctx.initExtent (some "newuidmap") ty init) 32
      vrfFunc.body = 44 := by
  simp [vrfFunc, vrfBody, frameSizeWith, frameMaxWith, layoutFuel, ExecCtx.initExtent,
    stmtWeight, blockWeight, declWeight, initWeight, exprWeight, initListWeight,
    exprListWeight, stmtLayoutWith, blockLayoutWith, declLayoutWith, exprLayoutWith,
    argsLayoutWith, initLayoutWith, initsLayoutWith, alignTo, alignUp, FrameLayout.at,
    CTy.alignOf, CTy.sizeOf]


/-! ### verify_ranges structural, entry and loop lemmas -/

private theorem vrf_chunk_size_pos (c : Chunk) : 0 < c.size := by
  cases c <;> simp [Chunk.size]

private theorem vrf_loadScalar_bounds {obj : ObjMem} {r : Ref} {t : OTy} {v : Val}
    (h : loadScalar obj r t = .ok v) :
    ∃ blk : Alloc, obj.mem.blocks r.block = some blk ∧ r.off < blk.size := by
  unfold loadScalar at h
  cases hc : chunkOf? t with
  | none => simp [hc] at h
  | some c =>
      rw [hc] at h
      unfold Mem.load at h
      cases hb : obj.mem.blocks r.block with
      | none => simp [hb] at h
      | some blk =>
          by_cases hbound : r.off + c.size > blk.size
          · simp [hb, hbound] at h
          · have hsize : 0 < c.size := vrf_chunk_size_pos c
            have hle : r.off + c.size ≤ blk.size := Nat.le_of_not_gt hbound
            have hlt : r.off < blk.size :=
              Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hsize) hle
            exact ⟨blk, rfl, hlt⟩

private theorem vrf_cstring_block {m : Mem} {b : Block} {o : Offset} {s : List UInt8}
    (h : CStringAt m b o s) : ∃ blk : Alloc, m.blocks b = some blk ∧ o + s.length < blk.size := by
  have hcell : m.cell? b (o + s.length) = some (.byte 0) := by
    unfold CStringAt CStringAtB at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.2
  unfold Mem.cell? at hcell
  cases hb : m.blocks b with
  | none => simp [hb] at hcell
  | some blk =>
      by_cases hlt : o + s.length < blk.size
      · exact ⟨blk, rfl, hlt⟩
      · simp [hb, hlt] at hcell

private theorem vrf_global_load_bounds {st : WState} {g : Global} {b : Block} {o : Offset}
    (h : loadScalar st.obj { block := g.block, off := g.off } (.ptr .void) = .ok (.ptr b o)) :
    ∃ blk : Alloc, st.obj.mem.blocks g.block = some blk ∧ g.off < blk.size :=
  vrf_loadScalar_bounds h

private theorem vrf_storeSlot44_shape
    (st : WState) (b : Block) (off : Offset) (t : OTy) (c : Chunk) (v : Val)
    (blk : Alloc) (hsize : blk.size = 44) (hwr : blk.writable = fun _ => true)
    (hc : chunkOf? t = some c)
    (hblk : st.obj.mem.blocks b = some blk)
    (hbound : off + c.size ≤ 44) (halign : off % c.align = 0) :
    ∃ obj', storeScalar st.obj { block := b, off := off } t v = .ok obj' ∧
      obj'.mem.next = st.obj.mem.next ∧
      (∀ x, x ≠ b → obj'.mem.blocks x = st.obj.mem.blocks x) ∧
      ∃ blk', obj'.mem.blocks b = some blk' ∧ blk'.size = 44 ∧
        blk'.writable = fun _ => true := by
  have hbound' : off + c.size ≤ blk.size := by rw [hsize]; exact hbound
  have hw : blk.canWrite off c.size = true := by
    simp [Alloc.canWrite, hwr]
  obtain ⟨obj', hstore, hother, hnext⟩ :=
    totality_storeScalar_ok_of (m := st.obj) (r := { block := b, off := off })
      (t := t) (v := v) hc hblk hbound' halign hw
  obtain ⟨blk0, c0, hblk0, blk', hblk', hsize', hwr'⟩ :=
    totality_storeScalar_block_shape hstore
  have hblk0eq : blk0 = blk := Option.some.inj (hblk0.symm.trans hblk)
  subst hblk0eq
  exact ⟨obj', hstore, hnext, hother, blk', hblk',
    by rw [hsize', hsize], by rw [hwr', hwr]⟩

private theorem vrf_openFrame (ctx : ExecCtx) (st : WState)
    (pw : Val) (rangesArg : Int) (mapsBlk : Block) (mapsOff : Offset)
    (hloR : -((2 : Int) ^ 31) ≤ rangesArg) (hhiR : rangesArg < (2 : Int) ^ 31)
    (hptr : ∃ pb po, pw = .ptr pb po) :
    ∃ st',
      openFrame ctx vrfFunc [pw, .int rangesArg, .ptr mapsBlk mapsOff] st =
        .ok (st', vrfFrame st.obj.mem.next) ∧
      TotalityShape st st' ∧
      (∃ blk : Alloc, st'.obj.mem.blocks st.obj.mem.next = some blk ∧
        blk.size = 44 ∧ blk.writable = fun _ => true) ∧
      loadScalar st'.obj { block := st.obj.mem.next, off := 8 }
        (.ptr (.record "passwd" 48 8)) = .ok pw ∧
      loadScalar st'.obj { block := st.obj.mem.next, off := 16 } .i32 =
        .ok (.int rangesArg) ∧
      loadScalar st'.obj { block := st.obj.mem.next, off := 24 }
        (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapsBlk mapsOff) := by
  obtain ⟨pb, po, rfl⟩ := hptr
  let b : Block := st.obj.mem.next
  let st0 : WState := st.setObj { st.obj with mem := (Mem.alloc st.obj.mem 44).1 }
  have hblk0 : st0.obj.mem.blocks b = some (Alloc.fresh 44) := by
    simp [st0, b, WState.setObj, Mem.alloc]
  obtain ⟨obj1, hstore1, blk1, hblk1, hsize1, hwr1, hother1, hnext1⟩ :=
    totality_storeAtObj_scalar_succeeds (obj := st0.obj)
      (r := { block := b, off := 8 }) (ty := .ptr (.record "passwd" 48 8))
      (v := .ptr pb po) (t := .ptr (.record "passwd" 48 8)) (c := .ptr)
      (blk := Alloc.fresh 44)
      rfl rfl rfl hblk0 rfl
      (by change (8 : Nat) + 8 ≤ 44; decide)
      (by change (8 : Nat) % 8 = 0; decide)
  have hsize1' : blk1.size = 44 := by simpa [Alloc.fresh] using hsize1
  have hwr1' : blk1.writable = fun _ => true := by simpa [Alloc.fresh] using hwr1
  let st1 : WState := st0.setObj obj1
  obtain ⟨obj2, hstore2, blk2, hblk2, hsize2, hwr2, hother2, hnext2⟩ :=
    totality_storeAtObj_scalar_succeeds (obj := st1.obj)
      (r := { block := b, off := 16 }) (ty := .i32)
      (v := .int (Val.normalize 32 rangesArg))
      (t := .i32) (c := .i32) (blk := blk1)
      rfl rfl rfl hblk1 hwr1'
      (by rw [hsize1']; change (16 : Nat) + 4 ≤ 44; decide)
      (by change (16 : Nat) % 4 = 0; decide)
  have hsize2' : blk2.size = 44 := by rw [hsize2]; exact hsize1'
  have hwr2' : blk2.writable = fun _ => true := by rw [hwr2]; exact hwr1'
  let st2 : WState := st1.setObj obj2
  obtain ⟨obj3, hstore3, blk3, hblk3, hsize3, hwr3, hother3, hnext3⟩ :=
    totality_storeAtObj_scalar_succeeds (obj := st2.obj)
      (r := { block := b, off := 24 }) (ty := .ptr (.record "map_range" 24 8))
      (v := .ptr mapsBlk mapsOff)
      (t := .ptr (.record "map_range" 24 8)) (c := .ptr) (blk := blk2)
      rfl rfl rfl hblk2 hwr2'
      (by rw [hsize2']; change (24 : Nat) + 8 ≤ 44; decide)
      (by change (24 : Nat) % 8 = 0; decide)
  have hsize3' : blk3.size = 44 := by rw [hsize3]; exact hsize2'
  have hwr3' : blk3.writable = fun _ => true := by rw [hwr3]; exact hwr2'
  let st3 : WState := st2.setObj obj3
  have hbind3 : Sealean.C.Source.Admission.bindParams b
      [("mappings", { off := 24, ty := .ptr (.record "map_range" 24 8) })]
      [.ptr mapsBlk mapsOff] st2 = .ok st3 :=
    totality_bindParams_step b st2 "mappings"
      { off := 24, ty := .ptr (.record "map_range" 24 8) } []
      (.ptr mapsBlk mapsOff) [] (.ptr mapsBlk mapsOff) obj3 st3 rfl hstore3 rfl
  have hbind2 : Sealean.C.Source.Admission.bindParams b
      [("ranges", { off := 16, ty := .i32 }),
       ("mappings", { off := 24, ty := .ptr (.record "map_range" 24 8) })]
      [.int rangesArg, .ptr mapsBlk mapsOff] st1 = .ok st3 :=
    totality_bindParams_step b st1 "ranges" { off := 16, ty := .i32 }
      [("mappings", { off := 24, ty := .ptr (.record "map_range" 24 8) })]
      (.int rangesArg) [.ptr mapsBlk mapsOff]
      (.int (Val.normalize 32 rangesArg)) obj2 st3 rfl hstore2 hbind3
  have hbind1 : Sealean.C.Source.Admission.bindParams b
      [("pw", { off := 8, ty := .ptr (.record "passwd" 48 8) }),
       ("ranges", { off := 16, ty := .i32 }),
       ("mappings", { off := 24, ty := .ptr (.record "map_range" 24 8) })]
      [.ptr pb po, .int rangesArg, .ptr mapsBlk mapsOff] st0 = .ok st3 :=
    totality_bindParams_step b st0 "pw" { off := 8, ty := .ptr (.record "passwd" 48 8) }
      [("ranges", { off := 16, ty := .i32 }),
       ("mappings", { off := 24, ty := .ptr (.record "map_range" 24 8) })]
      (.ptr pb po) [.int rangesArg, .ptr mapsBlk mapsOff]
      (.ptr pb po) obj1 st3 rfl hstore1 hbind2
  have hopen : openFrame ctx vrfFunc [.ptr pb po, .int rangesArg, .ptr mapsBlk mapsOff] st =
      .ok (st3, vrfFrame b) := by
    unfold openFrame
    rw [show retReserve vrfFunc.ret = 8 by rfl]
    rw [vrf_slot_layout]
    dsimp only
    rw [show vrfFunc.unit = "newuidmap" from rfl]
    rw [vrf_frame_size ctx]
    have hbind1' : Sealean.C.Source.Admission.bindParams (st.obj.mem.alloc 44).snd
        [("pw", { off := 8, ty := .ptr (.record "passwd" 48 8) }),
         ("ranges", { off := 16, ty := .i32 }),
         ("mappings", { off := 24, ty := .ptr (.record "map_range" 24 8) })]
        [.ptr pb po, .int rangesArg, .ptr mapsBlk mapsOff]
        (st.setObj { st.obj with mem := (st.obj.mem.alloc 44).fst }) = .ok st3 := by
      simpa [b, st0, Mem.alloc, WState.setObj] using hbind1
    rw [hbind1']
    simp only [vrfFunc, vrfFrame]
    have hblock : (st.obj.mem.alloc 44).snd = st.obj.mem.next := rfl
    have hvariadic : List.drop
        [("pw", CTy.ptr (CTy.record "passwd" 48 8)), ("ranges", CTy.i32),
         ("mappings", CTy.ptr (CTy.record "map_range" 24 8))].length
        [Val.ptr pb po, Val.int rangesArg, Val.ptr mapsBlk mapsOff] = [] := by
      rw [show [("pw", CTy.ptr (CTy.record "passwd" 48 8)), ("ranges", CTy.i32),
         ("mappings", CTy.ptr (CTy.record "map_range" 24 8))].length = 3 from rfl]
      rfl
    rw [hblock, hvariadic]
  have hshape : TotalityShape st st3 := by
    have hnextAll : st3.obj.mem.next = st.obj.mem.next + 1 := by
      simp only [st3, st2, st1, st0, WState.setObj, b, hnext3, hnext2, hnext1]
      simp [Mem.alloc]
    have hotherAll : ∀ x, x ≠ b → st3.obj.mem.blocks x = st0.obj.mem.blocks x := by
      intro x hx
      calc st3.obj.mem.blocks x = st2.obj.mem.blocks x := hother3 x hx
        _ = st1.obj.mem.blocks x := hother2 x hx
        _ = st0.obj.mem.blocks x := hother1 x hx
    refine ⟨?_, ?_, ?_, ?_, ?_, hnextAll, ?_, ?_⟩
    · simp only [st3, st2, st1, st0, WState.setObj]
    · simp only [st3, st2, st1, st0, WState.setObj]
    · simp only [st3, st2, st1, st0, WState.setObj]
    · simp only [st3, st2, st1, st0, WState.setObj]
    · simp only [st3, st2, st1, st0, WState.setObj]
    · intro x hx
      have hxb : x ≠ b := by
        intro hEq
        rw [hEq] at hx
        exact Nat.lt_irrefl _ hx
      rw [hotherAll x hxb]
      simp [st0, WState.setObj, b, Mem.alloc, hxb]
    · intro x hx
      have hxb : x ≠ b := by
        intro hEq
        have hle : st.obj.mem.next + 1 ≤ st.obj.mem.next := by
          rw [hEq] at hx
          simpa [hnextAll, b] using hx
        exact (Nat.not_succ_le_self _) hle
      rw [hotherAll x hxb]
      simp [st0, WState.setObj, b, Mem.alloc, hxb]
  have hblkAt : st3.obj.mem.blocks b = some blk3 := by
    simpa [st3, st2, st1, WState.setObj, b] using hblk3
  have hblkFinal : ∃ blk : Alloc, st3.obj.mem.blocks b = some blk ∧
      blk.size = 44 ∧ blk.writable = fun _ => true :=
    ⟨blk3, hblkAt, hsize3', hwr3'⟩
  have hstore1_sc : storeScalar st0.obj { block := b, off := 8 }
      (.ptr (.record "passwd" 48 8)) (.ptr pb po) = .ok obj1 :=
    storeAtObj_eq_storeScalar (ty := .ptr (.record "passwd" 48 8))
      (t := .ptr (.record "passwd" 48 8)) rfl rfl hstore1
  have hstore2_sc : storeScalar st1.obj { block := b, off := 16 } .i32
      (.int (Val.normalize 32 rangesArg)) = .ok obj2 :=
    storeAtObj_eq_storeScalar (ty := .i32) (t := .i32) rfl rfl hstore2
  have hstore3_sc : storeScalar st2.obj { block := b, off := 24 }
      (.ptr (.record "map_range" 24 8)) (.ptr mapsBlk mapsOff) = .ok obj3 :=
    storeAtObj_eq_storeScalar (ty := .ptr (.record "map_range" 24 8))
      (t := .ptr (.record "map_range" 24 8)) rfl rfl hstore3
  have hloadP1 : loadScalar obj1 { block := b, off := 8 }
      (.ptr (.record "passwd" 48 8)) = .ok (.ptr pb po) :=
    storeAtObj_ptr_load (rty := .ptr (.record "passwd" 48 8))
      (u := .record "passwd" 48 8) (b := pb) (o := po)
      rfl rfl rfl (totality_canonical_ptr (.record "passwd" 48 8) pb po) hstore1
  have hloadP2 : loadScalar obj2 { block := b, off := 8 }
      (.ptr (.record "passwd" 48 8)) = .ok (.ptr pb po) := by
    have h := loadScalar_store_disjoint hstore2_sc
      (r' := { block := b, off := 8 }) (t' := .ptr (.record "passwd" 48 8))
      (c' := .ptr) (c := .i32) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    exact h.trans hloadP1
  have hloadP3 : loadScalar obj3 { block := b, off := 8 }
      (.ptr (.record "passwd" 48 8)) = .ok (.ptr pb po) := by
    have h := loadScalar_store_disjoint hstore3_sc
      (r' := { block := b, off := 8 }) (t' := .ptr (.record "passwd" 48 8))
      (c' := .ptr) (c := .ptr) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    exact h.trans hloadP2
  have hloadR2 : loadScalar obj2 { block := b, off := 16 } .i32 = .ok (.int rangesArg) :=
    storeAtObj_i32_load hloR hhiR hstore2
  have hloadR3 : loadScalar obj3 { block := b, off := 16 } .i32 = .ok (.int rangesArg) := by
    have h := loadScalar_store_disjoint hstore3_sc
      (r' := { block := b, off := 16 }) (t' := .i32)
      (c' := .i32) (c := .ptr) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    exact h.trans hloadR2
  have hloadM3 : loadScalar obj3 { block := b, off := 24 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapsBlk mapsOff) :=
    storeAtObj_ptr_load (rty := .ptr (.record "map_range" 24 8))
      (u := .record "map_range" 24 8) (b := mapsBlk) (o := mapsOff)
      rfl rfl rfl (totality_canonical_ptr (.record "map_range" 24 8) mapsBlk mapsOff) hstore3
  refine ⟨st3, hopen, hshape, hblkFinal, ?_, ?_, ?_⟩
  · have h1 : loadScalar st3.obj { block := b, off := 8 }
        (.ptr (.record "passwd" 48 8)) =
        loadScalar obj3 { block := b, off := 8 } (.ptr (.record "passwd" 48 8)) := by rfl
    rw [h1, hloadP3]
  · have h1 : loadScalar st3.obj { block := b, off := 16 } .i32 =
        loadScalar obj3 { block := b, off := 16 } .i32 := by rfl
    rw [h1, hloadR3]
  · have h1 : loadScalar st3.obj { block := b, off := 24 }
        (.ptr (.record "map_range" 24 8)) =
        loadScalar obj3 { block := b, off := 24 } (.ptr (.record "map_range" 24 8)) := by rfl
    rw [h1, hloadM3]

private theorem vrfFrame_witness (st : WState) (b : Block) (blk : Alloc)
    (hblk : st.obj.mem.blocks b = some blk)
    (hsize : blk.size = 44) (hwr : blk.writable = fun _ => true) :
    ∃ blk' : Alloc, st.obj.mem.blocks (vrfFrame b).block = some blk' ∧
      blk'.canWrite 0 blk'.size = true ∧ (vrfFrame b).cursor ≤ blk'.size ∧
      (vrfFrame b).retSlot + 8 ≤ blk'.size ∧
      (∀ p ∈ (vrfFrame b).locals, p.2.off + p.2.ty.sizeOf ≤ blk'.size) ∧
      (∀ sc ∈ (vrfFrame b).scopes, ∀ p ∈ sc.1,
        p.2.off + p.2.ty.sizeOf ≤ blk'.size) := by
  refine ⟨blk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [vrfFrame] using hblk
  · unfold Alloc.canWrite
    simp [hsize, hwr]
  · show (32 : Nat) ≤ blk.size
    rw [hsize]; decide
  · show (0 : Nat) + 8 ≤ blk.size
    rw [hsize]; decide
  · intro p hp
    simp [vrfFrame] at hp
    rcases hp with rfl | rfl | rfl <;> (rw [hsize]; simp [CTy.sizeOf])
  · intro sc hs
    simp [vrfFrame] at hs

private theorem vrf_runtimeStart
    (ctx : ExecCtx) (st0 st1 : WState) (blk : Alloc)
    (hrt0 : PinnedRuntimeInvariant ctx st0)
    (hframes0 : st0.frames = [])
    (hshape : TotalityShape st0 st1)
    (hblk : st1.obj.mem.blocks st0.obj.mem.next = some blk)
    (hsize44 : blk.size = 44)
    (hwr44 : blk.writable = fun _ => true) :
    PinnedRuntimeInvariant ctx
      { st1 with frames := vrfFrame st0.obj.mem.next :: st1.frames } := by
  rcases hshape with ⟨hframes1, hunit1, hglobals1, hstrings1, hworld1, hnext1,
    hold1, hhigh1⟩
  have hmem1 : PinnedMemProfile st1.obj.mem := by
    refine gmr_memProfile_next_succ hrt0.1 hnext1 ?_ ?_
    · intro b hb
      exact hold1 b hb
    · intro b hb
      exact hhigh1 b (by rw [hnext1]; exact hb)
  have hwf0 : st0.world.wellFormedB = true := hrt0.2.2.1
  have hpos1 : 0 < st1.obj.mem.next := hmem1.2.1
  have hfresh1 : st1.obj.mem.blocks st1.obj.mem.next = none := by
    rcases hmem1 with ⟨_, _, _, _, _, hhigh, _⟩
    exact hhigh st1.obj.mem.next (Nat.le_refl _)
  have hwf1 : st1.world.wellFormedB = true := by
    have hw : st1.world = { st0.world with mem := st1.obj.mem } := hworld1
    rw [hw]
    exact totality_wellFormedB_update_mem hwf0 hpos1 hfresh1
  have hwm1 : st1.world.mem = st1.obj.mem := by
    have hw : st1.world = { st0.world with mem := st1.obj.mem } := hworld1
    simpa [hw]
  have hrt1 : PinnedRuntimeInvariant ctx st1 :=
    gmr_runtimeInvariant_above_next hrt0 hmem1 hwf1 hwm1
      hframes1 hunit1 hglobals1 hstrings1
      (by rw [hnext1]; exact Nat.le_add_right _ 1)
      (fun b hb => hold1 b hb)
  refine gmr_runtimeInvariant_pushFrame hrt1 ?_
  exact vrfFrame_witness st1 st0.obj.mem.next blk hblk hsize44 hwr44

private structure VrfEntry3 (ctx : ExecCtx) (rangesArg : Int) (pw : Val)
    (mapsBlk : Block) (mapsOff : Offset) (fr : Frame) (rest : List Frame)
    (st : WState) : Prop where
  frames : st.frames = fr :: rest
  unit : fr.unit = "newuidmap"
  cursor : fr.cursor = 44
  scopes : fr.scopes.length = 1
  runtime : PinnedRuntimeInvariant ctx st
  frameShape : ∃ blk : Alloc, st.obj.mem.blocks fr.block = some blk ∧
    blk.size = 44 ∧ blk.writable = (fun _ => true)
  frameNeErrno : fr.block ≠ Sealean.Extern.errnoBlock
  frameNeGlob : ∀ g ∈ st.globals, g.block ≠ fr.block
  frameNeStr : ∀ p ∈ st.strings, p.2 ≠ fr.block
  locPw : fr.local? "pw" = some { off := 8, ty := .ptr (.record "passwd" 48 8) }
  locRanges : fr.local? "ranges" = some { off := 16, ty := .i32 }
  locMappings : fr.local? "mappings" =
    some { off := 24, ty := .ptr (.record "map_range" 24 8) }
  locMapping : fr.local? "mapping" =
    some { off := 32, ty := .ptr (.record "map_range" 24 8) }
  locIdx : fr.local? "idx" = some { off := 40, ty := .i32 }
  loadPw : loadScalar st.obj { block := fr.block, off := 8 }
    (.ptr (.record "passwd" 48 8)) = .ok pw
  loadRanges : loadScalar st.obj { block := fr.block, off := 16 } .i32 =
    .ok (.int rangesArg)
  loadMappings : loadScalar st.obj { block := fr.block, off := 24 }
    (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapsBlk mapsOff)

private theorem vrf_prefix3
    (ctx : ExecCtx) (o : ExternOracle) (rangesArg : Int) (pw : Val)
    (mapsBlk : Block) (mapsOff : Offset)
    (st0 st1 : WState) (blk : Alloc) (D F : Nat)
    (hopen : openFrame ctx vrfFunc [pw, .int rangesArg, .ptr mapsBlk mapsOff] st0 =
      .ok (st1, vrfFrame st0.obj.mem.next))
    (hrt0 : PinnedRuntimeInvariant ctx st0)
    (hframes0 : st0.frames = [])
    (hshape : TotalityShape st0 st1)
    (hblk : st1.obj.mem.blocks st0.obj.mem.next = some blk)
    (hsize44 : blk.size = 44)
    (hwr44 : blk.writable = fun _ => true)
    (hloadPw1 : loadScalar st1.obj { block := st0.obj.mem.next, off := 8 }
      (.ptr (.record "passwd" 48 8)) = .ok pw)
    (hloadR1 : loadScalar st1.obj { block := st0.obj.mem.next, off := 16 } .i32 =
      .ok (.int rangesArg))
    (hloadM1 : loadScalar st1.obj { block := st0.obj.mem.next, off := 24 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapsBlk mapsOff)) :
    ∃ (st2 : WState) (fr2 : Frame),
      VrfEntry3 ctx rangesArg pw mapsBlk mapsOff fr2 st1.frames st2 ∧
      fr2.block = st0.obj.mem.next ∧ st2.obj = st1.obj ∧
      runInstrsWith ctx o (machineAt ctx o D) (F + 3) vrfCode 0 none
          { st1 with frames := vrfFrame st0.obj.mem.next :: st1.frames } =
        runInstrsWith ctx o (machineAt ctx o D) F vrfCode 3 none st2 := by
  let b := st0.obj.mem.next
  let ptrTy : CTy := .ptr (.record "map_range" 24 8)
  let fr0 := vrfFrame b
  let stS : WState := { st1 with frames := fr0 :: st1.frames }
  let pushFun : Frame → Frame := fun f =>
    { f with scopes := (f.locals, f.cursor) :: f.scopes }
  let fr1 : Frame := pushFun fr0
  let st1' : WState := updateTop stS pushFun
  have hframe1' : st1'.frames.head? = some fr1 := by
    simp [st1', updateTop, stS, fr0, fr1, pushFun]
  have hcur1' : st1'.currentUnit = some "newuidmap" := by
    simp [WState.currentUnit, st1', updateTop, stS, fr0, fr1, pushFun, vrfFrame]
  have hblk1' : st1'.obj.mem.block? fr1.block = some blk := by
    show st1'.obj.mem.blocks fr1.block = some blk
    simpa [st1', updateTop, stS, fr0, fr1, pushFun, vrfFrame, b] using hblk
  let lvMapping : LocalVal := { off := 32, ty := ptrTy }
  let fr2 : Frame := { fr1 with cursor := 40, locals := ("mapping", lvMapping) :: fr1.locals }
  have hstep1 : runInstrsWith ctx o (machineAt ctx o D) (F + 2)
      vrfCode 1 none st1' =
      runInstrsWith ctx o (machineAt ctx o D) (F + 1) vrfCode 2 none
        (st1'.setTop fr2) := by
    have hbound1 : alignTo fr1.cursor ptrTy.alignOf +
        ctx.initExtent st1'.currentUnit ptrTy none ≤ blk.size := by
      rw [hsize44]
      simp [hcur1', fr1, fr0, pushFun, vrfFrame, alignTo, CTy.alignOf,
        ExecCtx.initExtent, CTy.sizeOf, alignUp, ptrTy]
    have h := gmr_run_decl_none ctx o (machineAt ctx o D) (F + 1)
      vrfCode 1 none st1' "mapping" ptrTy
      fr1 blk (by rfl) hframe1' hblk1' hbound1
    have hfrEq : { fr1 with
        cursor := alignTo fr1.cursor ptrTy.alignOf +
          ctx.initExtent st1'.currentUnit ptrTy none,
        locals := ("mapping", ({ off := alignTo fr1.cursor ptrTy.alignOf, ty := ptrTy } : LocalVal)) ::
          fr1.locals } = fr2 := by
      simp [hcur1', fr2, lvMapping, fr1, fr0, pushFun, vrfFrame, alignTo,
        CTy.alignOf, ExecCtx.initExtent, CTy.sizeOf, alignUp, ptrTy]
    rw [hfrEq] at h
    exact h
  let st2' : WState := st1'.setTop fr2
  have hcur2' : st2'.currentUnit = some "newuidmap" := by
    simp [WState.currentUnit, st2', WState.setTop, st1', updateTop, stS,
      fr0, fr1, fr2, pushFun, vrfFrame]
  let i32Ty : CTy := .i32
  let lvIdx : LocalVal := { off := 40, ty := i32Ty }
  let fr3 : Frame := { fr2 with cursor := alignTo fr2.cursor i32Ty.alignOf + ctx.initExtent st2'.currentUnit i32Ty none, locals := ("idx", lvIdx) :: fr2.locals }
  have hframe2' : st2'.frames.head? = some fr2 := by
    simp [st2', WState.setTop, st1', updateTop, stS, fr0, fr1, fr2, pushFun]
  have hblk2' : st2'.obj.mem.block? fr2.block = some blk := by
    show st2'.obj.mem.blocks fr2.block = some blk
    simpa [st2', WState.setTop, st1', updateTop, stS, fr0, fr1, fr2, pushFun, vrfFrame, b]
      using hblk
  have hstep2 : runInstrsWith ctx o (machineAt ctx o D) (F + 1)
      vrfCode 2 none st2' =
      runInstrsWith ctx o (machineAt ctx o D) F vrfCode 3 none
        (st2'.setTop fr3) := by
    have hbound2 : alignTo fr2.cursor i32Ty.alignOf +
        ctx.initExtent st2'.currentUnit i32Ty none ≤ blk.size := by
      rw [hsize44]
      simp [hcur2', fr2, fr1, fr0, pushFun, vrfFrame, alignTo, CTy.alignOf,
        ExecCtx.initExtent, CTy.sizeOf, alignUp, i32Ty]
    have h := gmr_run_decl_none ctx o (machineAt ctx o D) F
      vrfCode 2 none st2' "idx" i32Ty
      fr2 blk (by rfl) hframe2' hblk2' hbound2
    have hfrEq : { fr2 with
        cursor := alignTo fr2.cursor i32Ty.alignOf +
          ctx.initExtent st2'.currentUnit i32Ty none,
        locals := ("idx", ({ off := alignTo fr2.cursor i32Ty.alignOf, ty := i32Ty } : LocalVal)) ::
          fr2.locals } = fr3 := by
      simp [hcur2', fr3, lvIdx, fr2, fr1, fr0, pushFun, vrfFrame, alignTo,
        CTy.alignOf, ExecCtx.initExtent, CTy.sizeOf, alignUp, i32Ty]
    rw [hfrEq] at h
    exact h
  let st3 : WState := st2'.setTop fr3
  have hstep0 : runInstrsWith ctx o (machineAt ctx o D) (F + 3)
      vrfCode 0 none stS =
      runInstrsWith ctx o (machineAt ctx o D) (F + 2) vrfCode 1 none st1' := by
    have h := gmr_run_enterScope ctx o (machineAt ctx o D) (F + 2)
      vrfCode 0 none stS (by rfl)
    simpa [st1', pushFun] using h
  have hst3Obj : st3.obj = st1.obj := by
    simp [st3, st2', st1', WState.setTop, updateTop, stS]
  rcases hshape with ⟨hframes1, hunit1, hglobals1, hstrings1, hworld1, hnext1,
    hold1, hhigh1⟩
  have hmem1 : PinnedMemProfile st1.obj.mem := by
    refine gmr_memProfile_next_succ hrt0.1 hnext1 ?_ ?_
    · intro x hx; exact hold1 x hx
    · intro x hx; exact hhigh1 x (by rw [hnext1]; exact hx)
  have hwf0 : st0.world.wellFormedB = true := hrt0.2.2.1
  have hpos1 : 0 < st1.obj.mem.next := hmem1.2.1
  have hfresh1 : st1.obj.mem.blocks st1.obj.mem.next = none := by
    rcases hmem1 with ⟨_, _, _, _, _, hhigh, _⟩
    exact hhigh st1.obj.mem.next (Nat.le_refl _)
  have hwf1 : st1.world.wellFormedB = true := by
    have hw : st1.world = { st0.world with mem := st1.obj.mem } := hworld1
    rw [hw]
    exact totality_wellFormedB_update_mem hwf0 hpos1 hfresh1
  have hwm1 : st1.world.mem = st1.obj.mem := by
    have hw : st1.world = { st0.world with mem := st1.obj.mem } := hworld1
    simpa [hw]
  have hrt1 : PinnedRuntimeInvariant ctx st1 :=
    gmr_runtimeInvariant_above_next hrt0 hmem1 hwf1 hwm1
      hframes1 hunit1 hglobals1 hstrings1
      (by rw [hnext1]; exact Nat.le_add_right _ 1)
      (fun x hx => hold1 x hx)
  have hfr3w : ∃ blkW : Alloc, st3.obj.mem.blocks fr3.block = some blkW ∧
      blkW.canWrite 0 blkW.size = true ∧ fr3.cursor ≤ blkW.size ∧
      fr3.retSlot + 8 ≤ blkW.size ∧
      (∀ p ∈ fr3.locals, p.2.off + p.2.ty.sizeOf ≤ blkW.size) ∧
      (∀ sc ∈ fr3.scopes, ∀ p ∈ sc.1, p.2.off + p.2.ty.sizeOf ≤ blkW.size) := by
    refine ⟨blk, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show st3.obj.mem.blocks fr3.block = some blk
      rw [hst3Obj]; exact hblk
    · unfold Alloc.canWrite; simp [hsize44, hwr44]
    · show fr3.cursor ≤ blk.size
      rw [show fr3.cursor = 44 by simp [fr3, fr2, fr1, fr0, pushFun, vrfFrame,
        alignTo, CTy.alignOf, ExecCtx.initExtent, CTy.sizeOf, alignUp, ptrTy, i32Ty, hcur2']]
      rw [hsize44]; decide
    · show (0 : Nat) + 8 ≤ blk.size
      rw [hsize44]; decide
    · intro p hp
      simp [fr3, fr2, fr1, fr0, pushFun, lvMapping, lvIdx, vrfFrame, ptrTy, i32Ty] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> (rw [hsize44]; simp [CTy.sizeOf])
    · intro sc hs
      simp [fr3, fr2, fr1, fr0, pushFun, vrfFrame] at hs
      rcases hs with rfl
      intro p hp
      simp [fr1, fr0, pushFun, vrfFrame] at hp
      rcases hp with rfl | rfl | rfl <;> (rw [hsize44]; simp [CTy.sizeOf])
  have hrt3 : PinnedRuntimeInvariant ctx st3 := by
    have h := gmr_runtimeInvariant_pushFrame hrt1 hfr3w
    have hEq : st3 = { st1 with frames := fr3 :: st1.frames } := by
      simp [st3, st2', st1', WState.setTop, updateTop, stS, fr0, fr1, fr2, fr3, pushFun]
    rw [hEq]; exact h
  have hshape3 : ∃ blkW : Alloc, st3.obj.mem.blocks fr3.block = some blkW ∧
      blkW.size = 44 ∧ blkW.writable = (fun _ => true) := by
    refine ⟨blk, ?_, hsize44, hwr44⟩
    show st3.obj.mem.blocks fr3.block = some blk
    rw [hst3Obj]; exact hblk
  have herrLtB : Sealean.Extern.errnoBlock < b := by
    rcases hrt0.1 with ⟨_, _, _, _, _, hhigh, _, herrBlk, _, _, _⟩
    by_cases h : Sealean.Extern.errnoBlock < b
    · exact h
    · have hb_le : b ≤ Sealean.Extern.errnoBlock := Nat.le_of_not_lt h
      have hnone := hhigh Sealean.Extern.errnoBlock hb_le
      rw [hnone] at herrBlk
      cases herrBlk
  have hst3Frames : st3.frames = fr3 :: st1.frames := by
    simp [st3, st2', st1', WState.setTop, updateTop, stS, fr0, fr1, fr2, fr3, pushFun]
  have hst3Globals : st3.globals = st0.globals := by
    simp [st3, st2', st1', WState.setTop, updateTop, stS]; exact hglobals1
  have hst3Strings : st3.strings = st0.strings := by
    simp [st3, st2', st1', WState.setTop, updateTop, stS]; exact hstrings1
  refine ⟨st3, fr3, ?_, ?_, hst3Obj, ?_⟩
  · refine {
      frames := hst3Frames
      unit := rfl
      cursor := ?_
      scopes := ?_
      runtime := hrt3
      frameShape := hshape3
      frameNeErrno := ?_
      frameNeGlob := ?_
      frameNeStr := ?_
      locPw := ?_
      locRanges := ?_
      locMappings := ?_
      locMapping := ?_
      locIdx := ?_
      loadPw := ?_
      loadRanges := ?_
      loadMappings := ?_ }
    · simp [hcur2', fr3, fr2, fr1, fr0, pushFun, vrfFrame, alignTo, CTy.alignOf,
        ExecCtx.initExtent, CTy.sizeOf, alignUp, ptrTy, i32Ty]
    · simp [fr3, fr2, fr1, fr0, pushFun, vrfFrame]
    · rw [show fr3.block = b from rfl]
      exact (Nat.ne_of_lt herrLtB).symm
    · intro g hg
      have hg0 : g ∈ st0.globals := by rw [hst3Globals] at hg; exact hg
      have hglt := hrt0.2.2.2.2.2.2.2 g hg0
      intro hEq
      have hbEq : g.block = b := hEq
      rw [hbEq] at hglt
      exact Nat.lt_irrefl _ hglt
    · intro p hp
      have hp0 : p ∈ st0.strings := by rw [hst3Strings] at hp; exact hp
      have hplt := hrt0.2.2.2.2.2.2.1 p hp0
      intro hEq
      have hbEq : p.2 = b := hEq
      rw [hbEq] at hplt
      exact Nat.lt_irrefl _ hplt
    · simp [Frame.local?, fr3, fr2, fr1, fr0, pushFun, vrfFrame]
    · simp [Frame.local?, fr3, fr2, fr1, fr0, pushFun, vrfFrame]
    · simp [Frame.local?, fr3, fr2, fr1, fr0, pushFun, vrfFrame]
    · simp [Frame.local?, fr3, fr2, fr1, fr0, pushFun, lvMapping, vrfFrame, ptrTy]
    · simp [Frame.local?, fr3, fr2, fr1, fr0, pushFun, lvIdx, vrfFrame, i32Ty]
    · rw [hst3Obj]
      change loadScalar st1.obj { block := b, off := 8 }
        (.ptr (.record "passwd" 48 8)) = .ok pw
      exact hloadPw1
    · rw [hst3Obj]
      change loadScalar st1.obj { block := b, off := 16 } .i32 = .ok (.int rangesArg)
      exact hloadR1
    · rw [hst3Obj]
      change loadScalar st1.obj { block := b, off := 24 }
        (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapsBlk mapsOff)
      exact hloadM1
  · rfl
  · rw [hstep0, hstep1, hstep2]


private structure VrfLoopInv (ctx : ExecCtx) (rangesArg : Int) (pw : Val)
    (mapsBlk : Block) (mapsOff : Offset)
    (fr : Frame) (rest : List Frame) (st : WState) (k : Nat) : Prop where
  frames : st.frames = fr :: rest
  unit : fr.unit = "newuidmap"
  cursor : fr.cursor = 44
  scopesLen : fr.scopes.length = 2
  runtime : PinnedRuntimeInvariant ctx st
  frameShape : ∃ blk : Alloc, st.obj.mem.blocks fr.block = some blk ∧
    blk.size = 44 ∧ blk.writable = (fun _ => true)
  frameNeErrno : fr.block ≠ Sealean.Extern.errnoBlock
  frameNeGlob : ∀ g ∈ st.globals, g.block ≠ fr.block
  frameNeStr : ∀ p ∈ st.strings, p.2 ≠ fr.block
  locPw : fr.local? "pw" = some { off := 8, ty := .ptr (.record "passwd" 48 8) }
  locRanges : fr.local? "ranges" = some { off := 16, ty := .i32 }
  locMappings : fr.local? "mappings" =
    some { off := 24, ty := .ptr (.record "map_range" 24 8) }
  locMapping : fr.local? "mapping" =
    some { off := 32, ty := .ptr (.record "map_range" 24 8) }
  locIdx : fr.local? "idx" = some { off := 40, ty := .i32 }
  loadPw : loadScalar st.obj { block := fr.block, off := 8 }
    (.ptr (.record "passwd" 48 8)) = .ok pw
  loadRanges : loadScalar st.obj { block := fr.block, off := 16 } .i32 =
    .ok (.int rangesArg)
  loadMappings : loadScalar st.obj { block := fr.block, off := 24 }
    (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapsBlk mapsOff)
  loadMapping : loadScalar st.obj { block := fr.block, off := 32 }
    (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapsBlk (mapsOff + 24 * k))
  loadIdx : loadScalar st.obj { block := fr.block, off := 40 } .i32 =
    .ok (.int (k : Int))
  mapProfile : MappingArrayProfile st mapsBlk mapsOff rangesArg.toNat
  kLe : k ≤ rangesArg.toNat

private theorem vrf_loadScalar_block_congr {obj obj' : ObjMem} {r : Ref} {t : OTy}
    (h : obj'.mem.blocks r.block = obj.mem.blocks r.block) :
    loadScalar obj' r t = loadScalar obj r t := by
  unfold loadScalar
  cases hc : chunkOf? t with
  | none => rfl
  | some c =>
      unfold Mem.load
      rw [h]

private theorem vrf_mapProfile_of_block_eq {st st' : WState}
    {mapsBlk : Block} {mapsOff : Offset} {ranges : Nat}
    (h : MappingArrayProfile st mapsBlk mapsOff ranges)
    (hblk : st'.obj.mem.blocks mapsBlk = st.obj.mem.blocks mapsBlk) :
    MappingArrayProfile st' mapsBlk mapsOff ranges := by
  rcases h with ⟨hne, hal, blk, hblk0, hbound, hloads⟩
  refine ⟨hne, hal, blk, ?_, hbound, ?_⟩
  · rw [hblk]; exact hblk0
  · intro j hj
    rcases hloads j hj with ⟨u, l, c, hu, hl, hc⟩
    refine ⟨u, l, c, ?_, ?_, ?_⟩
    · rw [vrf_loadScalar_block_congr (obj := st.obj) (obj' := st'.obj)
        (r := { block := mapsBlk, off := mapsOff + 24 * j }) (t := .u64)
        (by simpa using hblk)]
      exact hu
    · rw [vrf_loadScalar_block_congr (obj := st.obj) (obj' := st'.obj)
        (r := { block := mapsBlk, off := mapsOff + 24 * j + 8 }) (t := .u64)
        (by simpa using hblk)]
      exact hl
    · rw [vrf_loadScalar_block_congr (obj := st.obj) (obj' := st'.obj)
        (r := { block := mapsBlk, off := mapsOff + 24 * j + 16 }) (t := .u64)
        (by simpa using hblk)]
      exact hc

private theorem vrf_updateTop_obj (st : WState) (g : Frame → Frame) :
    (updateTop st g).obj = st.obj := by
  unfold updateTop
  cases st.frames <;> rfl

private theorem vrf_updateTop_globals (st : WState) (g : Frame → Frame) :
    (updateTop st g).globals = st.globals := by
  unfold updateTop
  cases st.frames <;> rfl

private theorem vrf_updateTop_strings (st : WState) (g : Frame → Frame) :
    (updateTop st g).strings = st.strings := by
  unfold updateTop
  cases st.frames <;> rfl

private theorem vrf_updateTop_unit (st : WState) (g : Frame → Frame) :
    (updateTop st g).unit = st.unit := by
  unfold updateTop
  cases st.frames <;> rfl

private theorem vrf_init
    (ctx : ExecCtx) (o : ExternOracle) (rangesArg : Int) (pw : Val)
    (mapsBlk : Block) (mapsOff : Offset)
    (fr3 : Frame) (rest : List Frame) (st3 : WState) (D K0 : Nat)
    (hentry : VrfEntry3 ctx rangesArg pw mapsBlk mapsOff fr3 rest st3)
    (hmapProf : MappingArrayProfile st3 mapsBlk mapsOff rangesArg.toNat)
    (hmapNeFrame : mapsBlk ≠ fr3.block) :
    ∃ (st6 : WState) (fr6 : Frame),
      VrfLoopInv ctx rangesArg pw mapsBlk mapsOff fr6 rest st6 0 ∧
      fr6.block = fr3.block ∧ st6.obj.mem.next = st3.obj.mem.next ∧
      (∀ b : Block, b ≠ fr3.block → st6.obj.mem.blocks b = st3.obj.mem.blocks b) ∧
      runInstrsWith ctx o (machineAt ctx o D) (K0 + 5) vrfCode 3 none st3 =
        runInstrsWith ctx o (machineAt ctx o D) (K0 + 2) vrfCode 6
          (some (.int 0)) st6 := by
  let ptrTy : CTy := .ptr (.record "map_range" 24 8)
  let hk : Hooks := machineHooks (machineAt ctx o D)
  have hframe3 : st3.frames.head? = some fr3 := by
    rw [hentry.frames]; rfl
  -- pc3: mapping = mappings
  have hlvMap : evalLValue ctx hk (K0 + 3) (.ident "mapping" .local ptrTy) st3 =
      .ok (st3, .normal,
        some { ref := { block := fr3.block, off := 32 }, ty := ptrTy, bit := none }) := by
    have h := gmr_evalLValue_local ctx hk (K0 + 2) "mapping" ptrTy st3 fr3
      { off := 32, ty := ptrTy } hframe3 hentry.locMapping
    exact h
  have hrhsMap : Sealean.C.Source.Admission.evalExpr ctx hk (K0 + 3)
      (.ident "mappings" .local ptrTy) st3 =
      .ok (st3, .normal, some (.ptr mapsBlk mapsOff)) := by
    have h := gmr_eval_local_scalar ctx hk (K0 + 2) "mappings" ptrTy st3 fr3
      { off := 24, ty := ptrTy } (.ptr mapsBlk mapsOff) (.ptr (.record "map_range" 24 8))
      hframe3 hentry.locMappings rfl rfl hentry.loadMappings
    exact h
  have hconvMap : CTy.convert ptrTy (.ptr mapsBlk mapsOff) = .ok (.ptr mapsBlk mapsOff) := rfl
  rcases hentry.frameShape with ⟨blk3, hblk3', hsize3, hwr3⟩
  obtain ⟨objM, hstoreM, hnextM, hotherM, blkM, hblkM, hsizeM, hwrM⟩ :=
    vrf_storeSlot44_shape st3 fr3.block 32 (.ptr (.record "map_range" 24 8)) .ptr
      (.ptr mapsBlk mapsOff) blk3 hsize3 hwr3 rfl hblk3' (by decide) (by decide)
  have hwriteMap : writeLValue
      ({ ref := { block := fr3.block, off := 32 }, ty := ptrTy, bit := none } :
        Sealean.C.Source.Admission.LValue)
      (.ptr mapsBlk mapsOff) st3 = .ok (st3.setObj objM, .normal, some ()) :=
    gmr_writeLValue_scalar st3 { block := fr3.block, off := 32 } ptrTy
      (.ptr (.record "map_range" 24 8)) (.ptr mapsBlk mapsOff) objM rfl rfl hstoreM
  let st4 : WState := st3.setObj objM
  have hevalMap : Sealean.C.Source.Admission.evalExpr ctx hk (K0 + 4)
      (.assign .assign (.ident "mapping" .local ptrTy) (.ident "mappings" .local ptrTy)
        ptrTy) st3 =
      .ok (st4, .normal, some (.ptr mapsBlk mapsOff)) :=
    s0_eval_assign_apply ctx hk (K0 + 3)
      (.ident "mapping" .local ptrTy) (.ident "mappings" .local ptrTy) ptrTy
      st3 st3 st3 st4
      { ref := { block := fr3.block, off := 32 }, ty := ptrTy, bit := none }
      (.ptr mapsBlk mapsOff) (.ptr mapsBlk mapsOff) (.ptr mapsBlk mapsOff)
      hlvMap hrhsMap hconvMap hwriteMap hconvMap
  have hrt4 : PinnedRuntimeInvariant ctx st4 :=
    gmr_runtimeInvariant_store_away hentry.runtime hstoreM hentry.frameNeErrno
      hentry.frameNeGlob hentry.frameNeStr
  have hfrs4 : st4.frames = fr3 :: rest := by simpa [st4, WState.setObj] using hentry.frames
  have hloadP4 : loadScalar st4.obj { block := fr3.block, off := 8 }
      (.ptr (.record "passwd" 48 8)) = .ok pw := by
    have h := loadScalar_store_disjoint hstoreM
      (r' := { block := fr3.block, off := 8 }) (t' := .ptr (.record "passwd" 48 8))
      (c' := .ptr) (c := .ptr) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    exact h.trans hentry.loadPw
  have hloadR4 : loadScalar st4.obj { block := fr3.block, off := 16 } .i32 =
      .ok (.int rangesArg) := by
    have h := loadScalar_store_disjoint hstoreM
      (r' := { block := fr3.block, off := 16 }) (t' := .i32)
      (c' := .i32) (c := .ptr) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    exact h.trans hentry.loadRanges
  have hloadMS4 : loadScalar st4.obj { block := fr3.block, off := 24 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapsBlk mapsOff) := by
    have h := loadScalar_store_disjoint hstoreM
      (r' := { block := fr3.block, off := 24 }) (t' := .ptr (.record "map_range" 24 8))
      (c' := .ptr) (c := .ptr) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    exact h.trans hentry.loadMappings
  have hloadMap4 : loadScalar st4.obj { block := fr3.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapsBlk mapsOff) :=
    storeScalar_load_canonical (h := hstoreM)
      (totality_canonical_ptr (.record "map_range" 24 8) mapsBlk mapsOff)
  have hstep3 : runInstrsWith ctx o (machineAt ctx o D) (K0 + 5) vrfCode 3 none st3 =
      runInstrsWith ctx o (machineAt ctx o D) (K0 + 4) vrfCode 4
        (some (.ptr mapsBlk mapsOff)) st4 := by
    have h := gmr_run_eval ctx o (machineAt ctx o D) (K0 + 4) vrfCode 3 none st3 st4
      (.assign .assign (.ident "mapping" .local ptrTy) (.ident "mappings" .local ptrTy)
        ptrTy) (.ptr mapsBlk mapsOff) (by rfl) hevalMap
    simpa using h
  -- pc4: enterScope
  let pushFun : Frame → Frame := fun f =>
    { f with scopes := (f.locals, f.cursor) :: f.scopes }
  let fr5 : Frame := pushFun fr3
  let st5 : WState := updateTop st4 pushFun
  have hst5obj : st5.obj = st4.obj := by rw [vrf_updateTop_obj]
  have hst5glob : st5.globals = st3.globals := by
    rw [show st5.globals = st4.globals from vrf_updateTop_globals st4 pushFun]; rfl
  have hst5str : st5.strings = st3.strings := by
    rw [show st5.strings = st4.strings from vrf_updateTop_strings st4 pushFun]; rfl
  have hstep4 : runInstrsWith ctx o (machineAt ctx o D) (K0 + 4) vrfCode 4
      (some (.ptr mapsBlk mapsOff)) st4 =
      runInstrsWith ctx o (machineAt ctx o D) (K0 + 3) vrfCode 5
        (some (.ptr mapsBlk mapsOff)) st5 := by
    have h := gmr_run_enterScope ctx o (machineAt ctx o D) (K0 + 3) vrfCode 4
      (some (.ptr mapsBlk mapsOff)) st4 (by rfl)
    simpa [st5, pushFun] using h
  have hfrs5 : st5.frames = fr5 :: rest := by
    simp [st5, updateTop, hfrs4, fr5, pushFun]
  have hrt5 : PinnedRuntimeInvariant ctx st5 := by
    simpa [st5, pushFun] using gmr_runtimeInvariant_pushScope hrt4
  have hframe5 : st5.frames.head? = some fr5 := by rw [hfrs5]; rfl
  have hloadP5 : loadScalar st5.obj { block := fr5.block, off := 8 }
      (.ptr (.record "passwd" 48 8)) = .ok pw := by
    rw [hst5obj]; exact hloadP4
  have hloadR5 : loadScalar st5.obj { block := fr5.block, off := 16 } .i32 =
      .ok (.int rangesArg) := by
    rw [hst5obj]; exact hloadR4
  have hloadMS5 : loadScalar st5.obj { block := fr5.block, off := 24 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapsBlk mapsOff) := by
    rw [hst5obj]; exact hloadMS4
  have hloadMap5 : loadScalar st5.obj { block := fr5.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapsBlk mapsOff) := by
    rw [hst5obj]; exact hloadMap4
  have hblk5 : st5.obj.mem.blocks fr5.block = some blkM := by
    rw [hst5obj]; exact hblkM
  have hfrs5' : st5.frames = fr5 :: rest := hfrs5
  -- pc5: idx = 0
  have hlvIdx : evalLValue ctx hk (K0 + 1) (.ident "idx" .local .i32) st5 =
      .ok (st5, .normal,
        some { ref := { block := fr5.block, off := 40 }, ty := .i32, bit := none }) := by
    have h := gmr_evalLValue_local ctx hk K0 "idx" .i32 st5 fr5
      { off := 40, ty := .i32 } hframe5 (by simpa [fr5, pushFun, Frame.local?] using hentry.locIdx)
    exact h
  have hrhsIdx : Sealean.C.Source.Admission.evalExpr ctx hk (K0 + 1)
      (.intConst 0 .i32) st5 = .ok (st5, .normal, some (.int 0)) := by
    have h := gmr_eval_intConst_zero_i32 ctx hk K0 st5
    exact h
  have hconvIdx1 : CTy.convert .i32 (.int 0) = .ok (.int (Val.normalize 32 0)) := rfl
  have hconvIdx0 : Val.normalize 32 (0 : Int) = 0 := by decide
  have hconvIdx1' : CTy.convert .i32 (.int 0) = .ok (.int 0) := by
    rw [hconvIdx1, hconvIdx0]
  obtain ⟨objI, hstoreI, hnextI, hotherI, blkI, hblkI, hsizeI, hwrI⟩ :=
    vrf_storeSlot44_shape st5 fr5.block 40 .i32 .i32 (.int 0)
      blkM hsizeM hwrM rfl hblk5 (by decide) (by decide)
  have hwriteIdx : writeLValue
      ({ ref := { block := fr5.block, off := 40 }, ty := .i32, bit := none } :
        Sealean.C.Source.Admission.LValue) (.int 0) st5 =
      .ok (st5.setObj objI, .normal, some ()) :=
    gmr_writeLValue_scalar st5 { block := fr5.block, off := 40 } .i32 .i32
      (.int 0) objI rfl rfl hstoreI
  let st6 : WState := st5.setObj objI
  have hevalIdx : Sealean.C.Source.Admission.evalExpr ctx hk (K0 + 2)
      (.assign .assign (.ident "idx" .local .i32) (.intConst 0 .i32) .i32) st5 =
      .ok (st6, .normal, some (.int 0)) :=
    s0_eval_assign_apply ctx hk (K0 + 1)
      (.ident "idx" .local .i32) (.intConst 0 .i32) .i32
      st5 st5 st5 st6
      { ref := { block := fr5.block, off := 40 }, ty := .i32, bit := none }
      (.int 0) (.int 0) (.int 0) hlvIdx hrhsIdx hconvIdx1' hwriteIdx hconvIdx1'
  have hstep5 : runInstrsWith ctx o (machineAt ctx o D) (K0 + 3) vrfCode 5
      (some (.ptr mapsBlk mapsOff)) st5 =
      runInstrsWith ctx o (machineAt ctx o D) (K0 + 2) vrfCode 6
        (some (.int 0)) st6 := by
    have h := gmr_run_eval ctx o (machineAt ctx o D) (K0 + 2) vrfCode 5
      (some (.ptr mapsBlk mapsOff)) st5 st6
      (.assign .assign (.ident "idx" .local .i32) (.intConst 0 .i32) .i32)
      (.int 0) (by rfl) hevalIdx
    simpa using h
  have hrt6 : PinnedRuntimeInvariant ctx st6 := by
    have hfrNeGlob5 : ∀ g ∈ st5.globals, g.block ≠ fr5.block := by
      intro g hg
      rw [hst5glob] at hg
      exact hentry.frameNeGlob g hg
    have hfrNeStr5 : ∀ p ∈ st5.strings, p.2 ≠ fr5.block := by
      intro p hp
      rw [hst5str] at hp
      exact hentry.frameNeStr p hp
    exact gmr_runtimeInvariant_store_away hrt5 hstoreI hentry.frameNeErrno hfrNeGlob5 hfrNeStr5
  have hfrs6 : st6.frames = fr5 :: rest := by simpa [st6, WState.setObj] using hfrs5
  have hloadP6 : loadScalar st6.obj { block := fr5.block, off := 8 }
      (.ptr (.record "passwd" 48 8)) = .ok pw := by
    have h := loadScalar_store_disjoint hstoreI
      (r' := { block := fr5.block, off := 8 })
      (t' := .ptr (.record "passwd" 48 8)) (c' := .ptr) (c := .i32) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    exact h.trans hloadP5
  have hloadR6 : loadScalar st6.obj { block := fr5.block, off := 16 } .i32 =
      .ok (.int rangesArg) := by
    have h := loadScalar_store_disjoint hstoreI
      (r' := { block := fr5.block, off := 16 }) (t' := .i32)
      (c' := .i32) (c := .i32) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    exact h.trans hloadR5
  have hloadMS6 : loadScalar st6.obj { block := fr5.block, off := 24 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapsBlk mapsOff) := by
    have h := loadScalar_store_disjoint hstoreI
      (r' := { block := fr5.block, off := 24 })
      (t' := .ptr (.record "map_range" 24 8)) (c' := .ptr) (c := .i32) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    exact h.trans hloadMS5
  have hloadMap6 : loadScalar st6.obj { block := fr5.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapsBlk mapsOff) := by
    have h := loadScalar_store_disjoint hstoreI
      (r' := { block := fr5.block, off := 32 })
      (t' := .ptr (.record "map_range" 24 8)) (c' := .ptr) (c := .i32) rfl rfl
      (Or.inr (Or.inl (by simp [Chunk.size])))
    exact h.trans hloadMap5
  have hloadIdx6 : loadScalar st6.obj { block := fr5.block, off := 40 } .i32 =
      .ok (.int 0) :=
    storeScalar_load_canonical (h := hstoreI) totality_canonical_i32_zero
  have hlocPw5 : fr5.local? "pw" = some { off := 8, ty := .ptr (.record "passwd" 48 8) } := by
    simpa [fr5, pushFun, Frame.local?] using hentry.locPw
  have hlocR5 : fr5.local? "ranges" = some { off := 16, ty := .i32 } := by
    simpa [fr5, pushFun, Frame.local?] using hentry.locRanges
  have hlocMS5' : fr5.local? "mappings" =
      some { off := 24, ty := .ptr (.record "map_range" 24 8) } := by
    simpa [fr5, pushFun, Frame.local?] using hentry.locMappings
  have hlocMap5' : fr5.local? "mapping" =
      some { off := 32, ty := .ptr (.record "map_range" 24 8) } := by
    simpa [fr5, pushFun, Frame.local?, ptrTy] using hentry.locMapping
  have hlocIdx5 : fr5.local? "idx" = some { off := 40, ty := .i32 } := by
    simpa [fr5, pushFun, Frame.local?] using hentry.locIdx
  have hmapProf6 : MappingArrayProfile st6 mapsBlk mapsOff rangesArg.toNat := by
    have h34 : st4.obj.mem.blocks mapsBlk = st3.obj.mem.blocks mapsBlk :=
      hotherM mapsBlk hmapNeFrame
    have hm4 : MappingArrayProfile st4 mapsBlk mapsOff rangesArg.toNat :=
      vrf_mapProfile_of_block_eq hmapProf h34
    have h45 : st5.obj.mem.blocks mapsBlk = st4.obj.mem.blocks mapsBlk := by
      rw [hst5obj]
    have hm5 : MappingArrayProfile st5 mapsBlk mapsOff rangesArg.toNat :=
      vrf_mapProfile_of_block_eq hm4 h45
    have h56 : st6.obj.mem.blocks mapsBlk = st5.obj.mem.blocks mapsBlk :=
      hotherI mapsBlk hmapNeFrame
    exact vrf_mapProfile_of_block_eq hm5 h56
  refine ⟨st6, fr5, ?_, rfl, ?_, ?_, ?_⟩
  · refine {
      frames := hfrs6
      unit := by simpa [fr5, pushFun, vrfFrame] using hentry.unit
      cursor := by simpa [fr5, pushFun] using hentry.cursor
      scopesLen := by simp [fr5, pushFun, hentry.scopes]
      runtime := hrt6
      frameShape := ⟨blkI, hblkI, hsizeI, hwrI⟩
      frameNeErrno := hentry.frameNeErrno
      frameNeGlob := by
        intro g hg
        have hg5 : g ∈ st5.globals := by simpa [st6, WState.setObj] using hg
        rw [hst5glob] at hg5
        exact hentry.frameNeGlob g hg5
      frameNeStr := by
        intro p hp
        have hp5 : p ∈ st5.strings := by simpa [st6, WState.setObj] using hp
        rw [hst5str] at hp5
        exact hentry.frameNeStr p hp5
      locPw := hlocPw5
      locRanges := hlocR5
      locMappings := hlocMS5'
      locMapping := hlocMap5'
      locIdx := hlocIdx5
      loadPw := hloadP6
      loadRanges := hloadR6
      loadMappings := hloadMS6
      loadMapping := by simpa using hloadMap6
      loadIdx := hloadIdx6
      mapProfile := hmapProf6
      kLe := Nat.zero_le rangesArg.toNat }
  · calc st6.obj.mem.next = objI.mem.next := rfl
      _ = st5.obj.mem.next := hnextI
      _ = st4.obj.mem.next := by rw [hst5obj]
      _ = st3.obj.mem.next := hnextM
  · intro b hb
    have h1 : st6.obj.mem.blocks b = st5.obj.mem.blocks b := hotherI b hb
    have h2 : st5.obj.mem.blocks b = st4.obj.mem.blocks b := by rw [hst5obj]
    have h3 : st4.obj.mem.blocks b = st3.obj.mem.blocks b := hotherM b hb
    exact h1.trans (h2.trans h3)
  · rw [hstep3, hstep4, hstep5]


/-! ### verify_ranges loop support -/

private def vrfLoopCondExpr : TExpr :=
  .binary .lt (.ident "idx" .local .i32) (.ident "ranges" .local .i32) .i32

private def vrfVerifyCallExpr : TExpr :=
  .call (.ident "verify_range" .func
      (.func .u8 [(.ptr (.record "passwd" 48 8)), (.ptr (.record "map_range" 24 8))] false))
    [(.ident "pw" .local (.ptr (.record "passwd" 48 8))),
     (.ident "mapping" .local (.ptr (.record "map_range" 24 8)))]
    .direct .u8

private def vrfCondExpr : TExpr :=
  .unary .not vrfVerifyCallExpr .i32

private def vrfFprintfExpr : TExpr :=
  .call (.ident "fprintf" .libFunc (.func .i32 [(.ptr .void), (.ptr .void)] true))
    [(.ident "stderr" .global (.ptr (.opaque "_IO_FILE"))),
     (.strLit 4 (.array .i8 50)),
     (.ident "Prog" .global (.array .i8 10)),
     (.memberPtr (.ident "mapping" .local (.ptr (.record "map_range" 24 8)))
       "map_range" "upper" 0 none none .u64),
     (.binary .add
       (.memberPtr (.ident "mapping" .local (.ptr (.record "map_range" 24 8)))
         "map_range" "upper" 0 none none .u64)
       (.memberPtr (.ident "mapping" .local (.ptr (.record "map_range" 24 8)))
         "map_range" "count" 16 none none .u64) .u64),
     (.memberPtr (.ident "mapping" .local (.ptr (.record "map_range" 24 8)))
       "map_range" "lower" 8 none none .u64),
     (.binary .add
       (.memberPtr (.ident "mapping" .local (.ptr (.record "map_range" 24 8)))
         "map_range" "lower" 8 none none .u64)
       (.memberPtr (.ident "mapping" .local (.ptr (.record "map_range" 24 8)))
         "map_range" "count" 16 none none .u64) .u64)]
    .direct .i32

private def vrfExitExpr : TExpr :=
  .call (.ident "exit" .libFunc (.func .void [.u64] false))
    [(.intConst 1 .i32)] .direct .void

private def vrfPostExpr : TExpr :=
  .comma
    (.postIncr (.ident "idx" .local .i32) .i32)
    (.postIncr (.ident "mapping" .local (.ptr (.record "map_range" 24 8)))
      (.ptr (.record "map_range" 24 8)))
    (.ptr (.record "map_range" 24 8))

private theorem vrf_at_6 : vrfCode[6]? = some .nop := by rfl
private theorem vrf_at_7 : vrfCode[7]? =
    some (.jumpIfFalse vrfLoopCondExpr 19) := by rfl
private theorem vrf_at_8 : vrfCode[8]? = some .enterScope := by rfl
private theorem vrf_at_9 : vrfCode[9]? =
    some (.jumpIfFalse vrfCondExpr 14) := by rfl
private theorem vrf_at_10 : vrfCode[10]? = some .enterScope := by rfl
private theorem vrf_at_11 : vrfCode[11]? = some (.eval vrfFprintfExpr) := by rfl
private theorem vrf_at_12 : vrfCode[12]? = some (.eval vrfExitExpr) := by rfl
private theorem vrf_at_14 : vrfCode[14]? = some .nop := by rfl
private theorem vrf_at_15 : vrfCode[15]? = some .exitScope := by rfl
private theorem vrf_at_16 : vrfCode[16]? = some .nop := by rfl
private theorem vrf_at_17 : vrfCode[17]? = some (.eval vrfPostExpr) := by rfl
private theorem vrf_at_18 : vrfCode[18]? = some (.goto 2 6) := by rfl
private theorem vrf_at_19 : vrfCode[19]? = some .nop := by rfl
private theorem vrf_at_20 : vrfCode[20]? = some .exitScope := by rfl
private theorem vrf_at_21 : vrfCode[21]? = some .exitScope := by rfl

private theorem vrf_pinned_stringBytes_4 :
    pinnedCtx.stringBytes? (some "newuidmap") 4 = some
      [37, 115, 58, 32, 117, 105, 100, 32, 114, 97, 110, 103, 101, 32, 91, 37, 108,
       117, 45, 37, 108, 117, 41, 32, 45, 62, 32, 91, 37, 108, 117, 45, 37, 108, 117,
       41, 32, 110, 111, 116, 32, 97, 108, 108, 111, 119, 101, 100, 10] := by rfl

private theorem vrf_stringBytes_4 {ctx : ExecCtx} (hsel : SelectedBodiesPinned ctx) :
    ctx.stringBytes? (some "newuidmap") 4 = some
      [37, 115, 58, 32, 117, 105, 100, 32, 114, 97, 110, 103, 101, 32, 91, 37, 108,
       117, 45, 37, 108, 117, 41, 32, 45, 62, 32, 91, 37, 108, 117, 45, 37, 108, 117,
       41, 32, 110, 111, 116, 32, 97, 108, 108, 111, 119, 101, 100, 10] := by
  rw [(gmr_selected_strings hsel).2 4, vrf_pinned_stringBytes_4]

private theorem vrf_eval_global_ptr (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (name unit : String) (ty : CTy) (st : WState) (g : Global) (b : Block) (o : Offset)
    (hcur : st.currentUnit = some unit)
    (hglob : st.globalOf? unit name = some g)
    (hscalar : ty.isScalar = true) (hcty : ctyToOTy? ty = some (.ptr .void))
    (hload : loadScalar st.obj { block := g.block, off := g.off } (.ptr .void) =
      .ok (.ptr b o)) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1)
      (.ident name .global ty) st = .ok (st, .normal, some (.ptr b o)) := by
  rw [totality_evalExpr_ident_global]
  simp only [totality_evalM_get_bind, hcur, hglob]
  unfold readRef readLValue
  simp only [totality_evalM_get_bind]
  simp [hscalar, hcty, hload, totality_evalM_pure_apply]

private theorem vrf_eval_global_stderr (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (st : WState) (hptr : PinnedOptionalPointerGlobals st)
    (hcur : st.currentUnit = some "newuidmap") :
    ∃ b o : Nat, Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1)
      (.ident "stderr" .global (.ptr (.opaque "_IO_FILE"))) st =
      .ok (st, .normal, some (.ptr b o)) := by
  match hglob : st.globalOf? "newuidmap" "stderr" with
  | some g =>
      have hpg := hptr.2.2.2 g hglob
      obtain ⟨b, o, hload⟩ := hpg.2
      refine ⟨b, o, ?_⟩
      exact vrf_eval_global_ptr ctx h fuel "stderr" "newuidmap"
        (.ptr (.opaque "_IO_FILE")) st g b o hcur hglob rfl rfl hload
  | none =>
      refine ⟨libObjectBlockBase, 0, ?_⟩
      rw [totality_evalExpr_ident_global]
      simp only [totality_evalM_get_bind, hcur, hglob]
      rfl

private theorem vrf_eval_global_prog (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (st : WState) (hcur : st.currentUnit = some "newuidmap") :
    ∃ b o : Nat, Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1)
      (.ident "Prog" .global (.array .i8 10)) st =
      .ok (st, .normal, some (.ptr b o)) := by
  match hglob : st.globalOf? "newuidmap" "Prog" with
  | some g =>
      refine ⟨g.block, g.off, ?_⟩
      rw [totality_evalExpr_ident_global]
      simp only [totality_evalM_get_bind, hcur, hglob]
      unfold readRef readLValue
      simp only [totality_evalM_get_bind]
      simp [CTy.isScalar, CTy.isInteger, CTy.isPointer, totality_evalM_pure_apply]
  | none =>
      refine ⟨libObjectBlockBase, 0, ?_⟩
      rw [totality_evalExpr_ident_global]
      simp only [totality_evalM_get_bind, hcur, hglob]
      rfl

private theorem vrf_applyBin_add_u64 (obj : ObjMem) (a b : Int) :
    applyBin obj .add .u64 .u64 .u64 (.int a) (.int b) =
      .ok (.int (Val.normalize 64 (Val.normalize 64 a + Val.normalize 64 b))) := by
  have hconvL : CTy.convert .u64 (.int a) = .ok (.int (Val.normalize 64 a)) := rfl
  have hconvR : CTy.convert .u64 (.int b) = .ok (.int (Val.normalize 64 b)) := rfl
  have hcp : CTy.isPointer .u64 = false := rfl
  have hci : CTy.isInteger .u64 = true := rfl
  have harithOp : arithOpOf .add = some Val.ArithOp.add := rfl
  have harith : Val.arith Ty.u64 .add (.int (Val.normalize 64 a))
      (.int (Val.normalize 64 b)) =
      .ok (.int (Val.normalize 64 (Val.normalize 64 a + Val.normalize 64 b))) := by
    change Val.ofSigned Ty.u64
        (Val.normalize 64 (Val.normalize 64 a) + Val.normalize 64 (Val.normalize 64 b)) =
      Except.ok (Val.int (Val.normalize 64 (Val.normalize 64 a + Val.normalize 64 b)))
    rw [gmr_normalize64_idem a, gmr_normalize64_idem b]
    rfl
  simp only [applyBin, hcp, hci, Bool.and_false, Bool.false_and, ite_false,
    harithOp, hconvL, hconvR, CTy.toTy]
  exact harith

private theorem vrf_eval_memberPtr_u64 (ctx : ExecCtx) (h : Hooks) (fuel : Nat)
    (field : String) (fieldOff : Nat) (l : Int)
    (st : WState) (fr : Frame) (mapsBlk : Block) (mapsOff : Offset)
    (hframe : st.frames.head? = some fr)
    (hloc : fr.local? "mapping" =
      some { off := 32, ty := .ptr (.record "map_range" 24 8) })
    (hload : loadScalar st.obj { block := fr.block, off := 32 }
      (.ptr (.record "map_range" 24 8)) = .ok (.ptr mapsBlk mapsOff))
    (hloadField : loadScalar st.obj { block := mapsBlk, off := mapsOff + fieldOff } .u64 =
      .ok (.int l)) :
    Sealean.C.Source.Admission.evalExpr ctx h (fuel + 3)
      (.memberPtr (.ident "mapping" .local (.ptr (.record "map_range" 24 8)))
        "map_range" field fieldOff none none .u64) st =
      .ok (st, .normal, some (.int l)) := by
  have hbase : Sealean.C.Source.Admission.evalExpr ctx h (fuel + 1)
      (.ident "mapping" .local (.ptr (.record "map_range" 24 8))) st =
      .ok (st, .normal, some (.ptr mapsBlk mapsOff)) :=
    gmr_eval_local_scalar ctx h fuel "mapping" (.ptr (.record "map_range" 24 8))
      st fr { off := 32, ty := .ptr (.record "map_range" 24 8) }
      (.ptr mapsBlk mapsOff) (.ptr (.record "map_range" 24 8))
      hframe hloc (by rfl) (by rfl) hload
  have hlv : Sealean.C.Source.Admission.evalLValue ctx h (fuel + 2)
      (.memberPtr (.ident "mapping" .local (.ptr (.record "map_range" 24 8)))
        "map_range" field fieldOff none none .u64) st =
      .ok (st, .normal, some ({ ref := { block := mapsBlk, off := mapsOff + fieldOff }, ty := .u64, bit := none } : Sealean.C.Source.Admission.LValue)) := by
    rw [gmr_evalLValue_memberPtr_none_direct ctx h (fuel + 1) _ "map_range" field fieldOff .u64]
    rw [totality_evalM_bind_apply]
    unfold EvalM.bind
    rw [hbase]
    dsimp only
    rw [totality_evalM_pure_apply]
  rw [gmr_evalExpr_memberPtr_none_direct ctx h (fuel + 2) _ "map_range" field fieldOff .u64]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hlv]
  dsimp only
  exact readLValue_scalar st
    { ref := { block := mapsBlk, off := mapsOff + fieldOff }, ty := .u64, bit := none }
    .u64 (.int l) rfl rfl rfl hloadField

private theorem vrf_run_eval_abort {ctx : ExecCtx} {o : ExternOracle} {m : Machine}
    (fuel : Nat) (code : List Instr) (pc : Nat) (last : Option Val)
    (st st' : WState) (e : TExpr) (v : Val)
    (h : code[pc]? = some (.eval e))
    (hev : Sealean.C.Source.Admission.evalExpr ctx (machineHooks m) fuel e st =
      .ok (st', .ret (some v), none)) :
    Sealean.C.Source.Admission.runInstrsWith ctx o m (fuel + 1) code pc last st =
      .ok (st', .ret (some v), none) := by
  rw [VerifyLemmas.runInstrsWith_eval ctx o m fuel code pc last e h]
  rw [totality_evalM_bind_apply]
  unfold EvalM.bind
  rw [hev]

private theorem vrf_externCall_exit {ctx : ExecCtx} {o : ExternOracle} {st : WState}
    (hext : PinnedExternContract o) (hrt : PinnedRuntimeInvariant ctx st) :
    ∃ st' : WState,
      externStep o st "exit" [.int 1] = .ok (st', exitBoundaryVal 1) ∧
      externCall o st "exit" [.int 1] .void st =
        .ok (st', .ret (some (exitBoundaryVal 1)), none) := by
  have hm : PinnedMemProfile st.obj.mem := hrt.1
  have hwm : st.world.mem = st.obj.mem := hrt.2.1
  have hwf : st.world.wellFormedB = true := hrt.2.2.1
  obtain ⟨e0, he0⟩ := gmr_readErrno_ok hm
  let w0e : Sealean.Extern.World := { st.world with mem := st.obj.mem, errno := e0 }
  have hwf0 : w0e.wellFormedB = true := by
    simpa [w0e, Sealean.Extern.World.wellFormedB, hwm] using hwf
  have hpre0 : PinnedExitPre w0e [.int 1] := ⟨1, rfl⟩
  obtain ⟨w', v, hsome, hfr⟩ := hext.2.1 w0e [.int 1] hwf0 hpre0
  rcases hfr with ⟨hpost, hframe⟩
  unfold ExitBoundaryPost at hpost
  rcases hpost with ⟨code, hargs, hv, hw'eq⟩
  have hval : (1 : Int) = (code : Int) := by
    have hhead := congrArg (fun l : List Val => l.head?) hargs
    simpa using hhead
  have hcode : code = 1 := by omega
  subst hcode
  subst hv
  have hm' : PinnedMemProfile w'.mem := by
    rw [hw'eq]
    simpa [w0e] using hm
  have hrow : ∃ r, Sealean.C.Source.rowOf? "exit" = some r :=
    gmr_exists_rowOf "exit" (by decide)
  rcases hrow with ⟨r, hrow⟩
  have hsig : Sealean.C.Source.libSig "exit" = some ([.size], .void) := by decide
  have hadapt : adaptLibVals [.int 1] [.size] = .ok [.int 1] := by rfl
  have hsome' : o w0e "exit" (Sealean.C.Source.adaptArgs "exit" [.int 1]) =
      some (w', exitBoundaryVal 1) := by
    simpa [w0e, Sealean.C.Source.adaptArgs] using hsome
  obtain ⟨st', hstep, -, -, -, -, -, -, -, -, -, -⟩ :=
    gmr_externStep_post hm' hrow hsig hadapt he0 hsome'
  have hexit : isExitBoundaryVal (exitBoundaryVal 1) = some 1 := by decide
  have hcall := s0_externCall_abort (ty := .void) hstep hexit
  exact ⟨st', hstep, hcall⟩


end Sealean.Newuidmap.Bridge
