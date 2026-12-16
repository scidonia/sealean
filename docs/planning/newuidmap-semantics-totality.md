# newuidmap C-semantics bridge: all-input totality and fault freedom

This page records the all-input totality and fault-freedom formalization over
the pinned `newuidmap` flow in
`Sealean/Newuidmap/Bridge/Totality.lean`, its harness under
`tests/newuidmap/bridge/totality`, the admission, profile and extern
contracts, the selected-body pinning, the constructive oracle and model-context
witnesses, the explicit fuel and exit bounds, the exact theorem statements and
the trust boundary. The failure-path background is
[newuidmap-semantics-failure-paths.md](newuidmap-semantics-failure-paths.md);
the write-request boundary is
[newuidmap-semantics-write.md](newuidmap-semantics-write.md); the published
final boundary is
[newuidmap-semantics-final.md](newuidmap-semantics-final.md); the roadmap is
[ROADMAP.newuidmap-execution.md](ROADMAP.newuidmap-execution.md).

## 1. Scope and status

- **Status.** `Sealean/Newuidmap/Bridge/Totality.lean` states the all-input
  termination and fault-freedom results for the three pinned selected bodies
  `idmapping/get_map_ranges`, `newuidmap/verify_ranges` and
  `idmapping/write_mapping`: under selected-body pinning, admission, the named
  extern contract and the named helper profile contract, each `runUnit` call
  returns `.ok (st', v)` with the corresponding terminal outcome predicate and
  no fault. The module also carries the constructive total extern oracle
  witness, the model-context/profile nonvacuity witness and five path witness
  statements (success, malformed input, refusal, allocation failure and write
  failure). All proofs are now closed with zero `sorry` declarations: the
  `get_map_ranges`, `verify_ranges` and `write_mapping` total theorems, the
  combined selected-bodies theorem, the model-context witness and the five path
  witnesses elaborate and kernel-check against the allowed axiom set
  `{propext, Classical.choice, Quot.sound}` with no `sorryAx`. The harness
  under `tests/newuidmap/bridge/totality` builds the module, scans it for
  forbidden tokens, checks the kernel axiom census, the fixture guards, the
  source digest, the page tokens and counts, the page axiom table and the
  positive-control-guarded negative controls. The full gate passes 244 rows
  with 0 failures; the proof-receipt row in §11 remains pending because the
  worker has no `omp-proof` wrapper, while the fresh build log, module trace and
  axiom report are recorded there.
- **Not claimed.** No compiler, binary, ABI, linker, machine-code or source
  `Program` correspondence; no live NSS or live-store behavior; no discharge of
  the non-selected helper bodies (they are the explicit profile contract
  premise); no relational heap/event reconciliation; no kernel application; no
  `sorry`, `native_decide` or declared `axiom`, and no sorryAx in the kernel
  reports.
- **Files.** `Sealean/Newuidmap/Bridge/Totality.lean`,
  `tests/newuidmap/bridge/totality/{Check.lean,Fixtures.lean,run.sh,census.sh,required-docs.txt,source-digest.tsv}`,
  this page, and the additive cross-reference in
  [newuidmap-semantics-final.md](newuidmap-semantics-final.md). The pinned
  admission artifact, the pinned bridge modules, `Bridge/WriteRequest.lean`,
  `Bridge/Write.lean` and the bridge modules they import are unchanged.

## 2. Explicit fuel bounds and terminal outcomes

The fuel functions fix the execution budget in terms of the admitted range
count, and the outcome predicates name the pointer/null, void and named-exit
results allowed for the three selected bodies:

```lean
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
    writeMappingFuel 1 = 2048
```

The profile fuel at one range is 1024 and each selected-body fuel at one range
is 2048; at `ranges` ranges the profile budget is `512 * (ranges + 1)` and each
selected-body budget is `1024 * (ranges + 1)`.

## 3. Structural state and profile invariant

The reduced structural invariant supplies the heap, pointer-global, literal,
frame and db/nss profile facts used by the selected bodies:

```lean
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
```

`PinnedMemProfile` keeps `next` strictly above the exit sentinel tag and every
reserved tag, keeps the errno cell live, writable and initialized, keeps all
live blocks below `next` and keeps the exit-boundary block dead. The optional
pointer globals are the four globals read directly by the selected bodies and
are separated from the reserved errno cell; the db/nss profile covers the
verifier's initialized db fields, nonzero nss flags and null NSS handle without
chain-length recursion; pinned literals and the selected units' string tables
avoid the reserved errno block. `PinnedStateProfile` additionally requires the
string/global separation conjuncts `∀ p ∈ st.strings, p.2 < st.obj.mem.next` and
`∀ g ∈ st.globals, g.block < st.obj.mem.next`, so every interned string and
pointer-global block lies below `next` and is disjoint from fresh frames and the
exit-boundary block. Admission carries these conjuncts explicitly through
`PinnedRuntimeInvariant`; `totalityWitnessState` places the fixture, global and
interned blocks below the final `next > exitBoundaryBlock`, the model witness
`pinned_model_context_witness` is revalidated against the full revised profile,
and helper and direct-extern operations preserve them because strings and
globals are unchanged and `mem.next` is nondecreasing (fresh `calloc`
allocations start at `next`).

## 4. Admission predicates and argument shapes

The admission predicates give the exact admitted input shapes, including the
signed negative early branches for `get_map_ranges` and `verify_ranges`:

```lean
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
    fb ≠ Sealean.Extern.errnoBlock ∧
    CStringAt st.obj.mem fb fo mapFilePath) ∧
  PinnedBufferSpare st (Sealean.Newuidmap.bufSize rangesArg.toNat) ∧
  ruid < 2 ^ 32
```

For `get_map_ranges`, `rangesArg` and `argcArg` are signed canonical i32
values; the fatal `3 * rangesArg ≤ 2^31 - 1` bound applies when `rangesArg` is
nonnegative, and `ArgvStringsAt` applies when the loop branch is taken
(`0 ≤ rangesArg ∧ 3 * rangesArg = argcArg`). The pointer, row and record
profiles keep every loaded address and string away from the reserved errno
cell. `calloc` allocation and failure are covered by the extern contract
rather than an admission assumption. For `verify_ranges`, `VerifyRangesAdmission`
requires unconditionally that `pw` be a non-errno pointer
(`∃ b o, pw = .ptr b o ∧ b ≠ Sealean.Extern.errnoBlock`), because `runUnit`
always opens the `verify_ranges` frame and `bindParams` applies `CTy.convert`
(`.ptr passwd`) and `storeAtObj` to `pw` before the body's `rangesArg ≤ 0`
branch: a non-pointer integer `pw` such as `.int 5` converts to
`.error .invalidCast`, so the `rangesArg ≤ 0` branch still returns `.undef`
only for pointer-shaped `pw` (`.int 0` converts to `.null`, `.undef` writes
undefined pointer cells, and any `.ptr` converts unchanged). Nonpositive
`rangesArg` makes the loop vacuous and returns `.undef`; positive values also
carry the password, mapping-array and db/nss profile. For `write_mapping`,
`rangesArg` is constrained to `0 ≤ rangesArg ≤ 2^31 - 1` and the mapping
array, NUL-terminated map file, buffer spare of `bufSize rangesArg.toNat` bytes
and `ruid < 2^32` are required; negative `write_mapping` ranges are excluded
because the C unsigned `bufsize` arithmetic has no early refusal branch. The
`map_file` existential requires its pointer block to be disjoint from the
reserved errno block (`fb ≠ Sealean.Extern.errnoBlock`): the first `strcmp`
calls `externStep`/`writeErrno`, which rewrites the errno cell bytes even
though the `strcmp` post leaves the world unchanged, so a map file living in
`errnoBlock` would lose its `CStringAt` certificate before the second `strcmp`
and could fault outside the oracle precondition; the non-errno block keeps
`CStringAt` preserved across the first `strcmp` for the second.

## 5. Named extern contracts and constructive oracle witness

The extern contract schema requires a total answer with the named post for
every well-formed pre-state and argument list:

```lean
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
```

`PinnedWorldFrame` preserves every world field except the memory, errno,
descriptor and file fields that the returning extern posts themselves change;
`PinnedWorldFrameNoCreds` additionally leaves the credential field free for
`seteuid`. `FramedPost` conjoins a frame with a post predicate.

The named pre/post definitions are:

```lean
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
```

The contract conjunction covers exactly the eleven externs called directly by
the three selected bodies — `fprintf`, `exit`, `__errno_location`, `calloc`,
`free`, `strcmp`, `geteuid`, `prctl`, `seteuid`, `bzero` and `close`:

```lean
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

theorem pinned_total_oracle_witness :
    ∃ o : ExternOracle, PinnedExternContract o
```

The named pre/post definitions (`OracleTotalPost`, `PinnedWorldFrame`,
`PinnedWorldFrameNoCreds`, `FramedPost`, `PinnedErrorReportPre`, `PinnedExitPre`,
`PinnedCallocPre`, `PinnedCallocPost`, `PinnedStrcmpPre`, `PinnedStrcmpPost`,
`PinnedSeteuidPre`, `PinnedClosePre`) contain trivial constructible branches:
error report `-1`, the exit boundary from the integer code, `calloc` null with
`ENOMEM`, `free` release from `freePreW`, `strcmp` any integer with unchanged
world, `bzero` via `memWriteBytes`, `close` returning `0`, and the trivial
process/errno answers. `pinnedTrivialTotalOracle` supplies those branches for
the eleven names, and `pinned_total_oracle_witness` proves the conjunction is
inhabited without assuming a nontrivial frozen branch. Formatter, base-0
parsing, allocation-library, syscall and va-list externs remain inside the
non-selected helpers covered by the profile contract.

## 6. Selected-body pinning and helper profile contract

Pinning is byte-identical on the three selected entries in both static-linkage
lookup and direct `runUnit` lookup, on the selected units' string tables, on
every direct helper resolution to its declaring unit, and pointwise on every
`fieldsOf?` record-layout lookup:

```lean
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
  SelectedStringsPinned ctx ∧ SelectedHelperResolutionPinned ctx ∧
  (∀ (u : Option String) (tag : String),
    ctx.fieldsOf? u tag = pinnedCtx.fieldsOf? u tag)
```

The final conjunct pins the evaluator-visible record-layout lookup
`ctx.fieldsOf? u tag` pointwise to `pinnedCtx`: declaration initialisation
reaches a record type through `Eval.items`' `.record tag _ _` branch, which
looks up `ctx.fieldsOf? st.currentUnit tag` (reading `ctx.records` before
falling back to `recordInfoOf?`). In `write_mapping` the `hdr` and `data` record
initialisers (`__user_cap_header_struct` and `__user_cap_data_struct`) therefore
see `pinnedCtx`'s field slots, offsets, types and bitfield geometry; pinning
`fieldsOf?` pointwise is weaker than pinning `ctx.records` and covers nested or
future record initialiser lookups without enumerating tags. The predicate is
appended last so the entry/string projections stay unchanged; only the
`SelectedHelperResolutionPinned` projection moves one level (the new equality is
the last conjunct).

The non-selected helper call shapes are named by `PinnedHelperPre` and
`PinnedHelperPost` for the direct calls from the three pinned bodies:

```lean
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
```

The exact post shapes are:

```lean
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
```

Helper preservation fixes the allowed old-block changes:

```lean
def StatusCellOnlyChange (blk blk' : Alloc) (so : Offset) : Prop :=
  blk'.size = blk.size ∧ blk'.writable = blk.writable ∧
  ∀ j : Nat, (j < so ∨ so + 4 ≤ j) → blk'.data j = blk.data j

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
```

`PinnedHelperPreserves` keeps frames, unit, globals, strings and the
non-memory/errno world fields unchanged; `next` is nondecreasing; old blocks are
unchanged except the reserved errno cell or the 4-byte status cell written by
`strtou_noneg`; fresh blocks at or above old `next` are unconstrained.

The pre and post shapes fix the continuation outcome and sentinel discipline:
`strtou_noneg` requires its status cell to be frame-local and disjoint from
globals, strings and errno (`StatusCellSafe`), stores that cell and returns an
integer; `mallocarray` returns null or a live writable block of the requested
extent, separate from both the errno and exit-boundary blocks; `exit_if_null_`
reaches `exitBoundaryVal 13` on null and returns `.undef` otherwise;
`seprintf` returns null or its original destination when that destination is a
non-sentinel pointer and `¬ ExitBoundaryResult v`; `verify_range` returns `0` or
`1`; `write_full` returns `0` or `-1`; `samedev_openat` and `fprintec` return
integers; `maps_lower_root` and `my_capset` return integers; the logging helpers
return non-sentinel pointers. The helper exit restriction follows the pinned
source/call graph: only `idmapping.exit_if_null_` may return a `.ret` exit
boundary, and only with code `13`; every other helper returns `.normal` with
`¬ ExitBoundaryResult v`.

The profile contract quantifies each direct helper call at the `callWith` level
with the explicit fuel bound, the actual current unit and resolving lookup,
runtime-invariant continuation and helper preservation, mentioning no
selected-body result:

```lean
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
```

No helper body is proved in the module; `PinnedProfileContract ctx o ranges` is
an explicit premise. The `.ret` disjunct is restricted to
`unit = "idmapping" ∧ entry = "exit_if_null_"` with code `13` only; ordinary
helpers return `.normal` with `¬ ExitBoundaryResult v`, and the pointer posts
exclude `exitBoundaryBlock` together with the errno-separation profiles. The
selected entries of `ctx` remain the pinned bodies and are never stubbed.

## 7. All-input theorem statements

The main theorems quantify over the execution context, the extern oracle, an
arbitrary admitted state, argument strings, records and ids. Selected-body
pinning, admission, the extern contract and the profile contract are premises;
the conclusion is an `.ok` result with the named terminal outcome, excluding
every fault:

```lean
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
      GetMapRangesOutcome v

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
      VerifyRangesOutcome v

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
      WriteMappingOutcome v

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
        WriteMappingOutcome v)
```

## 8. Model-context witnesses and closed path witnesses

`pinned_model_context_witness` proves the premise conjunction is inhabited by a
concrete execution context with simple typed stub entries for the non-selected
helpers and a constructive total extern oracle:

```lean
theorem pinned_model_context_witness :
    ∃ (ctx : ExecCtx) (o : ExternOracle),
      SelectedBodiesPinned ctx ∧ PinnedExternContract o ∧
      PinnedProfileContract ctx o 1
```

The model context is built as `{ pinnedCtx with funcTable := ... }`: it keeps
`pinnedCtx`'s three selected entries, selected-unit string tables, pointwise
`fieldsOf?` record-layout lookups and direct-helper resolutions, and prepends
nonstatic `TFunc` stub entries for the helper entries above with their declaring
units: constant returns, the `strtou_noneg` status-cell store, conditional
`exit(13)` for `exit_if_null_`, `seprintf` returning its destination and
`mallocarray` delegating to `calloc` or returning null depending on the witness
oracle. Because the record table is `pinnedCtx.records` definitionally, the
pointwise `fieldsOf?` conjunct of `SelectedBodiesPinned` holds by `rfl`. The
witness state supplies fixture blocks, nonzero nss flag bytes, interned pinned
literals and a live writable buffer spare, with `next` strictly above every
live block, every interned string and every global block and above
`exitBoundaryBlock`, so the revised `PinnedStateProfile` (including the
string/global separation conjuncts) and the admission predicates hold; the
model-context witness is revalidated against the full revised profile. The
argument-string fixture is:

```lean
def totalityArgStrings : List (List UInt8) :=
  [[49,48,48,48], [49,48,48,48,48,48], [49]]
```

The five closed path witnesses instantiate the selected bodies on that model
context with concrete admittances and oracles:

```lean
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
      WriteMappingOutcome v ∧ v = .undef)

theorem pinned_totality_malformed_witness :
    ∃ (ctx : ExecCtx) (o : ExternOracle) (st st' : WState) (v : Val),
      SelectedBodiesPinned ctx ∧ PinnedExternContract o ∧
      PinnedProfileContract ctx o 1 ∧
      GetMapRangesAdmission ctx st 1 3 malformedArgvBlock
        [[120], [49,48,48,48], [49]] ∧
      runUnit ctx o "idmapping" "get_map_ranges" (getMapRangesFuel 1) st
        [.int 1, .int 3, .ptr malformedArgvBlock 0] = .ok (st', v) ∧
      v = .ptr 0 0

theorem pinned_totality_refusal_witness :
    ∃ (ctx : ExecCtx) (o : ExternOracle) (st st' : WState) (v : Val)
      (pw : Val) (entry : Sealean.Newuidmap.PasswdEntry)
      (mapsBlk : Block) (mapsOff : Offset),
      SelectedBodiesPinned ctx ∧ PinnedExternContract o ∧
      PinnedProfileContract ctx o 1 ∧
      VerifyRangesAdmission ctx st 1 pw entry mapsBlk mapsOff ∧
      runUnit ctx o "newuidmap" "verify_ranges" (verifyRangesFuel 1) st
        [pw, .int 1, .ptr mapsBlk mapsOff] = .ok (st', v) ∧
      v = exitBoundaryVal 1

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
      v = exitBoundaryVal 13)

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
      v = exitBoundaryVal 1
```

The success witness returns a non-null pointer from `get_map_ranges` through
the calloc-success allocation oracle, `.undef` from `verify_ranges` and
`.undef` from `write_mapping`; the malformed witness takes the parser-refusal
branch through a nonzero-status parser stub after a successful allocation and
returns the null pointer; the refusal witness reaches `exitBoundaryVal 1`; the
allocation witness returns the null pointer from `get_map_ranges` on `calloc`
failure and reaches `exitBoundaryVal 13` through `mallocarray`/`exit_if_null_`;
the write-failure witness reaches `exitBoundaryVal 1`.

## 9. Proof architecture

1. **Extern oracle witness.** `pinnedTrivialTotalOracle` handles the eleven
   names in `PinnedExternContract` using the constructible post branches; each
   answer is checked against its named post and world frame by case reduction.
   No nontrivial frozen branch is required for totality.
2. **State and heap preservation.** `PinnedMemProfile` uses the high-next
   discipline: `next` is strictly above the exit sentinel, all live blocks sit
   below `next`, the errno cell is live, writable and initialized, and fresh
   allocations at `m.next` advance `next` while preserving old blocks. The
   errno cell is maintained by the executor's `readErrno`/`writeErrno` and
   `readErrno_writeErrno`; `PinnedHelperPreserves` allows old-block changes only
   for the errno cell or the four-byte `strtou_noneg` status cell described by
   `StatusCellOnlyChange`. The string/global separation conjuncts
   (`∀ p ∈ st.strings, p.2 < st.obj.mem.next`, `∀ g ∈ st.globals,
   g.block < st.obj.mem.next`) are preserved because helpers and extern posts
   leave `st.strings` and `st.globals` unchanged, `mem.next` is nondecreasing,
   and fresh `calloc` blocks allocate at old `next` without moving any existing
   string or global block. The pointer globals, string literals, frames,
   mapping array, passwd profile, db/nss profile and buffer spare are preserved
   or re-established by the named helper and extern contracts.
3. **Selected-body proof.** `runUnit` unfolds to `runDef` and
   `runFunctionWith` for the selected entry; `SelectedBodiesPinned` identifies
   the function and body byte-identically with `pinnedCtx`'s selected entry,
   pins the selected units' string tables, pins every direct helper resolution
   to its declaring unit and pins `ctx.fieldsOf? u tag` pointwise to
   `pinnedCtx.fieldsOf? u tag`, so the `hdr` and `data` record initialisers in
   `write_mapping` see the pinned record layouts in `Eval.items`. The function
   frame is opened with
   `frameSizeWith` and the concrete declaration/scope placements fit the frame
   block and remain writable. Each nested helper call uses the corresponding
   `PinnedHelperContract` at the actual current unit and remaining fuel, with
   remaining fuel at least `pinnedProfileFuel ranges` from the selected body's
   fuel function; direct extern calls use `PinnedExternContract`.
   - `get_map_ranges`: signed `rangesArg`/`argcArg` branches; negative or
     `argc`-mismatch branches report through `fprintf` and return null; the
     admitted loop branch has `0 ≤ rangesArg`, `3 * rangesArg ≤ 2^31 - 1`,
     `argcArg = 3 * rangesArg` and `ArgvStringsAt`; the loop measure is
     `3 * rangesArg.toNat - i`; `calloc` success yields the fresh zeroed block
     with writable fields, or null returns null after `fprintf`; each row calls
     `strtou_noneg` under the profile contract, reads the status cell, reads
     errno via `__errno_location` on `-1`, may `fprintf`, calls `free` and
     returns null; on success it writes initialized `u64` fields into the
     mappings block.
   - `verify_ranges`: `rangesArg ≤ 0` makes the loop vacuous and returns
     `.undef`; positive `rangesArg` uses measure `rangesArg.toNat - idx`; each
     iteration calls `verify_range` under the profile contract; a false result
     reports through `fprintf` (loading the three initialized current mapping
     fields) and propagates `exit(1)` to `exitBoundaryVal 1`; all-true exits
     with `.undef`.
   - `write_mapping`: `map_file` equality uses `strcmp` with `CStringAt` from
     admission and the strings profile; the admitted non-errno `map_file`
     block (`fb ≠ Sealean.Extern.errnoBlock`) keeps its `CStringAt` across the
     first `strcmp`, whose `externStep`/`writeErrno` rewrite touches only the
     errno cell, so the second `strcmp` retains its precondition; invalid map
     file reports and reaches `exit(1)`; `geteuid`/`prctl`/`seteuid` refusal
     branches report and reach
     `exit(1)`; `bzero` acts on the live writable cap-data area;
     `maps_lower_root` and `my_capset` use the profile contract; on the
     nonnegative branch `bufsize = bufSize rangesArg` fits `u64`;
     `mallocarray` returns null or a live writable block of the requested
     extent; `exit_if_null_` on null reaches `exit(13)`, otherwise `pos = buf`
     and `end = buf + bufsize` lie within the spare block; the `seprintf` loop
     measure is `rangesArg.toNat - idx` and preserves `pos = null ∨ pos = buf`
     and pointer bounds; after the loop `pos == end ∨ pos = null` reports and
     reaches `exit(1)`; negative `samedev_openat` fd reports and reaches
     `exit(1)`; `write_full = -1` reports and reaches `exit(1)`; `close` with
     nonzero result and `errno ≠ EINTR` reports and reaches `exit(1)`; finally
     `free(buf)` and void return. The `pos - buf` subtraction occurs only after
     the nonnull `pos` check and on the same live block.
   - Every branch concludes `.ok (st', v)` with `v` in the outcome predicate;
     exit sentinels propagate through the executor and no `.error` fault occurs
     on any admitted path.
4. **Model-context witnesses.** The concrete model context and its nonstatic
   stub `TFunc` entries satisfy `SelectedBodiesPinned`: the selected entries,
   selected-string tables, pointwise `fieldsOf?` lookups (`rfl`, since
   `totalityModelCtx` is `{ pinnedCtx with funcTable := ... }`) and
   direct-helper resolutions come from `pinnedCtx`, and each nonstatic stub
   carries its declaring unit. Each helper contract
   field is proved by symbolic reduction over the machine tower: unfolding
   `machineAt` by cases on `depth` (with `2 ≤ depth`) exposes the concrete
   lower tower, then reducing the actual current unit and resolving lookup, the
   constant return, the status store under its live writable pre, `mallocarray`
   through the `calloc` contract, `exit_if_null_` through the conditional exit
   contract, and `seprintf` returning its destination, with
   `PinnedHelperPreserves` maintaining the state invariant. The selected-body
   proofs instantiate `depth` from the actual `machineAt` in `runInstrsWith`
   and derive `2 ≤ depth` from the explicit fuel bound. The path oracles
   satisfy `PinnedExternContract`, and each path witness closes with concrete
   admission, profile and extern premises and an `.ok` equation.

## 10. Harness, checks and negative controls

The harness under `tests/newuidmap/bridge/totality` has modes `--axioms`,
`--fixtures`, `--digest`, `--docs`, `--negative` and `--all`; no mode means all
modes. The current harness reports:

totality census rows: 214
totality guard rows: 21

- `--axioms` builds `Sealean.Newuidmap.Bridge.Totality`, scans
  `Totality.lean` for `sorry`, `sorryAx`, `native_decide` and `axiom`, checks
  one declaration per census entry, elaborates `Check.lean`, requires exactly
  one `#print axioms` report per census declaration naming only `propext`,
  `Classical.choice` and `Quot.sound` with no `sorryAx`, and compares the
  parsed reports against the per-declaration table below.
- `--fixtures` elaborates `Fixtures.lean` and enforces the exact `#guard` count
  reported above. The diagnostic rows cover the fuel values at one and two
  ranges, the three terminal outcome predicates on concrete values, the
  `totalityArgStrings` content and lengths, concrete `pinnedTrivialTotalOracle`
  answers, the negative/nonpositive-range `VerifyRangesAdmission` pointer-shape
  sanity guard (a non-errno pointer `pw` is accepted and a non-pointer integer
  rejected, matching the unconditional admission conjunct tied by an
  equivalence lemma), the `WriteMappingAdmission` witness-map-file block
  separation guard (`witnessMapPathBlock` is neither `0`, nor
  `Sealean.Extern.errnoBlock`, nor `exitBoundaryBlock`, and its pointer/literal
  pair is a `CStringAt` witness), and non-tautology sanity checks between
  distinct fuels, exit codes and outcome shapes. The page's
  `GetMapRangesOutcome` check uses the equivalent `Val.isPtr` boolean mirror
  because the existential predicate has no evaluable `Decidable` instance.
- `--digest` verifies `source-digest.tsv` over the module, `Check.lean`,
  `Fixtures.lean` and `run.sh`.
- `--docs` checks every token in `required-docs.txt` and the exact census and
  guard counts on this page.
- `--negative` runs positive-control-guarded mutation controls: a duplicated
  census report, a falsified fuel guard, a falsified outcome guard, a missing
  page token, a stale census count, a stale guard count, a stale page axiom
  cell, a mutated source digest, injected forbidden tokens (`sorry`,
  `sorryAx`, `native_decide`, `axiom`) and a failing `lake env lean` stub for
  the axiom census. Each control checks that the unmutated copy passes before
  the mutation is rejected.
- `census.sh --write` refreshes `Check.lean`, the `run.sh` census array and the
  page table skeleton from the module's public declarations;
  `--axioms-report FILE` fills the table cells from a saved `Check.lean`
  output while preserving existing rows for unchanged declarations.
- The observed whole-gate run `bash tests/newuidmap/bridge/totality/run.sh --all`
  exited `0` with `244 passed, 0 failed`, including the 214-declaration
  census, 214 axiom reports, 21 fixture guards, digest, docs tokens/counts and
  all positive-control-guarded negative controls; the retained log is
  `evidence-t2/Totality/run-all.log`.

## 11. Receipt and axiom census

The fresh whole-module build, trace copy and `Check.lean` axiom report for
`Sealean.Newuidmap.Bridge.Totality` are recorded under
`evidence-t2/Totality/` with target `Sealean`, Lean toolchain
`leanprover/lean4:v4.35.0` (Lean 4.35.0, Lake 5.0.0-src), allowed axioms
`{propext, Classical.choice, Quot.sound}`, no `sorryAx`, source sha256 matching
the module, build log, trace and assumption/axiom rows. The `--verbose` build
completed 96 jobs and `lake env lean tests/newuidmap/bridge/totality/Check.lean`
exited `0`, reproducing the 214-row axiom report filled into the table below.
The fresh receipt was produced on the worker with the matching
`leanprover/lean4:v4.35.0` toolchain and `omp-proof receipt`/`omp-proof axioms`
over the committed module bytes; `proof-receipt.json` binds the module sha256,
build log, trace and the 214-row assumption report, and `axioms-report.json`
records the per-theorem axiom census with no `sorryAx` and no excess axioms.
The observed fields are:

| receipt field | observed value |
| --- | --- |
| commit | `0fc94969a0e172d13d4297f582c06e7967ca08b4` |
| source sha256 | `89f08c9febdfca8ebe9a6568fecdb4c1ca39adb97f63606eaa4642f47b56c261` |
| proof receipt sha256 | `293355dcedef34ef70e9eea5e40a7ab5db09b583798a894be505e9c97b80c2c1` |
| axioms report sha256 | `8d1cc3e2034410197da5990d234abcb4cc8e06503a13bce00107f8dce2e8bd0e` |
| build log sha256 | `50f0fec7613935ec528462a61f0da5b977c6e5a908900d762c32ae8f45fa0849` |
| module trace sha256 | `35a1ab4dfe374639ecdefcd2cb44c0c613f673fcdf0017fcc619797d0e6ef3bb` |
| assumption rows | 214 declarations, 0 `sorryAx` |

<!-- BEGIN AXIOM TABLE -->
| declaration | axioms |
| --- | --- |
| `pinnedProfileFuel` | none |
| `getMapRangesFuel` | none |
| `verifyRangesFuel` | none |
| `writeMappingFuel` | none |
| `GetMapRangesOutcome` | none |
| `VerifyRangesOutcome` | none |
| `WriteMappingOutcome` | none |
| `pinned_fuel_bounds` | none |
| `PinnedMemProfile` | none |
| `PinnedPointerGlobal` | `propext`, `Classical.choice`, `Quot.sound` |
| `PinnedOptionalPointerGlobals` | `propext`, `Classical.choice`, `Quot.sound` |
| `PinnedDbNssProfile` | `propext`, `Classical.choice`, `Quot.sound` |
| `PinnedLiteralReady` | `propext` |
| `PinnedStringsProfile` | `propext` |
| `PinnedFrameInvariant` | none |
| `PinnedStateProfile` | `propext`, `Classical.choice`, `Quot.sound` |
| `PinnedRuntimeInvariant` | `propext`, `Classical.choice`, `Quot.sound` |
| `ArgvStringsAt` | `propext`, `Classical.choice`, `Quot.sound` |
| `MappingArrayProfile` | `propext`, `Classical.choice`, `Quot.sound` |
| `PinnedPasswdProfile` | `propext`, `Classical.choice`, `Quot.sound` |
| `PinnedBufferSpare` | none |
| `PinnedAdmissionState` | `propext`, `Classical.choice`, `Quot.sound` |
| `GetMapRangesAdmission` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyRangesAdmission` | `propext`, `Classical.choice`, `Quot.sound` |
| `WriteMappingAdmission` | `propext`, `Classical.choice`, `Quot.sound` |
| `OracleTotalPost` | none |
| `PinnedWorldFrame` | none |
| `PinnedWorldFrameNoCreds` | none |
| `FramedPost` | none |
| `PinnedErrorReportPre` | none |
| `PinnedExitPre` | none |
| `PinnedCallocPre` | none |
| `PinnedCallocPost` | none |
| `PinnedStrcmpPre` | `propext` |
| `PinnedStrcmpPost` | `propext` |
| `PinnedSeteuidPre` | none |
| `PinnedClosePre` | none |
| `PinnedExternContract` | `propext` |
| `pinnedTrivialTotalOracle` | `propext` |
| `pinned_trivial_total_oracle_contract` | `propext`, `Quot.sound` |
| `pinned_total_oracle_witness` | `propext`, `Quot.sound` |
| `PinnedEntry` | none |
| `SelectedStringsPinned` | `propext` |
| `ResolvesTo` | none |
| `SelectedHelperResolutionPinned` | none |
| `SelectedBodiesPinned` | `propext`, `Quot.sound` |
| `StatusCellSafe` | none |
| `PinnedHelperPre` | `propext` |
| `PinnedHelperPost` | `propext`, `Classical.choice`, `Quot.sound` |
| `StatusCellOnlyChange` | none |
| `PinnedHelperPreserves` | none |
| `PinnedHelperContract` | `propext`, `Classical.choice`, `Quot.sound` |
| `PinnedProfileContract` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.evalExpr_ident_local` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.evalExpr_ident_global` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.evalExpr_intConst` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.evalExpr_strLit` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.evalExpr_call_direct` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.evalExpr_call_indirect` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.evalExpr_memberPtr_none` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.evalExpr_member_none` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.evalExpr_postIncr` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.evalExpr_unary_not` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.evalExpr_unary_indirection` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.evalExpr_binary` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.evalExpr_assign` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.evalExpr_comma` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.evalExpr_stmtExpr` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.evalExpr_compound` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.evalLValue_ident_local` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.evalLValue_memberPtr_none` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.evalArgs_nil` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.evalArgs_cons` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.runInstrsWith_nop` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.runInstrsWith_enterScope` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.runInstrsWith_exitScope` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.runInstrsWith_goto` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.runInstrsWith_eval` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.runInstrsWith_jumpIfFalse` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.runInstrsWith_jumpIfTrue` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.runInstrsWith_ret_none` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.runInstrsWith_ret_some` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.runInstrsWith_decl` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.evalLValue_unary_indirection` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.evalExpr_ident_func` | `propext`, `Classical.choice`, `Quot.sound` |
| `VerifyLemmas.evalExpr_cond` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_evalExpr_intConst` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_evalExpr_ident_local` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_evalExpr_ident_global` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_evalLValue_unary_indirection` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_evalExpr_assign` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_evalExpr_ident_func` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_evalExpr_cond` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_evalExpr_binary` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_bindParams_step` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_statusCellOnlyChange_writeRange` | `propext` |
| `totality_statusCellOnlyChange_writeRange4` | `propext` |
| `totality_runInstrsWith_ret_some` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_evalM_get_bind` | none |
| `totality_evalM_bind_apply` | none |
| `totality_evalM_pure_apply` | none |
| `totality_evalM_set_apply` | none |
| `totality_evalM_get_apply` | none |
| `totality_evalM_ret_apply` | none |
| `totality_canonical_i32_zero` | `propext`, `Quot.sound` |
| `totality_canonical_u8_zero` | `propext`, `Quot.sound` |
| `totality_canonical_u64_zero` | `propext`, `Quot.sound` |
| `totality_canonical_ptr` | `propext`, `Quot.sound` |
| `totality_mem_store_shape` | `propext` |
| `totality_storeScalar_shape` | `propext` |
| `totality_storeScalar_ok_of` | `propext`, `Quot.sound` |
| `totality_storeScalar_block_shape` | `propext` |
| `totality_storeAtObj_scalar_succeeds` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_fresh_canWrite` | `propext`, `Quot.sound` |
| `totality_finishReturn_scalar_ret` | `propext`, `Classical.choice`, `Quot.sound` |
| `TotalityShape` | none |
| `totality_openFrame_zeroStub` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_runFunction_zeroStub` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_zeroStub_callWith` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_loadScalar_ok_blocks_ne` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_loadScalar_congr_blocks` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_cstringAt_blocks_ne` | `propext` |
| `totality_cstringAt_congr_blocks` | `propext`, `Quot.sound` |
| `totality_mem_of_find?_some` | `propext` |
| `totality_globalOf?_mem` | `propext` |
| `totality_stringBlock?_mem` | `propext` |
| `totality_wellFormedB_update_mem` | `propext` |
| `TotalityShape.preserves` | `propext` |
| `TotalityShape.runtimeInvariant` | `propext`, `Classical.choice`, `Quot.sound` |
| `TotalityStatusShape` | none |
| `totality_statusCellOnlyChange_canWrite` | `propext`, `Quot.sound` |
| `TotalityStatusShape.runtimeInvariant` | `propext`, `Classical.choice`, `Quot.sound` |
| `TotalityStatusShape.preserves_strtou` | `propext` |
| `totalityHelperNames` | none |
| `totalityIsHelperName` | none |
| `totalityLogGetLogfd` | none |
| `totalityLogGetProgname` | none |
| `totalityStrtouNoneg` | none |
| `totalityMapsLowerRoot` | none |
| `totalityMyCapset` | none |
| `totalityMallocarray` | none |
| `totalityExitIfNull` | none |
| `totalitySprintf` | none |
| `totalitySamedevOpenat` | none |
| `totalityWriteFull` | none |
| `totalityFprintec` | none |
| `totalityVerifyRange` | none |
| `totalityStrtouSlots` | none |
| `totality_slotLayout_strtou` | none |
| `totalityStrtouFrame` | none |
| `totality_strtou_frameSize` | `propext`, `Quot.sound` |
| `totality_strtou_local_status` | none |
| `totality_storeScalar_blocks_other` | `propext` |
| `totality_storeScalar_next` | `propext` |
| `totality_finishReturn_u64_fresh` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_eval_strtou_assign` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_storeAtObj_scalar_load_canonical` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_openFrame_strtou` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_finishReturn_void` | `propext`, `Classical.choice`, `Quot.sound` |
| `totalityExitFrame` | none |
| `totality_slotLayout_exitIfNull` | none |
| `totality_exit_frameSize` | `propext`, `Quot.sound` |
| `totality_openFrame_exitIfNull` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_eval_exit_cond_null` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_eval_exit_cond_nonnull` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_runFunction_strtou` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_runFunction_exitIfNull_null` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_runFunction_exitIfNull_nonnull` | `propext`, `Classical.choice`, `Quot.sound` |
| `totalityModelRefs` | none |
| `totalityModelCtx` | none |
| `totalityModelOracle` | `propext` |
| `totality_find?_filter_eq` | `propext` |
| `totality_find?_none_of_false` | `propext` |
| `totality_find?_append_none` | `propext`, `Quot.sound` |
| `totality_find?_some_of_mem` | `propext` |
| `totality_find?_some_sound` | `propext` |
| `totality_eq_of_mem_filter_singleton` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_funcOf?_of_stub` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_resolve_log_get_logfd` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_resolve_log_get_progname` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_resolve_strtou_noneg` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_resolve_maps_lower_root` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_resolve_my_capset` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_resolve_mallocarray` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_resolve_exit_if_null` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_resolve_seprintf` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_resolve_samedev_openat` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_resolve_write_full` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_resolve_fprintec` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_resolve_verify_range` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_zeroStub_contract` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_helper_log_get_logfd` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_helper_log_get_progname` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_helper_maps_lower_root` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_helper_my_capset` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_helper_mallocarray` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_helper_seprintf` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_helper_samedev_openat` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_helper_write_full` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_helper_fprintec` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_helper_verify_range` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_helper_strtou_noneg` | `propext`, `Classical.choice`, `Quot.sound` |
| `totality_helper_exit_if_null_` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_model_context_witness` | `propext`, `Classical.choice`, `Quot.sound` |
| `totalityArgStrings` | none |
| `pinned_get_map_ranges_total` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_verify_ranges_total` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_write_mapping_total` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_selected_bodies_total` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_totality_refusal_witness` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_totality_allocation_witness` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_totality_write_failure_witness` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_totality_success_witness` | `propext`, `Classical.choice`, `Quot.sound` |
| `pinned_totality_malformed_witness` | `propext`, `Classical.choice`, `Quot.sound` |
<!-- END AXIOM TABLE -->

## 12. Trust boundary and exclusions

The proved statements cover the three selected bodies at `runUnit` level under
`SelectedBodiesPinned` (selected entries, selected-string tables, direct
helper resolutions and pointwise `fieldsOf?` record-layout lookups), the
reduced admission predicates (including the unconditional non-errno pointer
shape for `VerifyRangesAdmission` and the non-errno `map_file` block for
`WriteMappingAdmission`), the revised `PinnedStateProfile` string/global
separation, the eleven-name
`FramedPost`/`PinnedExternContract` and the named `PinnedProfileContract`
premise. The non-selected helper bodies are not proved; their call shapes,
fuel bound, pre/post conditions and `PinnedHelperPreserves` state discipline
are explicit premises. The extern oracles are named total contracts, not a
model of libc, the kernel, the filesystem or NSS; formatter, base-0 parsing,
allocation-library, syscall and va-list externs inside non-selected helpers
remain under the profile contract. The model-context and path witnesses use a
concrete execution context and nonstatic stub helper entries chosen for the
witness; they do not alter the selected entries and do not assert that the
full shadow-utils program or its admitted artifact has that context.

Excluded: compiler, binary, ABI, linker, machine-code or source `Program`
correspondence; relational heap/event reconciliation; live NSS or live-store
behavior; discharged non-selected helper bodies; discharge of any later
roadmap item; claims about inputs outside the stated admission predicates
(including negative `write_mapping` ranges); and any unrecorded receipt or
unrun gate.
