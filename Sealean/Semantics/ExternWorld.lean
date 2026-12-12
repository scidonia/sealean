/-
The process world the libc and syscall contracts are stated over, the contract
vocabulary, and the errno family.

A contract is a specification over a process world, not a proof of a library
implementation: the world carries the observable state the refinement reads —
the caller heap, the descriptor table and its offsets, file contents, the stat
table, `errno`, allocation liveness, the passwd/group snapshot, the process
credentials, the descriptor handles, the log stream, the passwd lock and the
exit handler list. `Contract.Realized` is the trusted-interface assumption that
the runtime honours a returning contract; `Contract.WorldFrame` and
`Contract.HeapFrame` name the two frames the laws project.
-/

import Sealean.Contracts.Footprint
import Sealean.Core.Mem

namespace Sealean.Extern

open Sealean.Contracts

/-! ## Roles and argument shapes -/

/-- The role a symbol plays in the frozen call inventory. `getopt` and
`timeRandom` are part of the vocabulary so the inventory can state that their
families are empty rather than leave them unrepresented. -/
inductive Role where
  | fdFile
  | stringFormat
  | process
  | passwdGroup
  | alloc
  | dl
  | compilerBuiltin
  | errnoRole
  | syslogRole
  | assertRole
  | other
  | getopt
  | timeRandom
deriving DecidableEq, Repr

/-- The role's spelling in the frozen role table. -/
def Role.toString : Role → String
  | .fdFile => "fd/file"
  | .stringFormat => "string/format"
  | .process => "process"
  | .passwdGroup => "passwd/group"
  | .alloc => "alloc"
  | .dl => "dl"
  | .compilerBuiltin => "compiler-builtin"
  | .errnoRole => "errno"
  | .syslogRole => "syslog"
  | .assertRole => "assert"
  | .other => "other"
  | .getopt => "getopt"
  | .timeRandom => "time/random"

/-- Every role, in the order the inventory theorem counts them. -/
def Role.all : List Role :=
  [.fdFile, .stringFormat, .process, .passwdGroup, .alloc, .dl,
   .compilerBuiltin, .errnoRole, .syslogRole, .assertRole, .other, .getopt,
   .timeRandom]

/-- A symbol's argument shape: at least `min` arguments, and variadic when the
call site may pass more. -/
structure ArgShape where
  min : Nat
  variadic : Bool
deriving DecidableEq, Repr

/-! ## The process world's observable records -/

/-- The caller's credentials and login name. -/
structure Credentials where
  uid : Nat
  gid : Nat
  euid : Nat
  egid : Nat
  login : List UInt8
deriving DecidableEq, Repr

/-- A resolved passwd row: the fields the program reads. -/
structure PasswdRow where
  name : List UInt8
  uid : Nat
  gid : Nat
deriving DecidableEq, Repr

/-- A resolved group row. The frozen inventory calls no group lookup; the type
exists so the snapshot is whole and the empty group-call family is stated. -/
structure GroupRow where
  name : List UInt8
  gid : Nat
deriving DecidableEq, Repr

/-- A path's stat metadata, at the field values the program reads. -/
structure StatRow where
  uid : Nat
  gid : Nat
  mode : Nat
  size : Nat
deriving DecidableEq, Repr

/-- One open descriptor: the file it names, its read/write offset, and its
access and end-of-file flags. A `FILE` handle is identified by its descriptor;
the object model owns any concrete stream representation. -/
structure FdEntry where
  path : List UInt8
  off : Nat
  readable : Bool
  writable : Bool
  append : Bool
  eof : Bool
deriving DecidableEq, Repr

/-- The descriptor table: the next identity to hand out, and the live
descriptors keyed by number. -/
structure FdTable where
  next : Nat
  entries : List (Nat × FdEntry)
deriving DecidableEq, Repr

private def lookupEntries : List (Nat × FdEntry) → Nat → Option FdEntry
  | [], _ => none
  | (k, v) :: rest, fd => if k = fd then some v else lookupEntries rest fd

namespace FdTable

/-- The live entry for a descriptor, if any. -/
def lookup (t : FdTable) (fd : Nat) : Option FdEntry := lookupEntries t.entries fd

/-- Install a fresh descriptor at the table's next identity. -/
def install (t : FdTable) (e : FdEntry) : FdTable :=
  { next := t.next + 1, entries := (t.next, e) :: t.entries }

/-- Remove a descriptor. -/
def erase (t : FdTable) (fd : Nat) : FdTable :=
  { t with entries := t.entries.filter (fun p => p.1 ≠ fd) }

/-- Replace a descriptor's entry; the next identity is kept. -/
def update (t : FdTable) (fd : Nat) (e : FdEntry) : FdTable :=
  { t with entries := (fd, e) :: t.entries.filter (fun p => p.1 ≠ fd) }

theorem install_next (t : FdTable) (e : FdEntry) : (t.install e).next = t.next + 1 := rfl

theorem install_entries (t : FdTable) (e : FdEntry) :
    (t.install e).entries = (t.next, e) :: t.entries := rfl

theorem erase_entries (t : FdTable) (fd : Nat) :
    (t.erase fd).entries = t.entries.filter (fun p => p.1 ≠ fd) := rfl

theorem erase_next (t : FdTable) (fd : Nat) : (t.erase fd).next = t.next := rfl

theorem update_entries (t : FdTable) (fd : Nat) (e : FdEntry) :
    (t.update fd e).entries = (fd, e) :: t.entries.filter (fun p => p.1 ≠ fd) := rfl

theorem update_next (t : FdTable) (fd : Nat) (e : FdEntry) : (t.update fd e).next = t.next := rfl

theorem lookup_install (t : FdTable) (e : FdEntry) :
    (t.install e).lookup t.next = some e := by
  simp [lookup, install, lookupEntries]

theorem lookup_update_self (t : FdTable) (fd : Nat) (e : FdEntry) :
    (t.update fd e).lookup fd = some e := by
  simp [lookup, update, lookupEntries]

end FdTable

/-- The errno codes the contract layer names. The set is the codes the pinned
program's failure paths observe; a code outside it is not stated. -/
inductive Errno where
  | eperm
  | enoent
  | eintr
  | eio
  | ebadf
  | eagain
  | enomem
  | eacces
  | efault
  | ebusy
  | eexist
  | enotdir
  | einval
  | enospc
  | erofs
  | epipe
  | erange
  | enametoolong
  | enosys
  | enotempty
  | eloop
  | eoverflow
  | edquot
  | eopnotsupp
deriving DecidableEq, Repr

/-- The Linux x86-64 value of an errno code. -/
def Errno.number : Errno → Int
  | .eperm => 1
  | .enoent => 2
  | .eintr => 4
  | .eio => 5
  | .ebadf => 9
  | .eagain => 11
  | .enomem => 12
  | .eacces => 13
  | .efault => 14
  | .ebusy => 16
  | .eexist => 17
  | .enotdir => 20
  | .einval => 22
  | .enospc => 28
  | .erofs => 30
  | .epipe => 32
  | .erange => 34
  | .enametoolong => 36
  | .enosys => 38
  | .enotempty => 39
  | .eloop => 40
  | .eoverflow => 75
  | .eopnotsupp => 95
  | .edquot => 122

/-- Every errno code the vocabulary names. -/
def Errno.all : List Errno :=
  [.eperm, .enoent, .eintr, .eio, .ebadf, .eagain, .enomem, .eacces, .efault,
   .ebusy, .eexist, .enotdir, .einval, .enospc, .erofs, .epipe, .erange,
   .enametoolong, .enosys, .enotempty, .eloop, .eoverflow, .edquot, .eopnotsupp]

/-- A contract's errno discipline: which code a failure sets, which code a
success sets, or none. -/
inductive ErrnoPolicy where
  | none
  | onFailure (e : Errno)
  | onSuccess (e : Errno)
deriving DecidableEq, Repr

/-! ## Declared effects -/

/-- The descriptor-table observable a contract changes. -/
inductive FdEffect where
  | none
  | openFresh
  | closeTarget
  | readPrefix
  | writePrefix
  | statRecord
  | pathChange
  | streamWrap
deriving DecidableEq, Repr

/-- The allocation observable a contract changes. -/
inductive AllocEffect where
  | none
  | fresh
  | zeroed
  | prefix
  | release
deriving DecidableEq, Repr

/-- The passwd/group observable a contract changes. -/
inductive DbEffect where
  | none
  | staticRecord
  | resultRecord
  | lockChange
deriving DecidableEq, Repr

/-- The credential observable a contract changes. -/
inductive CredsEffect where
  | none
  | read
  | change
deriving DecidableEq, Repr

/-- The descriptor-handle observable a contract changes. -/
inductive DlEffect where
  | none
  | handle
  | symbol
  | error
deriving DecidableEq, Repr

/-- What a contract declares it may read and write: heap footprints plus the
process fields it touches. The heap part is the existing `Footprint`; no second
frame vocabulary is introduced. -/
structure Effect where
  reads : Footprint
  /-- The footprint of locations the contract can name independently of its
  arguments; a range reached through a pointer argument is named by
  `bufferWrites` and by the post. -/
  writes : Footprint
  /-- The argument indices whose pointed-to range the call writes. -/
  bufferWrites : List Nat
  fd : FdEffect
  fileGrowth : Bool
  errno : ErrnoPolicy
  alloc : AllocEffect
  db : DbEffect
  creds : CredsEffect
  dl : DlEffect
  log : Bool
  noReturn : Bool
deriving DecidableEq, Repr

namespace Effect

/-- The effect that reads and writes nothing and changes no process field. -/
def empty : Effect where
  reads := Footprint.empty
  writes := Footprint.empty
  bufferWrites := []
  fd := .none
  fileGrowth := false
  errno := .none
  alloc := .none
  db := .none
  creds := .none
  dl := .none
  log := false
  noReturn := false

end Effect

/-! ## The world -/

/-- The process world a contract is stated over. Only `mem` is the caller heap;
the other fields are the external state the refinement reads. -/
structure World where
  mem : Mem
  fds : FdTable
  files : List UInt8 → List UInt8
  stats : List UInt8 → StatRow
  errno : Option Errno
  passwd : List PasswdRow
  group : List GroupRow
  creds : Credentials
  pid : Nat
  dlHandles : List Nat
  log : List (List UInt8)
  lock : Bool
  exitHandlers : List Nat

namespace World

/-- The default world: an empty heap, descriptors starting at 3, empty tables,
no errno, zero credentials, pid 1, no handles, no log, an unheld lock and no
exit handlers. -/
def empty : World where
  mem := Mem.empty
  fds := { next := 3, entries := [] }
  files := fun _ => []
  stats := fun _ => { uid := 0, gid := 0, mode := 0, size := 0 }
  errno := none
  passwd := []
  group := []
  creds := { uid := 0, gid := 0, euid := 0, egid := 0, login := [] }
  pid := 1
  dlHandles := []
  log := []
  lock := false
  exitHandlers := []

/-- The world with only a heap: every process field is default and `mem` is the
given heap. This is the projection the step bridge uses. -/
def heapOnly (m : Mem) : World := { empty with mem := m }

/-- The world invariant, as a computable conjunction: every descriptor key is
below the next identity, every descriptor's offset is within its file, the
descriptor keys are distinct, the heap's next identity is allocatable, and the
passwd and group snapshots are unique by id and by name. -/
def wellFormedB (w : World) : Bool :=
  w.fds.entries.all (fun p => p.1 < w.fds.next) &&
  w.fds.entries.all (fun p => p.2.off ≤ (w.files p.2.path).length) &&
  (w.fds.entries.map (fun p => p.1)).Nodup &&
  decide (0 < w.mem.next) &&
  (w.mem.blocks w.mem.next).isNone &&
  (w.passwd.map (fun r => r.uid)).Nodup &&
  (w.passwd.map (fun r => r.name)).Nodup &&
  (w.group.map (fun r => r.gid)).Nodup &&
  (w.group.map (fun r => r.name)).Nodup

/-- The world invariant. -/
def WellFormed (w : World) : Prop := w.wellFormedB = true

end World

/-- The heap's next identity is allocatable: positive and not live. -/
def memNextFresh (m : Mem) : Bool := decide (0 < m.next) && (m.blocks m.next).isNone

/-! ## Heap relations and writers -/

/-- The `len` cells starting at `(b, o)`, as memory values. -/
def memBytesAt (m : Mem) (b : Block) (o : Offset) (len : Nat) : List MemVal :=
  (List.range len).map (fun i => (m.cell? b (o + i)).getD .undef)

/-- The cells starting at `(b, o)` hold `bs`, byte for byte. -/
def memBytesEq (m : Mem) (b : Block) (o : Offset) (bs : List UInt8) : Prop :=
  ∀ i : Nat, i < bs.length → m.cell? b (o + i) = some (.byte (bs.getD i 0))

/-- Computable form of `memBytesEq`. -/
def memBytesEqB (m : Mem) (b : Block) (o : Offset) (bs : List UInt8) : Bool :=
  (List.range bs.length).all
    (fun i => decide (m.cell? b (o + i) = some (.byte (bs.getD i 0))))

/-- The cells at `(b, o)` hold the pointer `p`, as eight fragment cells. -/
def memPtrAt (m : Mem) (b : Block) (o : Offset) (p : Val) : Prop :=
  ∀ i : Nat, i < 8 → m.cell? b (o + i) = some (.frag p 8 i)

/-- Every cell of the range `[o, o + len)` is writable in a live block. -/
def memRangeWritable (m : Mem) (b : Block) (o : Offset) (len : Nat) : Prop :=
  ∃ blk : Alloc, m.blocks b = some blk ∧ blk.canWrite o len = true

/-- The heap after writing `bs` at `(b, o)`. The writes are the caller's;
whether the range was writable is the contract's precondition. -/
def memWriteBytes (m : Mem) (b : Block) (o : Offset) (bs : List UInt8) : Mem :=
  { m with
    blocks := fun x =>
      if x = b then
        (match m.blocks b with
         | none => none
         | some blk => some (blk.writeRange o (bs.map MemVal.byte)))
      else m.blocks x }

theorem memWriteBytes_blocks_ne (m : Mem) (b : Block) (o : Offset) (bs : List UInt8)
    {x : Block} (hx : x ≠ b) : (memWriteBytes m b o bs).blocks x = m.blocks x := by
  simp [memWriteBytes, hx]

theorem memWriteBytes_blocks_self (m : Mem) (b : Block) (o : Offset) (bs : List UInt8) :
    (memWriteBytes m b o bs).blocks b =
      (m.blocks b).map (fun blk => blk.writeRange o (bs.map MemVal.byte)) := by
  cases h : m.blocks b <;> simp [memWriteBytes, h]

theorem memWriteBytes_cell_ne (m : Mem) (b : Block) (o : Offset) (bs : List UInt8)
    {x : Block} (hx : x ≠ b) (o' : Offset) :
    (memWriteBytes m b o bs).cell? x o' = m.cell? x o' := by
      simp [Mem.cell?, memWriteBytes, hx]

theorem map_byte_getD_option (bs : List UInt8) (i : Nat) (h : i < bs.length) :
    (Option.map MemVal.byte bs[i]?).getD MemVal.undef = MemVal.byte (bs[i]?.getD 0) := by
  have hsome : bs[i]? = some (bs[i]'h) := List.getElem?_eq_getElem h
  rw [hsome]
  rfl

theorem memWriteBytes_cell_self (m : Mem) (b : Block) (o : Offset) (bs : List UInt8)
    {blk : Alloc} (hblk : m.blocks b = some blk) (hin : o + bs.length ≤ blk.size)
    {i : Nat} (hi : i < bs.length) :
    (memWriteBytes m b o bs).cell? b (o + i) = some (.byte (bs.getD i 0)) := by
  have hb : o + i < o + bs.length := Nat.add_lt_add_left hi o
  have hlt : o + i < blk.size := Nat.lt_of_lt_of_le hb hin
  have hi' : i < (bs.map MemVal.byte).length := by simpa using hi
  have hsize : (blk.writeRange o (bs.map MemVal.byte)).size = blk.size :=
    Alloc.writeRange_size blk o (bs.map MemVal.byte)
  have hdata : (blk.writeRange o (bs.map MemVal.byte)).data (o + i) =
      (bs.map MemVal.byte).getD i .undef := Alloc.writeRange_at blk o _ hi'
  simp [Mem.cell?, memWriteBytes, hblk, hsize, hlt, hdata, map_byte_getD_option bs i hi]

theorem memWriteBytes_cell_out (m : Mem) (b : Block) (o : Offset) (bs : List UInt8)
    {i : Offset} (hi : ¬ (o ≤ i ∧ i < o + bs.length)) :
    (memWriteBytes m b o bs).cell? b i = m.cell? b i := by
  cases hb : m.blocks b with
  | none => simp [Mem.cell?, memWriteBytes, hb]
  | some blk =>
      have hfar : ¬ (o ≤ i ∧ i < o + (bs.map MemVal.byte).length) := by
        intro h
        exact hi ⟨h.1, by simpa using h.2⟩
      simp [Mem.cell?, memWriteBytes, hb, Alloc.writeRange_size,
        Alloc.writeRange_out blk o (bs.map MemVal.byte) hfar]

/-- The cells at `(b, o)` hold the bytes `bs` and then a NUL: a C string. -/
def CStringAtB (m : Mem) (b : Block) (o : Offset) (s : List UInt8) : Bool :=
  memBytesEqB m b o s && decide (m.cell? b (o + s.length) = some (.byte 0))

/-- A C string of `s` bytes followed by a NUL at `(b, o)`. -/
def CStringAt (m : Mem) (b : Block) (o : Offset) (s : List UInt8) : Prop :=
  CStringAtB m b o s = true

theorem memBytesEqB_eq {m : Mem} {b : Block} {o : Offset} {bs : List UInt8} :
    memBytesEqB m b o bs = true ↔ memBytesEq m b o bs := by
  simp [memBytesEqB, memBytesEq, List.all_eq_true, decide_eq_true_eq]

theorem cstringAtB_eq {m : Mem} {b : Block} {o : Offset} {s : List UInt8} :
    CStringAtB m b o s = true ↔ CStringAt m b o s := Iff.rfl

/-- The block identity of a stream handle: an address outside every caller
allocation. A handle is identified by its descriptor, which is its offset. -/
def fileHandleBlock : Block := 2 ^ 20 + 1

/-- The handle a stream constructor returns for descriptor `fd`. -/
def fileHandle (fd : Nat) : Val := .ptr fileHandleBlock fd

/-- A wholly writable allocation holding `s` and a NUL. -/
def stringBlock (s : List UInt8) : Alloc where
  size := s.length + 1
  data := fun j => if j < s.length then MemVal.byte (s.getD j 0) else MemVal.byte 0
  writable := fun _ => true

/-- A heap with block `1` holding `bs` and a NUL, wholly writable, and no other
live block. The fixture the string witnesses are stated over. -/
def heapWithString (bs : List UInt8) : Mem where
  blocks := fun x => if x = 1 then some (stringBlock bs) else none
  next := 2

/-- A heap whose block is a string block holds that C string at offset `0`. -/
theorem cstringAt_stringBlock {m : Mem} {b : Block} {s : List UInt8}
    (h : m.blocks b = some (stringBlock s)) : CStringAt m b 0 s := by
  unfold CStringAt CStringAtB
  rw [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rw [memBytesEqB_eq]
    intro i hi
    have hle : i < s.length + 1 := Nat.lt_of_lt_of_le hi (Nat.le_succ s.length)
    simp [Mem.cell?, h, stringBlock, hi, hle]
  · rw [decide_eq_true]
    simp [Mem.cell?, h, stringBlock]

/-- The cells of a string fixture hold the bytes. -/
theorem heapWithString_bytes (bs : List UInt8) :
    memBytesEq (heapWithString bs) 1 0 bs := by
  intro i hi
  have hle : i < bs.length + 1 := Nat.lt_of_lt_of_le hi (Nat.le_succ bs.length)
  simp [heapWithString, Mem.cell?, hi, hle, stringBlock]

/-- A byte read inside the left operand of an append is that operand's byte. -/
theorem getD_append_left (a b : List UInt8) {i : Nat} (h : i < a.length) :
    (a ++ b).getD i (0 : UInt8) = a.getD i 0 := by
  induction a generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero i)
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ k =>
          simp only [List.getD_cons_succ]
          have hk : k < xs.length := by simpa using h
          exact ih hk

/-- A byte read at the join of an append is the right operand's first byte. -/
theorem getD_append_at (a b : List UInt8) :
    (a ++ b).getD a.length (0 : UInt8) = b.getD 0 0 := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.length_cons, List.getD_cons_succ]
      exact ih

/-- The cells of a string fixture hold the bytes and then a NUL. -/
theorem heapWithString_cstring (bs : List UInt8) :
    CStringAt (heapWithString bs) 1 0 bs :=
  cstringAt_stringBlock rfl

/-- The little-endian bytes of a 32-bit value. -/
def encodeU32 (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n % 256), UInt8.ofNat ((n / 256) % 256),
   UInt8.ofNat ((n / 65536) % 256), UInt8.ofNat ((n / 16777216) % 256)]

/-- The cells at `(b, o)` hold the 64-bit value `n`, little-endian. -/
def memU64At (m : Mem) (b : Block) (o : Offset) (n : Nat) : Prop :=
  ∀ i : Nat, i < 8 →
    m.cell? b (o + i) = some (.byte (UInt8.ofNat ((n / 256 ^ i) % 256)))

/-- A failing call's world: every field except `errno` is unchanged and `errno`
names the failure. -/
def failedFrom (w : World) (e : Errno) (w' : World) : Prop :=
  w'.mem = w.mem ∧ w'.fds = w.fds ∧ w'.files = w.files ∧ w'.stats = w.stats ∧
  w'.passwd = w.passwd ∧ w'.group = w.group ∧ w'.creds = w.creds ∧
  w'.pid = w.pid ∧ w'.dlHandles = w.dlHandles ∧ w'.log = w.log ∧
  w'.lock = w.lock ∧ w'.exitHandlers = w.exitHandlers ∧ w'.errno = some e

/-- A failed call names its errno. -/
theorem failedFrom_errno {w w' : World} {e : Errno} (h : failedFrom w e w') :
    w'.errno = some e := by
  unfold failedFrom at h
  exact h.2.2.2.2.2.2.2.2.2.2.2.2


/-! ## Contract vocabulary -/

/-- A family core: a computable precondition, a post relation and a declared
effect. A symbol's contract is the core with the symbol's name, role and
arity. -/
structure Core where
  pre : World → List Val → Bool
  post : World → List Val → World → Val → Prop
  effect : Effect

/-- A symbol's contract: its name, role, argument shape, precondition,
postcondition and declared effect. -/
structure Contract where
  name : String
  role : Role
  arity : ArgShape
  pre : World → List Val → Bool
  post : World → List Val → World → Val → Prop
  effect : Effect

namespace Contract

/-- The trusted-interface predicate for a returning call: the contract is not
fail-stop, and every call meeting its precondition has a value and world
satisfying its postcondition. It is an assumption about the runtime, never a
proved implementation. -/
def Realized (c : Contract) : Prop :=
  c.effect.noReturn = false ∧
    ∀ w args, c.pre w args = true → ∃ v w', c.post w args w' v

/-- The non-heap frame: every process field outside the heap is unchanged. -/
def WorldFrame (_c : Contract) (w w' : World) : Prop :=
  w'.fds = w.fds ∧ w'.files = w.files ∧ w'.stats = w.stats ∧
  w'.errno = w.errno ∧ w'.passwd = w.passwd ∧ w'.group = w.group ∧
  w'.creds = w.creds ∧ w'.pid = w.pid ∧ w'.dlHandles = w.dlHandles ∧
  w'.log = w.log ∧ w'.lock = w.lock ∧ w'.exitHandlers = w.exitHandlers

/-- The heap frame for the fixed-region footprint: the next allocation identity
is kept and every cell outside the contract's argument-independent `writes`
footprint keeps its value. A range reached through a pointer argument is not in
`writes`; it is named by `bufferWrites` and bounded by the contract's post. -/
def HeapFrame (c : Contract) (w w' : World) : Prop :=
  w'.mem.next = w.mem.next ∧
    ∀ l : Loc, l ∉ c.effect.writes →
      w'.mem.cell? l.block l.off = w.mem.cell? l.block l.off

end Contract

namespace Core

/-- A contract from a family core; the name, role and arity are the row's. -/
def toContract (c : Core) (name : String) (role : Role) (arity : ArgShape) : Contract :=
  { name := name, role := role, arity := arity, pre := c.pre, post := c.post,
    effect := c.effect }

end Core

/-! ## The errno family -/

/-- The errno cell's distinguished block: an address outside every caller
allocation, so the pointer the program stores is stable. -/
def errnoBlock : Block := 2 ^ 20

/-- The errno cell. -/
def errnoCell : Loc := ⟨errnoBlock, 0⟩

/-- The pointer `__errno_location` returns. -/
def errnoPointer : Val := .ptr errnoBlock 0

/-- `__errno_location`'s post: no arguments, the stable errno-cell pointer, and
the world unchanged. The cell's value is `World.errno`. -/
def errnoLocationPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  args = [] ∧ v = errnoPointer ∧ w' = w

/-- The errno-cell contract. -/
def errnoLocationCore : Core where
  pre := fun w args => decide (args = []) && w.wellFormedB
  post := errnoLocationPost
  effect := { Effect.empty with reads := ⟨[errnoCell]⟩ }

/-- `__errno_location` as a symbol contract. -/
def errnoLocationContract : Contract :=
  errnoLocationCore.toContract "__errno_location" .errnoRole ⟨0, false⟩

/-- The errno pointer is stable: two calls at the same world return the same
pointer, so a stored address keeps denoting the errno cell. -/
theorem errnoLocation_stable {w w' : World} {v₁ v₂ : Val}
    (h₁ : errnoLocationCore.post w [] w' v₁)
    (h₂ : errnoLocationCore.post w [] w' v₂) : v₁ = v₂ := by
  simp only [errnoLocationCore, errnoLocationPost] at h₁ h₂
  rw [h₁.2.1, h₂.2.1]

/-- The errno contract is inhabited: the empty world satisfies the
precondition and one call satisfies the post. -/
theorem errnoLocation_witness :
    errnoLocationCore.pre World.empty [] = true ∧
      errnoLocationCore.post World.empty [] World.empty errnoPointer := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp [errnoLocationCore, World.wellFormedB, World.empty, Mem.empty]

/-- The empty world is well formed; the world invariant is inhabited. -/
theorem World.empty_wellFormed : World.empty.WellFormed := by
  simp [World.WellFormed, World.wellFormedB, World.empty, Mem.empty]

/-- A world with only a heap is well formed exactly when the heap's next
identity is allocatable. -/
theorem World.heapOnly_wellFormed {m : Mem} (h : memNextFresh m = true) :
    (World.heapOnly m).WellFormed := by
  unfold World.WellFormed World.wellFormedB World.heapOnly
  unfold memNextFresh at h
  simp [World.empty] at h ⊢
  exact h

/-! ## Axiom report -/

#print axioms errnoLocation_stable
#print axioms errnoLocation_witness
#print axioms World.empty_wellFormed
#print axioms World.heapOnly_wellFormed

end Sealean.Extern
