/-
The descriptor, file and passwd/group contracts, and the allocation contracts:
one named pre/post/effect contract per symbol, over the process world of
`Sealean.Semantics.ExternWorld`.

A contract states the observable the refinement reads — a fresh descriptor, a
removed descriptor, a byte prefix and an offset advance, file growth, a stat
record written into the caller's buffer, an immutable passwd snapshot, a fresh
allocation and its release. It is not a proof of a library implementation. Each
family law is a projection of the corresponding post relation; the concrete
witnesses at the end of each section show the post is inhabited.
-/

import Sealean.Semantics.ExternWorld
import Sealean.Semantics.Alloc

namespace Sealean.Extern

open Sealean.Contracts

/-! ## File-table and record helpers -/

/-- The first `n` bytes of `f` starting at `off`. -/
def filePrefix (f : List UInt8) (off n : Nat) : List UInt8 := (f.drop off).take n

/-- The integer a file byte denotes: the byte at `i`, or `0` past the end. -/
def byteAt (f : List UInt8) (i : Nat) : Int := ((f.getD i 0 : UInt8)).toNat

/-- `f` padded with zero bytes up to length `n`. -/
def padTo (f : List UInt8) (n : Nat) : List UInt8 :=
  f ++ List.replicate (n - f.length) (0 : UInt8)

/-- The file after writing `bs` at `off`: the old prefix, the written bytes, and
the old suffix, with a gap past the old end zero-filled. -/
def fileSplice (f : List UInt8) (off : Nat) (bs : List UInt8) : List UInt8 :=
  (padTo f off).take off ++ bs ++ f.drop (off + bs.length)

/-- The prefix of `bs` through the first newline, or all of `bs` when it carries
none. -/
def throughNewline : List UInt8 → List UInt8
  | [] => []
  | c :: cs => if c = 10 then [c] else c :: throughNewline cs

/-- The bytes `fgets` reads at `off`: the file's next at most `n - 1` bytes,
cut after the terminating newline when one occurs within that bound. -/
def fgetsLine (f : List UInt8) (off n : Nat) : List UInt8 :=
  throughNewline ((f.drop off).take (n - 1))

/-- The line `getline` reads at `off`: the bytes through the first newline
inclusive, or the remainder at end of file. -/
def getlineLine (f : List UInt8) (off : Nat) : List UInt8 :=
  throughNewline (f.drop off)

/-- The position `fseek` installs for a valid whence: `SEEK_SET` (`0`) is `pos`
from the start, `SEEK_CUR` (`1`) is the entry's offset plus `pos`, and
`SEEK_END` (`2`) is the file's length plus `pos`. -/
def fseekOffset (e : FdEntry) (fileLen : Nat) (pos wc : Int) : Nat :=
  match wc with
  | 0 => pos.toNat
  | 1 => ((e.off : Int) + pos).toNat
  | _ => fileLen + pos.toNat

/-- Byte offset of `st_uid` in the stat record. -/
def statUidOff : Offset := 28
/-- Byte offset of `st_gid` in the stat record. -/
def statGidOff : Offset := 32
/-- The size of the stat record the contract writes. -/
def statSize : Nat := 144

/-! ## fd/file contracts -/

/-- `open`'s precondition: a well-formed world and a path pointer. -/
def openPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr b _, .int _, .int _] => decide (b ≠ 0)
     | _ => false)

/-- `open`'s post: a fresh descriptor at the table's next identity, offset `0`,
file bytes and heap unchanged, or `-1` with `ENOENT` or `EACCES`. -/
def openPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ b : Block, ∃ o : Offset, ∃ fl : Int, ∃ md : Int, ∃ path : List UInt8,
      args = [.ptr b o, .int fl, .int md] ∧ CStringAt w.mem b o path ∧
      w.fds.lookup w.fds.next = none ∧
      v = .int (w.fds.next : Int) ∧
      w'.fds = w.fds.install
        { path := path, off := 0, readable := true, writable := true,
          append := false, eof := false } ∧
      w'.files = w.files ∧ w'.mem = w.mem ∧ w'.errno = w.errno) ∨
    (∃ b : Block, ∃ o : Offset, ∃ fl : Int, ∃ md : Int,
      args = [.ptr b o, .int fl, .int md] ∧ v = .int (-1) ∧
      (failedFrom w .enoent w' ∨ failedFrom w .eacces w'))

/-- The `open` contract. -/
def openCore : Core where
  pre := openPre
  post := openPost
  effect := { Effect.empty with fd := .openFresh, errno := .onFailure .enoent }

def openContract : Contract := openCore.toContract "open" .fdFile ⟨3, false⟩

/-- `close`'s precondition: a live descriptor. -/
def closePre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.int fd] => decide (0 ≤ fd) && (w.fds.lookup fd.toNat).isSome
     | _ => false)

/-- `close`'s post: `0` and exactly the named descriptor removed, or `-1` with
`EBADF`. -/
def closePost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ fd : Nat, args = [.int (fd : Int)] ∧
      v = .int 0 ∧ w'.fds = w.fds.erase fd ∧
      w'.files = w.files ∧ w'.mem = w.mem ∧ w'.errno = w.errno) ∨
    (∃ fd : Nat, args = [.int (fd : Int)] ∧ v = .int (-1) ∧
      failedFrom w .ebadf w')

/-- The `close` contract. -/
def closeCore : Core where
  pre := closePre
  post := closePost
  effect := { Effect.empty with fd := .closeTarget, errno := .onFailure .ebadf }

def closeContract : Contract := closeCore.toContract "close" .fdFile ⟨1, false⟩

/-- `read`'s precondition: a live descriptor and a writable caller buffer. -/
def readPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.int fd, .ptr b o, .int n] =>
         decide (0 ≤ fd) && decide (0 ≤ n) &&
           w.mem.inBounds b o n.toNat && w.mem.writable b o n.toNat &&
           (w.fds.lookup fd.toNat).isSome
     | _ => false)

/-- `read`'s post: the requested prefix, the count, the advanced offset, the
buffer holding those bytes, and every other field unchanged. -/
def readPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ fd : Nat, ∃ e : FdEntry, ∃ b : Block, ∃ o : Offset, ∃ n : Nat,
    ∃ bytes : List UInt8,
      args = [.int (fd : Int), .ptr b o, .int (n : Int)] ∧
      w.fds.lookup fd = some e ∧
      bytes = filePrefix (w.files e.path) e.off n ∧
      v = .int (bytes.length : Int) ∧
      w'.fds = w.fds.update fd
        { e with off := e.off + bytes.length,
                 eof := decide ((w.files e.path).length ≤ e.off + bytes.length) } ∧
      w'.files = w.files ∧
      w'.mem = memWriteBytes w.mem b o bytes ∧
      memBytesEq w'.mem b o bytes ∧
      w'.errno = w.errno) ∨
    (∃ fd : Nat, ∃ b : Block, ∃ o : Offset, ∃ n : Nat,
      args = [.int (fd : Int), .ptr b o, .int (n : Int)] ∧
      v = .int (-1) ∧ failedFrom w .ebadf w')

/-- The `read` contract. -/
def readCore : Core where
  pre := readPre
  post := readPost
  effect := { Effect.empty with fd := .readPrefix, errno := .onFailure .ebadf, bufferWrites := [1]}

def readContract : Contract := readCore.toContract "read" .fdFile ⟨3, false⟩

/-- `write`'s precondition: a live descriptor and a readable caller buffer. -/
def writePre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.int fd, .ptr b o, .int n] =>
         decide (0 ≤ fd) && decide (0 ≤ n) &&
           w.mem.inBounds b o n.toNat && (w.fds.lookup fd.toNat).isSome
     | _ => false)

/-- `write`'s post: the count written, the file grown with the written bytes at
the offset, the advanced offset, and the descriptor table unchanged. -/
def writePost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ fd : Nat, ∃ e : FdEntry, ∃ b : Block, ∃ o : Offset, ∃ n : Nat,
    ∃ bytes : List UInt8,
      args = [.int (fd : Int), .ptr b o, .int (n : Int)] ∧
      w.fds.lookup fd = some e ∧
      memBytesEq w.mem b o bytes ∧ bytes.length = n ∧
      v = .int (bytes.length : Int) ∧
      w'.fds = w.fds.update fd { e with off := e.off + bytes.length } ∧
      w'.files = (fun p => if p = e.path then fileSplice (w.files e.path) e.off bytes
                          else w.files p) ∧
      w'.mem = w.mem ∧
      w'.errno = w.errno) ∨
    (∃ fd : Nat, ∃ b : Block, ∃ o : Offset, ∃ n : Nat,
      args = [.int (fd : Int), .ptr b o, .int (n : Int)] ∧
      v = .int (-1) ∧ failedFrom w .eio w')

/-- The `write` contract. -/
def writeCore : Core where
  pre := writePre
  post := writePost
  effect := { Effect.empty with fd := .writePrefix, fileGrowth := true, errno := .onFailure .eio }

def writeContract : Contract := writeCore.toContract "write" .fdFile ⟨3, false⟩

/-- `fstat`'s precondition: a live descriptor and a writable stat record. -/
def fstatPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.int fd, .ptr b o] =>
         decide (0 ≤ fd) && w.mem.inBounds b o statSize &&
           w.mem.writable b o statSize && (w.fds.lookup fd.toNat).isSome
     | _ => false)

/-- `fstat`'s post: `0` and the stat row's ids at their declared offsets, or
`-1` with `EBADF`. -/
def fstatPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ fd : Nat, ∃ e : FdEntry, ∃ b : Block, ∃ o : Offset,
      args = [.int (fd : Int), .ptr b o] ∧
      w.fds.lookup fd = some e ∧ v = .int 0 ∧
      memBytesEq w'.mem b (o + statUidOff) (encodeU32 (w.stats e.path).uid) ∧
      memBytesEq w'.mem b (o + statGidOff) (encodeU32 (w.stats e.path).gid) ∧
      (∀ i : Offset, ¬ (o + statUidOff ≤ i ∧ i < o + statUidOff + 4) →
        ¬ (o + statGidOff ≤ i ∧ i < o + statGidOff + 4) →
        w'.mem.cell? b i = w.mem.cell? b i) ∧
      (∀ x : Block, x ≠ b → w'.mem.blocks x = w.mem.blocks x) ∧
      w'.fds = w.fds ∧ w'.files = w.files ∧ w'.errno = w.errno) ∨
    (∃ fd : Nat, ∃ b : Block, ∃ o : Offset,
      args = [.int (fd : Int), .ptr b o] ∧ v = .int (-1) ∧
      failedFrom w .ebadf w')

/-- The `fstat` contract. `bufferWrites` names the caller's stat record
(argument 1); the record's region is reached through the argument pointer, so it
is not part of the fixed-region `writes` footprint. -/
def fstatCore : Core where
  pre := fstatPre
  post := fstatPost
  effect := { Effect.empty with fd := .statRecord, errno := .onFailure .ebadf, bufferWrites := [1]}

def fstatContract : Contract := fstatCore.toContract "fstat" .fdFile ⟨2, false⟩

/-- `stat`'s precondition: a path and a writable stat record. -/
def statPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr b _, .ptr sb so] =>
         decide (b ≠ 0) && w.mem.inBounds sb so statSize &&
           w.mem.writable sb so statSize
     | _ => false)

/-- `stat`'s post: `0` and the path's stat row at its declared offsets, or `-1`
with `ENOENT`. -/
def statPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ b : Block, ∃ o : Offset, ∃ sb : Block, ∃ so : Offset, ∃ path : List UInt8,
      args = [.ptr b o, .ptr sb so] ∧ CStringAt w.mem b o path ∧
      v = .int 0 ∧
      memBytesEq w'.mem sb (so + statUidOff) (encodeU32 (w.stats path).uid) ∧
      memBytesEq w'.mem sb (so + statGidOff) (encodeU32 (w.stats path).gid) ∧
      (∀ i : Offset, ¬ (so + statUidOff ≤ i ∧ i < so + statUidOff + 4) →
        ¬ (so + statGidOff ≤ i ∧ i < so + statGidOff + 4) →
        w'.mem.cell? sb i = w.mem.cell? sb i) ∧
      (∀ x : Block, x ≠ sb → w'.mem.blocks x = w.mem.blocks x) ∧
      w'.fds = w.fds ∧ w'.files = w.files ∧ w'.errno = w.errno) ∨
    (∃ b : Block, ∃ o : Offset, ∃ sb : Block, ∃ so : Offset,
      args = [.ptr b o, .ptr sb so] ∧ v = .int (-1) ∧ failedFrom w .enoent w')

/-- The `stat` contract. `bufferWrites` names the caller's stat record
(argument 1); as with `fstat`, the record's region is reached through the
argument pointer and is not part of the fixed-region `writes` footprint. -/
def statCore : Core where
  pre := statPre
  post := statPost
  effect := { Effect.empty with fd := .statRecord, errno := .onFailure .enoent, bufferWrites := [1]}

def statContract : Contract := statCore.toContract "stat" .fdFile ⟨2, false⟩

/-- `fopen`'s precondition: a path pointer and a mode pointer. -/
def fopenPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr b _, .ptr _ _] => decide (b ≠ 0)
     | _ => false)

/-- `fopen`'s post: open's fresh descriptor plus its handle, or null with
`ENOENT`. -/
def fopenPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ b : Block, ∃ o : Offset, ∃ mb : Block, ∃ mo : Offset, ∃ path : List UInt8,
      args = [.ptr b o, .ptr mb mo] ∧ CStringAt w.mem b o path ∧
      w.fds.lookup w.fds.next = none ∧
      v = fileHandle w.fds.next ∧
      w'.fds = w.fds.install
        { path := path, off := 0, readable := true, writable := true,
          append := false, eof := false } ∧
      w'.files = w.files ∧ w'.errno = w.errno) ∨
    (∃ b : Block, ∃ o : Offset, ∃ mb : Block, ∃ mo : Offset,
      args = [.ptr b o, .ptr mb mo] ∧ v = .ptr 0 0 ∧ failedFrom w .enoent w')

/-- The `fopen` contract. -/
def fopenCore : Core where
  pre := fopenPre
  post := fopenPost
  effect := { Effect.empty with fd := .openFresh, errno := .onFailure .enoent }

def fopenContract : Contract := fopenCore.toContract "fopen" .fdFile ⟨2, false⟩

/-- `fdopen`'s precondition: a live descriptor. -/
def fdopenPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.int fd, .ptr _ _] => decide (0 ≤ fd) && (w.fds.lookup fd.toNat).isSome
     | _ => false)

/-- `fdopen`'s post: the handle for the existing descriptor, or null with
`EBADF`. -/
def fdopenPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ fd : Nat, ∃ mb : Block, ∃ mo : Offset,
      args = [.int (fd : Int), .ptr mb mo] ∧
      v = fileHandle fd ∧ w'.fds = w.fds ∧ w'.files = w.files ∧
      w'.mem = w.mem ∧ w'.errno = w.errno) ∨
    (∃ fd : Nat, ∃ mb : Block, ∃ mo : Offset,
      args = [.int (fd : Int), .ptr mb mo] ∧ v = .ptr 0 0 ∧ failedFrom w .ebadf w')

/-- The `fdopen` contract. -/
def fdopenCore : Core where
  pre := fdopenPre
  post := fdopenPost
  effect := { Effect.empty with fd := .streamWrap, errno := .onFailure .ebadf }

def fdopenContract : Contract := fdopenCore.toContract "fdopen" .fdFile ⟨2, false⟩

/-- `fileno`'s precondition: a live handle. -/
def filenoPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr hb ho] => decide (hb = fileHandleBlock) && (w.fds.lookup ho).isSome
     | _ => false)

/-- `fileno`'s post: the handle's descriptor, or `-1` with `EBADF`. -/
def filenoPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ hb : Block, ∃ ho : Offset, args = [.ptr hb ho] ∧ hb = fileHandleBlock ∧
      v = .int (ho : Int) ∧ w' = w) ∨
    (∃ hb : Block, ∃ ho : Offset, args = [.ptr hb ho] ∧ v = .int (-1) ∧
      failedFrom w .ebadf w')

/-- The `fileno` contract. -/
def filenoCore : Core where
  pre := filenoPre
  post := filenoPost
  effect := { Effect.empty with errno := .onFailure .ebadf }

def filenoContract : Contract := filenoCore.toContract "fileno" .fdFile ⟨1, false⟩

/-- `fclose`'s precondition: a live handle. -/
def fclosePre (w : World) (args : List Val) : Bool := filenoPre w args

/-- `fclose`'s post: `0` and the handle's descriptor removed, or `-1` with
`EBADF`. -/
def fclosePost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ hb : Block, ∃ ho : Offset, args = [.ptr hb ho] ∧ hb = fileHandleBlock ∧
      v = .int 0 ∧ w'.fds = w.fds.erase ho ∧ w'.files = w.files ∧
      w'.mem = w.mem ∧ w'.errno = w.errno) ∨
    (∃ hb : Block, ∃ ho : Offset, args = [.ptr hb ho] ∧ v = .int (-1) ∧
      failedFrom w .ebadf w')

/-- The `fclose` contract. -/
def fcloseCore : Core where
  pre := fclosePre
  post := fclosePost
  effect := { Effect.empty with fd := .closeTarget, errno := .onFailure .ebadf }

def fcloseContract : Contract := fcloseCore.toContract "fclose" .fdFile ⟨1, false⟩

/-- `fflush`'s precondition: a live handle. -/
def fflushPre (w : World) (args : List Val) : Bool := filenoPre w args

/-- `fflush`'s post: `0` and the world unchanged, or `-1` with `EBADF`. -/
def fflushPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ hb : Block, ∃ ho : Offset, args = [.ptr hb ho] ∧ hb = fileHandleBlock ∧
      v = .int 0 ∧ w' = w) ∨
    (∃ hb : Block, ∃ ho : Offset, args = [.ptr hb ho] ∧ v = .int (-1) ∧
      failedFrom w .ebadf w')

/-- The `fflush` contract. -/
def fflushCore : Core where
  pre := fflushPre
  post := fflushPost
  effect := { Effect.empty with errno := .onFailure .ebadf }

def fflushContract : Contract := fflushCore.toContract "fflush" .fdFile ⟨1, false⟩

/-- `fsync`'s precondition: a live descriptor. -/
def fsyncPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.int fd] => decide (0 ≤ fd) && (w.fds.lookup fd.toNat).isSome
     | _ => false)

/-- `fsync`'s post: `0` with the world unchanged, or `-1` with `EBADF`. -/
def fsyncPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ fd : Nat, args = [.int (fd : Int)] ∧ v = .int 0 ∧
      w'.fds = w.fds ∧ w'.files = w.files ∧ w'.mem = w.mem ∧ w'.errno = w.errno) ∨
    (∃ fd : Nat, args = [.int (fd : Int)] ∧ v = .int (-1) ∧ failedFrom w .ebadf w')

/-- The `fsync` contract. -/
def fsyncCore : Core where
  pre := fsyncPre
  post := fsyncPost
  effect := { Effect.empty with errno := .onFailure .ebadf }

def fsyncContract : Contract := fsyncCore.toContract "fsync" .fdFile ⟨1, false⟩

/-- `fdatasync`'s post: the same observable as `fsync`. -/
def fdatasyncCore : Core where
  pre := fsyncPre
  post := fsyncPost
  effect := { Effect.empty with errno := .onFailure .ebadf }

def fdatasyncContract : Contract := fdatasyncCore.toContract "fdatasync" .fdFile ⟨1, false⟩

/-- `ferror`'s precondition: a live handle. -/
def ferrorPre (w : World) (args : List Val) : Bool := filenoPre w args

/-- `ferror`'s post: the error flag, `0` for the streams in this profile, with
the world unchanged. -/
def ferrorPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  ∃ hb : Block, ∃ ho : Offset, args = [.ptr hb ho] ∧ hb = fileHandleBlock ∧
    v = .int 0 ∧ w' = w

/-- The `ferror` contract. -/
def ferrorCore : Core where
  pre := ferrorPre
  post := ferrorPost
  effect := Effect.empty

def ferrorContract : Contract := ferrorCore.toContract "ferror" .fdFile ⟨1, false⟩

/-- `fgets`'s precondition: a live handle and a writable buffer of `n` bytes,
with room for at least one byte and its NUL. -/
def fgetsPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr b o, .int n, .ptr hb ho] =>
         decide (hb = fileHandleBlock) && decide (1 < n) &&
           w.mem.inBounds b o n.toNat && w.mem.writable b o n.toNat &&
           (w.fds.lookup ho).isSome
     | _ => false)

/-- `fgets`'s post: the file's next line — its next at most `n - 1` bytes,
including the terminating newline when one occurs within that bound — written
into the buffer with a NUL, the offset advanced by the line's length, eof set
when the file is exhausted, and the buffer pointer; or null at end of file with
the world unchanged. -/
def fgetsPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ b : Block, ∃ o : Offset, ∃ n : Nat, ∃ hb : Block, ∃ ho : Offset,
    ∃ e : FdEntry, ∃ line : List UInt8,
      args = [.ptr b o, .int (n : Int), .ptr hb ho] ∧ hb = fileHandleBlock ∧
      w.fds.lookup ho = some e ∧
      e.off < (w.files e.path).length ∧
      line = fgetsLine (w.files e.path) e.off n ∧ line ≠ [] ∧
      v = .ptr b o ∧
      w'.fds = w.fds.update ho
        { e with off := e.off + line.length,
                 eof := decide ((w.files e.path).length ≤ e.off + line.length) } ∧
      w'.files = w.files ∧
      w'.mem = memWriteBytes w.mem b o (line ++ [0]) ∧
      memBytesEq w'.mem b o line ∧
      w'.mem.cell? b (o + line.length) = some (.byte 0) ∧
      w'.errno = w.errno) ∨
    (∃ b : Block, ∃ o : Offset, ∃ n : Nat, ∃ hb : Block, ∃ ho : Offset,
      ∃ e : FdEntry,
      args = [.ptr b o, .int (n : Int), .ptr hb ho] ∧ hb = fileHandleBlock ∧
      w.fds.lookup ho = some e ∧ (w.files e.path).length ≤ e.off ∧
      v = .ptr 0 0 ∧ w' = w)

/-- The `fgets` contract. Its failure is end of file, which sets no errno and
changes nothing; the effect declares no errno code. -/
def fgetsCore : Core where
  pre := fgetsPre
  post := fgetsPost
  effect := { Effect.empty with fd := .readPrefix, bufferWrites := [0] }

def fgetsContract : Contract := fgetsCore.toContract "fgets" .fdFile ⟨3, false⟩

/-- `getline`'s precondition: a live handle and two writable output cells. -/
def getlinePre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr pp po, .ptr np no, .ptr hb ho] =>
         decide (hb = fileHandleBlock) && decide (pp ≠ 0) && decide (np ≠ 0) &&
           w.mem.inBounds pp po 8 && w.mem.writable pp po 8 &&
           w.mem.inBounds np no 8 && w.mem.writable np no 8 &&
           (w.fds.lookup ho).isSome
     | _ => false)

/-- `getline`'s post: the file's next line at the entry's offset — the bytes
through the first newline inclusive, or the remainder at end of file —
allocated as a fresh block whose base and size the caller's cells receive, the
offset advanced by the line's length, and the line's length; or `-1` at end of
file with the world unchanged, or `-1` with `ENOMEM`. -/
def getlinePost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ pp : Block, ∃ po : Offset, ∃ np : Block, ∃ no : Offset,
    ∃ hb : Block, ∃ ho : Offset, ∃ e : FdEntry, ∃ line : List UInt8,
    ∃ blk : Block,
      args = [.ptr pp po, .ptr np no, .ptr hb ho] ∧ hb = fileHandleBlock ∧
      w.fds.lookup ho = some e ∧
      e.off < (w.files e.path).length ∧
      line = getlineLine (w.files e.path) e.off ∧
      blk = w.mem.next ∧
      v = .int (line.length : Int) ∧
      w'.mem.next = blk + 1 ∧
      w'.mem.blocks blk = some (stringBlock line) ∧
      memPtrAt w'.mem pp po (.ptr blk 0) ∧
      memU64At w'.mem np no (line.length + 1) ∧
      memBytesEq w'.mem blk 0 line ∧
      w'.mem.cell? blk line.length = some (.byte 0) ∧
      w'.fds = w.fds.update ho { e with off := e.off + line.length } ∧
      w'.files = w.files ∧ w'.errno = w.errno) ∨
    (∃ pp : Block, ∃ po : Offset, ∃ np : Block, ∃ no : Offset,
      ∃ hb : Block, ∃ ho : Offset, ∃ e : FdEntry,
      args = [.ptr pp po, .ptr np no, .ptr hb ho] ∧ hb = fileHandleBlock ∧
      w.fds.lookup ho = some e ∧ (w.files e.path).length ≤ e.off ∧
      v = .int (-1) ∧ w' = w) ∨
    (∃ pp : Block, ∃ po : Offset, ∃ np : Block, ∃ no : Offset,
      ∃ hb : Block, ∃ ho : Offset,
      args = [.ptr pp po, .ptr np no, .ptr hb ho] ∧ v = .int (-1) ∧
      failedFrom w .enomem w')

/-- `getline`'s core. The post states the allocation's effect: the block the call
allocates is `stringBlock line`, holding the line's bytes and its NUL, and the
declared `bufferWrites` names the caller's `char **` cell and size cell. The
residual gap is stated rather than implied: the two caller cells are bound at the
call site, and every block other than the allocated one is not framed by this
contract; the frame is a later refinement obligation. -/
def getlineCore : Core where
  pre := getlinePre
  post := getlinePost
  effect := { Effect.empty with fd := .readPrefix, alloc := .fresh, errno := .onFailure .enomem, bufferWrites := [0, 1]}

/-- The `getline` contract. -/
def getlineContract : Contract := getlineCore.toContract "getline" .fdFile ⟨3, false⟩

/-- `getc`'s precondition: a live handle. -/
def getcPre (w : World) (args : List Val) : Bool := filenoPre w args

/-- `getc`'s post: the byte at the offset and the advanced offset, or end of file
as `-1` with the world unchanged. -/
def getcPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ hb : Block, ∃ ho : Offset, ∃ e : FdEntry,
      args = [.ptr hb ho] ∧ hb = fileHandleBlock ∧ w.fds.lookup ho = some e ∧
      e.off < (w.files e.path).length ∧
      v = .int (byteAt (w.files e.path) e.off) ∧
      w'.fds = w.fds.update ho { e with off := e.off + 1 } ∧
      w'.files = w.files ∧ w'.mem = w.mem ∧ w'.errno = w.errno) ∨
    (∃ hb : Block, ∃ ho : Offset, ∃ e : FdEntry,
      args = [.ptr hb ho] ∧ hb = fileHandleBlock ∧ w.fds.lookup ho = some e ∧
      (w.files e.path).length ≤ e.off ∧ v = .int (-1) ∧ w' = w)

/-- The `getc` contract. -/
def getcCore : Core where
  pre := getcPre
  post := getcPost
  effect := { Effect.empty with fd := .readPrefix }

def getcContract : Contract := getcCore.toContract "getc" .fdFile ⟨1, false⟩

/-- `putc`'s precondition: a live handle. -/
def putcPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.int _, .ptr hb ho] => decide (hb = fileHandleBlock) && (w.fds.lookup ho).isSome
     | _ => false)

/-- `putc`'s post: the byte appended at the offset, the advanced offset and the
resulting file, or `-1` with `EBADF`. -/
def putcPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ c : Int, ∃ hb : Block, ∃ ho : Offset, ∃ e : FdEntry,
      args = [.int c, .ptr hb ho] ∧ hb = fileHandleBlock ∧
      w.fds.lookup ho = some e ∧
      v = .int c ∧
      w'.fds = w.fds.update ho { e with off := e.off + 1 } ∧
      w'.files = (fun p =>
        if p = e.path then fileSplice (w.files e.path) e.off
          [UInt8.ofNat c.toNat] else w.files p) ∧
      w'.mem = w.mem ∧ w'.errno = w.errno) ∨
    (∃ c : Int, ∃ hb : Block, ∃ ho : Offset,
      args = [.int c, .ptr hb ho] ∧ v = .int (-1) ∧ failedFrom w .ebadf w')

/-- The `putc` contract. -/
def putcCore : Core where
  pre := putcPre
  post := putcPost
  effect := { Effect.empty with fd := .writePrefix, fileGrowth := true, errno := .onFailure .ebadf }

def putcContract : Contract := putcCore.toContract "putc" .fdFile ⟨2, false⟩

/-- `fseek`'s precondition: a live handle and a non-negative offset. -/
def fseekPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr hb ho, .int off, .int _] =>
         decide (hb = fileHandleBlock) && decide (0 ≤ off) &&
           (w.fds.lookup ho).isSome
     | _ => false)

/-- `fseek`'s post: `0` and the position the whence selects — the start for
`SEEK_SET` (`0`), the entry's offset for `SEEK_CUR` (`1`), the file's end for
`SEEK_END` (`2`), each plus the offset — or `-1` with `EINVAL`. -/
def fseekPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ hb : Block, ∃ ho : Offset, ∃ e : FdEntry, ∃ pos : Int, ∃ wc : Int,
      args = [.ptr hb ho, .int pos, .int wc] ∧ hb = fileHandleBlock ∧
      w.fds.lookup ho = some e ∧ (wc = 0 ∨ wc = 1 ∨ wc = 2) ∧
      v = .int 0 ∧
      w'.fds = w.fds.update ho
        { e with off := fseekOffset e (w.files e.path).length pos wc } ∧
      w'.files = w.files ∧ w'.mem = w.mem ∧ w'.errno = w.errno) ∨
    (∃ hb : Block, ∃ ho : Offset, ∃ pos : Int, ∃ wc : Int,
      args = [.ptr hb ho, .int pos, .int wc] ∧ v = .int (-1) ∧
      failedFrom w .einval w')

/-- The `fseek` contract. -/
def fseekCore : Core where
  pre := fseekPre
  post := fseekPost
  effect := { Effect.empty with fd := .readPrefix, errno := .onFailure .einval }

def fseekContract : Contract := fseekCore.toContract "fseek" .fdFile ⟨3, false⟩

/-- `access`'s precondition: a path pointer. -/
def accessPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr b _, .int _] => decide (b ≠ 0)
     | _ => false)

/-- `access`'s post: `0`, or `-1` with `ENOENT`. -/
def accessPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ b : Block, ∃ o : Offset, ∃ md : Int, ∃ path : List UInt8,
      args = [.ptr b o, .int md] ∧ CStringAt w.mem b o path ∧ v = .int 0 ∧
      w'.fds = w.fds ∧ w'.files = w.files ∧ w'.mem = w.mem ∧
      w'.errno = w.errno) ∨
    (∃ b : Block, ∃ o : Offset, ∃ md : Int,
      args = [.ptr b o, .int md] ∧ v = .int (-1) ∧ failedFrom w .enoent w')

/-- The `access` contract. -/
def accessCore : Core where
  pre := accessPre
  post := accessPost
  effect := { Effect.empty with errno := .onFailure .enoent }

def accessContract : Contract := accessCore.toContract "access" .fdFile ⟨2, false⟩

/-- `link`'s precondition: two path pointers. -/
def linkPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr ob _, .ptr nb _] => decide (ob ≠ 0) && decide (nb ≠ 0)
     | _ => false)

/-- `link`'s post: `0` and the new name's contents equal the old name's, or `-1`
with `ENOENT`. -/
def linkPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ ob : Block, ∃ oo : Offset, ∃ nb : Block, ∃ no : Offset,
    ∃ op : List UInt8, ∃ np : List UInt8,
      args = [.ptr ob oo, .ptr nb no] ∧ CStringAt w.mem ob oo op ∧
      CStringAt w.mem nb no np ∧ v = .int 0 ∧
      w'.files = (fun p => if p = np then w.files op else w.files p) ∧
      w'.fds = w.fds ∧ w'.mem = w.mem ∧ w'.errno = w.errno) ∨
    (∃ ob : Block, ∃ oo : Offset, ∃ nb : Block, ∃ no : Offset,
      args = [.ptr ob oo, .ptr nb no] ∧ v = .int (-1) ∧ failedFrom w .enoent w')

/-- The `link` contract. -/
def linkCore : Core where
  pre := linkPre
  post := linkPost
  effect := { Effect.empty with fd := .pathChange, errno := .onFailure .enoent }

def linkContract : Contract := linkCore.toContract "link" .fdFile ⟨2, false⟩

/-- `unlink`'s precondition: a path pointer. -/
def unlinkPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr b _] => decide (b ≠ 0)
     | _ => false)

/-- `unlink`'s post: `0` and the path's contents emptied, or `-1` with
`ENOENT`. -/
def unlinkPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ b : Block, ∃ o : Offset, ∃ path : List UInt8,
      args = [.ptr b o] ∧ CStringAt w.mem b o path ∧ v = .int 0 ∧
      w'.files = (fun p => if p = path then [] else w.files p) ∧
      w'.fds = w.fds ∧ w'.mem = w.mem ∧ w'.errno = w.errno) ∨
    (∃ b : Block, ∃ o : Offset,
      args = [.ptr b o] ∧ v = .int (-1) ∧ failedFrom w .enoent w')

/-- The `unlink` contract. -/
def unlinkCore : Core where
  pre := unlinkPre
  post := unlinkPost
  effect := { Effect.empty with fd := .pathChange, errno := .onFailure .enoent }

def unlinkContract : Contract := unlinkCore.toContract "unlink" .fdFile ⟨1, false⟩

/-- `rename`'s precondition: two path pointers. -/
def renamePre (w : World) (args : List Val) : Bool := linkPre w args

/-- `rename`'s post: `0` with the new name's contents taken from the old and the
old name emptied, or `-1` with `ENOENT`. -/
def renamePost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ ab : Block, ∃ ao : Offset, ∃ bb : Block, ∃ bo : Offset,
    ∃ ap : List UInt8, ∃ bp : List UInt8,
      args = [.ptr ab ao, .ptr bb bo] ∧ CStringAt w.mem ab ao ap ∧
      CStringAt w.mem bb bo bp ∧ v = .int 0 ∧
      w'.files = (fun p =>
        if p = bp then w.files ap else if p = ap then [] else w.files p) ∧
      w'.fds = w.fds ∧ w'.mem = w.mem ∧ w'.errno = w.errno) ∨
    (∃ ab : Block, ∃ ao : Offset, ∃ bb : Block, ∃ bo : Offset,
      args = [.ptr ab ao, .ptr bb bo] ∧ v = .int (-1) ∧ failedFrom w .enoent w')

/-- The `rename` contract. -/
def renameCore : Core where
  pre := renamePre
  post := renamePost
  effect := { Effect.empty with fd := .pathChange, errno := .onFailure .enoent }

def renameContract : Contract := renameCore.toContract "rename" .fdFile ⟨2, false⟩

/-- `utime`'s precondition: a path pointer and a time-record pointer. -/
def utimePre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr b _, .ptr _ _] => decide (b ≠ 0)
     | _ => false)

/-- `utime`'s post: `0` with the file table and every modeled field unchanged, or
`-1` with `ENOENT`. The timestamps are metadata this layer does not model. -/
def utimePost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ b : Block, ∃ o : Offset, ∃ tb : Block, ∃ to : Offset,
      args = [.ptr b o, .ptr tb to] ∧ v = .int 0 ∧
      w'.fds = w.fds ∧ w'.files = w.files ∧ w'.stats = w.stats ∧
      w'.mem = w.mem ∧ w'.errno = w.errno) ∨
    (∃ b : Block, ∃ o : Offset, ∃ tb : Block, ∃ to : Offset,
      args = [.ptr b o, .ptr tb to] ∧ v = .int (-1) ∧ failedFrom w .enoent w')

/-- The `utime` contract. -/
def utimeCore : Core where
  pre := utimePre
  post := utimePost
  effect := { Effect.empty with errno := .onFailure .enoent }

def utimeContract : Contract := utimeCore.toContract "utime" .fdFile ⟨2, false⟩

/-- `fchmod`'s precondition: a live descriptor. -/
def fchmodPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.int fd, .int _] => decide (0 ≤ fd) && (w.fds.lookup fd.toNat).isSome
     | _ => false)

/-- `fchmod`'s post: `0` and the mode field of the descriptor's path, or `-1`
with `EBADF`. -/
def fchmodPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ fd : Nat, ∃ md : Nat, ∃ e : FdEntry,
      args = [.int (fd : Int), .int (md : Int)] ∧ w.fds.lookup fd = some e ∧
      v = .int 0 ∧
      w'.stats = (fun p => if p = e.path then { w.stats p with mode := md } else w.stats p) ∧
      w'.fds = w.fds ∧ w'.files = w.files ∧ w'.mem = w.mem ∧ w'.errno = w.errno) ∨
    (∃ fd : Nat, ∃ md : Int,
      args = [.int (fd : Int), .int md] ∧ v = .int (-1) ∧ failedFrom w .ebadf w')

/-- The `fchmod` contract. -/
def fchmodCore : Core where
  pre := fchmodPre
  post := fchmodPost
  effect := { Effect.empty with errno := .onFailure .ebadf }

def fchmodContract : Contract := fchmodCore.toContract "fchmod" .fdFile ⟨2, false⟩

/-- `fchown`'s precondition: a live descriptor. -/
def fchownPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.int fd, .int _, .int _] => decide (0 ≤ fd) && (w.fds.lookup fd.toNat).isSome
     | _ => false)

/-- `fchown`'s post: `0` and the ids of the descriptor's path in the stat table,
or `-1` with `EPERM`. -/
def fchownPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ fd : Nat, ∃ uid : Nat, ∃ gid : Nat, ∃ e : FdEntry,
      args = [.int (fd : Int), .int (uid : Int), .int (gid : Int)] ∧
      w.fds.lookup fd = some e ∧ v = .int 0 ∧
      w'.stats = (fun p =>
        if p = e.path then { w.stats p with uid := uid, gid := gid } else w.stats p) ∧
      w'.fds = w.fds ∧ w'.files = w.files ∧ w'.mem = w.mem ∧ w'.errno = w.errno) ∨
    (∃ fd : Nat, ∃ uid : Int, ∃ gid : Int,
      args = [.int (fd : Int), .int uid, .int gid] ∧ v = .int (-1) ∧
      failedFrom w .eperm w')

/-- The `fchown` contract. -/
def fchownCore : Core where
  pre := fchownPre
  post := fchownPost
  effect := { Effect.empty with errno := .onFailure .eperm }

def fchownContract : Contract := fchownCore.toContract "fchown" .fdFile ⟨3, false⟩

/-- `mkostemp`'s precondition: a writable template path. -/
def mkostempPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr b o, .int _] => decide (b ≠ 0) && w.mem.inBounds b o 6
     | _ => false)

/-- `mkostemp`'s post: a fresh descriptor on a fresh path with empty contents, or
`-1` with `EEXIST`. -/
def mkostempPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ b : Block, ∃ o : Offset, ∃ fl : Int, ∃ path : List UInt8,
      args = [.ptr b o, .int fl] ∧ CStringAt w.mem b o path ∧
      w.fds.lookup w.fds.next = none ∧
      v = .int (w.fds.next : Int) ∧
      w'.fds = w.fds.install
        { path := path, off := 0, readable := true, writable := true,
          append := true, eof := false } ∧
      w'.files = (fun p => if p = path then [] else w.files p) ∧
      w'.errno = w.errno) ∨
    (∃ b : Block, ∃ o : Offset, ∃ fl : Int,
      args = [.ptr b o, .int fl] ∧ v = .int (-1) ∧ failedFrom w .eexist w')

/-- The `mkostemp` contract. -/
def mkostempCore : Core where
  pre := mkostempPre
  post := mkostempPost
  effect := { Effect.empty with fd := .openFresh, errno := .onFailure .eexist }

def mkostempContract : Contract := mkostempCore.toContract "mkostemp" .fdFile ⟨2, false⟩

/-! ## fd/file laws -/

/-- `open` returns a descriptor that was not live, at offset `0`, changes
neither the file table nor the heap; or it reports `ENOENT` or `EACCES` with the
table and heap unchanged. -/
theorem open_laws {w : World} {args : List Val} {w' : World} {v : Val}
    (h : openCore.post w args w' v) :
    (∃ b : Block, ∃ o : Offset, ∃ fl : Int, ∃ md : Int, ∃ path : List UInt8,
        args = [.ptr b o, .int fl, .int md] ∧ CStringAt w.mem b o path ∧
        w.fds.lookup w.fds.next = none ∧ v = .int (w.fds.next : Int) ∧
        w'.fds.next = w.fds.next + 1 ∧
        w'.fds.lookup w.fds.next =
          some { path := path, off := 0, readable := true, writable := true,
                 append := false, eof := false } ∧
        w'.files = w.files ∧ w'.mem = w.mem) ∨
      (∃ b : Block, ∃ o : Offset, ∃ fl : Int, ∃ md : Int,
        args = [.ptr b o, .int fl, .int md] ∧ v = .int (-1) ∧
        w'.fds = w.fds ∧ w'.files = w.files ∧ w'.mem = w.mem ∧
        (w'.errno = some .enoent ∨ w'.errno = some .eacces)) := by
  simp only [openCore, openPost] at h
  rcases h with
      ⟨b, o, fl, md, path, hargs, hcs, hlk, hv, hfds, hfiles, hmem, herr⟩ |
    ⟨b, o, fl, md, hargs, hv, hfail⟩
  · refine Or.inl ⟨b, o, fl, md, path, hargs, hcs, hlk, hv, ?_, ?_, hfiles, hmem⟩
    · rw [hfds, FdTable.install_next]
    · rw [hfds, FdTable.lookup_install]
  · rcases hfail with hfail | hfail
    · rcases hfail with ⟨hmem, hfds, hfiles, hstats, hpasswd, hgroup, hcreds,
        hpid, hdl, hlog, hlock, hexit, herrno⟩
      exact Or.inr ⟨b, o, fl, md, hargs, hv, hfds, hfiles, hmem, Or.inl herrno⟩
    · rcases hfail with ⟨hmem, hfds, hfiles, hstats, hpasswd, hgroup, hcreds,
        hpid, hdl, hlog, hlock, hexit, herrno⟩
      exact Or.inr ⟨b, o, fl, md, hargs, hv, hfds, hfiles, hmem, Or.inr herrno⟩

/-- `close` removes exactly the named descriptor from a success; a failure
leaves the table unchanged and names `EBADF`. -/
theorem close_laws {w : World} {args : List Val} {w' : World} {v : Val}
    (h : closeCore.post w args w' v) :
    (∃ fd : Nat, args = [.int (fd : Int)] ∧ v = .int 0 ∧
        w'.fds = w.fds.erase fd ∧ w'.files = w.files) ∨
      (∃ fd : Nat, args = [.int (fd : Int)] ∧ v = .int (-1) ∧
        w'.fds = w.fds ∧ w'.files = w.files ∧ w'.errno = some .ebadf) := by
  simp only [closeCore, closePost] at h
  rcases h with ⟨fd, hargs, hv, hfds, hfiles, hmem, herr⟩ |
    ⟨fd, hargs, hv, hfail⟩
  · exact Or.inl ⟨fd, hargs, hv, hfds, hfiles⟩
  · rcases hfail with ⟨hmem, hfds, hfiles, hstats, hpasswd, hgroup, hcreds,
      hpid, hdl, hlog, hlock, hexit, herrno⟩
    exact Or.inr ⟨fd, hargs, hv, hfds, hfiles, herrno⟩

/-- `read` returns the requested file prefix's length, puts those bytes in the
caller buffer, advances the offset by exactly that count, and leaves the file
table unchanged; a failure leaves the heap and descriptor table unchanged and
names `EBADF`. -/
theorem read_laws {w : World} {args : List Val} {w' : World} {v : Val}
    (h : readCore.post w args w' v) :
    (∃ fd : Nat, ∃ e : FdEntry, ∃ b : Block, ∃ o : Offset, ∃ n : Nat,
        ∃ bytes : List UInt8,
        args = [.int (fd : Int), .ptr b o, .int (n : Int)] ∧
        w.fds.lookup fd = some e ∧
        bytes = filePrefix (w.files e.path) e.off n ∧
        v = .int (bytes.length : Int) ∧
        w'.fds.lookup fd =
          some { e with off := e.off + bytes.length,
                        eof := decide ((w.files e.path).length ≤
                          e.off + bytes.length) } ∧
        w'.files = w.files ∧ memBytesEq w'.mem b o bytes) ∨
      (∃ fd : Nat, ∃ b : Block, ∃ o : Offset, ∃ n : Nat,
        args = [.int (fd : Int), .ptr b o, .int (n : Int)] ∧ v = .int (-1) ∧
        w'.mem = w.mem ∧ w'.fds = w.fds ∧ w'.files = w.files ∧
        w'.errno = some .ebadf) := by
  simp only [readCore, readPost] at h
  rcases h with ⟨fd, e, b, o, n, bytes, hargs, hlk, hbytes, hv, hfds, hfiles,
      hmem, hbyteseq, herr⟩ |
    ⟨fd, b, o, n, hargs, hv, hfail⟩
  · refine Or.inl ⟨fd, e, b, o, n, bytes, hargs, hlk, hbytes, hv, ?_, hfiles,
      hbyteseq⟩
    rw [hfds, FdTable.lookup_update_self]
  · rcases hfail with ⟨hmem, hfds, hfiles, hstats, hpasswd, hgroup, hcreds,
      hpid, hdl, hlog, hlock, hexit, herrno⟩
    exact Or.inr ⟨fd, b, o, n, hargs, hv, hmem, hfds, hfiles, herrno⟩

/-- `write` reports the count written, grows the file with those bytes at the
offset, advances the offset, and leaves the descriptor's other state and every
other file unchanged; a failure names `EIO` and leaves the heap, the descriptor
table and the file table unchanged. -/
theorem write_laws {w : World} {args : List Val} {w' : World} {v : Val}
    (h : writeCore.post w args w' v) :
    (∃ fd : Nat, ∃ e : FdEntry, ∃ b : Block, ∃ o : Offset, ∃ n : Nat,
        ∃ bytes : List UInt8,
        args = [.int (fd : Int), .ptr b o, .int (n : Int)] ∧
        w.fds.lookup fd = some e ∧ memBytesEq w.mem b o bytes ∧
        bytes.length = n ∧ v = .int (bytes.length : Int) ∧
        w'.fds.lookup fd = some { e with off := e.off + bytes.length } ∧
        w'.files e.path = fileSplice (w.files e.path) e.off bytes ∧
        (∀ p, p ≠ e.path → w'.files p = w.files p)) ∨
      (∃ fd : Nat, ∃ b : Block, ∃ o : Offset, ∃ n : Nat,
        args = [.int (fd : Int), .ptr b o, .int (n : Int)] ∧ v = .int (-1) ∧
        w'.mem = w.mem ∧ w'.fds = w.fds ∧ w'.files = w.files ∧
        w'.errno = some .eio) := by
  simp only [writeCore, writePost] at h
  rcases h with ⟨fd, e, b, o, n, bytes, hargs, hlk, hbytes, hlen, hv, hfds,
      hfiles, hmem, herr⟩ |
    ⟨fd, b, o, n, hargs, hv, hfail⟩
  · refine Or.inl ⟨fd, e, b, o, n, bytes, hargs, hlk, hbytes, hlen, hv, ?_,
      ?_, ?_⟩
    · rw [hfds, FdTable.lookup_update_self]
    · simp [hfiles]
    · intro p hp
      simp [hfiles, hp]
  · rcases hfail with ⟨hmem, hfds, hfiles, hstats, hpasswd, hgroup, hcreds,
      hpid, hdl, hlog, hlock, hexit, herrno⟩
    exact Or.inr ⟨fd, b, o, n, hargs, hv, hmem, hfds, hfiles, herrno⟩

/-- `fstat` writes the stat row's ids at their declared offsets and returns `0`;
a failure names `EBADF` and leaves the record and table unchanged. -/
theorem fstat_laws {w : World} {args : List Val} {w' : World} {v : Val}
    (h : fstatCore.post w args w' v) :
    (∃ fd : Nat, ∃ e : FdEntry, ∃ b : Block, ∃ o : Offset,
        args = [.int (fd : Int), .ptr b o] ∧ w.fds.lookup fd = some e ∧
        v = .int 0 ∧
        memBytesEq w'.mem b (o + statUidOff) (encodeU32 (w.stats e.path).uid) ∧
        memBytesEq w'.mem b (o + statGidOff) (encodeU32 (w.stats e.path).gid) ∧
        w'.fds = w.fds ∧ w'.files = w.files) ∨
      (∃ fd : Nat, ∃ b : Block, ∃ o : Offset,
        args = [.int (fd : Int), .ptr b o] ∧ v = .int (-1) ∧
        w'.fds = w.fds ∧ w'.files = w.files ∧ w'.errno = some .ebadf) := by
  simp only [fstatCore, fstatPost] at h
  rcases h with
      ⟨fd, e, b, o, hargs, hlk, hv, huid, hgid, -, -, hfds, hfiles, herr⟩ |
    ⟨fd, b, o, hargs, hv, hfail⟩
  · exact Or.inl ⟨fd, e, b, o, hargs, hlk, hv, huid, hgid, hfds, hfiles⟩
  · rcases hfail with ⟨hmem, hfds, hfiles, hstats, hpasswd, hgroup, hcreds,
      hpid, hdl, hlog, hlock, hexit, herrno⟩
    exact Or.inr ⟨fd, b, o, hargs, hv, hfds, hfiles, herrno⟩

/-- `fopen` opens the path's fresh descriptor and returns its handle. -/
theorem fopen_laws :
    ∀ (w : World) (args : List Val) (w' : World) (v : Val),
      fopenCore.post w args w' v →
        (∃ b : Block, ∃ o : Offset, ∃ mb : Block, ∃ mo : Offset,
            ∃ path : List UInt8,
            args = [.ptr b o, .ptr mb mo] ∧ CStringAt w.mem b o path ∧
            v = fileHandle w.fds.next ∧ w'.fds.next = w.fds.next + 1 ∧
            w'.fds.lookup w.fds.next =
              some { path := path, off := 0, readable := true, writable := true,
                     append := false, eof := false } ∧
            w'.files = w.files) ∨
          (∃ b : Block, ∃ o : Offset, ∃ mb : Block, ∃ mo : Offset,
            args = [.ptr b o, .ptr mb mo] ∧ v = .ptr 0 0 ∧
            w'.fds = w.fds ∧ w'.files = w.files ∧ w'.errno = some .enoent) := by
  intro w args w' v h
  simp only [fopenCore, fopenPost] at h
  rcases h with ⟨b, o, mb, mo, path, hargs, hcs, hlk, hv, hfds, hfiles, herr⟩ |
    ⟨b, o, mb, mo, hargs, hv, hfail⟩
  · refine Or.inl ⟨b, o, mb, mo, path, hargs, hcs, hv, ?_, ?_, hfiles⟩
    · rw [hfds, FdTable.install_next]
    · rw [hfds, FdTable.lookup_install]
  · rcases hfail with ⟨hmem, hfds, hfiles, hstats, hpasswd, hgroup, hcreds,
      hpid, hdl, hlog, hlock, hexit, herrno⟩
    exact Or.inr ⟨b, o, mb, mo, hargs, hv, hfds, hfiles, herrno⟩

/-- `fdopen` returns the handle of an existing descriptor without changing the
table. -/
theorem fdopen_laws :
    ∀ (w : World) (args : List Val) (w' : World) (v : Val),
      fdopenCore.post w args w' v →
        (∃ fd : Nat, ∃ mb : Block, ∃ mo : Offset,
            args = [.int (fd : Int), .ptr mb mo] ∧ v = fileHandle fd ∧
            w'.fds = w.fds) ∨
          (∃ fd : Nat, ∃ mb : Block, ∃ mo : Offset,
            args = [.int (fd : Int), .ptr mb mo] ∧ v = .ptr 0 0 ∧
            w'.fds = w.fds ∧ w'.errno = some .ebadf) := by
  intro w args w' v h
  simp only [fdopenCore, fdopenPost] at h
  rcases h with ⟨fd, mb, mo, hargs, hv, hfds, hfiles, hmem, herr⟩ |
    ⟨fd, mb, mo, hargs, hv, hfail⟩
  · exact Or.inl ⟨fd, mb, mo, hargs, hv, hfds⟩
  · rcases hfail with ⟨hmem, hfds, hfiles, hstats, hpasswd, hgroup, hcreds,
      hpid, hdl, hlog, hlock, hexit, herrno⟩
    exact Or.inr ⟨fd, mb, mo, hargs, hv, hfds, herrno⟩

/-- `fileno` returns the handle's descriptor and changes nothing. -/
theorem fileno_laws :
    ∀ (w : World) (args : List Val) (w' : World) (v : Val),
      filenoCore.post w args w' v →
        (∃ hb : Block, ∃ ho : Offset, args = [.ptr hb ho] ∧
            hb = fileHandleBlock ∧ v = .int (ho : Int) ∧ w' = w) ∨
          (∃ hb : Block, ∃ ho : Offset, args = [.ptr hb ho] ∧
            v = .int (-1) ∧ w'.errno = some .ebadf) := by
  intro w args w' v h
  simp only [filenoCore, filenoPost] at h
  rcases h with ⟨hb, ho, hargs, hhb, hv, hweq⟩ | ⟨hb, ho, hargs, hv, hfail⟩
  · exact Or.inl ⟨hb, ho, hargs, hhb, hv, hweq⟩
  · rcases hfail with ⟨hmem, hfds, hfiles, hstats, hpasswd, hgroup, hcreds,
      hpid, hdl, hlog, hlock, hexit, herrno⟩
    exact Or.inr ⟨hb, ho, hargs, hv, herrno⟩

/-- `fclose` removes the handle's descriptor. -/
theorem fclose_laws :
    ∀ (w : World) (args : List Val) (w' : World) (v : Val),
      fcloseCore.post w args w' v →
        (∃ hb : Block, ∃ ho : Offset, args = [.ptr hb ho] ∧
            hb = fileHandleBlock ∧ v = .int 0 ∧ w'.fds = w.fds.erase ho) ∨
          (∃ hb : Block, ∃ ho : Offset, args = [.ptr hb ho] ∧
            v = .int (-1) ∧ w'.errno = some .ebadf) := by
  intro w args w' v h
  simp only [fcloseCore, fclosePost] at h
  rcases h with ⟨hb, ho, hargs, hhb, hv, hfds, hfiles, hmem, herr⟩ |
    ⟨hb, ho, hargs, hv, hfail⟩
  · exact Or.inl ⟨hb, ho, hargs, hhb, hv, hfds⟩
  · rcases hfail with ⟨hmem, hfds, hfiles, hstats, hpasswd, hgroup, hcreds,
      hpid, hdl, hlog, hlock, hexit, herrno⟩
    exact Or.inr ⟨hb, ho, hargs, hv, herrno⟩

/-- `fflush` succeeds with the world unchanged. -/
theorem fflush_laws :
    ∀ (w : World) (args : List Val) (w' : World) (v : Val),
      fflushCore.post w args w' v →
        (∃ hb : Block, ∃ ho : Offset, args = [.ptr hb ho] ∧
            hb = fileHandleBlock ∧ v = .int 0 ∧ w' = w) ∨
          (∃ hb : Block, ∃ ho : Offset, args = [.ptr hb ho] ∧
            v = .int (-1) ∧ w'.errno = some .ebadf) := by
  intro w args w' v h
  simp only [fflushCore, fflushPost] at h
  rcases h with ⟨hb, ho, hargs, hhb, hv, hweq⟩ | ⟨hb, ho, hargs, hv, hfail⟩
  · exact Or.inl ⟨hb, ho, hargs, hhb, hv, hweq⟩
  · rcases hfail with ⟨hmem, hfds, hfiles, hstats, hpasswd, hgroup, hcreds,
      hpid, hdl, hlog, hlock, hexit, herrno⟩
    exact Or.inr ⟨hb, ho, hargs, hv, herrno⟩

/-- `ferror` reports the flag with the world unchanged. -/
theorem ferror_laws :
    ∀ (w : World) (args : List Val) (w' : World) (v : Val),
      ferrorCore.post w args w' v →
        ∃ hb : Block, ∃ ho : Offset, args = [.ptr hb ho] ∧
          hb = fileHandleBlock ∧ v = .int 0 ∧ w' = w := by
  intro w args w' v h
  simp only [ferrorCore, ferrorPost] at h
  exact h

/-- `getc` returns the byte at the offset and advances it, or reports end of file
with the world unchanged. -/
theorem getc_laws :
    ∀ (w : World) (args : List Val) (w' : World) (v : Val),
      getcCore.post w args w' v →
        (∃ hb : Block, ∃ ho : Offset, ∃ e : FdEntry,
            args = [.ptr hb ho] ∧ hb = fileHandleBlock ∧
            w.fds.lookup ho = some e ∧
            v = .int (byteAt (w.files e.path) e.off) ∧
            w'.fds.lookup ho = some { e with off := e.off + 1 }) ∨
          (∃ hb : Block, ∃ ho : Offset, ∃ e : FdEntry,
            args = [.ptr hb ho] ∧ hb = fileHandleBlock ∧
            w.fds.lookup ho = some e ∧ (w.files e.path).length ≤ e.off ∧
            v = .int (-1) ∧ w' = w) := by
  intro w args w' v h
  simp only [getcCore, getcPost] at h
  rcases h with ⟨hb, ho, e, hargs, hhb, hlk, hlt, hv, hfds, hfiles, hmem, herr⟩ |
    ⟨hb, ho, e, hargs, hhb, hlk, hge, hv, hweq⟩
  · refine Or.inl ⟨hb, ho, e, hargs, hhb, hlk, hv, ?_⟩
    rw [hfds, FdTable.lookup_update_self]
  · exact Or.inr ⟨hb, ho, e, hargs, hhb, hlk, hge, hv, hweq⟩

/-- `putc` appends the byte, advances the offset, and returns the character. -/
theorem putc_laws :
    ∀ (w : World) (args : List Val) (w' : World) (v : Val),
      putcCore.post w args w' v →
        (∃ c : Int, ∃ hb : Block, ∃ ho : Offset, ∃ e : FdEntry,
            args = [.int c, .ptr hb ho] ∧ hb = fileHandleBlock ∧
            w.fds.lookup ho = some e ∧ v = .int c ∧
            w'.fds.lookup ho = some { e with off := e.off + 1 } ∧
            w'.files e.path = fileSplice (w.files e.path) e.off
              [UInt8.ofNat c.toNat]) ∨
          (∃ c : Int, ∃ hb : Block, ∃ ho : Offset,
            args = [.int c, .ptr hb ho] ∧ v = .int (-1) ∧
            w'.fds = w.fds ∧ w'.errno = some .ebadf) := by
  intro w args w' v h
  simp only [putcCore, putcPost] at h
  rcases h with ⟨c, hb, ho, e, hargs, hhb, hlk, hv, hfds, hfiles, hmem, herr⟩ |
    ⟨c, hb, ho, hargs, hv, hfail⟩
  · refine Or.inl ⟨c, hb, ho, e, hargs, hhb, hlk, hv, ?_, ?_⟩
    · rw [hfds, FdTable.lookup_update_self]
    · simp [hfiles]
  · rcases hfail with ⟨hmem, hfds, hfiles, hstats, hpasswd, hgroup, hcreds,
      hpid, hdl, hlog, hlock, hexit, herrno⟩
    exact Or.inr ⟨c, hb, ho, hargs, hv, hfds, herrno⟩

/-- `fgets` writes the file's next line and a NUL into the buffer, advances the
offset by the line's length, and sets eof when the file is exhausted; at end of
file it returns null and changes nothing. -/
theorem fgets_laws :
    ∀ (w : World) (args : List Val) (w' : World) (v : Val),
      fgetsCore.post w args w' v →
        (∃ b : Block, ∃ o : Offset, ∃ n : Nat, ∃ hb : Block, ∃ ho : Offset,
            ∃ e : FdEntry, ∃ line : List UInt8,
            args = [.ptr b o, .int (n : Int), .ptr hb ho] ∧
            hb = fileHandleBlock ∧ w.fds.lookup ho = some e ∧
            e.off < (w.files e.path).length ∧
            line = fgetsLine (w.files e.path) e.off n ∧ line ≠ [] ∧
            v = .ptr b o ∧
            w'.fds.lookup ho = some
              { e with off := e.off + line.length,
                       eof := decide ((w.files e.path).length ≤
                         e.off + line.length) } ∧
            memBytesEq w'.mem b o line ∧
            w'.mem.cell? b (o + line.length) = some (.byte 0)) ∨
          (∃ b : Block, ∃ o : Offset, ∃ n : Nat, ∃ hb : Block, ∃ ho : Offset,
            ∃ e : FdEntry,
            args = [.ptr b o, .int (n : Int), .ptr hb ho] ∧
            hb = fileHandleBlock ∧ w.fds.lookup ho = some e ∧
            (w.files e.path).length ≤ e.off ∧ v = .ptr 0 0 ∧ w' = w) := by
  intro w args w' v h
  simp only [fgetsCore, fgetsPost] at h
  rcases h with ⟨b, o, n, hb, ho, e, line, hargs, hhb, hlk, hlt, hline, hne,
      hv, hfds, hfiles, hmem, hbytes, hcell, herr⟩ |
    ⟨b, o, n, hb, ho, e, hargs, hhb, hlk, hge, hv, hw⟩
  · refine Or.inl ⟨b, o, n, hb, ho, e, line, hargs, hhb, hlk, hlt, hline, hne,
      hv, ?_, hbytes, hcell⟩
    rw [hfds, FdTable.lookup_update_self]
  · exact Or.inr ⟨b, o, n, hb, ho, e, hargs, hhb, hlk, hge, hv, hw⟩

/-- `getline` allocates the file's next line, stores its base and size in the
caller's cells, advances the offset by the line's length, and returns that
length; at end of file it returns `-1` and changes nothing, and an allocation
failure returns `-1` with `ENOMEM`. -/
theorem getline_laws :
    ∀ (w : World) (args : List Val) (w' : World) (v : Val),
      getlineCore.post w args w' v →
        (∃ pp : Block, ∃ po : Offset, ∃ np : Block, ∃ no : Offset,
            ∃ hb : Block, ∃ ho : Offset, ∃ e : FdEntry, ∃ line : List UInt8,
            ∃ blk : Block,
            args = [.ptr pp po, .ptr np no, .ptr hb ho] ∧
            hb = fileHandleBlock ∧ w.fds.lookup ho = some e ∧
            e.off < (w.files e.path).length ∧
            line = getlineLine (w.files e.path) e.off ∧
            blk = w.mem.next ∧ v = .int (line.length : Int) ∧
            w'.mem.next = blk + 1 ∧
            w'.mem.blocks blk = some (stringBlock line) ∧
            memPtrAt w'.mem pp po (.ptr blk 0) ∧
            memU64At w'.mem np no (line.length + 1) ∧
            w'.fds.lookup ho = some { e with off := e.off + line.length }) ∨
          (∃ pp : Block, ∃ po : Offset, ∃ np : Block, ∃ no : Offset,
            ∃ hb : Block, ∃ ho : Offset, ∃ e : FdEntry,
            args = [.ptr pp po, .ptr np no, .ptr hb ho] ∧
            hb = fileHandleBlock ∧ w.fds.lookup ho = some e ∧
            (w.files e.path).length ≤ e.off ∧ v = .int (-1) ∧ w' = w) ∨
          (∃ pp : Block, ∃ po : Offset, ∃ np : Block, ∃ no : Offset,
            ∃ hb : Block, ∃ ho : Offset,
            args = [.ptr pp po, .ptr np no, .ptr hb ho] ∧ v = .int (-1) ∧
            w'.fds = w.fds ∧ w'.errno = some .enomem) := by
  intro w args w' v h
  simp only [getlineCore, getlinePost] at h
  rcases h with ⟨pp, po, np, no, hb, ho, e, line, blk, hargs, hhb, hlk, hlt,
      hline, hblk, hv, hnext, hblocks, hptr, hn, hbytes, hcell, hfds, hfiles,
      herr⟩ |
    ⟨pp, po, np, no, hb, ho, e, hargs, hhb, hlk, hge, hv, hw⟩ |
    ⟨pp, po, np, no, hb, ho, hargs, hv, hfail⟩
  · refine Or.inl ⟨pp, po, np, no, hb, ho, e, line, blk, hargs, hhb, hlk, hlt,
      hline, hblk, hv, hnext, hblocks, hptr, hn, ?_⟩
    rw [hfds, FdTable.lookup_update_self]
  · exact Or.inr (Or.inl ⟨pp, po, np, no, hb, ho, e, hargs, hhb, hlk, hge, hv,
      hw⟩)
  · rcases hfail with ⟨hmem, hfds, hfiles, hstats, hpasswd, hgroup, hcreds,
      hpid, hdl, hlog, hlock, hexit, herrno⟩
    exact Or.inr (Or.inr ⟨pp, po, np, no, hb, ho, hargs, hv, hfds, herrno⟩)

/-- `fseek` sets the handle's entry to the position the whence selects and
returns `0`, or returns `-1` with `EINVAL`. -/
theorem fseek_laws :
    ∀ (w : World) (args : List Val) (w' : World) (v : Val),
      fseekCore.post w args w' v →
        (∃ hb : Block, ∃ ho : Offset, ∃ e : FdEntry, ∃ pos : Int, ∃ wc : Int,
            args = [.ptr hb ho, .int pos, .int wc] ∧
            hb = fileHandleBlock ∧ w.fds.lookup ho = some e ∧
            (wc = 0 ∨ wc = 1 ∨ wc = 2) ∧ v = .int 0 ∧
            w'.fds.lookup ho = some
              { e with off :=
                  fseekOffset e (w.files e.path).length pos wc }) ∨
          (∃ hb : Block, ∃ ho : Offset, ∃ pos : Int, ∃ wc : Int,
            args = [.ptr hb ho, .int pos, .int wc] ∧ v = .int (-1) ∧
            w'.fds = w.fds ∧ w'.errno = some .einval) := by
  intro w args w' v h
  simp only [fseekCore, fseekPost] at h
  rcases h with ⟨hb, ho, e, pos, wc, hargs, hhb, hlk, hwc, hv, hfds, hfiles,
      hmem, herr⟩ |
    ⟨hb, ho, pos, wc, hargs, hv, hfail⟩
  · refine Or.inl ⟨hb, ho, e, pos, wc, hargs, hhb, hlk, hwc, hv, ?_⟩
    rw [hfds, FdTable.lookup_update_self]
  · rcases hfail with ⟨hmem, hfds, hfiles, hstats, hpasswd, hgroup, hcreds,
      hpid, hdl, hlog, hlock, hexit, herrno⟩
    exact Or.inr ⟨hb, ho, pos, wc, hargs, hv, hfds, herrno⟩

/-- The stdio family's observables: a handle is its descriptor, `fclose` removes
it, and the byte operations advance the offset and grow or fill the buffer. -/
theorem stdio_laws :
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      fopenCore.post w args w' v →
        (∃ b : Block, ∃ o : Offset, ∃ mb : Block, ∃ mo : Offset,
            ∃ path : List UInt8,
            args = [.ptr b o, .ptr mb mo] ∧ CStringAt w.mem b o path ∧
            v = fileHandle w.fds.next) ∨
          (∃ b : Block, ∃ o : Offset, ∃ mb : Block, ∃ mo : Offset,
            args = [.ptr b o, .ptr mb mo] ∧ v = .ptr 0 0)) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      filenoCore.post w args w' v →
        (∃ hb : Block, ∃ ho : Offset, args = [.ptr hb ho] ∧
            hb = fileHandleBlock ∧ v = .int (ho : Int)) ∨
          (∃ hb : Block, ∃ ho : Offset, args = [.ptr hb ho] ∧
            v = .int (-1))) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      fcloseCore.post w args w' v →
        (∃ hb : Block, ∃ ho : Offset, args = [.ptr hb ho] ∧
            hb = fileHandleBlock ∧ v = .int 0 ∧ w'.fds = w.fds.erase ho) ∨
          (∃ hb : Block, ∃ ho : Offset, args = [.ptr hb ho] ∧ v = .int (-1))) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      getcCore.post w args w' v →
        (∃ hb : Block, ∃ ho : Offset, ∃ e : FdEntry,
            args = [.ptr hb ho] ∧ w.fds.lookup ho = some e ∧
            v = .int (byteAt (w.files e.path) e.off) ∧
            w'.fds.lookup ho = some { e with off := e.off + 1 }) ∨
          (∃ hb : Block, ∃ ho : Offset, ∃ e : FdEntry,
            args = [.ptr hb ho] ∧ w.fds.lookup ho = some e ∧
            (w.files e.path).length ≤ e.off)) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      putcCore.post w args w' v →
        (∃ c : Int, ∃ hb : Block, ∃ ho : Offset, ∃ e : FdEntry,
            args = [.int c, .ptr hb ho] ∧ w.fds.lookup ho = some e ∧
            v = .int c ∧
            w'.fds.lookup ho = some { e with off := e.off + 1 } ∧
            w'.files e.path = fileSplice (w.files e.path) e.off
              [UInt8.ofNat c.toNat]) ∨
          (∃ c : Int, ∃ hb : Block, ∃ ho : Offset,
            args = [.int c, .ptr hb ho] ∧ v = .int (-1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w args w' v h
    rcases fopen_laws w args w' v h with
      ⟨b, o, mb, mo, path, hargs, hcs, hv, -, -, -⟩ |
      ⟨b, o, mb, mo, hargs, hv, -, -, -⟩
    · exact Or.inl ⟨b, o, mb, mo, path, hargs, hcs, hv⟩
    · exact Or.inr ⟨b, o, mb, mo, hargs, hv⟩
  · intro w args w' v h
    rcases fileno_laws w args w' v h with ⟨hb, ho, hargs, hhb, hv, -⟩ |
      ⟨hb, ho, hargs, hv, -⟩
    · exact Or.inl ⟨hb, ho, hargs, hhb, hv⟩
    · exact Or.inr ⟨hb, ho, hargs, hv⟩
  · intro w args w' v h
    rcases fclose_laws w args w' v h with ⟨hb, ho, hargs, hhb, hv, hfds⟩ |
      ⟨hb, ho, hargs, hv, -⟩
    · exact Or.inl ⟨hb, ho, hargs, hhb, hv, hfds⟩
    · exact Or.inr ⟨hb, ho, hargs, hv⟩
  · intro w args w' v h
    rcases getc_laws w args w' v h with
      ⟨hb, ho, e, hargs, -, hlk, hv, hfds⟩ |
      ⟨hb, ho, e, hargs, -, hlk, hge, hv, -⟩
    · exact Or.inl ⟨hb, ho, e, hargs, hlk, hv, hfds⟩
    · exact Or.inr ⟨hb, ho, e, hargs, hlk, hge⟩
  · intro w args w' v h
    rcases putc_laws w args w' v h with
      ⟨c, hb, ho, e, hargs, -, hlk, hv, hfds, hfiles⟩ |
      ⟨c, hb, ho, hargs, hv, -⟩
    · exact Or.inl ⟨c, hb, ho, e, hargs, hlk, hv, hfds, hfiles⟩
    · exact Or.inr ⟨c, hb, ho, hargs, hv⟩

/-- `access` succeeds without changing the file table or names `ENOENT`. -/
theorem access_laws :
    ∀ (w : World) (args : List Val) (w' : World) (v : Val),
      accessCore.post w args w' v →
        (∃ b : Block, ∃ o : Offset, ∃ md : Int, ∃ path : List UInt8,
            args = [.ptr b o, .int md] ∧ CStringAt w.mem b o path ∧
            v = .int 0 ∧ w'.files = w.files) ∨
          (∃ b : Block, ∃ o : Offset, ∃ md : Int,
            args = [.ptr b o, .int md] ∧ v = .int (-1) ∧
            w'.files = w.files ∧ w'.errno = some .enoent) := by
  intro w args w' v h
  simp only [accessCore, accessPost] at h
  rcases h with ⟨b, o, md, path, hargs, hcs, hv, hfds, hfiles, hmem, herr⟩ |
    ⟨b, o, md, hargs, hv, hfail⟩
  · exact Or.inl ⟨b, o, md, path, hargs, hcs, hv, hfiles⟩
  · rcases hfail with ⟨hmem, hfds, hfiles, hstats, hpasswd, hgroup, hcreds,
      hpid, hdl, hlog, hlock, hexit, herrno⟩
    exact Or.inr ⟨b, o, md, hargs, hv, hfiles, herrno⟩

/-- `link` makes the new name denote the old name's contents. -/
theorem link_laws :
    ∀ (w : World) (args : List Val) (w' : World) (v : Val),
      linkCore.post w args w' v →
        (∃ ob : Block, ∃ oo : Offset, ∃ nb : Block, ∃ no : Offset,
            ∃ op : List UInt8, ∃ np : List UInt8,
            args = [.ptr ob oo, .ptr nb no] ∧ CStringAt w.mem ob oo op ∧
            CStringAt w.mem nb no np ∧ v = .int 0 ∧
            w'.files = (fun p => if p = np then w.files op else w.files p)) ∨
          (∃ ob : Block, ∃ oo : Offset, ∃ nb : Block, ∃ no : Offset,
            args = [.ptr ob oo, .ptr nb no] ∧ v = .int (-1) ∧
            w'.errno = some .enoent) := by
  intro w args w' v h
  simp only [linkCore, linkPost] at h
  rcases h with ⟨ob, oo, nb, no, op, np, hargs, hcs1, hcs2, hv, hfiles, hfds,
      hmem, herr⟩ |
    ⟨ob, oo, nb, no, hargs, hv, hfail⟩
  · exact Or.inl ⟨ob, oo, nb, no, op, np, hargs, hcs1, hcs2, hv, hfiles⟩
  · rcases hfail with ⟨hmem, hfds, hfiles, hstats, hpasswd, hgroup, hcreds,
      hpid, hdl, hlog, hlock, hexit, herrno⟩
    exact Or.inr ⟨ob, oo, nb, no, hargs, hv, herrno⟩

/-- `unlink` empties the named path's contents. -/
theorem unlink_laws :
    ∀ (w : World) (args : List Val) (w' : World) (v : Val),
      unlinkCore.post w args w' v →
        (∃ b : Block, ∃ o : Offset, ∃ path : List UInt8,
            args = [.ptr b o] ∧ CStringAt w.mem b o path ∧ v = .int 0 ∧
            w'.files = (fun p => if p = path then [] else w.files p)) ∨
          (∃ b : Block, ∃ o : Offset, args = [.ptr b o] ∧ v = .int (-1) ∧
            w'.errno = some .enoent) := by
  intro w args w' v h
  simp only [unlinkCore, unlinkPost] at h
  rcases h with ⟨b, o, path, hargs, hcs, hv, hfiles, hfds, hmem, herr⟩ |
    ⟨b, o, hargs, hv, hfail⟩
  · exact Or.inl ⟨b, o, path, hargs, hcs, hv, hfiles⟩
  · rcases hfail with ⟨hmem, hfds, hfiles, hstats, hpasswd, hgroup, hcreds,
      hpid, hdl, hlog, hlock, hexit, herrno⟩
    exact Or.inr ⟨b, o, hargs, hv, herrno⟩

/-- `rename` moves the old name's contents to the new name and empties the old. -/
theorem rename_laws :
    ∀ (w : World) (args : List Val) (w' : World) (v : Val),
      renameCore.post w args w' v →
        (∃ ab : Block, ∃ ao : Offset, ∃ bb : Block, ∃ bo : Offset,
            ∃ ap : List UInt8, ∃ bp : List UInt8,
            args = [.ptr ab ao, .ptr bb bo] ∧ CStringAt w.mem ab ao ap ∧
            CStringAt w.mem bb bo bp ∧ v = .int 0 ∧
            w'.files = (fun p => if p = bp then w.files ap
                                  else if p = ap then [] else w.files p)) ∨
          (∃ ab : Block, ∃ ao : Offset, ∃ bb : Block, ∃ bo : Offset,
            args = [.ptr ab ao, .ptr bb bo] ∧ v = .int (-1) ∧
            w'.errno = some .enoent) := by
  intro w args w' v h
  simp only [renameCore, renamePost] at h
  rcases h with ⟨ab, ao, bb, bo, ap, bp, hargs, hcs1, hcs2, hv, hfiles, hfds,
      hmem, herr⟩ |
    ⟨ab, ao, bb, bo, hargs, hv, hfail⟩
  · exact Or.inl ⟨ab, ao, bb, bo, ap, bp, hargs, hcs1, hcs2, hv, hfiles⟩
  · rcases hfail with ⟨hmem, hfds, hfiles, hstats, hpasswd, hgroup, hcreds,
      hpid, hdl, hlog, hlock, hexit, herrno⟩
    exact Or.inr ⟨ab, ao, bb, bo, hargs, hv, herrno⟩

/-- `utime` reports success with the modeled tables unchanged. -/
theorem utime_laws :
    ∀ (w : World) (args : List Val) (w' : World) (v : Val),
      utimeCore.post w args w' v →
        (∃ b : Block, ∃ o : Offset, ∃ tb : Block, ∃ to : Offset,
            args = [.ptr b o, .ptr tb to] ∧ v = .int 0 ∧
            w'.files = w.files ∧ w'.stats = w.stats) ∨
          (∃ b : Block, ∃ o : Offset, ∃ tb : Block, ∃ to : Offset,
            args = [.ptr b o, .ptr tb to] ∧ v = .int (-1) ∧
            w'.errno = some .enoent) := by
  intro w args w' v h
  simp only [utimeCore, utimePost] at h
  rcases h with ⟨b, o, tb, to, hargs, hv, hfds, hfiles, hstats, hmem, herr⟩ |
    ⟨b, o, tb, to, hargs, hv, hfail⟩
  · exact Or.inl ⟨b, o, tb, to, hargs, hv, hfiles, hstats⟩
  · rcases hfail with ⟨hmem, hfds, hfiles, hstats, hpasswd, hgroup, hcreds,
      hpid, hdl, hlog, hlock, hexit, herrno⟩
    exact Or.inr ⟨b, o, tb, to, hargs, hv, herrno⟩

/-- `fchmod` writes the mode into the descriptor path's stat row. -/
theorem fchmod_laws :
    ∀ (w : World) (args : List Val) (w' : World) (v : Val),
      fchmodCore.post w args w' v →
        (∃ fd : Nat, ∃ md : Nat, ∃ e : FdEntry,
            args = [.int (fd : Int), .int (md : Int)] ∧
            w.fds.lookup fd = some e ∧ v = .int 0 ∧
            w'.stats = (fun p => if p = e.path then { w.stats p with mode := md }
                                  else w.stats p)) ∨
          (∃ fd : Nat, ∃ md : Int, args = [.int (fd : Int), .int md] ∧
            v = .int (-1) ∧ w'.errno = some .ebadf) := by
  intro w args w' v h
  simp only [fchmodCore, fchmodPost] at h
  rcases h with ⟨fd, md, e, hargs, hlk, hv, hstats, hfds, hfiles, hmem, herr⟩ |
    ⟨fd, md, hargs, hv, hfail⟩
  · exact Or.inl ⟨fd, md, e, hargs, hlk, hv, hstats⟩
  · rcases hfail with ⟨hmem, hfds, hfiles, hstats, hpasswd, hgroup, hcreds,
      hpid, hdl, hlog, hlock, hexit, herrno⟩
    exact Or.inr ⟨fd, md, hargs, hv, herrno⟩

/-- `fchown` writes the ids into the descriptor path's stat row. -/
theorem fchown_laws :
    ∀ (w : World) (args : List Val) (w' : World) (v : Val),
      fchownCore.post w args w' v →
        (∃ fd : Nat, ∃ uid : Nat, ∃ gid : Nat, ∃ e : FdEntry,
            args = [.int (fd : Int), .int (uid : Int), .int (gid : Int)] ∧
            w.fds.lookup fd = some e ∧ v = .int 0 ∧
            w'.stats = (fun p =>
              if p = e.path then { w.stats p with uid := uid, gid := gid }
              else w.stats p)) ∨
          (∃ fd : Nat, ∃ uid : Int, ∃ gid : Int,
            args = [.int (fd : Int), .int uid, .int gid] ∧ v = .int (-1) ∧
            w'.errno = some .eperm) := by
  intro w args w' v h
  simp only [fchownCore, fchownPost] at h
  rcases h with
      ⟨fd, uid, gid, e, hargs, hlk, hv, hstats, hfds, hfiles, hmem, herr⟩ |
    ⟨fd, uid, gid, hargs, hv, hfail⟩
  · exact Or.inl ⟨fd, uid, gid, e, hargs, hlk, hv, hstats⟩
  · rcases hfail with ⟨hmem, hfds, hfiles, hstats, hpasswd, hgroup, hcreds,
      hpid, hdl, hlog, hlock, hexit, herrno⟩
    exact Or.inr ⟨fd, uid, gid, hargs, hv, herrno⟩

/-- `mkostemp` installs a fresh descriptor on a fresh path with empty contents. -/
theorem mkostemp_laws :
    ∀ (w : World) (args : List Val) (w' : World) (v : Val),
      mkostempCore.post w args w' v →
        (∃ b : Block, ∃ o : Offset, ∃ fl : Int, ∃ path : List UInt8,
            args = [.ptr b o, .int fl] ∧ CStringAt w.mem b o path ∧
            v = .int (w.fds.next : Int) ∧ w'.fds.next = w.fds.next + 1 ∧
            w'.files = (fun p => if p = path then [] else w.files p)) ∨
          (∃ b : Block, ∃ o : Offset, ∃ fl : Int,
            args = [.ptr b o, .int fl] ∧ v = .int (-1) ∧
            w'.errno = some .eexist) := by
  intro w args w' v h
  simp only [mkostempCore, mkostempPost] at h
  rcases h with ⟨b, o, fl, path, hargs, hcs, hlk, hv, hfds, hfiles, herr⟩ |
    ⟨b, o, fl, hargs, hv, hfail⟩
  · refine Or.inl ⟨b, o, fl, path, hargs, hcs, hv, ?_, hfiles⟩
    rw [hfds, FdTable.install_next]
  · rcases hfail with ⟨hmem, hfds, hfiles, hstats, hpasswd, hgroup, hcreds,
      hpid, hdl, hlog, hlock, hexit, herrno⟩
    exact Or.inr ⟨b, o, fl, hargs, hv, herrno⟩

/-- The path family's observables: each call states its path-table change and its
success-only metadata result, and names its failure otherwise. -/
theorem path_laws :
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      unlinkCore.post w args w' v →
        (∃ b : Block, ∃ o : Offset, ∃ path : List UInt8,
            args = [.ptr b o] ∧ CStringAt w.mem b o path ∧ v = .int 0 ∧
            w'.files = (fun p => if p = path then [] else w.files p)) ∨
          (∃ b : Block, ∃ o : Offset, args = [.ptr b o] ∧ v = .int (-1) ∧
            w'.errno = some .enoent)) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      mkostempCore.post w args w' v →
        (∃ b : Block, ∃ o : Offset, ∃ fl : Int, ∃ path : List UInt8,
            args = [.ptr b o, .int fl] ∧ CStringAt w.mem b o path ∧
            v = .int (w.fds.next : Int) ∧ w'.fds.next = w.fds.next + 1) ∨
          (∃ b : Block, ∃ o : Offset, ∃ fl : Int,
            args = [.ptr b o, .int fl] ∧ v = .int (-1))) := by
  refine ⟨?_, ?_⟩
  · intro w args w' v h
    rcases unlink_laws w args w' v h with ⟨b, o, path, hargs, hcs, hv, hfiles⟩ |
      ⟨b, o, hargs, hv, herrno⟩
    · exact Or.inl ⟨b, o, path, hargs, hcs, hv, hfiles⟩
    · exact Or.inr ⟨b, o, hargs, hv, herrno⟩
  · intro w args w' v h
    rcases mkostemp_laws w args w' v h with
      ⟨b, o, fl, path, hargs, hcs, hv, hnext, hfiles⟩ |
      ⟨b, o, fl, hargs, hv, -⟩
    · exact Or.inl ⟨b, o, fl, path, hargs, hcs, hv, hnext⟩
    · exact Or.inr ⟨b, o, fl, hargs, hv⟩

/-! ## fd/file witnesses -/

/-- The fixture path `/etc/subuid`. -/
def subuidPath : List UInt8 := [47, 101, 116, 99, 47, 115, 117, 98, 117, 105, 100]

/-- A heap with block `1` holding `fileBytes` and block `2` a fresh writable
buffer of `bufSize` bytes. -/
def heapFileAndBuffer (fileBytes : List UInt8) (bufSize : Nat) : Mem where
  blocks := fun x =>
    if x = 1 then
      some { size := fileBytes.length
             data := fun j => MemVal.byte (fileBytes.getD j 0)
             writable := fun _ => true }
    else if x = 2 then some (Alloc.fresh bufSize)
    else none
  next := 3

/-- The descriptor entry a successful open installs. -/
def openedEntry (path : List UInt8) : FdEntry where
  path := path
  off := 0
  readable := true
  writable := true
  append := false
  eof := false

/-- The world the `open` witness starts from: `/etc/subuid` holds `abc`, the
heap holds its name, and no descriptor is live. -/
def openWitnessWorld : World where
  mem := heapWithString subuidPath
  fds := { next := 3, entries := [] }
  files := fun p => if p = subuidPath then [97, 98, 99] else []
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

/-- A world with descriptor `3` live on `/etc/subuid`. -/
def fd3World : World :=
  { openWitnessWorld with fds := { next := 4, entries := [(3, openedEntry subuidPath)] } }

/-- `open` on `/etc/subuid` at the empty table returns descriptor `3` at offset
`0` and leaves the file bytes unchanged. -/
theorem open_witness :
    openCore.pre openWitnessWorld [.ptr 1 0, .int 0, .int 0] = true ∧
      openPost openWitnessWorld [.ptr 1 0, .int 0, .int 0]
        { openWitnessWorld with
          fds := openWitnessWorld.fds.install (openedEntry subuidPath) }
        (.int 3) := by
  refine ⟨by decide,
    Or.inl ⟨1, 0, 0, 0, subuidPath, rfl, heapWithString_cstring subuidPath, rfl, rfl,
      rfl, rfl, rfl, rfl⟩⟩

/-- `close` on the live descriptor `3` removes exactly that descriptor. -/
theorem close_witness :
    closeCore.pre fd3World [.int 3] = true ∧
      closePost fd3World [.int 3]
        { fd3World with fds := fd3World.fds.erase 3 } (.int 0) := by
  exact ⟨by decide, Or.inl ⟨3, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The world the `read` witness starts from: descriptor `3` at offset `0` on a
three-byte file, and a two-byte writable buffer at block `2`. -/
def readWitnessWorld : World :=
  { fd3World with
    mem := heapFileAndBuffer [97, 98, 99] 2
    files := fun p => if p = subuidPath then [97, 98, 99] else [] }

/-- `read` of two bytes from the start of `abc` returns `2`, stores `ab` in the
buffer and advances the offset to `2`. -/
theorem read_witness :
    readCore.pre readWitnessWorld [.int 3, .ptr 2 0, .int 2] = true ∧
      readPost readWitnessWorld [.int 3, .ptr 2 0, .int 2]
        { readWitnessWorld with
          mem := memWriteBytes readWitnessWorld.mem 2 0 [97, 98]
          fds := readWitnessWorld.fds.update 3
            { openedEntry subuidPath with off := 2, eof := decide (3 ≤ 2) } }
        (.int 2) := by
  refine ⟨by decide,
    Or.inl ⟨3, openedEntry subuidPath, 2, 0, 2, [97, 98], rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, ?_, rfl⟩⟩
  intro i hi
  exact memWriteBytes_cell_self readWitnessWorld.mem 2 0 [97, 98]
    (blk := Alloc.fresh 2) (by simp [readWitnessWorld, fd3World, openWitnessWorld,
      heapFileAndBuffer]) (by decide) hi

/-- The world the `write` witness starts from: descriptor `3` on an empty file
and `abc` in a writable block. -/
def writeWitnessWorld : World :=
  { fd3World with
    mem := heapWithString [97, 98, 99]
    files := fun _ => [] }

/-- `write` of `abc` at offset `0` returns `3`, grows the file to `abc` and
advances the offset to `3`. -/
theorem write_witness :
    writeCore.pre writeWitnessWorld [.int 3, .ptr 1 0, .int 3] = true ∧
      writePost writeWitnessWorld [.int 3, .ptr 1 0, .int 3]
        { writeWitnessWorld with
          fds := writeWitnessWorld.fds.update 3
            { openedEntry subuidPath with off := 3 }
          files := fun p =>
            if p = subuidPath then fileSplice (writeWitnessWorld.files subuidPath) 0
              [97, 98, 99] else writeWitnessWorld.files p }
        (.int 3) := by
  refine ⟨by decide,
    Or.inl ⟨3, openedEntry subuidPath, 1, 0, 3, [97, 98, 99], rfl, rfl,
      heapWithString_bytes [97, 98, 99], rfl, rfl, rfl, ?_, rfl, rfl⟩⟩
  funext p
  by_cases hp : p = subuidPath
  · simp [hp, fileSplice, padTo, writeWitnessWorld, openedEntry]
  · simp [hp, writeWitnessWorld, openedEntry]

/-- The world the `fstat` witness starts from: descriptor `3` on a path whose
stat row is `(1000, 1000)`, and a writable stat record at block `2`. -/
def fstatWitnessWorld : World :=
  { fd3World with
    mem := heapFileAndBuffer [] statSize
    stats := fun _ => { uid := 1000, gid := 1000, mode := 0, size := 0 } }

/-- `fstat` writes the two ids at their declared offsets and returns `0`. -/
theorem fstat_witness :
    fstatCore.pre fstatWitnessWorld [.int 3, .ptr 2 0] = true ∧
      fstatPost fstatWitnessWorld [.int 3, .ptr 2 0]
        { fstatWitnessWorld with
          mem := memWriteBytes
            (memWriteBytes fstatWitnessWorld.mem 2 statGidOff (encodeU32 1000))
            2 statUidOff (encodeU32 1000) }
        (.int 0) := by
  refine ⟨by decide,
    Or.inl ⟨3, openedEntry subuidPath, 2, 0, rfl, rfl, rfl, ?_, ?_, ?_, ?_, rfl, rfl,
      rfl⟩⟩
  · have hblk : (memWriteBytes fstatWitnessWorld.mem 2 statGidOff
        (encodeU32 1000)).blocks 2 =
        some ((Alloc.fresh statSize).writeRange statGidOff
          ((encodeU32 1000).map MemVal.byte)) := by
      simp [memWriteBytes_blocks_self, fstatWitnessWorld, fd3World, openWitnessWorld,
        heapFileAndBuffer]
    intro i hi
    refine memWriteBytes_cell_self _ 2 statUidOff (encodeU32 1000) hblk ?_ hi
    rw [Alloc.writeRange_size]
    decide
  · intro i hi
    have hout : (memWriteBytes (memWriteBytes fstatWitnessWorld.mem 2 statGidOff
          (encodeU32 1000)) 2 statUidOff (encodeU32 1000)).cell?
        2 (0 + statGidOff + i) =
        (memWriteBytes fstatWitnessWorld.mem 2 statGidOff (encodeU32 1000)).cell?
          2 (0 + statGidOff + i) :=
      memWriteBytes_cell_out (m := memWriteBytes fstatWitnessWorld.mem 2 statGidOff
        (encodeU32 1000)) (b := 2) (o := statUidOff) (bs := encodeU32 1000)
        (i := 0 + statGidOff + i) (by
          intro h
          have h' : (32 : Nat) + i < 32 := by
            have h2 := h.2
            simp [statUidOff, statGidOff, encodeU32] at h2
            exact h2
          omega)
    have hin : (memWriteBytes fstatWitnessWorld.mem 2 statGidOff
          (encodeU32 1000)).cell? 2 (0 + statGidOff + i) =
        some (.byte ((encodeU32 1000).getD i 0)) :=
      memWriteBytes_cell_self fstatWitnessWorld.mem 2 statGidOff (encodeU32 1000)
        (blk := Alloc.fresh statSize) (by simp [fstatWitnessWorld, fd3World,
          openWitnessWorld, heapFileAndBuffer]) (by decide) hi
    exact hout.trans hin
  · intro i hiu hig
    rw [memWriteBytes_cell_out (m := memWriteBytes fstatWitnessWorld.mem 2 statGidOff
        (encodeU32 1000)) (b := 2) (o := statUidOff) (bs := encodeU32 1000)
        (i := i) hiu]
    rw [memWriteBytes_cell_out (m := fstatWitnessWorld.mem) (b := 2) (o := statGidOff)
        (bs := encodeU32 1000) (i := i) hig]
  · intro x hx
    simp only [memWriteBytes_blocks_ne (x := x) (hx := hx)]

/-- The stdio witness: `fileno` of a handle for descriptor `3` returns `3`, and
`fclose` removes descriptor `3`. -/
theorem stdio_witness :
    filenoCore.pre fd3World [.ptr fileHandleBlock 3] = true ∧
      filenoPost fd3World [.ptr fileHandleBlock 3] fd3World (.int 3) ∧
      fcloseCore.pre fd3World [.ptr fileHandleBlock 3] = true ∧
      fclosePost fd3World [.ptr fileHandleBlock 3]
        { fd3World with fds := fd3World.fds.erase 3 } (.int 0) := by
  exact ⟨by decide, Or.inl ⟨fileHandleBlock, 3, rfl, rfl, rfl, rfl⟩,
    by decide, Or.inl ⟨fileHandleBlock, 3, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The path witness: `unlink` empties `/etc/subuid`'s contents, and `mkostemp`
installs a fresh descriptor on a fresh path. -/
theorem path_witness :
    unlinkCore.pre openWitnessWorld [.ptr 1 0] = true ∧
      unlinkPost openWitnessWorld [.ptr 1 0]
        { openWitnessWorld with
          files := fun p => if p = subuidPath then [] else openWitnessWorld.files p }
        (.int 0) ∧
      mkostempCore.pre openWitnessWorld [.ptr 1 0, .int 0] = true ∧
      mkostempPost openWitnessWorld [.ptr 1 0, .int 0]
        { openWitnessWorld with
          fds := openWitnessWorld.fds.install
            { openedEntry subuidPath with append := true }
          files := fun p => if p = subuidPath then [] else openWitnessWorld.files p }
        (.int 3) := by
  refine ⟨by decide, Or.inl ⟨1, 0, subuidPath, rfl, heapWithString_cstring subuidPath,
    rfl, ?_, rfl, rfl, rfl⟩, by decide, Or.inl ⟨1, 0, 0, subuidPath, rfl,
    heapWithString_cstring subuidPath, rfl, rfl, rfl, ?_, rfl⟩⟩
  · rfl
  · rfl

/-! ## passwd/group contracts -/

/-- The block identity of the static passwd record the non-`_r` lookups return;
the record is reused across calls. -/
def passwdStaticBlock : Block := 2 ^ 20 + 2

/-- Byte offset of the `pw_name` pointer in the passwd record. -/
def pwNameOff : Offset := 0
/-- Byte offset of the name bytes the `pw_name` pointer names, after the record's
fixed 32-byte part. -/
def pwNameBytesOff : Offset := 32
/-- Byte offset of `pw_uid` in the passwd record. -/
def pwUidOff : Offset := 16
/-- Byte offset of `pw_gid` in the passwd record. -/
def pwGidOff : Offset := 20

/-- The caller's buffer holds the passwd record for `row`: the `pw_name` pointer
at the record's offset `0` names the name bytes and NUL at `pwNameBytesOff`, and
the ids are at their declared offsets. -/
def passwdRecordAt (m : Mem) (buf : Block) (bo : Offset) (row : PasswdRow) : Prop :=
  memPtrAt m buf (bo + pwNameOff) (.ptr buf (bo + pwNameBytesOff)) ∧
    memBytesEq m buf (bo + pwNameBytesOff) row.name ∧
    m.cell? buf (bo + pwNameBytesOff + row.name.length) = some (.byte 0) ∧
    memBytesEq m buf (bo + pwUidOff) (encodeU32 row.uid) ∧
    memBytesEq m buf (bo + pwGidOff) (encodeU32 row.gid)

/-- The static record block is live, wholly writable, and large enough for every
snapshot row's record. `wellFormedB` does not pin this distinguished block, so
the lookups that write it require this in their precondition. -/
def passwdStaticRoomB (w : World) : Bool :=
  match w.mem.blocks passwdStaticBlock with
  | none => false
  | some blk =>
      decide (pwNameBytesOff + 1 ≤ blk.size) &&
        w.passwd.all
          (fun r => decide (pwNameBytesOff + r.name.length + 1 ≤ blk.size)) &&
        blk.canWrite 0 blk.size

/-- `getpwnam`'s precondition: a name pointer and a static record block with
room for every snapshot row. -/
def getpwnamPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB && passwdStaticRoomB w &&
    (match args with
     | [.ptr b _] => decide (b ≠ 0)
     | _ => false)

/-- `getpwnam`'s post: the static record pointer for a snapshot row with that
name, with that row's record written into the static block and every other
block framed; or null with `ENOENT`. The snapshot is never changed. -/
def getpwnamPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ b : Block, ∃ o : Offset, ∃ name : List UInt8, ∃ row : PasswdRow,
      args = [.ptr b o] ∧ CStringAt w.mem b o name ∧
      w.passwd.find? (fun r => r.name = name) = some row ∧
      v = .ptr passwdStaticBlock 0 ∧
      passwdRecordAt w'.mem passwdStaticBlock 0 row ∧
      w'.passwd = w.passwd ∧ w'.fds = w.fds ∧ w'.files = w.files ∧
      w'.mem.next = w.mem.next ∧ w'.errno = w.errno ∧
      (∀ x : Block, x ≠ passwdStaticBlock → w'.mem.blocks x = w.mem.blocks x)) ∨
    (∃ b : Block, ∃ o : Offset, ∃ name : List UInt8,
      args = [.ptr b o] ∧ CStringAt w.mem b o name ∧
      w.passwd.find? (fun r => r.name = name) = none ∧
      v = .ptr 0 0 ∧ failedFrom w .enoent w')

/-- The `getpwnam` contract. -/
def getpwnamCore : Core where
  pre := getpwnamPre
  post := getpwnamPost
  effect := { Effect.empty with db := .staticRecord, errno := .onFailure .enoent }

def getpwnamContract : Contract := getpwnamCore.toContract "getpwnam" .passwdGroup ⟨1, false⟩

/-- `getpwuid`'s precondition: a uid argument and a static record block with
room for every snapshot row. -/
def getpwuidPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB && passwdStaticRoomB w &&
    (match args with | [.int _] => true | _ => false)

/-- `getpwuid`'s post: the static record pointer for the snapshot row with that
uid, with that row's record written into the static block and every other block
framed; or null with `ENOENT`. The snapshot is never changed. -/
def getpwuidPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ uid : Nat, ∃ row : PasswdRow,
      args = [.int (uid : Int)] ∧
      w.passwd.find? (fun r => r.uid = uid) = some row ∧
      v = .ptr passwdStaticBlock 0 ∧
      passwdRecordAt w'.mem passwdStaticBlock 0 row ∧
      w'.passwd = w.passwd ∧ w'.fds = w.fds ∧ w'.files = w.files ∧
      w'.mem.next = w.mem.next ∧ w'.errno = w.errno ∧
      (∀ x : Block, x ≠ passwdStaticBlock → w'.mem.blocks x = w.mem.blocks x)) ∨
    (∃ uid : Nat, args = [.int (uid : Int)] ∧
      w.passwd.find? (fun r => r.uid = uid) = none ∧
      v = .ptr 0 0 ∧ failedFrom w .enoent w')

/-- The `getpwuid` contract. -/
def getpwuidCore : Core where
  pre := getpwuidPre
  post := getpwuidPost
  effect := { Effect.empty with db := .staticRecord, errno := .onFailure .enoent }

def getpwuidContract : Contract := getpwuidCore.toContract "getpwuid" .passwdGroup ⟨1, false⟩

/-- The `_r` lookup's precondition: a key, a writable record buffer, a length and
a writable result cell. -/
def passwdLookupPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [_, .ptr buf bo, .int bl, .ptr res ro] =>
         decide (0 ≤ bl) && decide (buf ≠ 0) && decide (res ≠ 0) &&
           w.mem.inBounds buf bo bl.toNat && w.mem.writable buf bo bl.toNat &&
           w.mem.inBounds res ro 8 && w.mem.writable res ro 8
     | _ => false)

/-- `getpwuid_r`'s post: status `0` and `*result` pointing at the caller buffer
holding the row's record; status `ENOENT` with a null result for an absent key;
status `ERANGE` with a null result for a short buffer. The snapshot is
unchanged. -/
def passwdUidLookupPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ uid : Nat, ∃ buf : Block, ∃ bo : Offset, ∃ bl : Nat, ∃ res : Block,
    ∃ ro : Offset, ∃ row : PasswdRow,
      args = [.int (uid : Int), .ptr buf bo, .int (bl : Int), .ptr res ro] ∧
      w.passwd.find? (fun r => r.uid = uid) = some row ∧
      pwNameBytesOff + row.name.length + 1 ≤ bl ∧
      v = .int 0 ∧ memPtrAt w'.mem res ro (.ptr buf bo) ∧
      passwdRecordAt w'.mem buf bo row ∧
      w'.passwd = w.passwd ∧ w'.fds = w.fds ∧ w'.files = w.files ∧
      w'.mem.next = w.mem.next ∧ w'.errno = w.errno) ∨
    (∃ uid : Nat, ∃ buf : Block, ∃ bo : Offset, ∃ bl : Nat, ∃ res : Block,
      ∃ ro : Offset,
      args = [.int (uid : Int), .ptr buf bo, .int (bl : Int), .ptr res ro] ∧
      w.passwd.find? (fun r => r.uid = uid) = none ∧
      v = .int (Errno.enoent.number) ∧
      memPtrAt w'.mem res ro (.ptr 0 0) ∧ failedFrom w .enoent w') ∨
    (∃ uid : Nat, ∃ buf : Block, ∃ bo : Offset, ∃ bl : Nat, ∃ res : Block,
      ∃ ro : Offset, ∃ row : PasswdRow,
      args = [.int (uid : Int), .ptr buf bo, .int (bl : Int), .ptr res ro] ∧
      w.passwd.find? (fun r => r.uid = uid) = some row ∧
      bl < pwNameBytesOff + row.name.length + 1 ∧
      v = .int (Errno.erange.number) ∧
      memPtrAt w'.mem res ro (.ptr 0 0) ∧ failedFrom w .erange w')

/-- The `getpwuid_r` contract. -/
def getpwuidrCore : Core where
  pre := passwdLookupPre
  post := passwdUidLookupPost
  effect := { Effect.empty with db := .resultRecord, errno := .onFailure .enoent, bufferWrites := [1, 3]}

def getpwuidrContract : Contract :=
  getpwuidrCore.toContract "getpwuid_r" .passwdGroup ⟨4, false⟩

/-- `getpwnam_r`'s post: the name-keyed counterpart of `passwdUidLookupPost`. -/
def passwdNameLookupPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ b : Block, ∃ o : Offset, ∃ buf : Block, ∃ bo : Offset, ∃ bl : Nat,
    ∃ res : Block, ∃ ro : Offset, ∃ name : List UInt8, ∃ row : PasswdRow,
      args = [.ptr b o, .ptr buf bo, .int (bl : Int), .ptr res ro] ∧
      CStringAt w.mem b o name ∧
      w.passwd.find? (fun r => r.name = name) = some row ∧
      pwNameBytesOff + row.name.length + 1 ≤ bl ∧
      v = .int 0 ∧ memPtrAt w'.mem res ro (.ptr buf bo) ∧
      passwdRecordAt w'.mem buf bo row ∧
      w'.passwd = w.passwd ∧ w'.fds = w.fds ∧ w'.files = w.files ∧
      w'.mem.next = w.mem.next ∧ w'.errno = w.errno) ∨
    (∃ b : Block, ∃ o : Offset, ∃ buf : Block, ∃ bo : Offset, ∃ bl : Nat,
      ∃ res : Block, ∃ ro : Offset, ∃ name : List UInt8,
      args = [.ptr b o, .ptr buf bo, .int (bl : Int), .ptr res ro] ∧
      CStringAt w.mem b o name ∧
      w.passwd.find? (fun r => r.name = name) = none ∧
      v = .int (Errno.enoent.number) ∧
      memPtrAt w'.mem res ro (.ptr 0 0) ∧ failedFrom w .enoent w') ∨
    (∃ b : Block, ∃ o : Offset, ∃ buf : Block, ∃ bo : Offset, ∃ bl : Nat,
      ∃ res : Block, ∃ ro : Offset, ∃ name : List UInt8, ∃ row : PasswdRow,
      args = [.ptr b o, .ptr buf bo, .int (bl : Int), .ptr res ro] ∧
      CStringAt w.mem b o name ∧
      w.passwd.find? (fun r => r.name = name) = some row ∧
      bl < pwNameBytesOff + row.name.length + 1 ∧
      v = .int (Errno.erange.number) ∧
      memPtrAt w'.mem res ro (.ptr 0 0) ∧ failedFrom w .erange w')

/-- The `getpwnam_r` contract. -/
def getpwnamrCore : Core where
  pre := passwdLookupPre
  post := passwdNameLookupPost
  effect := { Effect.empty with db := .resultRecord, errno := .onFailure .enoent, bufferWrites := [1, 3]}

def getpwnamrContract : Contract :=
  getpwnamrCore.toContract "getpwnam_r" .passwdGroup ⟨4, false⟩

/-- `lckpwdf`'s precondition: no arguments. -/
def lckpwdfPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB && decide (args = [])

/-- `lckpwdf`'s post: `0` and the lock held, or `-1` with `EAGAIN`. -/
def lckpwdfPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (args = [] ∧ v = .int 0 ∧ w' = { w with lock := true }) ∨
    (args = [] ∧ v = .int (-1) ∧ failedFrom w .eagain w')

/-- The `lckpwdf` contract. -/
def lckpwdfCore : Core where
  pre := lckpwdfPre
  post := lckpwdfPost
  effect := { Effect.empty with db := .lockChange, errno := .onFailure .eagain }

def lckpwdfContract : Contract := lckpwdfCore.toContract "lckpwdf" .passwdGroup ⟨0, false⟩

/-- `ulckpwdf`'s precondition: no arguments. -/
def ulckpwdfPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB && decide (args = [])

/-- `ulckpwdf`'s post: `0` and the lock cleared, or `-1` with `EPERM`. -/
def ulckpwdfPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (args = [] ∧ v = .int 0 ∧ w' = { w with lock := false }) ∨
    (args = [] ∧ v = .int (-1) ∧ failedFrom w .eperm w')

/-- The `ulckpwdf` contract. -/
def ulckpwdfCore : Core where
  pre := ulckpwdfPre
  post := ulckpwdfPost
  effect := { Effect.empty with db := .lockChange, errno := .onFailure .eperm }

def ulckpwdfContract : Contract := ulckpwdfCore.toContract "ulckpwdf" .passwdGroup ⟨0, false⟩

/-- A failing call leaves the passwd snapshot unchanged. -/
theorem failedFrom_passwd {w w' : World} {e : Errno} (h : failedFrom w e w') :
    w'.passwd = w.passwd := by
  rcases h with ⟨-, -, -, -, hpasswd, -⟩
  exact hpasswd

/-! ## passwd/group laws -/

/-- A lookup is a snapshot read: a found row returns the snapshot record — written
into the caller buffer at status `0` for the `_r` forms, and into the reused
static block for `getpwnam`/`getpwuid`, with every other block framed — an
absent key returns `ENOENT`, a short buffer returns `ERANGE`, and the snapshot
itself is never changed. -/
theorem passwd_lookup_laws :
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      getpwnamCore.post w args w' v →
        (∃ b : Block, ∃ o : Offset, ∃ name : List UInt8, ∃ row : PasswdRow,
            args = [.ptr b o] ∧ CStringAt w.mem b o name ∧
            w.passwd.find? (fun r => r.name = name) = some row ∧
            v = .ptr passwdStaticBlock 0 ∧
            passwdRecordAt w'.mem passwdStaticBlock 0 row ∧
            w'.mem.next = w.mem.next ∧ w'.passwd = w.passwd ∧
            (∀ x : Block, x ≠ passwdStaticBlock →
              w'.mem.blocks x = w.mem.blocks x)) ∨
          (∃ b : Block, ∃ o : Offset, ∃ name : List UInt8,
            args = [.ptr b o] ∧ CStringAt w.mem b o name ∧
            w.passwd.find? (fun r => r.name = name) = none ∧
            v = .ptr 0 0 ∧ w'.passwd = w.passwd ∧
            w'.errno = some .enoent)) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      getpwuidCore.post w args w' v →
        (∃ uid : Nat, ∃ row : PasswdRow,
            args = [.int (uid : Int)] ∧
            w.passwd.find? (fun r => r.uid = uid) = some row ∧
            v = .ptr passwdStaticBlock 0 ∧
            passwdRecordAt w'.mem passwdStaticBlock 0 row ∧
            w'.mem.next = w.mem.next ∧ w'.passwd = w.passwd ∧
            (∀ x : Block, x ≠ passwdStaticBlock →
              w'.mem.blocks x = w.mem.blocks x)) ∨
          (∃ uid : Nat,
            args = [.int (uid : Int)] ∧
            w.passwd.find? (fun r => r.uid = uid) = none ∧
            v = .ptr 0 0 ∧ w'.passwd = w.passwd ∧
            w'.errno = some .enoent)) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      getpwuidrCore.post w args w' v →
        (∃ uid : Nat, ∃ buf : Block, ∃ bo : Offset, ∃ bl : Nat, ∃ res : Block,
            ∃ ro : Offset, ∃ row : PasswdRow,
            args = [.int (uid : Int), .ptr buf bo, .int (bl : Int), .ptr res ro] ∧
            w.passwd.find? (fun r => r.uid = uid) = some row ∧
            v = .int 0 ∧ memPtrAt w'.mem res ro (.ptr buf bo) ∧
            passwdRecordAt w'.mem buf bo row ∧ w'.passwd = w.passwd) ∨
          (∃ uid : Nat, ∃ buf : Block, ∃ bo : Offset, ∃ bl : Nat,
            ∃ res : Block, ∃ ro : Offset,
            args = [.int (uid : Int), .ptr buf bo, .int (bl : Int), .ptr res ro] ∧
            w.passwd.find? (fun r => r.uid = uid) = none ∧
            v = .int (Errno.enoent.number) ∧
            memPtrAt w'.mem res ro (.ptr 0 0) ∧ w'.passwd = w.passwd) ∨
          (∃ uid : Nat, ∃ buf : Block, ∃ bo : Offset, ∃ bl : Nat,
            ∃ res : Block, ∃ ro : Offset, ∃ row : PasswdRow,
            args = [.int (uid : Int), .ptr buf bo, .int (bl : Int), .ptr res ro] ∧
            w.passwd.find? (fun r => r.uid = uid) = some row ∧
            bl < pwNameBytesOff + row.name.length + 1 ∧
            v = .int (Errno.erange.number) ∧
            memPtrAt w'.mem res ro (.ptr 0 0) ∧ w'.passwd = w.passwd)) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      getpwnamrCore.post w args w' v →
        (∃ b : Block, ∃ o : Offset, ∃ buf : Block, ∃ bo : Offset, ∃ bl : Nat,
            ∃ res : Block, ∃ ro : Offset, ∃ name : List UInt8, ∃ row : PasswdRow,
            args = [.ptr b o, .ptr buf bo, .int (bl : Int), .ptr res ro] ∧
            CStringAt w.mem b o name ∧
            w.passwd.find? (fun r => r.name = name) = some row ∧
            v = .int 0 ∧ memPtrAt w'.mem res ro (.ptr buf bo) ∧
            passwdRecordAt w'.mem buf bo row ∧ w'.passwd = w.passwd) ∨
          (∃ b : Block, ∃ o : Offset, ∃ buf : Block, ∃ bo : Offset, ∃ bl : Nat,
            ∃ res : Block, ∃ ro : Offset, ∃ name : List UInt8,
            args = [.ptr b o, .ptr buf bo, .int (bl : Int), .ptr res ro] ∧
            CStringAt w.mem b o name ∧
            w.passwd.find? (fun r => r.name = name) = none ∧
            v = .int (Errno.enoent.number) ∧
            memPtrAt w'.mem res ro (.ptr 0 0) ∧ w'.passwd = w.passwd) ∨
          (∃ b : Block, ∃ o : Offset, ∃ buf : Block, ∃ bo : Offset, ∃ bl : Nat,
            ∃ res : Block, ∃ ro : Offset, ∃ name : List UInt8, ∃ row : PasswdRow,
            args = [.ptr b o, .ptr buf bo, .int (bl : Int), .ptr res ro] ∧
            CStringAt w.mem b o name ∧
            w.passwd.find? (fun r => r.name = name) = some row ∧
            bl < pwNameBytesOff + row.name.length + 1 ∧
            v = .int (Errno.erange.number) ∧
            memPtrAt w'.mem res ro (.ptr 0 0) ∧ w'.passwd = w.passwd)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w args w' v h
    simp only [getpwnamCore, getpwnamPost] at h
    rcases h with hf | hf
    · obtain ⟨b, o, name, row, hargs, hcs, hfind, hv, hrec, hpasswd, hfds,
        hfiles, hnext, herr, hframe⟩ := hf
      exact Or.inl ⟨b, o, name, row, hargs, hcs, hfind, hv, hrec, hnext,
        hpasswd, hframe⟩
    · obtain ⟨b, o, name, hargs, hcs, hfind, hv, hfail⟩ := hf
      rcases hfail with ⟨-, -, -, -, hpasswd, -, -, -, -, -, -, -, herrno⟩
      exact Or.inr ⟨b, o, name, hargs, hcs, hfind, hv, hpasswd, herrno⟩
  · intro w args w' v h
    simp only [getpwuidCore, getpwuidPost] at h
    rcases h with hf | hf
    · obtain ⟨uid, row, hargs, hfind, hv, hrec, hpasswd, hfds, hfiles, hnext,
        herr, hframe⟩ := hf
      exact Or.inl ⟨uid, row, hargs, hfind, hv, hrec, hnext, hpasswd, hframe⟩
    · obtain ⟨uid, hargs, hfind, hv, hfail⟩ := hf
      rcases hfail with ⟨-, -, -, -, hpasswd, -, -, -, -, -, -, -, herrno⟩
      exact Or.inr ⟨uid, hargs, hfind, hv, hpasswd, herrno⟩
  · intro w args w' v h
    simp only [getpwuidrCore, passwdUidLookupPost] at h
    rcases h with hf | hf | hf
    · obtain ⟨uid, buf, bo, bl, res, ro, row, hargs, hfind, -, hv, hptr, hrec,
        hpasswd, -, -, -, -⟩ := hf
      exact Or.inl ⟨uid, buf, bo, bl, res, ro, row, hargs, hfind, hv, hptr, hrec,
        hpasswd⟩
    · obtain ⟨uid, buf, bo, bl, res, ro, hargs, hfind, hv, hptr, hfail⟩ := hf
      exact Or.inr (Or.inl ⟨uid, buf, bo, bl, res, ro, hargs, hfind, hv, hptr,
        failedFrom_passwd hfail⟩)
    · obtain ⟨uid, buf, bo, bl, res, ro, row, hargs, hfind, hlen, hv, hptr,
        hfail⟩ := hf
      exact Or.inr (Or.inr ⟨uid, buf, bo, bl, res, ro, row, hargs, hfind, hlen, hv,
        hptr, failedFrom_passwd hfail⟩)
  · intro w args w' v h
    simp only [getpwnamrCore, passwdNameLookupPost] at h
    rcases h with hf | hf | hf
    · obtain ⟨b, o, buf, bo, bl, res, ro, name, row, hargs, hcs, hfind, -, hv,
        hptr, hrec, hpasswd, -, -, -, -⟩ := hf
      exact Or.inl ⟨b, o, buf, bo, bl, res, ro, name, row, hargs, hcs, hfind, hv,
        hptr, hrec, hpasswd⟩
    · obtain ⟨b, o, buf, bo, bl, res, ro, name, hargs, hcs, hfind, hv, hptr,
        hfail⟩ := hf
      exact Or.inr (Or.inl ⟨b, o, buf, bo, bl, res, ro, name, hargs, hcs, hfind, hv,
        hptr, failedFrom_passwd hfail⟩)
    · obtain ⟨b, o, buf, bo, bl, res, ro, name, row, hargs, hcs, hfind, hlen, hv,
        hptr, hfail⟩ := hf
      exact Or.inr (Or.inr ⟨b, o, buf, bo, bl, res, ro, name, row, hargs, hcs, hfind,
        hlen, hv, hptr, failedFrom_passwd hfail⟩)

/-- The passwd lock is an observable: `lckpwdf` takes it and `ulckpwdf` releases
it, each reporting failure by `-1` with the named errno and leaving the lock
state unchanged. -/
theorem passwd_lock_laws :
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      lckpwdfCore.post w args w' v →
        (args = [] ∧ v = .int 0 ∧ w'.lock = true) ∨
          (args = [] ∧ v = .int (-1) ∧ w'.lock = w.lock ∧
            w'.errno = some .eagain)) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      ulckpwdfCore.post w args w' v →
        (args = [] ∧ v = .int 0 ∧ w'.lock = false) ∨
          (args = [] ∧ v = .int (-1) ∧ w'.lock = w.lock ∧
            w'.errno = some .eperm)) := by
  refine ⟨?_, ?_⟩
  · intro w args w' v h
    simp only [lckpwdfCore, lckpwdfPost] at h
    rcases h with ⟨hargs, hv, hw⟩ | ⟨hargs, hv, hfail⟩
    · exact Or.inl ⟨hargs, hv, by rw [hw]⟩
    · rcases hfail with ⟨-, -, -, -, -, -, -, -, -, -, hlock, -, herrno⟩
      exact Or.inr ⟨hargs, hv, hlock, herrno⟩
  · intro w args w' v h
    simp only [ulckpwdfCore, ulckpwdfPost] at h
    rcases h with ⟨hargs, hv, hw⟩ | ⟨hargs, hv, hfail⟩
    · exact Or.inl ⟨hargs, hv, by rw [hw]⟩
    · rcases hfail with ⟨-, -, -, -, -, -, -, -, -, -, hlock, -, herrno⟩
      exact Or.inr ⟨hargs, hv, hlock, herrno⟩

/-! ## passwd/group witnesses -/

/-- The snapshot row the passwd witnesses resolve. -/
def aliceRow : PasswdRow := { name := [97, 108, 105, 99, 101], uid := 1000, gid := 1000 }

/-- A heap with block `1` holding alice's passwd record (the `pw_name` pointer at
`0`, the ids at 16 and 20, the name bytes and NUL at 32) and block `2` the eight
fragment cells of `ptr`. -/
def heapAliceRecord (ptr : Val) : Mem where
  blocks := fun x =>
    if x = 1 then
      some { size := 40
             data := fun j =>
               if j < 8 then MemVal.frag (.ptr 1 32) 8 j
               else if j < 16 then MemVal.byte 0
               else if j < 20 then MemVal.byte ((encodeU32 1000).getD (j - 16) 0)
               else if j < 24 then MemVal.byte ((encodeU32 1000).getD (j - 20) 0)
               else if j < 32 then MemVal.byte 0
               else if j < 37 then MemVal.byte ([97, 108, 105, 99, 101].getD (j - 32) 0)
               else MemVal.byte 0
             writable := fun _ => true }
    else if x = 2 then
      some { size := 8, data := fun j => MemVal.frag ptr 8 j, writable := fun _ => true }
    else none
  next := 3

theorem heapAliceRecord_record :
    passwdRecordAt (heapAliceRecord (.ptr 1 0)) 1 0 aliceRow := by
  unfold passwdRecordAt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hi8 : i < 8 := hi
    have hi40 : i < 40 := by omega
    simp [heapAliceRecord, Mem.cell?, hi8, hi40, pwNameOff, pwNameBytesOff]
  · intro i hi
    have hi5 : i < 5 := by simpa [aliceRow] using hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp [heapAliceRecord, aliceRow, Mem.cell?, pwNameBytesOff]
  · simp [heapAliceRecord, aliceRow, Mem.cell?, pwNameBytesOff]
  · intro i hi
    have hi4 : i < 4 := by simpa [encodeU32] using hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;>
      simp [heapAliceRecord, aliceRow, Mem.cell?, encodeU32, pwUidOff]
  · intro i hi
    have hi4 : i < 4 := by simpa [encodeU32] using hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;>
      simp [heapAliceRecord, aliceRow, Mem.cell?, encodeU32, pwGidOff]

theorem heapAliceRecord_ptr :
    memPtrAt (heapAliceRecord (.ptr 1 0)) 2 0 (.ptr 1 0) := by
  intro i hi
  have hi8 : i < 8 := hi
  simp [heapAliceRecord, Mem.cell?, hi8]

/-- The world the passwd witnesses start from: alice's row in the snapshot. -/
def passwdWitnessWorld : World :=
  { World.empty with mem := heapAliceRecord (.ptr 1 0), passwd := [aliceRow] }

/-- `getpwuid_r(1000)` returns status `0` and points the result at the caller
buffer holding alice's record. -/
theorem passwd_found_witness :
    passwdLookupPre passwdWitnessWorld
        [.int 1000, .ptr 1 0, .int 40, .ptr 2 0] = true ∧
      passwdUidLookupPost passwdWitnessWorld
        [.int 1000, .ptr 1 0, .int 40, .ptr 2 0] passwdWitnessWorld (.int 0) := by
  refine ⟨by decide, Or.inl ⟨1000, 1, 0, 40, 2, 0, aliceRow, rfl, rfl, by decide,
    rfl, heapAliceRecord_ptr, heapAliceRecord_record, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The world the absent-key witness starts from: a null pointer cell at the
result block. -/
def passwdAbsentWorld : World :=
  { passwdWitnessWorld with mem := heapAliceRecord (.ptr 0 0) }

/-- `getpwuid_r(42)` returns `ENOENT` and a null result for an absent key. -/
theorem passwd_absent_witness :
    passwdLookupPre passwdAbsentWorld
        [.int 42, .ptr 1 0, .int 40, .ptr 2 0] = true ∧
      passwdUidLookupPost passwdAbsentWorld
        [.int 42, .ptr 1 0, .int 40, .ptr 2 0]
        { passwdAbsentWorld with errno := some .enoent } (.int 2) := by
  refine ⟨by decide, ?_⟩
  refine Or.inr (Or.inl ⟨42, 1, 0, 40, 2, 0, rfl, by decide, rfl, ?_, ?_⟩)
  · intro i hi
    have hi8 : i < 8 := hi
    simp [passwdAbsentWorld, passwdWitnessWorld, heapAliceRecord, Mem.cell?, hi8]
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `lckpwdf` takes the lock and `ulckpwdf` releases it. -/
theorem passwd_lock_witness :
    lckpwdfPre World.empty [] = true ∧
      lckpwdfPost World.empty [] { World.empty with lock := true } (.int 0) ∧
      ulckpwdfPre { World.empty with lock := true } [] = true ∧
      ulckpwdfPost { World.empty with lock := true } []
        { World.empty with lock := false } (.int 0) := by
  exact ⟨by decide, Or.inl ⟨rfl, rfl, rfl⟩, by decide, Or.inl ⟨rfl, rfl, rfl⟩⟩

/-! ## allocation contracts -/

/-- `malloc`'s precondition: a non-negative size and an allocatable next
identity. -/
def mallocPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB && allocPre args w.mem

/-- `malloc`'s post: the heap after a fresh allocation of the requested size, or
null with `ENOMEM` and the heap unchanged. -/
def mallocPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ n : Nat, args = [.int (n : Int)] ∧ allocPost args w.mem v w'.mem ∧
      w'.fds = w.fds ∧ w'.files = w.files ∧ w'.errno = w.errno) ∨
    (∃ n : Nat, args = [.int (n : Int)] ∧ v = .ptr 0 0 ∧
      w'.mem = w.mem ∧ w'.errno = some .enomem)

/-- The `malloc` contract. -/
def mallocCore : Core where
  pre := mallocPre
  post := mallocPost
  effect := { Effect.empty with alloc := .fresh, errno := .onFailure .enomem }

def mallocContract : Contract := mallocCore.toContract "malloc" .alloc ⟨1, false⟩

/-- `calloc`'s precondition: two non-negative extents. -/
def callocPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.int n, .int s] => decide (0 ≤ n) && decide (0 ≤ s)
     | _ => false)

/-- `calloc`'s post: a fresh block of `n * size` zeroed bytes, or null with
`ENOMEM`. -/
def callocPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ n : Nat, ∃ s : Nat, ∃ blk : Block, ∃ a : Alloc,
      args = [.int (n : Int), .int (s : Int)] ∧
      blk = w.mem.next ∧ blk ≠ 0 ∧ w.mem.blocks blk = none ∧
      v = .ptr blk 0 ∧ w'.mem.next = blk + 1 ∧
      w'.mem.blocks blk = some a ∧ a.size = n * s ∧
      (∀ o : Offset, o < n * s → w'.mem.cell? blk o = some (.byte 0)) ∧
      (∀ x : Block, x ≠ blk → w'.mem.blocks x = w.mem.blocks x) ∧
      w'.fds = w.fds ∧ w'.files = w.files ∧ w'.errno = w.errno) ∨
    (∃ n : Nat, ∃ s : Nat,
      args = [.int (n : Int), .int (s : Int)] ∧ v = .ptr 0 0 ∧
      w'.mem = w.mem ∧ w'.errno = some .enomem)

/-- The `calloc` contract. -/
def callocCore : Core where
  pre := callocPre
  post := callocPost
  effect := { Effect.empty with alloc := .zeroed, errno := .onFailure .enomem }

def callocContract : Contract := callocCore.toContract "calloc" .alloc ⟨2, false⟩

/-- `reallocarray`'s precondition: a live base pointer and two non-negative
extents. -/
def reallocPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr b 0, .int n, .int s] =>
         decide (b ≠ 0) && (w.mem.blocks b).isSome && decide (0 ≤ n) && decide (0 ≤ s)
     | _ => false)

/-- `reallocarray`'s post: a fresh block of `n * size` bytes with the old
block's prefix copied and the old block released, or null with `ENOMEM` and the
heap unchanged. -/
def reallocPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ b : Block, ∃ n : Nat, ∃ s : Nat, ∃ old : Alloc, ∃ nb : Block, ∃ blk : Alloc,
      args = [.ptr b 0, .int (n : Int), .int (s : Int)] ∧
      w.mem.blocks b = some old ∧
      nb = w.mem.next ∧ nb ≠ 0 ∧ w.mem.blocks nb = none ∧
      v = .ptr nb 0 ∧ w'.mem.next = nb + 1 ∧
      w'.mem.blocks nb = some blk ∧ blk.size = n * s ∧
      (∀ o : Offset, o < old.size → o < n * s →
        w'.mem.cell? nb o = w.mem.cell? b o) ∧
      w'.mem.blocks b = none ∧
      (∀ x : Block, x ≠ b → x ≠ nb → w'.mem.blocks x = w.mem.blocks x) ∧
      w'.fds = w.fds ∧ w'.files = w.files ∧ w'.errno = w.errno) ∨
    (∃ b : Block, ∃ n : Nat, ∃ s : Nat,
      args = [.ptr b 0, .int (n : Int), .int (s : Int)] ∧ v = .ptr 0 0 ∧
      w'.mem = w.mem ∧ w'.errno = some .enomem)

/-- The `reallocarray` contract. -/
def reallocCore : Core where
  pre := reallocPre
  post := reallocPost
  effect := { Effect.empty with alloc := .prefix, errno := .onFailure .enomem }

def reallocContract : Contract :=
  reallocCore.toContract "reallocarray" .alloc ⟨3, false⟩

/-- `free`'s precondition: a live block at its base. -/
def freePreW (w : World) (args : List Val) : Bool :=
  w.wellFormedB && freePre args w.mem

/-- `free`'s post: the released block, every other block and the next identity
unchanged, and no other world field touched. The precondition already requires a
live block, so the contract is the release only. -/
def freePostW (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  freePost args w.mem v w'.mem ∧ w'.fds = w.fds ∧ w'.files = w.files ∧
    w'.errno = w.errno

/-- The `free` contract. -/
def freeCore : Core where
  pre := freePreW
  post := freePostW
  effect := { Effect.empty with alloc := .release }

def freeContract : Contract := freeCore.toContract "free" .alloc ⟨1, false⟩

/-- `strdup`'s precondition: a C string. -/
def strdupPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr b _] => decide (b ≠ 0)
     | _ => false)

/-- `strdup`'s post: a fresh `len + 1` block holding the string and its NUL, or
null with `ENOMEM`. -/
def strdupPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ b : Block, ∃ o : Offset, ∃ src : List UInt8, ∃ nb : Block, ∃ blk : Alloc,
      args = [.ptr b o] ∧ CStringAt w.mem b o src ∧
      nb = w.mem.next ∧ nb ≠ 0 ∧ w.mem.blocks nb = none ∧
      v = .ptr nb 0 ∧ w'.mem.next = nb + 1 ∧
      w'.mem.blocks nb = some blk ∧ blk.size = src.length + 1 ∧
      memBytesEq w'.mem nb 0 src ∧
      w'.mem.cell? nb src.length = some (.byte 0) ∧
      w'.fds = w.fds ∧ w'.files = w.files ∧ w'.errno = w.errno) ∨
    (∃ b : Block, ∃ o : Offset, ∃ src : List UInt8,
      args = [.ptr b o] ∧ CStringAt w.mem b o src ∧ v = .ptr 0 0 ∧
      w'.mem = w.mem ∧ w'.errno = some .enomem)

/-- The `strdup` contract. -/
def strdupCore : Core where
  pre := strdupPre
  post := strdupPost
  effect := { Effect.empty with alloc := .fresh, errno := .onFailure .enomem }

def strdupContract : Contract := strdupCore.toContract "strdup" .alloc ⟨1, false⟩

/-! ## allocation laws -/

/-- `malloc`'s freshness and extent: the fresh block is the heap's next
identity, it is non-null and was not live, the next identity advances, and every
other block is unchanged; the failure is null with `ENOMEM` and an unchanged
heap. -/
theorem malloc_laws {w : World} {args : List Val} {w' : World} {v : Val}
    (h : mallocCore.post w args w' v) :
    (∃ n : Nat, ∃ b : Block, args = [.int (n : Int)] ∧ b = w.mem.next ∧
        b ≠ 0 ∧ w.mem.blocks b = none ∧ v = .ptr b 0 ∧
        w'.mem.next = b + 1 ∧
        (∀ x : Block, x ≠ b → w'.mem.blocks x = w.mem.blocks x)) ∨
      (∃ n : Nat, args = [.int (n : Int)] ∧ v = .ptr 0 0 ∧
        w'.mem = w.mem ∧ w'.errno = some .enomem) := by
  rcases h with ⟨n, hargs, hpost, -, -, -⟩ | ⟨n, hargs, hv, hmem, herr⟩
  · obtain ⟨b, hb, hb0, hblk, hv, hnext, hframe⟩ := allocPost_fresh hpost
    exact Or.inl ⟨n, b, hargs, hb, hb0, hblk, hv, hnext, hframe⟩
  · exact Or.inr ⟨n, hargs, hv, hmem, herr⟩

/-- `calloc`'s zeroed fresh block: the block is the heap's next identity, its
size is `n * size`, every byte below that size is a zero byte, and no other
block changes. -/
theorem calloc_laws {w : World} {args : List Val} {w' : World} {v : Val}
    (h : callocCore.post w args w' v) :
    (∃ n : Nat, ∃ s : Nat, ∃ blk : Block,
        args = [.int (n : Int), .int (s : Int)] ∧ blk = w.mem.next ∧
        blk ≠ 0 ∧ w.mem.blocks blk = none ∧ v = .ptr blk 0 ∧
        w'.mem.next = blk + 1 ∧
        (∀ o : Offset, o < n * s → w'.mem.cell? blk o = some (.byte 0))) ∨
      (∃ n : Nat, ∃ s : Nat,
        args = [.int (n : Int), .int (s : Int)] ∧ v = .ptr 0 0 ∧
        w'.mem = w.mem ∧ w'.errno = some .enomem) := by
  rcases h with ⟨n, s, blk, a, hargs, hblk, hb0, hlive, hv, hnext, hblocks, hsize,
    hzero, hframe, -, -, -⟩ |
    ⟨n, s, hargs, hv, hmem, herr⟩
  · exact Or.inl ⟨n, s, blk, hargs, hblk, hb0, hlive, hv, hnext, hzero⟩
  · exact Or.inr ⟨n, s, hargs, hv, hmem, herr⟩

/-- `reallocarray`'s prefix and release: a fresh block of the new size holds the
old block's prefix, the old block is released, the next identity advances, and
no other block changes. -/
theorem realloc_laws {w : World} {args : List Val} {w' : World} {v : Val}
    (h : reallocCore.post w args w' v) :
    (∃ b : Block, ∃ n : Nat, ∃ s : Nat, ∃ old : Alloc, ∃ nb : Block,
        args = [.ptr b 0, .int (n : Int), .int (s : Int)] ∧
        w.mem.blocks b = some old ∧ nb = w.mem.next ∧ v = .ptr nb 0 ∧
        w'.mem.next = nb + 1 ∧ w'.mem.blocks b = none ∧
        (∀ o : Offset, o < old.size → o < n * s →
          w'.mem.cell? nb o = w.mem.cell? b o)) ∨
      (∃ b : Block, ∃ n : Nat, ∃ s : Nat,
        args = [.ptr b 0, .int (n : Int), .int (s : Int)] ∧ v = .ptr 0 0 ∧
        w'.mem = w.mem ∧ w'.errno = some .enomem) := by
  rcases h with ⟨b, n, s, old, nb, blk, hargs, hlive, hnb, -, -, hv, hnext, -, -,
    hcopy, hfree, hframe, -, -, -⟩ |
    ⟨b, n, s, hargs, hv, hmem, herr⟩
  · exact Or.inl ⟨b, n, s, old, nb, hargs, hlive, hnb, hv, hnext, hfree, hcopy⟩
  · exact Or.inr ⟨b, n, s, hargs, hv, hmem, herr⟩

/-- `free`'s release: the named block was live and is dead, every other block
and the next identity are unchanged. -/
theorem free_laws {w : World} {args : List Val} {w' : World} {v : Val}
    (h : freeCore.post w args w' v) :
    ∃ a : Val, ∃ b : Block,
        args = [a] ∧ freeTarget a = some b ∧
        (∃ blk : Alloc, w.mem.blocks b = some blk) ∧ v = .undef ∧
        w'.mem.blocks b = none ∧
        (∀ x : Block, x ≠ b → w'.mem.blocks x = w.mem.blocks x) ∧
        w'.mem.next = w.mem.next := by
  rcases h with ⟨hpost, -, -, -⟩
  cases args with
  | nil => exact absurd hpost (by simp [freePost])
  | cons a rest =>
      cases rest with
      | nil =>
          obtain ⟨b, ht, hblk, hv, hfree, hframe, hnext⟩ := freePost_release hpost
          exact ⟨a, b, rfl, ht, hblk, hv, hfree, hframe, hnext⟩
      | cons a' rest' => exact absurd hpost (by simp [freePost])

/-- `strdup`'s copy: a fresh `len + 1` block holds the source string's bytes and
a NUL, the next identity advances, and no other world field changes. -/
theorem strdup_laws {w : World} {args : List Val} {w' : World} {v : Val}
    (h : strdupCore.post w args w' v) :
    (∃ b : Block, ∃ o : Offset, ∃ src : List UInt8, ∃ nb : Block,
        args = [.ptr b o] ∧ CStringAt w.mem b o src ∧ nb = w.mem.next ∧
        nb ≠ 0 ∧ w.mem.blocks nb = none ∧ v = .ptr nb 0 ∧
        w'.mem.next = nb + 1 ∧ memBytesEq w'.mem nb 0 src ∧
        w'.mem.cell? nb src.length = some (.byte 0)) ∨
      (∃ b : Block, ∃ o : Offset, ∃ src : List UInt8,
        args = [.ptr b o] ∧ CStringAt w.mem b o src ∧ v = .ptr 0 0 ∧
        w'.mem = w.mem ∧ w'.errno = some .enomem) := by
  rcases h with ⟨b, o, src, nb, blk, hargs, hcs, hnb, hb0, hlive, hv, hnext, -,
    -, hbytes, hcell, -, -, -⟩ |
    ⟨b, o, src, hargs, hcs, hv, hmem, herr⟩
  · exact Or.inl ⟨b, o, src, nb, hargs, hcs, hnb, hb0, hlive, hv, hnext, hbytes,
      hcell⟩
  · exact Or.inr ⟨b, o, src, hargs, hcs, hv, hmem, herr⟩

/-! ## allocation witnesses -/

/-- `malloc(4)` on the empty heap returns the base of fresh block `1`. -/
theorem malloc_witness :
    mallocCore.pre (World.heapOnly Mem.empty) [.int 4] = true ∧
      mallocCore.post (World.heapOnly Mem.empty) [.int 4]
        { World.heapOnly Mem.empty with mem := (Mem.alloc Mem.empty 4).1 }
        (.ptr 1 0) := by
  refine ⟨by decide, Or.inl ⟨4, rfl, ?_, rfl, rfl, rfl⟩⟩
  obtain ⟨v, m', hexec, hpost⟩ := allocKernel_satisfies [.int 4] Mem.empty (by decide)
  have hexec' : allocKernel.exec [.int 4] Mem.empty =
      .ok (.ptr 1 0) (Mem.alloc Mem.empty 4).1 := by
    simp [allocKernel, allocSizeOf, Mem.empty]
  rw [hexec'] at hexec
  injection hexec with hv hm
  subst hv
  subst hm
  exact hpost

/-- `calloc(2, 2)` returns the base of fresh block `1` with four zero bytes. -/
theorem calloc_witness :
    callocCore.pre (World.heapOnly Mem.empty) [.int 2, .int 2] = true ∧
      callocCore.post (World.heapOnly Mem.empty) [.int 2, .int 2]
        { World.heapOnly Mem.empty with
          mem := { blocks := fun x =>
                     if x = 1 then
                       some { size := 4, data := fun _ => .byte 0,
                              writable := fun _ => true }
                     else none
                   next := 2 } }
        (.ptr 1 0) := by
  refine ⟨by decide, Or.inl ⟨2, 2, 1, _, rfl, rfl, by decide, rfl, rfl, rfl, rfl,
    rfl, ?_, ?_, rfl, rfl, rfl⟩⟩
  · intro o ho
    have ho4 : o < 4 := ho
    simp [Mem.cell?, ho4]
  · intro x hx1
    simp [hx1, World.heapOnly, World.empty, Mem.empty]

/-- `reallocarray(p, 3, 1)` from a two-byte block returns a fresh three-byte
block with the first two bytes preserved and the old block released. -/
theorem realloc_witness :
    reallocCore.pre
        { (World.heapOnly (Mem.alloc Mem.empty 2).1) with
          mem := (Mem.alloc Mem.empty 2).1 } [.ptr 1 0, .int 3, .int 1] = true ∧
      reallocCore.post
        { (World.heapOnly (Mem.alloc Mem.empty 2).1) with
          mem := (Mem.alloc Mem.empty 2).1 } [.ptr 1 0, .int 3, .int 1]
        { (World.heapOnly (Mem.alloc Mem.empty 2).1) with
          mem := { blocks := fun x =>
                     if x = 2 then
                       some { size := 3, data := fun j =>
                                if j < 2 then .undef else .byte 0,
                              writable := fun _ => true }
                     else none
                   next := 3 } }
        (.ptr 2 0) := by
  refine ⟨by decide, Or.inl ⟨1, 3, 1, Alloc.fresh 2, 2, _, rfl, rfl, rfl, by decide,
    rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_, rfl, rfl, rfl⟩⟩
  · intro o ho hns
    have ho2 : o < 2 := ho
    have h3 : o < 3 := by omega
    simp [Mem.cell?, Mem.alloc, Mem.empty, Alloc.fresh, ho2, h3]
  · intro x hx1 hx2
    simp [hx1, hx2, Mem.alloc, Mem.empty]

/-- `free` of the `malloc(4)` block releases block `1` and keeps the next
identity. -/
theorem free_witness :
    freeCore.pre { (World.heapOnly (Mem.alloc Mem.empty 4).1) with mem := (Mem.alloc Mem.empty 4).1 } [.ptr 1 0] = true ∧
      freeCore.post { (World.heapOnly (Mem.alloc Mem.empty 4).1) with mem := (Mem.alloc Mem.empty 4).1 } [.ptr 1 0]
        { (World.heapOnly (Mem.alloc Mem.empty 4).1) with
          mem := Mem.free (Mem.alloc Mem.empty 4).1 1 } .undef := by
  refine ⟨by decide, ?_, rfl, rfl, rfl⟩
  obtain ⟨v, m', hexec, hpost⟩ := freeKernel_satisfies [.ptr 1 0]
    (Mem.alloc Mem.empty 4).1 (by decide)
  have hexec' : freeKernel.exec [.ptr 1 0] (Mem.alloc Mem.empty 4).1 =
      .ok .undef (Mem.free (Mem.alloc Mem.empty 4).1 1) := by
    simp [freeKernel, freeTarget, Mem.alloc, Mem.empty]
  rw [hexec'] at hexec
  injection hexec with hv hm
  subst hv
  subst hm
  exact hpost

/-- `strdup("alice")` returns a fresh six-byte block holding `alice` and a
NUL. -/
theorem strdup_witness :
    strdupCore.pre
        { World.heapOnly (heapWithString [97, 108, 105, 99, 101]) with
          mem := heapWithString [97, 108, 105, 99, 101] } [.ptr 1 0] = true ∧
      strdupCore.post
        { World.heapOnly (heapWithString [97, 108, 105, 99, 101]) with
          mem := heapWithString [97, 108, 105, 99, 101] } [.ptr 1 0]
        { World.heapOnly (heapWithString [97, 108, 105, 99, 101]) with
          mem := { blocks := fun x =>
                     if x = 2 then
                       some { size := 6, data := fun j =>
                                if j < 5 then MemVal.byte ([97, 108, 105, 99, 101].getD j 0)
                                else .byte 0,
                              writable := fun _ => true }
                     else none
                   next := 3 } }
        (.ptr 2 0) := by
  refine ⟨by decide, Or.inl ⟨1, 0, [97, 108, 105, 99, 101], 2, _, rfl,
    heapWithString_cstring [97, 108, 105, 99, 101], rfl, by decide, rfl, rfl, rfl,
    rfl, rfl, ?_, ?_, rfl, rfl, rfl⟩⟩
  · intro i hi
    have hi5 : i < 5 := by simpa using hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp [Mem.cell?, heapWithString]
  · simp [Mem.cell?]

/-! ## Axiom report -/

#print axioms open_laws
#print axioms malloc_laws
#print axioms calloc_laws
#print axioms realloc_laws
#print axioms free_laws
#print axioms strdup_laws
#print axioms close_laws
#print axioms read_laws
#print axioms write_laws
#print axioms fstat_laws
#print axioms stdio_laws
#print axioms path_laws
#print axioms passwd_lookup_laws
#print axioms passwd_lock_laws
#print axioms open_witness
#print axioms read_witness
#print axioms fstat_witness

end Sealean.Extern
