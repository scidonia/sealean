/-
The string, format and stream contracts: one named pre/post/effect contract per
symbol, over the process world of `Sealean.Semantics.ExternWorld`.

A contract states the observable the refinement reads: a length, a comparison
sign, a copied buffer with its NUL, a found pointer or span, a parsed value and
its end pointer with `ERANGE`, a rendered buffer with its required length and
truncation rule, and a stream append. It is not a proof of a library
implementation; the family laws are projections of the posts and the witnesses
are concrete.

The bytes a format string produces are the runtime's rendering; the contract
pins the length, the buffer contents and the truncation rule, and the later
refinement items bind the per-call-site format descriptor.
-/

import Sealean.Semantics.ExternWorld

namespace Sealean.Extern

open Sealean.Contracts

/-! ## Byte-string helpers -/

/-- The sign of comparing two bytes. -/
def byteSign (x y : UInt8) : Int := if x < y then -1 else if y < x then 1 else 0

/-- The sign of a lexicographic comparison. -/
def cmpSign : List UInt8 → List UInt8 → Int
  | [], [] => 0
  | [], _ :: _ => -1
  | _ :: _, [] => 1
  | x :: xs, y :: ys =>
      if x = y then cmpSign xs ys else byteSign x y

/-- Lower-case an ASCII byte. -/
def lowerByte (c : UInt8) : UInt8 :=
  if 65 ≤ c ∧ c ≤ 90 then UInt8.ofNat (c.toNat + 32) else c

/-- Lower-case a byte string. -/
def lowerList (s : List UInt8) : List UInt8 := s.map lowerByte

/-- The index of the first occurrence of `c` in `s`. -/
def firstIndexOf? (s : List UInt8) (c : UInt8) : Option Nat :=
  let rec go : List UInt8 → Nat → Option Nat
    | [], _ => none
    | x :: xs, i => if x = c then some i else go xs (i + 1)
  go s 0

/-- The length of the longest prefix of `s` whose bytes are all in `accept`. -/
def spanLen (s accept : List UInt8) : Nat :=
  (s.takeWhile (fun c => !accept.contains c)).length

/-- The length of the prefix of `s` before the first delimiter in `delim`. -/
def sepIndex (s delim : List UInt8) : Nat :=
  (s.takeWhile (fun c => !delim.contains c)).length

/-- The decimal digit a byte denotes. -/
def digitOf (c : UInt8) : Option Nat :=
  if 48 ≤ c ∧ c ≤ 57 then some (c.toNat - 48) else none

/-- Parse leading decimal digits: the value and the number of digits consumed.
A non-digit ends the parse. -/
def parseU : List UInt8 → Nat → Option (Nat × Nat)
  | [], _ => some (0, 0)
  | _ :: _, 0 => some (0, 0)
  | c :: cs, fuel + 1 =>
      match digitOf c with
      | none => some (0, 0)
      | some d =>
          match parseU cs fuel with
          | some (v, k) => some (d * 10 ^ k + v, k + 1)
          | none => none

/-- Parse at least one decimal digit: the value and the number of digits
consumed. A non-digit or the end ends the parse; `none` before any digit. -/
def parseDigits : List UInt8 → Nat → Option (Nat × Nat)
  | [], _ => none
  | _ :: _, 0 => none
  | c :: cs, fuel + 1 =>
      match digitOf c with
      | none => none
      | some d =>
          match parseDigits cs fuel with
          | some (v, k) => some (d * 10 ^ k + v, k + 1)
          | none => some (d, 1)

/-- The signed decimal parse `%d` performs: an optional `-`, then at least one
decimal digit. `none` when the string does not begin with a digit. -/
def parseS32 : List UInt8 → Option (Int × Nat)
  | [] => none
  | 45 :: cs =>
      match parseDigits cs cs.length with
      | some (v, k) => some (-(v : Int), k + 1)
      | none => none
  | s =>
      match parseDigits s s.length with
      | some (v, k) => some ((v : Int), k)
      | none => none

/-- The unsigned 64-bit maximum, the range of `strtoumax`. -/
def umaxValue : Nat := 2 ^ 64 - 1

/-- The signed 64-bit maximum, the range of `strtoimax`. -/
def imaxValue : Nat := 2 ^ 63 - 1

/-- The signed 32-bit minimum, the range `%d` writes into an `int`. -/
def i32Min : Int := -2147483648

/-- The signed 32-bit maximum, the range `%d` writes into an `int`. -/
def i32Max : Int := 2147483647

/-- The four little-endian bytes of a signed 32-bit value. -/
def encodeI32 (n : Int) : List UInt8 :=
  encodeU32 (if n < 0 then (n + 4294967296).toNat else n.toNat)

/-- The block identity of the static message `strerror` returns. -/
def messageBlock : Block := 2 ^ 20 + 3

/-! ## string contracts -/

/-- `strlen`'s precondition: a string pointer. -/
def strlenPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB && (match args with | [.ptr b _] => decide (b ≠ 0) | _ => false)

/-- `strlen`'s post: the first-NUL index, world unchanged. -/
def strlenPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  ∃ b : Block, ∃ o : Offset, ∃ s : List UInt8,
    args = [.ptr b o] ∧ CStringAt w.mem b o s ∧ v = .int (s.length : Int) ∧
      w' = w

/-- The `strlen` contract. -/
def strlenCore : Core where
  pre := strlenPre
  post := strlenPost
  effect := { Effect.empty with reads := Footprint.empty }

def strlenContract : Contract := strlenCore.toContract "strlen" .stringFormat ⟨1, false⟩

/-- `strcmp`'s precondition: two string pointers. -/
def strcmpPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr b _, .ptr c _] => decide (b ≠ 0) && decide (c ≠ 0)
     | _ => false)

/-- `strcmp`'s post: the sign of the lexicographic comparison. -/
def strcmpPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  ∃ b1 : Block, ∃ o1 : Offset, ∃ b2 : Block, ∃ o2 : Offset,
  ∃ s1 : List UInt8, ∃ s2 : List UInt8,
    args = [.ptr b1 o1, .ptr b2 o2] ∧ CStringAt w.mem b1 o1 s1 ∧
    CStringAt w.mem b2 o2 s2 ∧ v = .int (cmpSign s1 s2) ∧ w' = w

/-- The `strcmp` contract. -/
def strcmpCore : Core where
  pre := strcmpPre
  post := strcmpPost
  effect := Effect.empty

def strcmpContract : Contract := strcmpCore.toContract "strcmp" .stringFormat ⟨2, false⟩

/-- `strncmp`'s post: the sign of the comparison of the first `n` bytes. -/
def strncmpPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  ∃ b1 : Block, ∃ o1 : Offset, ∃ b2 : Block, ∃ o2 : Offset, ∃ n : Nat,
  ∃ s1 : List UInt8, ∃ s2 : List UInt8,
    args = [.ptr b1 o1, .ptr b2 o2, .int (n : Int)] ∧ CStringAt w.mem b1 o1 s1 ∧
    CStringAt w.mem b2 o2 s2 ∧ v = .int (cmpSign (s1.take n) (s2.take n)) ∧
    w' = w

/-- The `strncmp` contract. -/
def strncmpCore : Core where
  pre := strcmpPre
  post := strncmpPost
  effect := Effect.empty

def strncmpContract : Contract := strncmpCore.toContract "strncmp" .stringFormat ⟨3, false⟩

/-- `strcasecmp`'s post: the case-folded comparison sign. -/
def strcasecmpPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  ∃ b1 : Block, ∃ o1 : Offset, ∃ b2 : Block, ∃ o2 : Offset,
  ∃ s1 : List UInt8, ∃ s2 : List UInt8,
    args = [.ptr b1 o1, .ptr b2 o2] ∧ CStringAt w.mem b1 o1 s1 ∧
    CStringAt w.mem b2 o2 s2 ∧ v = .int (cmpSign (lowerList s1) (lowerList s2)) ∧
    w' = w

/-- The `strcasecmp` contract. -/
def strcasecmpCore : Core where
  pre := strcmpPre
  post := strcasecmpPost
  effect := Effect.empty

def strcasecmpContract : Contract :=
  strcasecmpCore.toContract "strcasecmp" .stringFormat ⟨2, false⟩

/-- `strncasecmp`'s post: the case-folded comparison sign of the first `n`. -/
def strncasecmpPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  ∃ b1 : Block, ∃ o1 : Offset, ∃ b2 : Block, ∃ o2 : Offset, ∃ n : Nat,
  ∃ s1 : List UInt8, ∃ s2 : List UInt8,
    args = [.ptr b1 o1, .ptr b2 o2, .int (n : Int)] ∧ CStringAt w.mem b1 o1 s1 ∧
    CStringAt w.mem b2 o2 s2 ∧
    v = .int (cmpSign ((lowerList s1).take n) ((lowerList s2).take n)) ∧ w' = w

/-- The `strncasecmp` contract. -/
def strncasecmpCore : Core where
  pre := strcmpPre
  post := strncasecmpPost
  effect := Effect.empty

def strncasecmpContract : Contract :=
  strncasecmpCore.toContract "strncasecmp" .stringFormat ⟨3, false⟩

/-- `strcpy`'s precondition: a writable destination and a source string. -/
def strcpyPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr db do_, .ptr sb _] => decide (db ≠ 0) && decide (sb ≠ 0)
     | _ => false)

/-- `strcpy`'s post: the source bytes and a NUL in the destination, the
destination pointer returned, and the destination footprint the only write. -/
def strcpyPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ db : Block, ∃ do_ : Offset, ∃ sb : Block, ∃ so : Offset, ∃ s : List UInt8,
      args = [.ptr db do_, .ptr sb so] ∧ CStringAt w.mem sb so s ∧
      v = .ptr db do_ ∧
      w'.mem = memWriteBytes w.mem db do_ (s ++ [0]) ∧
      memBytesEq w'.mem db do_ s ∧
      w'.mem.cell? db (do_ + s.length) = some (.byte 0) ∧
      w'.fds = w.fds ∧ w'.files = w.files ∧ w'.errno = w.errno) ∨
    (∃ db : Block, ∃ do_ : Offset, ∃ sb : Block, ∃ so : Offset,
      args = [.ptr db do_, .ptr sb so] ∧ v = .ptr 0 0 ∧ failedFrom w .efault w')

/-- The `strcpy` contract. -/
def strcpyCore : Core where
  pre := strcpyPre
  post := strcpyPost
  effect := { Effect.empty with writes := Footprint.empty, bufferWrites := [0]}

def strcpyContract : Contract := strcpyCore.toContract "strcpy" .stringFormat ⟨2, false⟩

/-- `stpcpy`'s post: the source bytes and NUL in the destination, with the NUL's
address returned. -/
def stpcpyPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  ∃ db : Block, ∃ do_ : Offset, ∃ sb : Block, ∃ so : Offset, ∃ s : List UInt8,
    args = [.ptr db do_, .ptr sb so] ∧ CStringAt w.mem sb so s ∧
    v = .ptr db (do_ + s.length) ∧
    w'.mem = memWriteBytes w.mem db do_ (s ++ [0]) ∧
    memBytesEq w'.mem db do_ s ∧
    w'.mem.cell? db (do_ + s.length) = some (.byte 0) ∧
    w'.fds = w.fds ∧ w'.files = w.files ∧ w'.errno = w.errno

/-- The `stpcpy` contract. -/
def stpcpyCore : Core where
  pre := strcpyPre
  post := stpcpyPost
  effect := { Effect.empty with writes := Footprint.empty, bufferWrites := [0]}

def stpcpyContract : Contract := stpcpyCore.toContract "stpcpy" .stringFormat ⟨2, false⟩

/-- `strchr`'s precondition: a string pointer and a character. -/
def strchrPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB && (match args with | [.ptr b _, .int _] => decide (b ≠ 0) | _ => false)

/-- `strchr`'s post: the pointer to the first occurrence, or null. -/
def strchrPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  ∃ b : Block, ∃ o : Offset, ∃ c : Int, ∃ s : List UInt8,
    args = [.ptr b o, .int c] ∧ CStringAt w.mem b o s ∧
    ((∃ i : Nat, firstIndexOf? s (UInt8.ofNat c.toNat) = some i ∧
        v = .ptr b (o + i)) ∨
      (firstIndexOf? s (UInt8.ofNat c.toNat) = none ∧ v = .ptr 0 0)) ∧
    w' = w

/-- The `strchr` contract. -/
def strchrCore : Core where
  pre := strchrPre
  post := strchrPost
  effect := Effect.empty

def strchrContract : Contract := strchrCore.toContract "strchr" .stringFormat ⟨2, false⟩

/-- `strspn`'s precondition: the string and the accepted byte set. -/
def strspnPre (w : World) (args : List Val) : Bool := strcmpPre w args

/-- `strspn`'s post: the length of the accepted prefix. -/
def strspnPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  ∃ b : Block, ∃ o : Offset, ∃ ab : Block, ∃ ao : Offset,
  ∃ s : List UInt8, ∃ acc : List UInt8,
    args = [.ptr b o, .ptr ab ao] ∧ CStringAt w.mem b o s ∧
    CStringAt w.mem ab ao acc ∧ v = .int (spanLen s acc) ∧ w' = w

/-- The `strspn` contract. -/
def strspnCore : Core where
  pre := strspnPre
  post := strspnPost
  effect := Effect.empty

def strspnContract : Contract := strspnCore.toContract "strspn" .stringFormat ⟨2, false⟩

/-- `strsep`'s precondition: a pointer-to-pointer and a delimiter string. -/
def strsepPre (w : World) (args : List Val) : Bool := strcmpPre w args

/-- `strsep`'s post: the token before the first delimiter, the advanced
`*stringp`, and the world frame. -/
def strsepPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  ∃ pb : Block, ∃ po : Offset, ∃ db : Block, ∃ do_ : Offset,
  ∃ sb : Block, ∃ so : Offset, ∃ s : List UInt8, ∃ delim : List UInt8,
  ∃ k : Nat,
    args = [.ptr pb po, .ptr db do_] ∧ memPtrAt w.mem pb po (.ptr sb so) ∧
    CStringAt w.mem sb so s ∧ CStringAt w.mem db do_ delim ∧
    k = sepIndex s delim ∧ v = .ptr sb so ∧
    (k < s.length →
      memPtrAt w'.mem pb po (.ptr sb (so + k + 1))) ∧
    w'.fds = w.fds ∧ w'.files = w.files ∧ w'.errno = w.errno ∧
    w'.mem.next = w.mem.next

/-- The `strsep` contract. `bufferWrites` names the `char **` whose cell the call
advances (argument 0). -/
def strsepCore : Core where
  pre := strsepPre
  post := strsepPost
  effect := { Effect.empty with writes := Footprint.empty, bufferWrites := [0]}

def strsepContract : Contract := strsepCore.toContract "strsep" .stringFormat ⟨2, false⟩

/-- `memcpy`'s precondition: a writable destination, a source and a length. -/
def memcpyPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr db do_, .ptr sb _, .int n] =>
         decide (db ≠ 0) && decide (0 ≤ n) && w.mem.inBounds db do_ n.toNat &&
           w.mem.writable db do_ n.toNat
     | _ => false)

/-- `memcpy`'s post: the source bytes in the destination and the destination
pointer returned. -/
def memcpyPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  ∃ db : Block, ∃ do_ : Offset, ∃ sb : Block, ∃ so : Offset, ∃ n : Nat,
  ∃ bytes : List UInt8,
    args = [.ptr db do_, .ptr sb so, .int (n : Int)] ∧
    memBytesEq w.mem sb so bytes ∧ bytes.length = n ∧
    v = .ptr db do_ ∧ w'.mem = memWriteBytes w.mem db do_ bytes ∧
    memBytesEq w'.mem db do_ bytes ∧
    w'.fds = w.fds ∧ w'.files = w.files ∧ w'.errno = w.errno

/-- The `memcpy` contract. -/
def memcpyCore : Core where
  pre := memcpyPre
  post := memcpyPost
  effect := { Effect.empty with writes := Footprint.empty, bufferWrites := [0]}

def memcpyContract : Contract := memcpyCore.toContract "memcpy" .stringFormat ⟨3, false⟩

/-- `bzero`'s precondition: a writable range. -/
def bzeroPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr b o, .int n] =>
         decide (b ≠ 0) && decide (0 ≤ n) && w.mem.inBounds b o n.toNat &&
           w.mem.writable b o n.toNat
     | _ => false)

/-- `bzero`'s post: the range zero-filled, no value, world frame. -/
def bzeroPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  ∃ b : Block, ∃ o : Offset, ∃ n : Nat,
    args = [.ptr b o, .int (n : Int)] ∧ v = .undef ∧
    w'.mem = memWriteBytes w.mem b o (List.replicate n (0 : UInt8)) ∧
    w'.fds = w.fds ∧ w'.files = w.files ∧ w'.errno = w.errno

/-- The `bzero` contract. -/
def bzeroCore : Core where
  pre := bzeroPre
  post := bzeroPost
  effect := { Effect.empty with writes := Footprint.empty, bufferWrites := [0]}

def bzeroContract : Contract := bzeroCore.toContract "bzero" .stringFormat ⟨2, false⟩

/-- The `explicit_bzero` contract; the compiler is not allowed to elide it, which
is outside this layer's claim. -/
def explicitBzeroCore : Core where
  pre := bzeroPre
  post := bzeroPost
  effect := { Effect.empty with writes := Footprint.empty, bufferWrites := [0]}

def explicitBzeroContract : Contract :=
  explicitBzeroCore.toContract "explicit_bzero" .stringFormat ⟨2, false⟩

/-- `strtoimax`/`strtoumax`'s precondition: a string pointer, a writable end
cell, and the base `10` the pinned call sites pass. -/
def strtoPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr b _, .ptr eb eo, .int 10] =>
         decide (b ≠ 0) && decide (eb ≠ 0) && w.mem.inBounds eb eo 8 &&
           w.mem.writable eb eo 8
     | _ => false)

/-- `strtoumax`'s post: the base-10 decimal parse's value and the first unparsed
byte at `*endp`, `ERANGE` and the saturated value when out of range, or `0` with
the input position for no digits. The pinned call sites pass base `10`; another
base is a per-call-site obligation this contract does not model. -/
def strtoumaxPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ b : Block, ∃ o : Offset, ∃ eb : Block, ∃ eo : Offset,
    ∃ s : List UInt8, ∃ val : Nat, ∃ cnt : Nat,
      args = [.ptr b o, .ptr eb eo, .int 10] ∧ CStringAt w.mem b o s ∧
      parseU s s.length = some (val, cnt) ∧ val ≤ umaxValue ∧
      v = .int (val : Int) ∧ memPtrAt w'.mem eb eo (.ptr b (o + cnt)) ∧
      w'.fds = w.fds ∧ w'.files = w.files ∧ w'.errno = w.errno) ∨
    (∃ b : Block, ∃ o : Offset, ∃ eb : Block, ∃ eo : Offset,
      ∃ s : List UInt8, ∃ val : Nat, ∃ cnt : Nat,
      args = [.ptr b o, .ptr eb eo, .int 10] ∧ CStringAt w.mem b o s ∧
      parseU s s.length = some (val, cnt) ∧ umaxValue < val ∧
      v = .int (umaxValue : Int) ∧ memPtrAt w'.mem eb eo (.ptr b (o + cnt)) ∧
      w'.fds = w.fds ∧ w'.files = w.files ∧ w'.errno = some .erange)

/-- The `strtoumax` contract. -/
def strtoumaxCore : Core where
  pre := strtoPre
  post := strtoumaxPost
  effect := { Effect.empty with errno := .onFailure .erange }

def strtoumaxContract : Contract :=
  strtoumaxCore.toContract "strtoumax" .stringFormat ⟨3, false⟩

/-- `strtoimax`'s post: the base-10 decimal parse's value saturated into the
signed maximum, with `ERANGE` past it. A negative sign or another base is a
per-call-site obligation this contract does not model. -/
def strtoimaxPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ b : Block, ∃ o : Offset, ∃ eb : Block, ∃ eo : Offset,
    ∃ s : List UInt8, ∃ val : Nat, ∃ cnt : Nat,
      args = [.ptr b o, .ptr eb eo, .int 10] ∧ CStringAt w.mem b o s ∧
      parseU s s.length = some (val, cnt) ∧ val ≤ imaxValue ∧
      v = .int (val : Int) ∧ memPtrAt w'.mem eb eo (.ptr b (o + cnt)) ∧
      w'.fds = w.fds ∧ w'.files = w.files ∧ w'.errno = w.errno) ∨
    (∃ b : Block, ∃ o : Offset, ∃ eb : Block, ∃ eo : Offset,
      ∃ s : List UInt8, ∃ val : Nat, ∃ cnt : Nat,
      args = [.ptr b o, .ptr eb eo, .int 10] ∧ CStringAt w.mem b o s ∧
      parseU s s.length = some (val, cnt) ∧ imaxValue < val ∧
      v = .int (imaxValue : Int) ∧ memPtrAt w'.mem eb eo (.ptr b (o + cnt)) ∧
      w'.fds = w.fds ∧ w'.files = w.files ∧ w'.errno = some .erange)

/-- The `strtoimax` contract. -/
def strtoimaxCore : Core where
  pre := strtoPre
  post := strtoimaxPost
  effect := { Effect.empty with errno := .onFailure .erange }

def strtoimaxContract : Contract :=
  strtoimaxCore.toContract "strtoimax" .stringFormat ⟨3, false⟩

/-- `sscanf`'s precondition: the observed call site `sscanf(owner, "%d",
&owner_uid)`. The input and format are strings, the format is exactly `%d` (bytes
`[37, 100]`), and the third argument is a writable four-byte destination cell. -/
def sscanfPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr b _, .ptr fb fo, .ptr dq dqo] =>
         decide (b ≠ 0) && decide (fb ≠ 0) && decide (dq ≠ 0) &&
           CStringAtB w.mem fb fo [37, 100] &&
           w.mem.inBounds dq dqo 4 && w.mem.writable dq dqo 4
     | _ => false)

/-- `sscanf`'s post at the pinned `%d` call site: either one assignment, with the
destination cell holding the parsed signed 32-bit value of the input's optional
`-` and at least one decimal digit and every other heap cell and process field
unchanged, or no assignment when the input has no digit, with the world
unchanged. -/
def sscanfPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ b : Block, ∃ o : Offset, ∃ fb : Block, ∃ fo : Offset,
    ∃ dq : Block, ∃ dqo : Offset, ∃ s : List UInt8, ∃ val : Int, ∃ cnt : Nat,
      args = [.ptr b o, .ptr fb fo, .ptr dq dqo] ∧
      CStringAt w.mem b o s ∧ CStringAt w.mem fb fo [37, 100] ∧
      parseS32 s = some (val, cnt) ∧ i32Min ≤ val ∧ val ≤ i32Max ∧
      v = .int 1 ∧
      w' = { w with mem := memWriteBytes w.mem dq dqo (encodeI32 val) }) ∨
    (∃ b : Block, ∃ o : Offset, ∃ fb : Block, ∃ fo : Offset,
      ∃ dq : Block, ∃ dqo : Offset, ∃ s : List UInt8,
      args = [.ptr b o, .ptr fb fo, .ptr dq dqo] ∧
      CStringAt w.mem b o s ∧ CStringAt w.mem fb fo [37, 100] ∧
      parseS32 s = none ∧ v = .int 0 ∧ w' = w)

/-- The `sscanf` contract at the pinned call site; the destination is the third
argument, so `bufferWrites [2]` names the cell the post writes. -/
def sscanfCore : Core where
  pre := sscanfPre
  post := sscanfPost
  effect := { Effect.empty with bufferWrites := [2] }

def sscanfContract : Contract := sscanfCore.toContract "sscanf" .stringFormat ⟨3, false⟩

/-- `vsnprintf`'s precondition: a non-null buffer — writable and in bounds when
`n > 0`, with `n = 0` the no-write case — a format and a `va_list`. -/
def vsnprintfPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr b o, .int n, .ptr fb _, .ptr _ _] =>
         decide (b ≠ 0) && decide (0 ≤ n) &&
           (decide (n = 0) ||
             (w.mem.inBounds b o n.toNat && w.mem.writable b o n.toNat))
     | _ => false)

/-- `vsnprintf`'s post: the required length, the NUL-terminated prefix that
fits, and the declared write footprint. -/
def vsnprintfPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  ∃ b : Block, ∃ o : Offset, ∃ n : Nat, ∃ fb : Block, ∃ fo : Offset,
  ∃ ap : Block, ∃ apo : Offset, ∃ out : List UInt8,
    args = [.ptr b o, .int (n : Int), .ptr fb fo, .ptr ap apo] ∧
    b ≠ 0 ∧ v = .int (out.length : Int) ∧
    ((n = 0 ∧ w'.mem = w.mem) ∨
      (0 < n ∧ n ≤ out.length ∧
        w'.mem = memWriteBytes w.mem b o ((out.take (n - 1)) ++ [0]) ∧
        memBytesEq w'.mem b o (out.take (n - 1)) ∧
        w'.mem.cell? b (o + n - 1) = some (.byte 0)) ∨
      (0 < n ∧ out.length < n ∧
        w'.mem = memWriteBytes w.mem b o (out ++ [0]) ∧
        memBytesEq w'.mem b o out ∧
        w'.mem.cell? b (o + out.length) = some (.byte 0))) ∧
    w'.fds = w.fds ∧ w'.files = w.files ∧ w'.errno = w.errno

/-- The `vsnprintf` contract. -/
def vsnprintfCore : Core where
  pre := vsnprintfPre
  post := vsnprintfPost
  effect := { Effect.empty with writes := Footprint.empty, bufferWrites := [0]}

def vsnprintfContract : Contract :=
  vsnprintfCore.toContract "vsnprintf" .stringFormat ⟨4, false⟩

/-- `vasprintf`'s precondition: a writable result cell, a format and a
`va_list`. -/
def vasprintfPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr sb so, .ptr fb _, .ptr _ _] =>
         decide (sb ≠ 0) && w.mem.inBounds sb so 8 && w.mem.writable sb so 8
     | _ => false)

/-- `vasprintf`'s post: a fresh block holding the rendering and its NUL, whose
base is stored in the caller's pointer, and the rendering's length. -/
def vasprintfPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ sb : Block, ∃ so : Offset, ∃ fb : Block, ∃ fo : Offset, ∃ ap : Block,
    ∃ apo : Offset, ∃ out : List UInt8, ∃ blk : Block,
      args = [.ptr sb so, .ptr fb fo, .ptr ap apo] ∧
      blk = w.mem.next ∧ v = .int (out.length : Int) ∧
      w'.mem.next = blk + 1 ∧ memPtrAt w'.mem sb so (.ptr blk 0) ∧
      memBytesEq w'.mem blk 0 out ∧
      w'.mem.cell? blk out.length = some (.byte 0) ∧
      w'.fds = w.fds ∧ w'.files = w.files ∧ w'.errno = w.errno) ∨
    (∃ sb : Block, ∃ so : Offset, ∃ fb : Block, ∃ fo : Offset, ∃ ap : Block,
      ∃ apo : Offset,
      args = [.ptr sb so, .ptr fb fo, .ptr ap apo] ∧ v = .int (-1) ∧
      memPtrAt w'.mem sb so (.ptr 0 0) ∧ failedFrom w .enomem w')

/-- The `vasprintf` contract. `bufferWrites` names the result cell the call
stores the fresh block's base in (argument 0). -/
def vasprintfCore : Core where
  pre := vasprintfPre
  post := vasprintfPost
  effect := { Effect.empty with alloc := .fresh, errno := .onFailure .enomem, bufferWrites := [0]}

def vasprintfContract : Contract :=
  vasprintfCore.toContract "vasprintf" .stringFormat ⟨3, false⟩

/-- A rendered byte string appended at a descriptor's offset: the offset
advances by its length and the file at that descriptor's path becomes the old
bytes with the rendering spliced in at the offset. -/
def streamAppend (w : World) (fd : Nat) (e : FdEntry) (out : List UInt8)
    (w' : World) : Prop :=
  w.fds.lookup fd = some e ∧
    w'.fds = w.fds.update fd { e with off := e.off + out.length } ∧
    w'.files = (fun p => if p = e.path then
      (w.files e.path).take e.off ++ out ++ (w.files e.path).drop (e.off + out.length)
      else w.files p) ∧
    w'.mem = w.mem ∧ w'.errno = w.errno

/-- `printf`'s precondition: a format and its arguments. -/
def printfPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB && (match args with | .ptr fb _ :: _ => decide (fb ≠ 0) | _ => false)

/-- `printf`'s post: the rendered bytes appended to standard output. -/
def printfPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ fb : Block, ∃ fo : Offset, ∃ rest : List Val, ∃ e : FdEntry,
    ∃ out : List UInt8,
      args = .ptr fb fo :: rest ∧ w.fds.lookup 1 = some e ∧
      v = .int (out.length : Int) ∧ streamAppend w 1 e out w') ∨
    (∃ fb : Block, ∃ fo : Offset, ∃ rest : List Val, ∃ err : Errno,
      args = .ptr fb fo :: rest ∧ v = .int (-1) ∧ failedFrom w err w')

/-- The `printf` contract; its argument list is variadic. -/
def printfCore : Core where
  pre := printfPre
  post := printfPost
  effect := { Effect.empty with fileGrowth := true }

def printfContract : Contract := printfCore.toContract "printf" .stringFormat ⟨1, true⟩

/-- `fprintf`'s precondition: the handle's descriptor live at `ho` and a
non-null format. -/
def fprintfPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | .ptr hb ho :: .ptr fb _ :: _ =>
         decide (hb = fileHandleBlock) && decide (fb ≠ 0) &&
           (w.fds.lookup ho).isSome
     | _ => false)

/-- `fprintf`'s post: the rendering appended to the handle's descriptor. -/
def fprintfPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ hb : Block, ∃ ho : Offset, ∃ fb : Block, ∃ fo : Offset,
    ∃ rest : List Val, ∃ e : FdEntry, ∃ out : List UInt8,
      args = .ptr hb ho :: .ptr fb fo :: rest ∧ hb = fileHandleBlock ∧
      v = .int (out.length : Int) ∧ streamAppend w ho e out w') ∨
    (∃ hb : Block, ∃ ho : Offset, ∃ fb : Block, ∃ fo : Offset,
      ∃ rest : List Val, ∃ err : Errno,
      args = .ptr hb ho :: .ptr fb fo :: rest ∧ v = .int (-1) ∧
      failedFrom w err w')

/-- The `fprintf` contract; its argument list is variadic. -/
def fprintfCore : Core where
  pre := fprintfPre
  post := fprintfPost
  effect := { Effect.empty with fileGrowth := true }

def fprintfContract : Contract := fprintfCore.toContract "fprintf" .stringFormat ⟨2, true⟩

/-- `vfprintf`'s precondition: the handle's descriptor live at `ho`, a non-null
format, and the 24-byte `va_list` object at `ap` readable. -/
def vfprintfPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr hb ho, .ptr fb _, .ptr ap apo] =>
         decide (hb = fileHandleBlock) && decide (fb ≠ 0) &&
           (w.fds.lookup ho).isSome && w.mem.inBounds ap apo 24
     | _ => false)

/-- `vfprintf`'s post: the rendering appended to the handle's descriptor. -/
def vfprintfPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ hb : Block, ∃ ho : Offset, ∃ fb : Block, ∃ fo : Offset, ∃ ap : Block,
    ∃ apo : Offset, ∃ e : FdEntry, ∃ out : List UInt8,
      args = [.ptr hb ho, .ptr fb fo, .ptr ap apo] ∧ hb = fileHandleBlock ∧
      v = .int (out.length : Int) ∧ streamAppend w ho e out w') ∨
    (∃ hb : Block, ∃ ho : Offset, ∃ fb : Block, ∃ fo : Offset, ∃ ap : Block,
      ∃ apo : Offset, ∃ err : Errno,
      args = [.ptr hb ho, .ptr fb fo, .ptr ap apo] ∧ v = .int (-1) ∧
      failedFrom w err w')

/-- The `vfprintf` contract. -/
def vfprintfCore : Core where
  pre := vfprintfPre
  post := vfprintfPost
  effect := { Effect.empty with fileGrowth := true }

def vfprintfContract : Contract :=
  vfprintfCore.toContract "vfprintf" .stringFormat ⟨3, false⟩

/-- `fputs`'s precondition: a string and a handle. -/
def fputsPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr b _, .ptr hb ho] =>
         decide (b ≠ 0) && decide (hb = fileHandleBlock) && (w.fds.lookup ho).isSome
     | _ => false)

/-- `fputs`'s post: the string's bytes appended to the handle's descriptor. -/
def fputsPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  ∃ b : Block, ∃ o : Offset, ∃ s : List UInt8, ∃ hb : Block, ∃ ho : Offset,
  ∃ e : FdEntry,
    args = [.ptr b o, .ptr hb ho] ∧ CStringAt w.mem b o s ∧ hb = fileHandleBlock ∧
    w.fds.lookup ho = some e ∧ v = .int 0 ∧
    w'.fds = w.fds.update ho { e with off := e.off + s.length } ∧
    w'.files = (fun p => if p = e.path then
      (w.files e.path).take e.off ++ s ++ (w.files e.path).drop (e.off + s.length)
      else w.files p) ∧
    w'.mem = w.mem ∧ w'.errno = w.errno

/-- The `fputs` contract. -/
def fputsCore : Core where
  pre := fputsPre
  post := fputsPost
  effect := { Effect.empty with fileGrowth := true }

def fputsContract : Contract := fputsCore.toContract "fputs" .stringFormat ⟨2, false⟩

/-- `strerror`'s precondition: an error number. -/
def strerrorPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB && (match args with | [.int _] => true | _ => false)

/-- `strerror`'s post: the stable static message pointer, world unchanged. The
message text is the runtime's. -/
def strerrorPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  ∃ e : Int, args = [.int e] ∧ v = .ptr messageBlock 0 ∧ w' = w

/-- The `strerror` contract. -/
def strerrorCore : Core where
  pre := strerrorPre
  post := strerrorPost
  effect := Effect.empty

def strerrorContract : Contract := strerrorCore.toContract "strerror" .stringFormat ⟨1, false⟩

/-! ## string laws -/

/-- `strlen`'s result is the first-NUL index and the world is unchanged. -/
theorem strlen_length {w : World} {args : List Val} {w' : World} {v : Val}
    (h : strlenCore.post w args w' v) :
    ∃ b : Block, ∃ o : Offset, ∃ s : List UInt8,
      CStringAt w.mem b o s ∧ v = .int (s.length : Int) ∧ w' = w := by
  obtain ⟨b, o, s, -, hcs, hv, hw⟩ := h
  exact ⟨b, o, s, hcs, hv, hw⟩

/-- The comparison family reports the sign of the specified comparison and
changes nothing. -/
theorem strcmp_laws :
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      strcmpCore.post w args w' v →
        ∃ s1 s2 : List UInt8, v = .int (cmpSign s1 s2) ∧ w' = w) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      strncmpCore.post w args w' v →
        ∃ n : Nat, ∃ s1 s2 : List UInt8,
          v = .int (cmpSign (s1.take n) (s2.take n)) ∧ w' = w) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      strcasecmpCore.post w args w' v →
        ∃ s1 s2 : List UInt8,
          v = .int (cmpSign (lowerList s1) (lowerList s2)) ∧ w' = w) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      strncasecmpCore.post w args w' v →
        ∃ n : Nat, ∃ s1 s2 : List UInt8,
          v = .int (cmpSign ((lowerList s1).take n) ((lowerList s2).take n)) ∧
            w' = w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w args w' v h
    obtain ⟨-, -, -, -, s1, s2, -, -, -, hv, hw⟩ := h
    exact ⟨s1, s2, hv, hw⟩
  · intro w args w' v h
    obtain ⟨-, -, -, -, n, s1, s2, -, -, -, hv, hw⟩ := h
    exact ⟨n, s1, s2, hv, hw⟩
  · intro w args w' v h
    obtain ⟨-, -, -, -, s1, s2, -, -, -, hv, hw⟩ := h
    exact ⟨s1, s2, hv, hw⟩
  · intro w args w' v h
    obtain ⟨-, -, -, -, n, s1, s2, -, -, -, hv, hw⟩ := h
    exact ⟨n, s1, s2, hv, hw⟩

/-- `strcpy` writes the source bytes and a NUL and returns the destination;
`stpcpy` returns the NUL's address. -/
theorem strcpy_laws :
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      strcpyCore.post w args w' v →
        (∃ db : Block, ∃ do_ : Offset, ∃ sb : Block, ∃ so : Offset,
            ∃ s : List UInt8,
            args = [.ptr db do_, .ptr sb so] ∧ CStringAt w.mem sb so s ∧
            v = .ptr db do_ ∧ memBytesEq w'.mem db do_ s ∧
            w'.mem.cell? db (do_ + s.length) = some (.byte 0) ∧
            w'.fds = w.fds ∧ w'.files = w.files) ∨
          (∃ db : Block, ∃ do_ : Offset, ∃ sb : Block, ∃ so : Offset,
            args = [.ptr db do_, .ptr sb so] ∧ v = .ptr 0 0)) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      stpcpyCore.post w args w' v →
        ∃ db : Block, ∃ do_ : Offset, ∃ sb : Block, ∃ so : Offset,
          ∃ s : List UInt8,
          args = [.ptr db do_, .ptr sb so] ∧ CStringAt w.mem sb so s ∧
          v = .ptr db (do_ + s.length) ∧ memBytesEq w'.mem db do_ s ∧
          w'.mem.cell? db (do_ + s.length) = some (.byte 0)) := by
  refine ⟨?_, ?_⟩
  · intro w args w' v h
    rcases h with ⟨db, do_, sb, so, s, ha, hcs, hv, hmem, hbytes, hcell, hfds,
      hfiles, herr⟩ |
      ⟨db, do_, sb, so, ha, hv, hfail⟩
    · exact Or.inl ⟨db, do_, sb, so, s, ha, hcs, hv, hbytes, hcell, hfds, hfiles⟩
    · exact Or.inr ⟨db, do_, sb, so, ha, hv⟩
  · intro w args w' v h
    obtain ⟨db, do_, sb, so, s, ha, hcs, hv, hmem, hbytes, hcell, hfds, hfiles,
      herr⟩ := h
    exact ⟨db, do_, sb, so, s, ha, hcs, hv, hbytes, hcell⟩

/-- The search family: `strchr` returns the occurrence's address or null,
`strspn` the accepted prefix's length, and `strsep` the token before the
delimiter with the advanced `*stringp`. -/
theorem strchr_spn_laws :
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      strchrCore.post w args w' v →
        ∃ b : Block, ∃ o : Offset, ∃ s : List UInt8, ∃ c : Int,
          CStringAt w.mem b o s ∧
            ((∃ i : Nat, firstIndexOf? s (UInt8.ofNat c.toNat) = some i ∧
                v = .ptr b (o + i)) ∨
              (firstIndexOf? s (UInt8.ofNat c.toNat) = none ∧ v = .ptr 0 0))) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      strspnCore.post w args w' v →
        ∃ s acc : List UInt8, v = .int (spanLen s acc)) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      strsepCore.post w args w' v →
        ∃ pb : Block, ∃ po : Offset, ∃ db : Block, ∃ do_ : Offset,
          ∃ sb : Block, ∃ so : Offset, ∃ s : List UInt8, ∃ delim : List UInt8,
          ∃ k : Nat,
          args = [.ptr pb po, .ptr db do_] ∧ memPtrAt w.mem pb po (.ptr sb so) ∧
          CStringAt w.mem sb so s ∧ CStringAt w.mem db do_ delim ∧
          k = sepIndex s delim ∧ v = .ptr sb so) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w args w' v h
    obtain ⟨b, o, c, s, -, hcs, hfound, hw⟩ := h
    exact ⟨b, o, s, c, hcs, hfound⟩
  · intro w args w' v h
    obtain ⟨-, -, -, -, s, acc, -, -, -, hv, hw⟩ := h
    exact ⟨s, acc, hv⟩
  · intro w args w' v h
    obtain ⟨pb, po, db, do_, sb, so, s, delim, k, ha, hptr, hcs, hcd, hk, hv,
      hrest, hfds, hfiles, herr, hnext⟩ := h
    exact ⟨pb, po, db, do_, sb, so, s, delim, k, ha, hptr, hcs, hcd, hk, hv⟩

/-- The buffer family: `memcpy` copies the source bytes, `bzero` and
`explicit_bzero` zero the range. -/
theorem memcpy_laws :
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      memcpyCore.post w args w' v →
        ∃ db : Block, ∃ do_ : Offset, ∃ bytes : List UInt8,
          v = .ptr db do_ ∧ memBytesEq w'.mem db do_ bytes) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      bzeroCore.post w args w' v →
        ∃ b : Block, ∃ o : Offset, ∃ n : Nat,
          v = .undef ∧ w'.mem = memWriteBytes w.mem b o (List.replicate n 0)) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      explicitBzeroCore.post w args w' v →
        ∃ b : Block, ∃ o : Offset, ∃ n : Nat,
          v = .undef ∧ w'.mem = memWriteBytes w.mem b o (List.replicate n 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w args w' v h
    obtain ⟨db, do_, sb, so, n, bytes, -, -, -, hv, hmem, hbytes, -, -, -⟩ := h
    exact ⟨db, do_, bytes, hv, hbytes⟩
  · intro w args w' v h
    obtain ⟨b, o, n, -, hv, hmem, -, -, -⟩ := h
    exact ⟨b, o, n, hv, hmem⟩
  · intro w args w' v h
    obtain ⟨b, o, n, -, hv, hmem, -, -, -⟩ := h
    exact ⟨b, o, n, hv, hmem⟩

/-- The numeric family: the arguments and source string, the base-10 parsed
value, the end pointer written at `*endp`, or the saturated value with
`ERANGE`. -/
theorem strto_laws :
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      strtoumaxCore.post w args w' v →
        (∃ b : Block, ∃ o : Offset, ∃ eb : Block, ∃ eo : Offset,
            ∃ s : List UInt8, ∃ val cnt : Nat,
            args = [.ptr b o, .ptr eb eo, .int 10] ∧
              CStringAt w.mem b o s ∧
              parseU s s.length = some (val, cnt) ∧ val ≤ umaxValue ∧
              v = .int (val : Int) ∧
              memPtrAt w'.mem eb eo (.ptr b (o + cnt))) ∨
          (∃ b : Block, ∃ o : Offset, ∃ eb : Block, ∃ eo : Offset,
            ∃ s : List UInt8, ∃ val cnt : Nat,
            args = [.ptr b o, .ptr eb eo, .int 10] ∧
              CStringAt w.mem b o s ∧
              parseU s s.length = some (val, cnt) ∧ umaxValue < val ∧
              v = .int (umaxValue : Int) ∧
              memPtrAt w'.mem eb eo (.ptr b (o + cnt)) ∧
              w'.errno = some .erange)) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      strtoimaxCore.post w args w' v →
        (∃ b : Block, ∃ o : Offset, ∃ eb : Block, ∃ eo : Offset,
            ∃ s : List UInt8, ∃ val cnt : Nat,
            args = [.ptr b o, .ptr eb eo, .int 10] ∧
              CStringAt w.mem b o s ∧
              parseU s s.length = some (val, cnt) ∧ val ≤ imaxValue ∧
              v = .int (val : Int) ∧
              memPtrAt w'.mem eb eo (.ptr b (o + cnt))) ∨
          (∃ b : Block, ∃ o : Offset, ∃ eb : Block, ∃ eo : Offset,
            ∃ s : List UInt8, ∃ val cnt : Nat,
            args = [.ptr b o, .ptr eb eo, .int 10] ∧
              CStringAt w.mem b o s ∧
              parseU s s.length = some (val, cnt) ∧ imaxValue < val ∧
              v = .int (imaxValue : Int) ∧
              memPtrAt w'.mem eb eo (.ptr b (o + cnt)) ∧
              w'.errno = some .erange)) := by
  refine ⟨?_, ?_⟩
  · intro w args w' v h
    rcases h with
        ⟨b, o, eb, eo, s, val, cnt, hargs, hcs, hparse, hle, hv, hptr, -,
          -, -⟩ |
      ⟨b, o, eb, eo, s, val, cnt, hargs, hcs, hparse, hlt, hv, hptr, -, -,
        herr⟩
    · exact Or.inl ⟨b, o, eb, eo, s, val, cnt, hargs, hcs, hparse, hle, hv,
        hptr⟩
    · exact Or.inr ⟨b, o, eb, eo, s, val, cnt, hargs, hcs, hparse, hlt, hv,
        hptr, herr⟩
  · intro w args w' v h
    rcases h with
        ⟨b, o, eb, eo, s, val, cnt, hargs, hcs, hparse, hle, hv, hptr, -,
          -, -⟩ |
      ⟨b, o, eb, eo, s, val, cnt, hargs, hcs, hparse, hlt, hv, hptr, -, -,
        herr⟩
    · exact Or.inl ⟨b, o, eb, eo, s, val, cnt, hargs, hcs, hparse, hle, hv,
        hptr⟩
    · exact Or.inr ⟨b, o, eb, eo, s, val, cnt, hargs, hcs, hparse, hlt, hv,
        hptr, herr⟩

/-- `sscanf` at the pinned `%d` call site: one assignment with the parsed signed
32-bit value in the destination cell, or no assignment with the world
unchanged. -/
theorem sscanf_laws {w : World} {args : List Val} {w' : World} {v : Val}
    (h : sscanfCore.post w args w' v) :
    (∃ b : Block, ∃ o : Offset, ∃ fb : Block, ∃ fo : Offset,
      ∃ dq : Block, ∃ dqo : Offset, ∃ s : List UInt8, ∃ val : Int, ∃ cnt : Nat,
        args = [.ptr b o, .ptr fb fo, .ptr dq dqo] ∧
        CStringAt w.mem b o s ∧ CStringAt w.mem fb fo [37, 100] ∧
        parseS32 s = some (val, cnt) ∧ i32Min ≤ val ∧ val ≤ i32Max ∧
        v = .int 1 ∧
        w' = { w with mem := memWriteBytes w.mem dq dqo (encodeI32 val) }) ∨
      (∃ b : Block, ∃ o : Offset, ∃ fb : Block, ∃ fo : Offset,
        ∃ dq : Block, ∃ dqo : Offset, ∃ s : List UInt8,
        args = [.ptr b o, .ptr fb fo, .ptr dq dqo] ∧
        CStringAt w.mem b o s ∧ CStringAt w.mem fb fo [37, 100] ∧
        parseS32 s = none ∧ v = .int 0 ∧ w' = w) := by
  rcases h with hf | hf
  · obtain ⟨b, o, fb, fo, dq, dqo, s, val, cnt, hargs, hcs, hfmt, hparse, hmin,
      hmax, hv, hw⟩ := hf
    exact Or.inl ⟨b, o, fb, fo, dq, dqo, s, val, cnt, hargs, hcs, hfmt, hparse,
      hmin, hmax, hv, hw⟩
  · obtain ⟨b, o, fb, fo, dq, dqo, s, hargs, hcs, hfmt, hparse, hv, hw⟩ := hf
    exact Or.inr ⟨b, o, fb, fo, dq, dqo, s, hargs, hcs, hfmt, hparse, hv, hw⟩

/-- The format family's length projections: `vsnprintf`'s returned length with
the file table unchanged, and `printf`'s returned length with the heap
unchanged, or `printf`'s `-1` result. The fitting prefix, the allocated
`vasprintf` rendering and the stream append are stated by the posts, not
projected here. -/
theorem format_laws :
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      vsnprintfCore.post w args w' v →
        ∃ out : List UInt8, v = .int (out.length : Int) ∧ w'.files = w.files) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      printfCore.post w args w' v →
        (∃ e : FdEntry, ∃ out : List UInt8,
            w.fds.lookup 1 = some e ∧ v = .int (out.length : Int) ∧
            w'.mem = w.mem) ∨
          (∃ err : Errno, v = .int (-1))) := by
  refine ⟨?_, ?_⟩
  · intro w args w' v h
    obtain ⟨-, -, -, -, -, -, -, out, -, -, hv, -, -, hfiles, -⟩ := h
    exact ⟨out, hv, hfiles⟩
  · intro w args w' v h
    rcases h with ⟨-, -, -, e, out, -, hlk, hv, hsa⟩ | ⟨-, -, -, err, -, hv, -⟩
    · rcases hsa with ⟨-, -, -, hmem, -⟩
      exact Or.inl ⟨e, out, hlk, hv, hmem⟩
    · exact Or.inr ⟨err, hv⟩


/-! ## string witnesses -/

/-- The world the reader witnesses start from: `alice` in block `1`. -/
def strWorld : World :=
  { World.empty with mem := heapWithString [97, 108, 105, 99, 101] }

/-- A heap with `s` in block `1` and a fresh writable buffer of `cap` bytes in
block `2`. -/
def strBufHeap (s : List UInt8) (cap : Nat) : Mem where
  blocks := fun x =>
    if x = 1 then some (stringBlock s)
    else if x = 2 then some (Alloc.fresh cap)
    else none
  next := 3

/-- The world with `s` in block `1` and a fresh buffer in block `2`. -/
def strBufWorld (s : List UInt8) (cap : Nat) : World :=
  { World.empty with mem := strBufHeap s cap }

/-- A heap with `s` in block `1` and the eight fragment cells of `p` in block
`2`. -/
def strPtrHeap (s : List UInt8) (p : Val) : Mem where
  blocks := fun x =>
    if x = 1 then some (stringBlock s)
    else if x = 2 then
      some { size := 8, data := fun j => MemVal.frag p 8 j, writable := fun _ => true }
    else none
  next := 3

/-- The world with `s` in block `1` and a pointer cell in block `2`. -/
def strPtrWorld (s : List UInt8) (p : Val) : World :=
  { World.empty with mem := strPtrHeap s p }

theorem strWorld_wf : strWorld.wellFormedB = true := by
  simp [strWorld, heapWithString, stringBlock, World.wellFormedB, World.empty, Mem.empty]

theorem strBufWorld_wf (s : List UInt8) (cap : Nat) :
    (strBufWorld s cap).wellFormedB = true := by
  simp [strBufWorld, strBufHeap, stringBlock, World.wellFormedB, World.empty, Mem.empty]

theorem strPtrWorld_wf (s : List UInt8) (p : Val) :
    (strPtrWorld s p).wellFormedB = true := by
  simp [strPtrWorld, strPtrHeap, stringBlock, World.wellFormedB, World.empty, Mem.empty]

/-- `strlen("alice") = 5`. -/
theorem strlen_witness :
    strlenCore.pre strWorld [.ptr 1 0] = true ∧
      strlenPost strWorld [.ptr 1 0] strWorld (.int 5) := by
  refine ⟨?_, 1, 0, [97, 108, 105, 99, 101], rfl,
    cstringAt_stringBlock rfl, rfl, rfl⟩
  simp [strlenCore, strlenPre, strWorld_wf, decide_eq_true_eq]

/-- `strcmp("alice", "alice") = 0`. -/
theorem strcmp_witness :
    strcmpCore.pre strWorld [.ptr 1 0, .ptr 1 0] = true ∧
      strcmpPost strWorld [.ptr 1 0, .ptr 1 0] strWorld (.int 0) := by
  refine ⟨?_, 1, 0, 1, 0, [97, 108, 105, 99, 101], [97, 108, 105, 99, 101], rfl,
    cstringAt_stringBlock rfl, cstringAt_stringBlock rfl, by decide, rfl⟩
  simp [strcmpCore, strcmpPre, strWorld_wf, decide_eq_true_eq]

/-- `strcpy` of `alice` into a fresh buffer writes `alice` and a NUL. -/
theorem strcpy_witness :
    strcpyCore.pre (strBufWorld [97, 108, 105, 99, 101] 8) [.ptr 2 0, .ptr 1 0] = true ∧
      strcpyPost (strBufWorld [97, 108, 105, 99, 101] 8) [.ptr 2 0, .ptr 1 0]
        { strBufWorld [97, 108, 105, 99, 101] 8 with
          mem := memWriteBytes (strBufWorld [97, 108, 105, 99, 101] 8).mem 2 0
            ([97, 108, 105, 99, 101] ++ [0]) }
        (.ptr 2 0) := by
  refine ⟨?_, Or.inl ⟨2, 0, 1, 0, [97, 108, 105, 99, 101], rfl,
    cstringAt_stringBlock (by simp [strBufWorld, strBufHeap]), rfl, rfl, ?_, ?_, rfl,
    rfl, rfl⟩⟩
  · simp [strcpyCore, strcpyPre, strBufWorld_wf, decide_eq_true_eq]
  · intro i hi
    have hi' : i < ([97, 108, 105, 99, 101] ++ [0]).length := by
      rw [List.length_append]
      exact Nat.lt_succ_of_le (Nat.le_of_lt hi)
    have hcell := memWriteBytes_cell_self (strBufWorld [97, 108, 105, 99, 101] 8).mem
      2 0 ([97, 108, 105, 99, 101] ++ [0]) (blk := Alloc.fresh 8)
      (by simp [strBufWorld, strBufHeap]) (by decide) hi'
    rw [getD_append_left [97, 108, 105, 99, 101] [0] hi] at hcell
    exact hcell
  · have hcell := memWriteBytes_cell_self (strBufWorld [97, 108, 105, 99, 101] 8).mem
      2 0 ([97, 108, 105, 99, 101] ++ [0]) (blk := Alloc.fresh 8)
      (by simp [strBufWorld, strBufHeap]) (by decide)
      (i := ([97, 108, 105, 99, 101]).length)
      (by rw [List.length_append]; exact Nat.lt_succ_self _)
    simpa using hcell

/-- `strchr("alice", 'l')` points at the `l`. -/
theorem strchr_witness :
    strchrCore.pre strWorld [.ptr 1 0, .int 108] = true ∧
      strchrPost strWorld [.ptr 1 0, .int 108] strWorld (.ptr 1 1) := by
  refine ⟨?_, 1, 0, 108, [97, 108, 105, 99, 101], rfl,
    cstringAt_stringBlock rfl, Or.inl ⟨1, by decide, rfl⟩, rfl⟩
  simp [strchrCore, strchrPre, strWorld_wf, decide_eq_true_eq]

/-- `strtoumax("1000") = 1000`, with the end pointer at the fourth byte. -/
theorem strto_witness :
    strtoPre (strPtrWorld [49, 48, 48, 48] (.ptr 1 4))
        [.ptr 1 0, .ptr 2 0, .int 10] = true ∧
      strtoumaxPost (strPtrWorld [49, 48, 48, 48] (.ptr 1 4))
        [.ptr 1 0, .ptr 2 0, .int 10] (strPtrWorld [49, 48, 48, 48] (.ptr 1 4))
        (.int 1000) := by
  refine ⟨?_, Or.inl ⟨1, 0, 2, 0, [49, 48, 48, 48], 1000, 4, rfl,
    cstringAt_stringBlock (by simp [strPtrWorld, strPtrHeap]), by decide, by decide,
    rfl, ?_, rfl, rfl, rfl⟩⟩
  · simp only [strtoPre]
    rw [strPtrWorld_wf]
    decide
  · intro i hi
    have hi8 : i < 8 := hi
    simp [strPtrWorld, strPtrHeap, Mem.cell?, hi8]

/-- `strtoumax` of twenty nines saturates and reports `ERANGE`. -/
theorem strto_erange_witness :
    strtoumaxPost (strPtrWorld (List.replicate 20 57) (.ptr 1 20))
      [.ptr 1 0, .ptr 2 0, .int 10]
      { strPtrWorld (List.replicate 20 57) (.ptr 1 20) with errno := some .erange }
      (.int (umaxValue : Int)) := by
  refine Or.inr ⟨1, 0, 2, 0, List.replicate 20 57,
    99999999999999999999, 20, rfl,
    cstringAt_stringBlock (by simp [strPtrWorld, strPtrHeap]), by decide, by decide,
    rfl, ?_, rfl, rfl, rfl⟩
  intro i hi
  have hi8 : i < 8 := hi
  simp [strPtrWorld, strPtrHeap, Mem.cell?, hi8]

/-- `vsnprintf(buf, 4, "%s", "alice")` returns `5` and stores `ali` and a
NUL. -/
theorem vsnprintf_witness :
    vsnprintfPre (strBufWorld [97, 108, 105, 99, 101] 8)
        [.ptr 2 0, .int 4, .ptr 1 0, .ptr 1 0] = true ∧
      vsnprintfPost (strBufWorld [97, 108, 105, 99, 101] 8)
        [.ptr 2 0, .int 4, .ptr 1 0, .ptr 1 0]
        { strBufWorld [97, 108, 105, 99, 101] 8 with
          mem := memWriteBytes (strBufWorld [97, 108, 105, 99, 101] 8).mem 2 0
            ([97, 108, 105] ++ [0]) }
        (.int 5) := by
  refine ⟨?_, 2, 0, 4, 1, 0, 1, 0, [97, 108, 105, 99, 101], rfl, by decide, rfl,
    Or.inr (Or.inl ⟨by decide, by decide, rfl, ?_, ?_⟩), rfl, rfl, rfl⟩
  · simp only [vsnprintfPre]
    rw [strBufWorld_wf]
    decide
  · intro i hi
    have hi' : i < ([97, 108, 105] ++ [0]).length := by
      rw [List.length_append]
      exact Nat.lt_succ_of_le (Nat.le_of_lt hi)
    have hcell := memWriteBytes_cell_self (strBufWorld [97, 108, 105, 99, 101] 8).mem
      2 0 ([97, 108, 105] ++ [0]) (blk := Alloc.fresh 8)
      (by simp [strBufWorld, strBufHeap]) (by decide) hi'
    rw [getD_append_left [97, 108, 105] [0] hi] at hcell
    exact hcell
  · have hcell := memWriteBytes_cell_self (strBufWorld [97, 108, 105, 99, 101] 8).mem
      2 0 ([97, 108, 105] ++ [0]) (blk := Alloc.fresh 8)
      (by simp [strBufWorld, strBufHeap]) (by decide)
      (i := ([97, 108, 105]).length)
      (by rw [List.length_append]; exact Nat.lt_succ_self _)
    simpa using hcell

/-- A heap with `s` in block `1`, `fmt` in block `2` and a fresh four-byte
destination cell in block `3`. -/
def strScanfHeap (s fmt : List UInt8) : Mem where
  blocks := fun x =>
    if x = 1 then some (stringBlock s)
    else if x = 2 then some (stringBlock fmt)
    else if x = 3 then some (Alloc.fresh 4)
    else none
  next := 4

/-- The world the `sscanf` witness starts from. -/
def strScanfWorld (s fmt : List UInt8) : World :=
  { World.empty with mem := strScanfHeap s fmt }

theorem strScanfWorld_wf (s fmt : List UInt8) :
    (strScanfWorld s fmt).wellFormedB = true := by
  simp [strScanfWorld, strScanfHeap, stringBlock, World.wellFormedB, World.empty,
    Mem.empty]

/-- `sscanf("1000", "%d", &cell)` makes one assignment and stores `1000`. -/
theorem sscanf_witness :
    sscanfCore.pre (strScanfWorld [49, 48, 48, 48] [37, 100])
        [.ptr 1 0, .ptr 2 0, .ptr 3 0] = true ∧
      sscanfPost (strScanfWorld [49, 48, 48, 48] [37, 100])
        [.ptr 1 0, .ptr 2 0, .ptr 3 0]
        { strScanfWorld [49, 48, 48, 48] [37, 100] with
          mem := memWriteBytes (strScanfWorld [49, 48, 48, 48] [37, 100]).mem 3 0
            (encodeI32 1000) } (.int 1) := by
  refine ⟨?_, Or.inl ⟨1, 0, 2, 0, 3, 0, [49, 48, 48, 48], 1000, 4, rfl,
    cstringAt_stringBlock (by simp [strScanfWorld, strScanfHeap]),
    cstringAt_stringBlock (by simp [strScanfWorld, strScanfHeap]),
    by decide, by decide, by decide, rfl, rfl⟩⟩
  · simp only [sscanfCore, sscanfPre]
    rw [strScanfWorld_wf]
    decide

/-- Both stream preconditions are satisfiable: descriptor `3` is live behind
the handle, and block `1` holds a readable 24-byte `va_list` object. -/
example :
    let w : World :=
      { World.empty with
        mem := { blocks := fun x => if x = 1 then some (Alloc.fresh 24) else none,
                 next := 2 }
        fds := { next := 4,
                 entries := [(3, { path := [], off := 0, readable := true,
                                   writable := true, append := false,
                                   eof := false })] } }
    fprintfCore.pre w [.ptr fileHandleBlock 3, .ptr 1 0, .int 0] = true ∧
      vfprintfCore.pre w [.ptr fileHandleBlock 3, .ptr 1 0, .ptr 1 0] = true := by
  dsimp only
  decide

/-! ## Axiom report -/

#print axioms strlen_length
#print axioms strcmp_laws
#print axioms strcpy_laws
#print axioms strchr_spn_laws
#print axioms memcpy_laws
#print axioms strto_laws
#print axioms sscanf_laws
#print axioms format_laws
#print axioms strlen_witness
#print axioms strcpy_witness
#print axioms vsnprintf_witness

end Sealean.Extern
