/-
The canonical form of the emitted SQLite WAL checksum body.

`Sealean/Sqlite/Wal/Program.lean` emits `walChecksumProg` from the pinned
`c/sqlite/wal_pin.c` with a trusted reader. This module ties the emitted body
to a term written out of the shared source constructors, so the correctness
proof reasons over a small named surface and the kernel still checks that the
surface is the emitted program: `walChecksumBody_eq_canon` is a `decide`d
equality between the emitted body and the term below.

The shape is the reader's: the hoisted `tmp` declaration first, the four
declarations, the seed branch, the three-loop branch, and the two output
stores. The swapped body expands the pinned `BYTESWAP32` macro in place; the
native bodies are the hoisted `*aData++` lowering of the reader.
-/

import Sealean.Sqlite.Wal.Program
import Sealean.Sqlite.Wal.Spec
import Sealean.C.Source.Compose
import Sealean.C.Source.Fragment
import Sealean.C.Source.Theorem

namespace Sealean.Sqlite.Wal

open Sealean
open Sealean.C.Source

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-! ## Expressions -/

/-- The first word of `aData`'s u32 array. -/
def dataWord0 : SExpr :=
  .index (.var "aData" (.ptr .u32)) (.num 0 .int) .u32

/-- The second word of `aData`'s u32 array. -/
def dataWord1 : SExpr :=
  .index (.var "aData" (.ptr .u32)) (.num 1 .int) .u32

/-- The pinned `BYTESWAP32` expansion over an arbitrary u32 expression. -/
def bswap32 (x : SExpr) : SExpr :=
  .arith .add
    (.arith .add
      (.arith .add
        (.shift .shl (.arith .band x (.hexNum 0x000000FF .int) .u32)
          (.num 24 .int) .u32)
        (.shift .shl (.arith .band x (.hexNum 0x0000FF00 .int) .u32)
          (.num 8 .int) .u32)
        .u32)
      (.shift .shr (.arith .band x (.hexNum 0x00FF0000 .int) .u32)
        (.num 8 .int) .u32)
      .u32)
    (.shift .shr (.arith .band x (.hexNum 0xFF000000 .u32) .u32)
      (.num 24 .int) .u32)
    .u32

/-- The loop test: the cursor has not reached the one-past end. -/
def loopCond : SExpr :=
  .ptrCmp .lt (.var "aData" (.ptr .u32)) (.var "aEnd" (.ptr .u32))

/-- The seed presence test. -/
def seedCond : SExpr := .var "aIn" (.ptr .u32)

/-- The `!nativeCksum` test. -/
def swapCond : SExpr := .un .not (.var "nativeCksum" .int) .int

/-- The `nByte % 64 == 0` test. -/
def unrollCond : SExpr :=
  .cmp .eq
    (.arith .mod (.var "nByte" .int) (.num 64 .int) .int)
    (.num 0 .int)

/-! ## The ordinary native pair, as the reader lowers it -/

/-- `tmp = aData[0]`. -/
def pairLoad : SStmt := .assign (.var "tmp" .u32) dataWord0

/-- `aData = &aData[1]`. -/
def pairInc : SStmt :=
  .assign (.var "aData" (.ptr .u32))
    (.addrOfIndex (.var "aData" (.ptr .u32)) (.num 1 .int) (.ptr .u32))

/-- `s1 = s1 + (tmp + s2)`. -/
def pairS1 : SStmt :=
  .assign (.var "s1" .u32)
    (.arith .add (.var "s1" .u32)
      (.arith .add (.var "tmp" .u32) (.var "s2" .u32) .u32) .u32)

/-- `s2 = s2 + (tmp + s1)`. -/
def pairS2 : SStmt :=
  .assign (.var "s2" .u32)
    (.arith .add (.var "s2" .u32)
      (.arith .add (.var "tmp" .u32) (.var "s1" .u32) .u32) .u32)

/-- Six statements of the pair, with an arbitrary following statement. The
emitted body right-nests the six statements; eight of these prefixes are the
64-byte body. -/
def pairPrefix (rest : SStmt) : SStmt :=
  .seq pairLoad (.seq pairInc (.seq pairS1
    (.seq pairLoad (.seq pairInc (.seq pairS2 rest)))))

/-- The full emitted ordinary native body. -/
def pairBody : SStmt := pairPrefix .skip

/-- The full emitted 64-byte unrolled body: eight copies of the pair. -/
def unrolledBody : SStmt :=
  pairPrefix (pairPrefix (pairPrefix (pairPrefix
    (pairPrefix (pairPrefix (pairPrefix (pairPrefix .skip)))))))

/-! ## The swapped body -/

/-- `s1 = s1 + (BYTESWAP32(aData[0]) + s2)`. -/
def swapS1 : SStmt :=
  .assign (.var "s1" .u32)
    (.arith .add (.var "s1" .u32)
      (.arith .add (bswap32 dataWord0) (.var "s2" .u32) .u32) .u32)

/-- `s2 = s2 + (BYTESWAP32(aData[1]) + s1)`. -/
def swapS2 : SStmt :=
  .assign (.var "s2" .u32)
    (.arith .add (.var "s2" .u32)
      (.arith .add (bswap32 dataWord1) (.var "s1" .u32) .u32) .u32)

/-- `aData = &aData[2]`. -/
def swapInc : SStmt :=
  .assign (.var "aData" (.ptr .u32))
    (.addrOfIndex (.var "aData" (.ptr .u32)) (.num 2 .int) (.ptr .u32))

/-- The three swapped statements, with an arbitrary following statement. -/
def swapPrefix (rest : SStmt) : SStmt :=
  .seq swapS1 (.seq swapS2 (.seq swapInc rest))

/-- The full emitted swapped body. -/
def swapBody : SStmt := swapPrefix .skip

/-! ## The three loop statements and the seed branch -/

/-- `do body while (aData < aEnd)`, as the reader emits it. -/
def doWhile (body : SStmt) : SStmt := .seq body (.loop loopCond body)

/-- The seed branch: a present seed reads both words, an absent one zeroes
them (in the emitted order, `s2` first and `s1` second). -/
def seedIte : SStmt :=
  .ite seedCond
    (.seq (.assign (.var "s1" .u32) (.index (.var "aIn" (.ptr .u32)) (.num 0 .int) .u32))
      (.seq (.assign (.var "s2" .u32) (.index (.var "aIn" (.ptr .u32)) (.num 1 .int) .u32))
        .skip))
    (.seq (.assign (.var "s2" .u32) (.num 0 .int))
      (.seq (.assign (.var "s1" .u32) (.var "s2" .u32)) .skip))

/-- `{ do body while (...); }`: the reader's compound-statement wrapper. -/
def doWhileBlock (body : SStmt) : SStmt := .seq (doWhile body) .skip

/-- The order and loop-path branch. The reader emits the `else if` chain's
else operand as a sequence of the nested branch and a closing `skip`. -/
def orderIte : SStmt :=
  .ite swapCond (doWhileBlock swapBody)
    (.seq (.ite unrollCond (doWhileBlock unrolledBody) (doWhileBlock pairBody))
      .skip)

/-- `aOut[0] = s1`. -/
def out0 : SStmt :=
  .assign (.index (.var "aOut" (.ptr .u32)) (.num 0 .int) .u32) (.var "s1" .u32)

/-- `aOut[1] = s2`. -/
def out1 : SStmt :=
  .assign (.index (.var "aOut" (.ptr .u32)) (.num 1 .int) .u32) (.var "s2" .u32)

/-! ## The whole body -/

/-- The emitted checksum body through both output stores, with the tail that
follows them as a parameter. The tail is the reader's closing statement: the
pinned `void` body falls off, and the WAL reader is to emit the implicit
`return;` there; keeping it a parameter keeps the body identity stable while
that tail is settled. -/
def walCanonPrefix (tail : SStmt) : SStmt :=
  .seq (.decl "tmp" .u32 (.undef .u32))
    (.seq (.decl "s1" .u32 (.undef .u32))
      (.seq (.decl "s2" .u32 (.undef .u32))
        (.seq (.decl "aData" (.ptr .u32)
                (.cast (.var "a" (.ptr .u8)) (.ptr .u32)))
          (.seq (.decl "aEnd" (.ptr .u32)
                  (.cast (.addrOfIndex (.var "a" (.ptr .u8))
                    (.var "nByte" .int) (.ptr .u8)) (.ptr .u32)))
            (.seq seedIte (.seq orderIte (.seq out0 (.seq out1 tail))))))))

/-- The canonical body with the closing `skip` the reader emits today. -/
def walCanonBody : SStmt := walCanonPrefix .skip

/-- The statement after the second output store in the emitted body. -/
noncomputable def walBodyTail : SStmt :=
  match walChecksumBody with
  | .seq (.decl "tmp" .u32 (.undef .u32))
      (.seq (.decl "s1" .u32 (.undef .u32))
      (.seq (.decl "s2" .u32 (.undef .u32))
      (.seq (.decl "aData" (.ptr .u32) _)
      (.seq (.decl "aEnd" (.ptr .u32) _)
      (.seq _ (.seq _ (.seq _ (.seq _ tail)))))))) => tail
  | _ => .skip

/-- The kernel-checked tie: the emitted body is the canonical prefix closed by
the tail the emitted term actually carries. -/
theorem walChecksumBody_eq_prefix : walChecksumBody = walCanonPrefix walBodyTail := by
  decide

/-- The one-line mutation of the pinned body is not the same construction. -/
theorem walChecksumMutantBody_ne_prefix :
    walChecksumMutantBody ≠ walCanonPrefix walBodyTail := by
  decide

/-! ## The emitted definition and the tail-parameterized program -/

/-- The serialized order the `nativeCksum` selector chooses on the pinned
little-endian host: nonzero means native (little-endian) input, zero means the
byteswapped (big-endian) loop. -/
def orderOfSelector (native : Bool) : ByteOrder :=
  if native then .little else .big

/-- The emitted `walChecksumBytes` definition: parameters, return type and body
taken from the emitted program. -/
noncomputable def walChecksumEmittedFunc : SFunc :=
  (walChecksumProg.lookup "walChecksumBytes").getD
    { name := "walChecksumBytes", ret := .void, params := [], body := .skip }

/-- The emitted checksum program with the body closed by `tail`. -/
noncomputable def walChecksumProgWithTail (tail : SStmt) : Program :=
  { funcs := [{ walChecksumEmittedFunc with body := walCanonPrefix tail }] }

theorem walChecksumProg_lookup :
    walChecksumProg.lookup "walChecksumBytes" = some walChecksumEmittedFunc := by
  decide

theorem walChecksumEmittedFunc_shape :
    walChecksumEmittedFunc.body = walCanonPrefix walBodyTail ∧
      walChecksumEmittedFunc.ret = .void ∧
      walChecksumEmittedFunc.params =
        [("nativeCksum", .int), ("a", .ptr .u8), ("nByte", .int),
         ("aIn", .ptr .u32), ("aOut", .ptr .u32)] := by
  decide

/-- Closing the canonical prefix with the emitted tail reconstructs the emitted
program. -/
theorem walChecksumProgWithTail_eq :
    walChecksumProgWithTail walBodyTail = walChecksumProg := by
  decide

/-! ## Reachability -/

/-- Some finite number of steps reaches the outcome. -/
def SRun (s : SState) (o : SOutcome) : Prop := ∃ n, SRunN s n o

theorem SRun.zero (s : SState) : SRun s (.step s) := ⟨0, SRunN.zero s⟩

theorem SRun.step {s s' : SState} {o : SOutcome}
    (h : SStep s (.step s')) (ht : SRun s' o) : SRun s o := by
  obtain ⟨n, hn⟩ := ht
  exact ⟨n + 1, SRunN.step h hn⟩

theorem SRun.ret {s : SState} {v : Val} {m : Mem} (h : SStep s (.ret v m)) :
    SRun s (.ret v m) := ⟨1, SRunN.ret h⟩

/-- Two finite runs compose: the general form keeps the first run's outcome a
variable so the derivation can be recursed on. -/
theorem SRunN_append_gen {s : SState} {o₁ : SOutcome} {n : Nat}
    {s' : SState} {m : Nat} {o : SOutcome}
    (h : SRunN s n o₁) (ho : o₁ = .step s') (ht : SRunN s' m o) :
    SRunN s (n + m) o := by
  revert ht
  revert ho
  induction h with
  | zero s0 =>
      intro ho ht
      cases ho
      simpa using ht
  | ret hstep => intro ho ht; cases ho
  | fault hstep => intro ho ht; cases ho
  | step hstep _ ih =>
      intro ho ht
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        SRunN.step hstep (ih ho ht)

/-- Two finite runs compose. -/
theorem SRunN_append {s s' : SState} {o : SOutcome} {n m : Nat}
    (h : SRunN s n (.step s')) (ht : SRunN s' m o) : SRunN s (n + m) o :=
  SRunN_append_gen h rfl ht

/-- A tail that returns `.undef` at the unchanged heap from the body's terminal
continuation. A hypothesis of the internal assembly lemma only. -/
def RetTail (tail : SStmt) : Prop :=
  ∀ (env : Env) (m : Mem) (p : Program),
    SRun ⟨env, m, p, .void, tail, .stop⟩ (.ret .undef m)

theorem retTail_retNone : RetTail (.ret none) := by
  intro env m p
  exact ⟨1, SRunN.ret (SStep.retNone rfl (SResumeRet.stop .undef))⟩

theorem retTail_seq_retNone (rest : SStmt) : RetTail (.seq (.ret none) rest) := by
  intro env m p
  exact ⟨2, SRunN.step SStep.seqStep
    (SRunN.ret (SStep.retNone rfl (SResumeRet.seq (SResumeRet.stop .undef))))⟩

/-! ## Admission and the output frame -/

/-- One admitted call of the pinned checksum helper. `native` is the selector
argument; `bytes` is the caller's content, exactly `nByte` bytes; `seed` is the
initial rolling pair; `aIn` is the C seed argument (null, a live seed pointer,
or exactly the output pointer for aliasing). -/
def WalChecksumAdmitted
    (native : Bool) (aBlock : Block) (aOff : Offset)
    (nByte : Nat) (bytes : Bytes) (aIn : Val) (seed : Checksum)
    (aOutBlock : Block) (aOutOff : Offset) (m : Mem) : Prop :=
  HelperLength nByte ∧
  bytes.length = nByte ∧
  aOff % 4 = 0 ∧
  m.inBounds aBlock aOff nByte = true ∧
  (∀ j, j < nByte → m.cell? aBlock (aOff + j) = some (.byte (bytes.getD j 0))) ∧
  (match aIn with
   | .ptr 0 0 => seed = ⟨0, 0⟩
   | .ptr sb so =>
       sb ≠ 0 ∧ so % 4 = 0 ∧
       m.load .u32 sb so = .ok (.int (seed.a : Int)) ∧
       m.load .u32 sb (so + 4) = .ok (.int (seed.b : Int))
   | _ => False) ∧
  aOutOff % 4 = 0 ∧
  m.inBounds aOutBlock aOutOff 8 = true ∧
  m.writable aOutBlock aOutOff 8 = true ∧
  (aBlock = aOutBlock → aOff + nByte ≤ aOutOff ∨ aOutOff + 8 ≤ aOff)

/-- Final-memory frame: every cell outside the eight-byte output is unchanged.
Transient writes outside the output are not claimed. -/
def OutsideOutputFrame (m m' : Mem) (b : Block) (o : Offset) : Prop :=
  ∀ (b' : Block) (j : Offset),
    (b' ≠ b ∨ j < o ∨ o + 8 ≤ j) → m'.cell? b' j = m.cell? b' j

/-! ## Admission witnesses -/

/-- A block holding exactly a byte run, wholly writable. -/
def bytesAlloc (bs : Bytes) : Alloc :=
  { size := bs.length, data := fun j => .byte (bs.getD j 0), writable := fun _ => true }

/-- A block holding two little-endian u32 words at offsets 0 and 4. -/
def seedAlloc (w0 w1 : UInt8) : Alloc :=
  { size := 8
    data := fun j =>
      match j with
      | 0 => .byte w0
      | 1 => .byte 0
      | 2 => .byte 0
      | 3 => .byte 0
      | 4 => .byte w1
      | 5 => .byte 0
      | 6 => .byte 0
      | 7 => .byte 0
      | _ => .undef
    writable := fun _ => true }

/-- The null-seed witness heap: block 1 holds one checksum group, block 2 is
the eight-byte output. -/
def walNullMem : Mem :=
  { blocks := fun b =>
      if b = 1 then some (bytesAlloc walPairBytes)
      else if b = 2 then some (Alloc.fresh 8)
      else none
    next := 3 }

/-- The separate-seed witness heap: block 1 input, block 2 output, block 3 the
two seed words. -/
def walSeedMem : Mem :=
  { blocks := fun b =>
      if b = 1 then some (bytesAlloc walPairBytes)
      else if b = 2 then some (Alloc.fresh 8)
      else if b = 3 then some (seedAlloc 0x11 0x22)
      else none
    next := 4 }

/-- The aliasing witness heap: the output block 2 carries the seed words, and
the seed argument is exactly the output pointer. -/
def walAliasMem : Mem :=
  { blocks := fun b =>
      if b = 1 then some (bytesAlloc walPairBytes)
      else if b = 2 then some (seedAlloc 0x11 0x22)
      else none
    next := 3 }

/-- Eight copies of the one-group witness: 64 bytes, the unrolled arm. -/
def wal64Bytes : Bytes :=
  walPairBytes ++ walPairBytes ++ walPairBytes ++ walPairBytes ++
    walPairBytes ++ walPairBytes ++ walPairBytes ++ walPairBytes

/-- The unrolled-arm witness heap: a 64-byte input block and the output. -/
def walUnrolledMem : Mem :=
  { blocks := fun b =>
      if b = 1 then some (bytesAlloc wal64Bytes)
      else if b = 2 then some (Alloc.fresh 8)
      else none
    next := 3 }

/-- A block holding a byte run serves its cells at offset zero. -/
theorem bytesAlloc_cell_zero (bs : Bytes) (b : Block) (m : Mem)
    (hblk : m.blocks b = some (bytesAlloc bs)) :
    ∀ j, j < bs.length → m.cell? b j = some (.byte (bs.getD j 0)) := by
  intro j hj
  simp [Mem.cell?, hblk, bytesAlloc, hj]

theorem walChecksumAdmitted_null :
    WalChecksumAdmitted true 1 0 8 walPairBytes (.ptr 0 0) ⟨0, 0⟩ 2 0
      walNullMem := by
  refine ⟨by decide, rfl, by decide, by decide, ?_, rfl, by decide, by decide,
    by decide, ?_⟩
  · intro j hj
    have hlen : j < walPairBytes.length := by simpa [walPairBytes] using hj
    simpa using bytesAlloc_cell_zero walPairBytes 1 walNullMem (by simp [walNullMem]) j hlen
  · intro h
    exact absurd h (by decide)

theorem walChecksumAdmitted_swap :
    WalChecksumAdmitted false 1 0 8 walPairBytes (.ptr 0 0) ⟨0, 0⟩ 2 0
      walNullMem :=
  walChecksumAdmitted_null

theorem walChecksumAdmitted_seed :
    WalChecksumAdmitted true 1 0 8 walPairBytes (.ptr 3 0) ⟨0x11, 0x22⟩ 2 0
      walSeedMem := by
  refine ⟨by decide, rfl, by decide, by decide, ?_, ?_, by decide, by decide,
    by decide, ?_⟩
  · intro j hj
    have hlen : j < walPairBytes.length := by simpa [walPairBytes] using hj
    simpa using bytesAlloc_cell_zero walPairBytes 1 walSeedMem (by simp [walSeedMem]) j hlen
  · refine ⟨by decide, by decide, rfl, rfl⟩
  · intro h
    exact absurd h (by decide)

theorem walChecksumAdmitted_alias :
    WalChecksumAdmitted false 1 0 8 walPairBytes (.ptr 2 0) ⟨0x11, 0x22⟩ 2 0
      walAliasMem := by
  refine ⟨by decide, rfl, by decide, by decide, ?_, ?_, by decide, by decide,
    by decide, ?_⟩
  · intro j hj
    have hlen : j < walPairBytes.length := by simpa [walPairBytes] using hj
    simpa using bytesAlloc_cell_zero walPairBytes 1 walAliasMem (by simp [walAliasMem]) j hlen
  · refine ⟨by decide, by decide, rfl, rfl⟩
  · intro h
    exact absurd h (by decide)

theorem walChecksumAdmitted_unrolled :
    WalChecksumAdmitted true 1 0 64 wal64Bytes (.ptr 0 0) ⟨0, 0⟩ 2 0
      walUnrolledMem := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, rfl, by decide,
    by decide, by decide, ?_⟩
  · intro j hj
    have hlen : j < wal64Bytes.length := by simpa [wal64Bytes, walPairBytes] using hj
    simpa using bytesAlloc_cell_zero wal64Bytes 1 walUnrolledMem (by simp [walUnrolledMem]) j hlen
  · intro h
    exact absurd h (by decide)

/-- The little-endian fold of the one-group witness. -/
theorem extend_pair_little :
    extend .little ⟨0, 0⟩ walPairBytes = ⟨0x03020100, 0x0A080604⟩ := by
  decide

/-- The big-endian fold of the one-group witness. -/
theorem extend_pair_big :
    extend .big ⟨0, 0⟩ walPairBytes = ⟨0x00010203, 0x0406080A⟩ := by
  decide

end Sealean.Sqlite.Wal
