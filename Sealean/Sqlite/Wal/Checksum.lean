/-
The canonical form of the emitted SQLite WAL checksum body.

`Sealean/Sqlite/Wal/Program.lean` emits `walChecksumProg` from the pinned
`c/sqlite/wal_pin.c` with a trusted reader. This module ties the emitted body
to a term written out of the shared source constructors, so the correctness
proof reasons over a small named surface and the kernel still checks that the
surface is the emitted program: `walChecksumBody_eq_prefix` is a `decide`d
equality between the emitted body and the same construction closed by the
statement the body actually carries after its two output stores.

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

/-- The swapped selector admits the same call; the swapped loop's own
reachability is established by its loop lemma. -/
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


/-! ## The u32 load bridge -/

/-- Four byte cells decode to the little-endian word they spell. -/
theorem u32_decode_bytes (b0 b1 b2 b3 : UInt8) :
    Chunk.decode .u32 [.byte b0, .byte b1, .byte b2, .byte b3]
      = .int (leWord [b0, b1, b2, b3]) := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  have hlt : b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) < 2 ^ 32 := by
    omega
  simp only [Chunk.decode, Chunk.decodeBytes, Chunk.interpret, Chunk.size_u32,
    Chunk.signed_u32, Bool.false_eq_true, ite_false, Val.normalize, Option.map_some,
    Int.mul_zero, Int.add_zero]
  have hcast : (↑b0.toNat + 256 * (↑b1.toNat + 256 * (↑b2.toNat + 256 * ↑b3.toNat)) : Int)
      = ↑(b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) := by
    push_cast
    rfl
  rw [hcast]
  have hltI : (↑(b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))) : Int)
      < (2 : Int) ^ 32 := by
    exact_mod_cast hlt
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hltI]
  have hL : b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat))
      = b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat := by
    omega
  rw [hL]
  simp [leWord, byteAt]

/-- A four-byte little-endian load of a block's cells is `leWord` of those
bytes, under the alignment and in-bounds facts the admission supplies. -/
theorem load_u32_eq_leWord {m : Mem} {b : Block} {blk : Alloc} {o : Offset}
    {d : Nat → UInt8}
    (hblk : m.blocks b = some blk)
    (hbound : o + 4 ≤ blk.size)
    (halign : o % 4 = 0)
    (hdata : ∀ i, i < 4 → blk.data (o + i) = .byte (d i)) :
    m.load .u32 b o = .ok (.int (leWord [d 0, d 1, d 2, d 3])) := by
  unfold Mem.load
  rw [hblk]
  dsimp only
  have h1 : ¬ o + Chunk.u32.size > blk.size := by
    rw [Chunk.size_u32]
    exact Nat.not_lt.mpr hbound
  have h2 : ¬ o % Chunk.u32.align ≠ 0 := by
    rw [Chunk.align_u32]
    intro h; exact h halign
  rw [if_neg h1, if_neg h2]
  have hcells : (List.range Chunk.u32.size).map (fun i => blk.data (o + i))
      = [.byte (d 0), .byte (d 1), .byte (d 2), .byte (d 3)] := by
    rw [Chunk.size_u32]
    have hrange : (List.range 4) = [0, 1, 2, 3] := by decide
    rw [hrange]
    simp only [List.map_cons, List.map_nil]
    rw [hdata 0 (by decide), hdata 1 (by decide), hdata 2 (by decide), hdata 3 (by decide)]
  rw [hcells]
  have hany : (([.byte (d 0), .byte (d 1), .byte (d 2), .byte (d 3)] : List MemVal).any
      (fun c => c == .undef)) = false := by
    simp
  rw [hany]
  simp only [Bool.false_eq_true, ite_false]
  rw [u32_decode_bytes]

/-! ## The u32 arithmetic bridge -/

theorem castVal_u32_self {a : Int} (h0 : 0 ≤ a) (h1 : a < 2 ^ 32) :
    castVal .u32 .u32 (.int a) = .ok (.int a) := by
  have h : Val.normalize 32 (Val.normalize 32 a) = a := by
    simp only [Val.normalize]
    rw [Int.emod_eq_of_lt h0 h1, Int.emod_eq_of_lt h0 h1]
  show Except.ok (Val.int (Val.normalize 32 (Val.normalize 32 a))) = Except.ok (Val.int a)
  rw [h]

theorem val_arith_band_u32 {a b : Int} :
    Val.arith .u32 .band (.int a) (.int b)
      = .ok (.int (Int.ofNat (Nat.land a.toNat b.toNat))) := rfl

theorem val_arith_add_u32 {a b : Int} :
    Val.arith .u32 .add (.int a) (.int b) = .ok (.int ((a + b) % 2 ^ 32)) := by
  show Except.ok (Val.int (Val.normalize 32
    (Val.normalize 32 a + Val.normalize 32 b))) =
    Except.ok (Val.int ((a + b) % 2 ^ 32))
  simp only [Val.normalize]
  rw [← Int.add_emod]

theorem val_arith_shl_u32 {a : Int} {k : Nat} (ha : 0 ≤ a) (ha' : a < 2 ^ 32)
    (hk : k < 32) :
    Val.arith .u32 .shl (.int a) (.int (k : Int))
      = .ok (.int ((a * 2 ^ k) % 2 ^ 32)) := by
  have htn : (Int.ofNat k).toNat = k := Int.toNat_natCast k
  have hif : ¬ (k ≥ 32) := by omega
  show (if (Int.ofNat k).toNat ≥ 32 then Except.error Fault.invalidShift
        else Except.ok (Val.int (Val.normalize 32
          (Val.normalize 32 a * 2 ^ (Int.ofNat k).toNat))))
      = Except.ok (Val.int ((a * 2 ^ k) % 2 ^ 32))
  rw [htn, if_neg hif]
  simp only [Val.normalize]
  rw [Int.emod_eq_of_lt ha ha']

theorem val_arith_shr_u32 {a : Int} {k : Nat} (ha : 0 ≤ a) (ha' : a < 2 ^ 32)
    (hk : k < 32) :
    Val.arith .u32 .shr (.int a) (.int (k : Int))
      = .ok (.int ((a / 2 ^ k) % 2 ^ 32)) := by
  have htn : (Int.ofNat k).toNat = k := Int.toNat_natCast k
  have hif : ¬ (k ≥ 32) := by omega
  show (if (Int.ofNat k).toNat ≥ 32 then Except.error Fault.invalidShift
        else Except.ok (Val.int (Val.normalize 32
          (Val.normalize 32 a / 2 ^ (Int.ofNat k).toNat))))
      = Except.ok (Val.int ((a / 2 ^ k) % 2 ^ 32))
  rw [htn, if_neg hif]
  simp only [Val.normalize]
  rw [Int.emod_eq_of_lt ha ha']

/-! ## The byteswap identity -/

/-- A mask of `r` low bits placed at bit `k` extracts exactly those bits. -/
theorem walLandShiftMask (a k r : Nat) :
    a &&& (((2 ^ r - 1) <<< k)) = (((a >>> k) &&& (2 ^ r - 1)) <<< k) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftLeft]
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  rw [Nat.testBit_two_pow_sub_one]
  by_cases hk : i ≥ k
  · have hsub : k + (i - k) = i := by omega
    simp [hk, hsub]
  · simp [hk]

/-- The four masked/shifted terms of the pinned `BYTESWAP32` expansion. -/
def walBswapNat (a : Nat) : Nat :=
  ((a &&& 255) <<< 24) + ((a &&& 0xFF00) <<< 8) +
    ((a &&& 0xFF0000) >>> 8) + ((a &&& 0xFF000000) >>> 24)

/-- The byte permutation, written as extracts. -/
def walBswapBytes (a : Nat) : Nat :=
  (a % 256) * 2 ^ 24 + (a / 256 % 256) * 2 ^ 16 +
    (a / 65536 % 256) * 2 ^ 8 + (a / 16777216 % 256)

theorem walBswapNat_eq_bytes (a : Nat) :
    walBswapNat a = walBswapBytes a := by
  unfold walBswapNat walBswapBytes
  rw [show a &&& 255 = a % 256 by
        rw [show (255 : Nat) = 2 ^ 8 - 1 by decide]
        exact Nat.and_two_pow_sub_one_eq_mod a 8]
  rw [show a &&& 0xFF00 = ((a / 256 % 256) <<< 8) by
        rw [show (0xFF00 : Nat) = (2 ^ 8 - 1) <<< 8 by decide]
        rw [walLandShiftMask a 8 8]
        rw [Nat.and_two_pow_sub_one_eq_mod]
        rw [Nat.shiftRight_eq_div_pow]]
  rw [show a &&& 0xFF0000 = ((a / 65536 % 256) <<< 16) by
        rw [show (0xFF0000 : Nat) = (2 ^ 8 - 1) <<< 16 by decide]
        rw [walLandShiftMask a 16 8]
        rw [Nat.and_two_pow_sub_one_eq_mod]
        rw [Nat.shiftRight_eq_div_pow]]
  rw [show a &&& 0xFF000000 = ((a / 16777216 % 256) <<< 24) by
        rw [show (0xFF000000 : Nat) = (2 ^ 8 - 1) <<< 24 by decide]
        rw [walLandShiftMask a 24 8]
        rw [Nat.and_two_pow_sub_one_eq_mod]
        rw [Nat.shiftRight_eq_div_pow]]
  rw [show ((a / 256 % 256) <<< 8) <<< 8 = (a / 256 % 256) <<< 16 by
        rw [← Nat.shiftLeft_add]]
  rw [show (((a / 65536 % 256) <<< 16) >>> 8) = (a / 65536 % 256) <<< 8 by
        rw [show (16 : Nat) = 8 + 8 by decide]
        rw [Nat.shiftLeft_add]
        rw [Nat.shiftLeft_shiftRight]]
  rw [show (((a / 16777216 % 256) <<< 24) >>> 24) = (a / 16777216 % 256) by
        rw [Nat.shiftLeft_shiftRight]]
  simp only [Nat.shiftLeft_eq]

/-- The low digit of the nested base-256 form. -/
theorem walExtract0 (b0 b1 b2 b3 : Nat) (h0 : b0 < 256) :
    (b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) % 256 = b0 := by
  rw [show b0 + 256 * (b1 + 256 * (b2 + 256 * b3))
        = b0 + (b1 + 256 * (b2 + 256 * b3)) * 256 by omega]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h0]

theorem walExtract1 (b0 b1 b2 b3 : Nat) (h0 : b0 < 256) (h1 : b1 < 256) :
    (b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) / 256 % 256 = b1 := by
  rw [show b0 + 256 * (b1 + 256 * (b2 + 256 * b3))
        = b0 + (b1 + 256 * (b2 + 256 * b3)) * 256 by omega]
  rw [Nat.add_mul_div_right b0 _ (by decide)]
  rw [Nat.div_eq_of_lt h0, Nat.zero_add]
  rw [show b1 + 256 * (b2 + 256 * b3) = b1 + (b2 + 256 * b3) * 256 by omega]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]

theorem walExtract2 (b0 b1 b2 b3 : Nat) (h0 : b0 < 256) (h1 : b1 < 256)
    (h2 : b2 < 256) :
    (b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) / 65536 % 256 = b2 := by
  rw [show b0 + 256 * (b1 + 256 * (b2 + 256 * b3))
        = (b0 + 256 * b1) + (b2 + 256 * b3) * 65536 by omega]
  rw [Nat.add_mul_div_right _ _ (by decide)]
  rw [Nat.div_eq_of_lt (by omega), Nat.zero_add]
  rw [show b2 + 256 * b3 = b2 + b3 * 256 by omega]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]

theorem walExtract3 (b0 b1 b2 b3 : Nat) (h0 : b0 < 256) (h1 : b1 < 256)
    (h2 : b2 < 256) (h3 : b3 < 256) :
    (b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) / 16777216 % 256 = b3 := by
  rw [show b0 + 256 * (b1 + 256 * (b2 + 256 * b3))
        = (b0 + 256 * b1 + 65536 * b2) + b3 * 16777216 by omega]
  rw [Nat.add_mul_div_right _ _ (by decide)]
  rw [Nat.div_eq_of_lt (by omega), Nat.zero_add]
  rw [Nat.mod_eq_of_lt h3]

/-- The four extracted bytes of a little-endian word are its big-endian word:
the byte pair the checksum reads in the two orders. -/
theorem walBswapBytes_leWord (b0 b1 b2 b3 : UInt8) :
    walBswapBytes (leWord [b0, b1, b2, b3]) = beWord [b0, b1, b2, b3] := by
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  have hL : leWord [b0, b1, b2, b3]
      = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) := by
    simp [leWord, byteAt]
    omega
  have hB : beWord [b0, b1, b2, b3]
      = b3.toNat + 256 * (b2.toNat + 256 * (b1.toNat + 256 * b0.toNat)) := by
    simp [beWord, byteAt]
    omega
  rw [hL, hB]
  unfold walBswapBytes
  rw [walExtract0 b0.toNat b1.toNat b2.toNat b3.toNat h0]
  rw [walExtract1 b0.toNat b1.toNat b2.toNat b3.toNat h0 h1]
  rw [walExtract2 b0.toNat b1.toNat b2.toNat b3.toNat h0 h1 h2]
  rw [walExtract3 b0.toNat b1.toNat b2.toNat b3.toNat h0 h1 h2 h3]
  rw [show (2 : Nat) ^ 8 = 256 by decide,
      show (2 : Nat) ^ 16 = 65536 by decide,
      show (2 : Nat) ^ 24 = 16777216 by decide]
  omega

/-- The masked/shifted byte swap of a little-endian word is its big-endian
word. -/
theorem walBswapNat_leWord (b0 b1 b2 b3 : UInt8) :
    walBswapNat (leWord [b0, b1, b2, b3]) = beWord [b0, b1, b2, b3] := by
  rw [walBswapNat_eq_bytes, walBswapBytes_leWord]


/-! ## The byteswap evaluation bridge -/

theorem castVal_u32_mod (a : Int) :
    castVal .u32 .u32 (.int a) = .ok (.int (a % 2 ^ 32)) := by
  have h : Val.normalize 32 (Val.normalize 32 a) = a % 2 ^ 32 := by
    simp only [Val.normalize]
    rw [Int.emod_emod]
  show Except.ok (Val.int (Val.normalize 32 (Val.normalize 32 a))) =
    Except.ok (Val.int (a % 2 ^ 32))
  rw [h]

theorem val_arith_shl_u32' (a : Int) {k : Nat} (hk : k < 32) :
    Val.arith .u32 .shl (.int a) (.int (k : Int))
      = .ok (.int (((a % 2 ^ 32) * 2 ^ k) % 2 ^ 32)) := by
  have htn : (Int.ofNat k).toNat = k := Int.toNat_natCast k
  have hif : ¬ (k ≥ 32) := by omega
  show (if (Int.ofNat k).toNat ≥ 32 then Except.error Fault.invalidShift
        else Except.ok (Val.int (Val.normalize 32
          (Val.normalize 32 a * 2 ^ (Int.ofNat k).toNat))))
      = Except.ok (Val.int (((a % 2 ^ 32) * 2 ^ k) % 2 ^ 32))
  rw [htn, if_neg hif]
  simp only [Val.normalize]

theorem val_arith_shr_u32' (a : Int) {k : Nat} (hk : k < 32) :
    Val.arith .u32 .shr (.int a) (.int (k : Int))
      = .ok (.int (((a % 2 ^ 32) / 2 ^ k) % 2 ^ 32)) := by
  have htn : (Int.ofNat k).toNat = k := Int.toNat_natCast k
  have hif : ¬ (k ≥ 32) := by omega
  show (if (Int.ofNat k).toNat ≥ 32 then Except.error Fault.invalidShift
        else Except.ok (Val.int (Val.normalize 32
          (Val.normalize 32 a / 2 ^ (Int.ofNat k).toNat))))
      = Except.ok (Val.int (((a % 2 ^ 32) / 2 ^ k) % 2 ^ 32))
  rw [htn, if_neg hif]
  simp only [Val.normalize]

theorem int_of_nat_lt_pow {m n : Nat} (h : m < 2 ^ n) :
    Int.ofNat m < (2 : Int) ^ n := by
  have hcast : (2 : Int) ^ n = ↑((2 : Nat) ^ n) := by push_cast; rfl
  rw [hcast]
  exact Int.ofNat_lt.mpr h

theorem natCast_ediv256 (m : Nat) :
    (↑m : Int) / (↑(256 : Nat) : Int) = ↑(m / 256) :=
  Int.ofNat_ediv_ofNat

theorem natCast_ediv16777216 (m : Nat) :
    (↑m : Int) / (↑(16777216 : Nat) : Int) = ↑(m / 16777216) :=
  Int.ofNat_ediv_ofNat

theorem walBswapInt (a : Nat) :
    ((((Int.ofNat (a.land 255) % 2 ^ 32 * 2 ^ 24 % 2 ^ 32 +
        Int.ofNat (a.land 65280) % 2 ^ 32 * 2 ^ 8 % 2 ^ 32) % 2 ^ 32 +
        Int.ofNat (a.land 16711680) % 2 ^ 32 / 2 ^ 8 % 2 ^ 32) % 2 ^ 32 +
        Int.ofNat (a.land 4278190080) % 2 ^ 32 / 2 ^ 24 % 2 ^ 32) % 2 ^ 32)
      = ↑(walBswapNat a) := by
  have b0 : a.land 255 ≤ 255 := by
    have h := Nat.and_lt_two_pow a (show (255 : Nat) < 2 ^ 8 by decide)
    rw [show (2 : Nat) ^ 8 = 256 by decide] at h
    show a &&& 255 ≤ 255
    exact Nat.le_of_lt_succ h
  have b1 : a.land 65280 ≤ 65280 := by
    show a &&& 65280 ≤ 65280
    exact Nat.and_le_right
  have b2 : a.land 16711680 ≤ 16711680 := by
    show a &&& 16711680 ≤ 16711680
    exact Nat.and_le_right
  have b3 : a.land 4278190080 ≤ 4278190080 := by
    show a &&& 4278190080 ≤ 4278190080
    exact Nat.and_le_right
  have n0 : 0 ≤ Int.ofNat (a.land 255) := Int.natCast_nonneg _
  have n1 : 0 ≤ Int.ofNat (a.land 65280) := Int.natCast_nonneg _
  have n2 : 0 ≤ Int.ofNat (a.land 16711680) := Int.natCast_nonneg _
  have n3 : 0 ≤ Int.ofNat (a.land 4278190080) := Int.natCast_nonneg _
  have hx0 : Int.ofNat (a.land 255) % (2 : Int) ^ 32 = Int.ofNat (a.land 255) :=
    Int.emod_eq_of_lt n0 (int_of_nat_lt_pow (by omega : a.land 255 < 2 ^ 32))
  have hx1 : Int.ofNat (a.land 65280) % (2 : Int) ^ 32 = Int.ofNat (a.land 65280) :=
    Int.emod_eq_of_lt n1 (int_of_nat_lt_pow (by omega : a.land 65280 < 2 ^ 32))
  have hx2 : Int.ofNat (a.land 16711680) % (2 : Int) ^ 32 = Int.ofNat (a.land 16711680) :=
    Int.emod_eq_of_lt n2 (int_of_nat_lt_pow (by omega : a.land 16711680 < 2 ^ 32))
  have hx3 : Int.ofNat (a.land 4278190080) % (2 : Int) ^ 32 =
      Int.ofNat (a.land 4278190080) :=
    Int.emod_eq_of_lt n3 (int_of_nat_lt_pow (by omega : a.land 4278190080 < 2 ^ 32))
  have hp0 : (Int.ofNat (a.land 255) * (2 : Int) ^ 24) % (2 : Int) ^ 32 =
      Int.ofNat (a.land 255) * (2 : Int) ^ 24 := by
    apply Int.emod_eq_of_lt
    · exact Int.mul_nonneg n0 (by decide)
    · apply int_of_nat_lt_pow
      rw [show (2 : Nat) ^ 24 = 16777216 by decide, show (2 : Nat) ^ 32 = 4294967296 by decide]
      omega
  have hp1 : (Int.ofNat (a.land 65280) * (2 : Int) ^ 8) % (2 : Int) ^ 32 =
      Int.ofNat (a.land 65280) * (2 : Int) ^ 8 := by
    apply Int.emod_eq_of_lt
    · exact Int.mul_nonneg n1 (by decide)
    · apply int_of_nat_lt_pow
      rw [show (2 : Nat) ^ 8 = 256 by decide, show (2 : Nat) ^ 32 = 4294967296 by decide]
      omega
  have hq2 : (Int.ofNat (a.land 16711680) / (2 : Int) ^ 8) % (2 : Int) ^ 32 =
      Int.ofNat (a.land 16711680) / (2 : Int) ^ 8 := by
    apply Int.emod_eq_of_lt
    · exact Int.ediv_nonneg n2 (by decide)
    · apply int_of_nat_lt_pow
      rw [show (2 : Nat) ^ 8 = 256 by decide, show (2 : Nat) ^ 32 = 4294967296 by decide]
      omega
  have hq3 : (Int.ofNat (a.land 4278190080) / (2 : Int) ^ 24) % (2 : Int) ^ 32 =
      Int.ofNat (a.land 4278190080) / (2 : Int) ^ 24 := by
    apply Int.emod_eq_of_lt
    · exact Int.ediv_nonneg n3 (by decide)
    · apply int_of_nat_lt_pow
      rw [show (2 : Nat) ^ 24 = 16777216 by decide, show (2 : Nat) ^ 32 = 4294967296 by decide]
      omega
  have hs1 : (Int.ofNat (a.land 255) * (2 : Int) ^ 24 +
      Int.ofNat (a.land 65280) * (2 : Int) ^ 8) % (2 : Int) ^ 32 =
      Int.ofNat (a.land 255) * (2 : Int) ^ 24 +
        Int.ofNat (a.land 65280) * (2 : Int) ^ 8 := by
    apply Int.emod_eq_of_lt
    · exact Int.add_nonneg (Int.mul_nonneg n0 (by decide)) (Int.mul_nonneg n1 (by decide))
    · apply int_of_nat_lt_pow
      rw [show (2 : Nat) ^ 8 = 256 by decide, show (2 : Nat) ^ 24 = 16777216 by decide,
        show (2 : Nat) ^ 32 = 4294967296 by decide]
      omega
  have hs2 : (Int.ofNat (a.land 255) * (2 : Int) ^ 24 +
      Int.ofNat (a.land 65280) * (2 : Int) ^ 8 +
      Int.ofNat (a.land 16711680) / (2 : Int) ^ 8) % (2 : Int) ^ 32 =
      Int.ofNat (a.land 255) * (2 : Int) ^ 24 +
        Int.ofNat (a.land 65280) * (2 : Int) ^ 8 +
        Int.ofNat (a.land 16711680) / (2 : Int) ^ 8 := by
    apply Int.emod_eq_of_lt
    · exact Int.add_nonneg (Int.add_nonneg (Int.mul_nonneg n0 (by decide))
        (Int.mul_nonneg n1 (by decide))) (Int.ediv_nonneg n2 (by decide))
    · apply int_of_nat_lt_pow
      rw [show (2 : Nat) ^ 8 = 256 by decide, show (2 : Nat) ^ 24 = 16777216 by decide,
        show (2 : Nat) ^ 32 = 4294967296 by decide]
      omega
  have hs3 : (Int.ofNat (a.land 255) * (2 : Int) ^ 24 +
      Int.ofNat (a.land 65280) * (2 : Int) ^ 8 +
      Int.ofNat (a.land 16711680) / (2 : Int) ^ 8 +
      Int.ofNat (a.land 4278190080) / (2 : Int) ^ 24) % (2 : Int) ^ 32 =
      Int.ofNat (a.land 255) * (2 : Int) ^ 24 +
        Int.ofNat (a.land 65280) * (2 : Int) ^ 8 +
        Int.ofNat (a.land 16711680) / (2 : Int) ^ 8 +
        Int.ofNat (a.land 4278190080) / (2 : Int) ^ 24 := by
    apply Int.emod_eq_of_lt
    · exact Int.add_nonneg (Int.add_nonneg (Int.add_nonneg
        (Int.mul_nonneg n0 (by decide)) (Int.mul_nonneg n1 (by decide)))
        (Int.ediv_nonneg n2 (by decide))) (Int.ediv_nonneg n3 (by decide))
    · apply int_of_nat_lt_pow
      rw [show (2 : Nat) ^ 8 = 256 by decide, show (2 : Nat) ^ 24 = 16777216 by decide,
        show (2 : Nat) ^ 32 = 4294967296 by decide]
      omega
  rw [hx0, hp0, hx1, hp1, hs1, hx2, hq2, hs2, hx3, hq3, hs3]
  rw [show (2 : Int) ^ 8 = 256 by decide, show (2 : Int) ^ 24 = 16777216 by decide]
  rw [show (16777216 : Int) = ↑(16777216 : Nat) by rfl,
      show (256 : Int) = ↑(256 : Nat) by rfl]
  simp only [Int.ofNat_eq_natCast]
  rw [← Int.natCast_mul (a.land 255) 16777216]
  rw [← Int.natCast_mul (a.land 65280) 256]
  rw [natCast_ediv256 (a.land 16711680)]
  rw [natCast_ediv16777216 (a.land 4278190080)]
  rw [← Int.natCast_add, ← Int.natCast_add, ← Int.natCast_add]
  unfold walBswapNat
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [show (2 : Nat) ^ 24 = 16777216 by decide,
      show (2 : Nat) ^ 8 = 256 by decide]
  rfl

theorem byteswap32_eval {env : Env} {m : Mem} {x : SExpr} {L : Int}
    (hx : Sealean.C.Source.evalExpr env m x = .ok (.int L)) (hxty : x.ty = .u32)
    (h0 : 0 ≤ L) (h1 : L < 2 ^ 32) :
    Sealean.C.Source.evalExpr env m (bswap32 x) = .ok (.int (walBswapNat L.toNat)) := by
  have h255 : castVal .int .u32 (.int (↑(255 : Nat))) = .ok (.int (↑(255 : Nat))) := rfl
  have h65280 : castVal .int .u32 (.int (↑(65280 : Nat))) = .ok (.int (↑(65280 : Nat))) := rfl
  have h16711680 : castVal .int .u32 (.int (↑(16711680 : Nat))) =
      .ok (.int (↑(16711680 : Nat))) := rfl
  have h4278190080 : castVal .u32 .u32 (.int (↑(4278190080 : Nat))) =
      .ok (.int (↑(4278190080 : Nat))) := rfl
  have h24 : castVal .int .int (.int (↑(24 : Nat))) = .ok (.int (↑(24 : Nat))) := rfl
  have h8 : castVal .int .int (.int (↑(8 : Nat))) = .ok (.int (↑(8 : Nat))) := rfl
  have hpromote : STy.promote .int = .int := rfl
  have hL : L % 2 ^ 32 = L := Int.emod_eq_of_lt h0 h1
  simp only [SExpr.ty] at hxty
  simp only [bswap32, Sealean.C.Source.evalExpr, hx, hxty, SExpr.ty, hpromote, STy.target, arithOpToVal, shiftOpToVal,
    castVal_u32_mod, val_arith_band_u32, val_arith_add_u32,
    val_arith_shl_u32' _ (k := 24) (by decide),
    val_arith_shl_u32' _ (k := 8) (by decide),
    val_arith_shr_u32' _ (k := 8) (by decide),
    val_arith_shr_u32' _ (k := 24) (by decide),
    h255, h65280, h16711680, h4278190080, h24, h8, hL]
  simp only [Int.toNat_natCast, Int.emod_emod]
  rw [walBswapInt]


/-! ## The loop guard and the fold step -/

theorem evalCond_ptrCmp_lt {env : Env} {m : Mem} {aBlock : Block} {o1 o2 : Offset}
    (h1 : env "aData" = some (.ptr aBlock o1))
    (h2 : env "aEnd" = some (.ptr aBlock o2)) :
    Sealean.C.Source.evalCond env m (.ptrCmp .lt (.var "aData" (.ptr .u32)) (.var "aEnd" (.ptr .u32)))
      = .ok (decide (o1 < o2)) := by
  simp only [Sealean.C.Source.evalCond, Sealean.C.Source.evalExpr, h1, h2, pointerOrder, Val.truthy]
  by_cases h : o1 < o2
  · simp [h]
  · simp [h]

theorem extend_take_step {order : ByteOrder} {seed : Checksum} {bs : Bytes} {k : Nat}
    (hle : 8 * k ≤ bs.length) :
    extend order seed (bs.take (8 * k + 8)) =
      extend order (extend order seed (bs.take (8 * k)))
        (List.take 8 (bs.drop (8 * k))) := by
  rw [show 8 * k + 8 = 8 * k + 8 by rfl, List.take_add]
  rw [extend_append]
  rw [List.length_take, Nat.min_eq_left hle]
  omega

/-! ## Byte-list bridges -/

theorem byteAt_getD (bs : Bytes) (i : Nat) : byteAt bs i = (bs.getD i 0).toNat := by
  induction bs generalizing i with
  | nil => rfl
  | cons b rest ih =>
      cases i with
      | zero => rfl
      | succ i => exact ih i

theorem walByteAt_getD (bs : Bytes) (i : Nat) (hi : i < bs.length) :
    byteAt bs i = (bs.getD i 0).toNat := byteAt_getD bs i

theorem byteAt_lt_256 (bs : Bytes) (i : Nat) : byteAt bs i < 256 := by
  induction bs generalizing i with
  | nil => exact Nat.zero_lt_succ 255
  | cons b rest ih =>
      cases i with
      | zero => exact b.toNat_lt
      | succ i => exact ih i

theorem walByteAt_take (bs : Bytes) (n i : Nat) (hi : i < n) :
    byteAt (bs.take n) i = byteAt bs i := by
  induction bs generalizing n i with
  | nil =>
      cases n with
      | zero => omega
      | succ n => rfl
  | cons b rest ih =>
      cases n with
      | zero => omega
      | succ n =>
          cases i with
          | zero => rfl
          | succ i =>
              simp only [List.take_succ_cons]
              exact ih n i (by omega)

theorem byteAt_drop_one (bs : Bytes) (i : Nat) :
    byteAt (bs.drop 1) i = byteAt bs (i + 1) := by
  cases bs with
  | nil => rfl
  | cons b rest => rfl

theorem walByteAt_drop (bs : Bytes) (o i : Nat) :
    byteAt (bs.drop o) i = byteAt bs (o + i) := by
  induction o generalizing bs i with
  | zero => simp [byteAt]
  | succ o ih =>
      have h1 : bs.drop (o + 1) = (bs.drop 1).drop o := by
        rw [List.drop_drop, show 1 + o = o + 1 by omega]
      rw [h1, ih (bs.drop 1) i, byteAt_drop_one]
      congr 1
      omega

theorem byteAt_take8_drop (bs : Bytes) (o i : Nat) (hi : i < 8) :
    byteAt (List.take 8 (bs.drop o)) i = (bs.getD (o + i) 0).toNat := by
  rw [walByteAt_take _ 8 _ hi, walByteAt_drop]
  exact byteAt_getD bs (o + i)

theorem leWord_take8_drop (bs : Bytes) (o : Nat) :
    leWord (List.take 8 (bs.drop o)) =
      leWord [bs.getD o 0, bs.getD (o + 1) 0, bs.getD (o + 2) 0,
        bs.getD (o + 3) 0] := by
  unfold leWord
  rw [byteAt_take8_drop bs o 0 (by decide), byteAt_take8_drop bs o 1 (by decide),
    byteAt_take8_drop bs o 2 (by decide), byteAt_take8_drop bs o 3 (by decide)]
  simp [byteAt]

theorem beWord_take8_drop (bs : Bytes) (o : Nat) :
    beWord (List.take 8 (bs.drop o)) =
      beWord [bs.getD o 0, bs.getD (o + 1) 0, bs.getD (o + 2) 0,
        bs.getD (o + 3) 0] := by
  unfold beWord
  rw [byteAt_take8_drop bs o 0 (by decide), byteAt_take8_drop bs o 1 (by decide),
    byteAt_take8_drop bs o 2 (by decide), byteAt_take8_drop bs o 3 (by decide)]
  simp [byteAt]

theorem byteAt_drop4_take8_drop (bs : Bytes) (o i : Nat) (hi : i < 4) :
    byteAt (List.drop 4 (List.take 8 (bs.drop o))) i = (bs.getD (o + 4 + i) 0).toNat := by
  rw [walByteAt_drop, walByteAt_take _ 8 _ (by omega), walByteAt_drop, byteAt_getD]
  rw [show o + (4 + i) = o + 4 + i by omega]

theorem leWord_drop4_take8_drop (bs : Bytes) (o : Nat) :
    leWord (List.drop 4 (List.take 8 (bs.drop o))) =
      leWord [bs.getD (o + 4) 0, bs.getD (o + 5) 0, bs.getD (o + 6) 0,
        bs.getD (o + 7) 0] := by
  unfold leWord
  rw [byteAt_drop4_take8_drop bs o 0 (by decide),
    byteAt_drop4_take8_drop bs o 1 (by decide),
    byteAt_drop4_take8_drop bs o 2 (by decide),
    byteAt_drop4_take8_drop bs o 3 (by decide)]
  rw [show o + 4 + 0 = o + 4 by omega, show o + 4 + 1 = o + 5 by omega,
    show o + 4 + 2 = o + 6 by omega, show o + 4 + 3 = o + 7 by omega]
  simp [byteAt]

theorem beWord_drop4_take8_drop (bs : Bytes) (o : Nat) :
    beWord (List.drop 4 (List.take 8 (bs.drop o))) =
      beWord [bs.getD (o + 4) 0, bs.getD (o + 5) 0, bs.getD (o + 6) 0,
        bs.getD (o + 7) 0] := by
  unfold beWord
  rw [byteAt_drop4_take8_drop bs o 0 (by decide),
    byteAt_drop4_take8_drop bs o 1 (by decide),
    byteAt_drop4_take8_drop bs o 2 (by decide),
    byteAt_drop4_take8_drop bs o 3 (by decide)]
  rw [show o + 4 + 0 = o + 4 by omega, show o + 4 + 1 = o + 5 by omega,
    show o + 4 + 2 = o + 6 by omega, show o + 4 + 3 = o + 7 by omega]
  simp [byteAt]

theorem leWord_lt (bs : Bytes) : leWord bs < 2 ^ 32 := by
  have h0 := byteAt_lt_256 bs 0
  have h1 := byteAt_lt_256 bs 1
  have h2 := byteAt_lt_256 bs 2
  have h3 := byteAt_lt_256 bs 3
  unfold leWord
  omega

theorem beWord_lt (bs : Bytes) : beWord bs < 2 ^ 32 := by
  have h0 := byteAt_lt_256 bs 0
  have h1 := byteAt_lt_256 bs 1
  have h2 := byteAt_lt_256 bs 2
  have h3 := byteAt_lt_256 bs 3
  unfold beWord
  omega

theorem walBswapNat_take8 (bs : Bytes) (o : Nat) :
    walBswapNat (leWord (List.take 8 (bs.drop o))) =
      beWord (List.take 8 (bs.drop o)) := by
  rw [leWord_take8_drop]
  rw [walBswapNat_leWord]
  rw [← beWord_take8_drop]

theorem walBswapNat_drop4 (bs : Bytes) (o : Nat) :
    walBswapNat (leWord (List.drop 4 (List.take 8 (bs.drop o)))) =
      beWord (List.drop 4 (List.take 8 (bs.drop o))) := by
  rw [leWord_drop4_take8_drop]
  rw [walBswapNat_leWord]
  rw [← beWord_drop4_take8_drop]

/-! ## The pair's two loads at a group boundary -/

theorem plainLoads {m : Mem} {aBlock : Block} {blk : Alloc} {aOff : Nat} {bytes : Bytes}
    (hblk : m.blocks aBlock = some blk) (halign : aOff % 4 = 0)
    (hdata : ∀ i, i < bytes.length → blk.data (aOff + i) = .byte (bytes.getD i 0))
    (hbound : aOff + bytes.length ≤ blk.size) :
    ∀ j, 8 * j + 8 ≤ bytes.length →
      m.load .u32 aBlock (aOff + 8 * j) =
        .ok (.int (leWord (List.take 8 (bytes.drop (8 * j))))) ∧
      m.load .u32 aBlock (aOff + 8 * j + 4) =
        .ok (.int (leWord (List.drop 4 (List.take 8 (bytes.drop (8 * j)))))) := by
  intro j hj
  have hal : (aOff + 8 * j) % 4 = 0 := by
    have h8 : (8 * j) % 4 = 0 := Nat.mod_eq_zero_of_dvd ⟨2 * j, by omega⟩
    rw [Nat.add_mod, halign, h8]
  have hal4 : (aOff + 8 * j + 4) % 4 = 0 := by
    rw [Nat.add_mod, hal, show 4 % 4 = 0 by decide]
  have hd0 : ∀ i, i < 4 → blk.data ((aOff + 8 * j) + i) = .byte (bytes.getD (8 * j + i) 0) := by
    intro i hi
    have hlt : 8 * j + i < bytes.length := by omega
    rw [show (aOff + 8 * j) + i = aOff + (8 * j + i) by omega]
    exact hdata (8 * j + i) hlt
  have hd1 : ∀ i, i < 4 → blk.data ((aOff + 8 * j + 4) + i) =
      .byte (bytes.getD (8 * j + 4 + i) 0) := by
    intro i hi
    have hlt : 8 * j + 4 + i < bytes.length := by omega
    rw [show (aOff + 8 * j + 4) + i = aOff + (8 * j + 4 + i) by omega]
    exact hdata (8 * j + 4 + i) hlt
  have h4 : 8 * j + 4 ≤ bytes.length :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 8) (8 * j)) hj
  have hb0 : (aOff + 8 * j) + 4 ≤ blk.size := by
    rw [Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left h4 aOff) hbound
  have hb1 : (aOff + 8 * j + 4) + 4 ≤ blk.size := by
    rw [show (aOff + 8 * j + 4) + 4 = aOff + (8 * j + 8) by
      rw [Nat.add_assoc, Nat.add_assoc]]
    exact Nat.le_trans (Nat.add_le_add_left hj aOff) hbound
  have hL0 := load_u32_eq_leWord (d := fun i => bytes.getD (8 * j + i) 0) hblk
    (o := aOff + 8 * j) hb0 hal hd0
  have hL1 := load_u32_eq_leWord (d := fun i => bytes.getD (8 * j + 4 + i) 0) hblk
    (o := aOff + 8 * j + 4) hb1 hal4 hd1
  refine ⟨?_, ?_⟩
  · rw [hL0, leWord_take8_drop bytes (8 * j)]
    simp
  · rw [hL1, leWord_drop4_take8_drop bytes (8 * j)]

/-! ## The final environment of one pair iteration -/

theorem int_add_emod_mod (a b : Int) :
    (a + b % 2 ^ 32) % 2 ^ 32 = (a + b) % 2 ^ 32 := by
  have h1 : (a + b % 2 ^ 32) % 2 ^ 32 = (a % 2 ^ 32 + b % 2 ^ 32) % 2 ^ 32 := by
    rw [Int.add_emod, Int.emod_emod]
  have h2 : (a + b) % 2 ^ 32 = (a % 2 ^ 32 + b % 2 ^ 32) % 2 ^ 32 :=
    Int.add_emod a b (2 ^ 32)
  rw [h1, h2]

theorem env_update_same (env : Env) (x : VarName) (v : Val) :
    (Env.update env x v) x = some v := by
  simp [Env.update]

theorem env_update_ne {env : Env} {x y : VarName} (h : x ≠ y) (v : Val) :
    (Env.update env x v) y = env y := by
  simp [Env.update, Ne.symm h]

/-- The exact final environment of one iteration of the ordinary pair body:
the six assignments write `tmp`, `aData`, `s1`, `tmp`, `aData`, `s2` in that
order. -/
def plainEnvAfter (env : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (s : Checksum) (j : Nat) : Env :=
  let g := List.take 8 (bytes.drop (8 * j))
  let a' := ((s.a : Int) + ((groupWords order g).1 : Int) + (s.b : Int)) % 2 ^ 32
  Env.update (Env.update (Env.update (Env.update (Env.update (Env.update env
    "tmp" (.int ((groupWords order g).1 : Int)))
    "aData" (.ptr aBlock (aOff + 8 * j + 4)))
    "s1" (.int a'))
    "tmp" (.int ((groupWords order g).2 : Int)))
    "aData" (.ptr aBlock (aOff + 8 * (j + 1))))
    "s2" (.int (((s.b : Int) + ((groupWords order g).2 : Int) + a') % 2 ^ 32))

theorem plainEnvAfter_s1 (env : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (s : Checksum) (j : Nat) :
    plainEnvAfter env aBlock aOff bytes order s j "s1" =
      some (.int (((s.a : Int) + ((groupWords order
        (List.take 8 (bytes.drop (8 * j)))).1 : Int) + (s.b : Int)) % 2 ^ 32)) := by
  simp [plainEnvAfter, Env.update]

theorem plainEnvAfter_s2 (env : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (s : Checksum) (j : Nat) :
    plainEnvAfter env aBlock aOff bytes order s j "s2" =
      some (.int (((s.b : Int) + ((groupWords order
        (List.take 8 (bytes.drop (8 * j)))).2 : Int) +
        (((s.a : Int) + ((groupWords order
          (List.take 8 (bytes.drop (8 * j)))).1 : Int) + (s.b : Int)) % 2 ^ 32))
        % 2 ^ 32)) := by
  simp [plainEnvAfter, Env.update]

theorem plainEnvAfter_aData (env : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (s : Checksum) (j : Nat) :
    plainEnvAfter env aBlock aOff bytes order s j "aData" =
      some (.ptr aBlock (aOff + 8 * (j + 1))) := by
  simp [plainEnvAfter, Env.update]

theorem plainEnvAfter_tmp (env : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (s : Checksum) (j : Nat) :
    plainEnvAfter env aBlock aOff bytes order s j "tmp" =
      some (.int ((groupWords order (List.take 8 (bytes.drop (8 * j)))).2 : Int)) := by
  simp [plainEnvAfter, Env.update]

theorem plainEnvAfter_other (env : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (s : Checksum) (j : Nat) {y : VarName}
    (h1 : y ≠ "tmp") (h2 : y ≠ "aData") (h3 : y ≠ "s1") (h4 : y ≠ "s2") :
    plainEnvAfter env aBlock aOff bytes order s j y = env y := by
  simp [plainEnvAfter, Env.update, h1, h2, h3, h4]

/-! ## Expression evaluation of the body statements -/

theorem ptrAdd_zero {m : Mem} {b : Block} {blk : Alloc} {o : Nat}
    (hblk : m.blocks b = some blk) (ho : o ≤ blk.size) :
    m.ptrAdd (.ptr b o) 0 = .ok (.ptr b o) := by
  have hnon : ¬ ((o : Int) + 0) < 0 := by omega
  have hto : ((o : Int) + 0).toNat = o := by
    rw [show (o : Int) + 0 = (o : Int) by omega, Int.toNat_natCast]
  simp only [Mem.ptrAdd, hblk]
  rw [if_neg hnon, if_pos (by rw [hto]; exact ho), hto]

theorem ptrAdd_nat {m : Mem} {b : Block} {blk : Alloc} {o k : Nat}
    (hblk : m.blocks b = some blk) (h : o + k ≤ blk.size) :
    m.ptrAdd (.ptr b o) (k : Int) = .ok (.ptr b (o + k)) := by
  have hcast : ((o : Int) + (k : Int)) = ((o + k : Nat) : Int) := by omega
  have hnon : ¬ ((o : Int) + (k : Int)) < 0 := by omega
  have hto : ((o : Int) + (k : Int)).toNat = o + k := by
    rw [hcast, Int.toNat_natCast]
  simp only [Mem.ptrAdd, hblk]
  rw [if_neg hnon, if_pos (by rw [hto]; exact h), hto]

theorem pairLoad0Eval {env : Env} {m : Mem} {aBlock : Block} {blk : Alloc} {o : Nat}
    {L : Int} (hblk : m.blocks aBlock = some blk) (ho : o ≤ blk.size)
    (hdata : env "aData" = some (.ptr aBlock o))
    (hload : m.load .u32 aBlock o = .ok (.int L)) :
    Sealean.C.Source.evalExpr env m dataWord0 = .ok (.int L) := by
  simp only [dataWord0, Sealean.C.Source.evalExpr, hdata]
  rw [show ((SExpr.num 0 STy.int).ty.target.interpret ((0 : Nat) : Int) * ↑STy.u32.target.sizeOf) = (0 : Int) by
    decide]
  rw [ptrAdd_zero hblk ho]
  simp [Chunk.ofTy?, STy.target, hload]

theorem pairLoad1Eval {env : Env} {m : Mem} {aBlock : Block} {blk : Alloc} {o : Nat}
    {L : Int} (hblk : m.blocks aBlock = some blk) (ho : o + 4 ≤ blk.size)
    (hdata : env "aData" = some (.ptr aBlock o))
    (hload : m.load .u32 aBlock (o + 4) = .ok (.int L)) :
    Sealean.C.Source.evalExpr env m dataWord1 = .ok (.int L) := by
  simp only [dataWord1, Sealean.C.Source.evalExpr, hdata]
  rw [show ((SExpr.num 1 STy.int).ty.target.interpret ((1 : Nat) : Int) * ↑STy.u32.target.sizeOf) = ((4 : Nat) : Int) by
    decide]
  rw [ptrAdd_nat hblk ho]
  simp [Chunk.ofTy?, STy.target, hload]

theorem pairIncEval {env : Env} {m : Mem} {aBlock : Block} {blk : Alloc} {o : Nat}
    (hblk : m.blocks aBlock = some blk) (ho : o + 4 ≤ blk.size)
    (hdata : env "aData" = some (.ptr aBlock o)) :
    Sealean.C.Source.evalExpr env m
      (.addrOfIndex (.var "aData" (.ptr .u32)) (.num 1 .int) (.ptr .u32))
      = .ok (.ptr aBlock (o + 4)) := by
  simp only [Sealean.C.Source.evalExpr, hdata]
  rw [show ((SExpr.num 1 STy.int).ty.target.interpret ((1 : Nat) : Int) * ↑STy.u32.target.sizeOf) = ((4 : Nat) : Int) by
    decide]
  rw [ptrAdd_nat hblk ho]

theorem swapIncEval {env : Env} {m : Mem} {aBlock : Block} {blk : Alloc} {o : Nat}
    (hblk : m.blocks aBlock = some blk) (ho : o + 8 ≤ blk.size)
    (hdata : env "aData" = some (.ptr aBlock o)) :
    Sealean.C.Source.evalExpr env m
      (.addrOfIndex (.var "aData" (.ptr .u32)) (.num 2 .int) (.ptr .u32))
      = .ok (.ptr aBlock (o + 8)) := by
  simp only [Sealean.C.Source.evalExpr, hdata]
  rw [show ((SExpr.num 2 STy.int).ty.target.interpret ((2 : Nat) : Int) * ↑STy.u32.target.sizeOf) = ((8 : Nat) : Int) by
    decide]
  rw [ptrAdd_nat hblk ho]

theorem evalExpr_s1_add {env : Env} {m : Mem} {X : SExpr} {sa sb w : Int}
    (hs1 : env "s1" = some (.int sa)) (hs2 : env "s2" = some (.int sb))
    (hX : Sealean.C.Source.evalExpr env m X = .ok (.int w)) (hXty : X.ty = .u32)
    (ha0 : 0 ≤ sa) (ha1 : sa < 2 ^ 32) (hb0 : 0 ≤ sb) (hb1 : sb < 2 ^ 32)
    (hw0 : 0 ≤ w) (hw1 : w < 2 ^ 32) :
    Sealean.C.Source.evalExpr env m
      (.arith .add (.var "s1" .u32) (.arith .add X (.var "s2" .u32) .u32) .u32)
      = .ok (.int ((sa + w + sb) % 2 ^ 32)) := by
  simp only [Sealean.C.Source.evalExpr, hs1, hs2, hX]
  rw [hXty]
  simp only [SExpr.ty, STy.target, arithOpToVal, castVal_u32_mod, val_arith_add_u32]
  rw [Int.emod_emod]
  rw [Int.emod_eq_of_lt ha0 ha1, Int.emod_eq_of_lt hb0 hb1,
    Int.emod_eq_of_lt hw0 hw1]
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  rw [Int.add_assoc]

theorem evalExpr_s2_add {env : Env} {m : Mem} {X : SExpr} {sb sx w : Int}
    (hs2 : env "s2" = some (.int sb)) (hs1 : env "s1" = some (.int sx))
    (hX : Sealean.C.Source.evalExpr env m X = .ok (.int w)) (hXty : X.ty = .u32)
    (ha0 : 0 ≤ sb) (ha1 : sb < 2 ^ 32) (hb0 : 0 ≤ sx) (hb1 : sx < 2 ^ 32)
    (hw0 : 0 ≤ w) (hw1 : w < 2 ^ 32) :
    Sealean.C.Source.evalExpr env m
      (.arith .add (.var "s2" .u32) (.arith .add X (.var "s1" .u32) .u32) .u32)
      = .ok (.int ((sb + w + sx) % 2 ^ 32)) := by
  simp only [Sealean.C.Source.evalExpr, hs2, hs1, hX]
  rw [hXty]
  simp only [SExpr.ty, STy.target, arithOpToVal, castVal_u32_mod, val_arith_add_u32]
  rw [Int.emod_emod]
  rw [Int.emod_eq_of_lt ha0 ha1, Int.emod_eq_of_lt hb0 hb1,
    Int.emod_eq_of_lt hw0 hw1]
  rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
  rw [Int.add_assoc]

theorem bswapWordEval {env : Env} {m : Mem} {X : SExpr} {w : Int}
    (hX : Sealean.C.Source.evalExpr env m X = .ok (.int w)) (hXty : X.ty = .u32)
    (hw0 : 0 ≤ w) (hw1 : w < 2 ^ 32) :
    Sealean.C.Source.evalExpr env m (bswap32 X) = .ok (.int (walBswapNat w.toNat)) :=
  byteswap32_eval hX hXty hw0 hw1

/-! ## One iteration of the ordinary native pair body -/

theorem plainStep {p : Program} {rt : STy} {env : Env} {K : SCont}
    {m : Mem} {aBlock : Block} {blk : Alloc} {aOff : Nat}
    {bytes : Bytes} {order : ByteOrder} {s : Checksum} {j : Nat}
    (hblk : m.blocks aBlock = some blk)
    (hbound : aOff + 8 * j + 8 ≤ blk.size)
    (h0 : m.load .u32 aBlock (aOff + 8 * j) =
            .ok (.int (leWord (List.take 8 (bytes.drop (8 * j))))))
    (h1 : m.load .u32 aBlock (aOff + 8 * j + 4) =
            .ok (.int (leWord (List.drop 4 (List.take 8 (bytes.drop (8 * j)))))))
    (hdata : env "aData" = some (.ptr aBlock (aOff + 8 * j)))
    (hs1 : env "s1" = some (.int (s.a : Int)))
    (hs2 : env "s2" = some (.int (s.b : Int)))
    (ha : (s.a : Int) < 2 ^ 32) (hb : (s.b : Int) < 2 ^ 32)
    (horder : order = .little) :
    SRunN ⟨env, m, p, rt, pairBody, K⟩ 12
      (.step ⟨plainEnvAfter env aBlock aOff bytes order s j, m, p, rt, .skip, K⟩) := by
  subst horder
  let g : Bytes := List.take 8 (bytes.drop (8 * j))
  let w0 : Int := ((groupWords .little g).1 : Int)
  let w1 : Int := ((groupWords .little g).2 : Int)
  let a1 : Int := ((s.a : Int) + w0 + (s.b : Int)) % 2 ^ 32
  let b1 : Int := ((s.b : Int) + w1 + a1) % 2 ^ 32
  let e1 : Env := Env.update env "tmp" (.int w0)
  let e2 : Env := Env.update e1 "aData" (.ptr aBlock (aOff + 8 * j + 4))
  let e3 : Env := Env.update e2 "s1" (.int a1)
  let e4 : Env := Env.update e3 "tmp" (.int w1)
  let e5 : Env := Env.update e4 "aData" (.ptr aBlock (aOff + 8 * (j + 1)))
  let e6 : Env := Env.update e5 "s2" (.int b1)
  let r1 : SStmt := .seq pairInc (.seq pairS1 (.seq pairLoad (.seq pairInc (.seq pairS2 .skip))))
  let r2 : SStmt := .seq pairS1 (.seq pairLoad (.seq pairInc (.seq pairS2 .skip)))
  let r3 : SStmt := .seq pairLoad (.seq pairInc (.seq pairS2 .skip))
  let r4 : SStmt := .seq pairInc (.seq pairS2 .skip)
  let r5 : SStmt := .seq pairS2 .skip
  have hw0n : 0 ≤ w0 := by
    show (0 : Int) ≤ ((groupWords .little g).1 : Int)
    exact Int.natCast_nonneg _
  have hw0l : w0 < 2 ^ 32 := by
    show ((groupWords .little g).1 : Int) < (2 : Int) ^ 32
    exact int_of_nat_lt_pow (leWord_lt g)
  have hw1n : 0 ≤ w1 := by
    show (0 : Int) ≤ ((groupWords .little g).2 : Int)
    exact Int.natCast_nonneg _
  have hw1l : w1 < 2 ^ 32 := by
    show ((groupWords .little g).2 : Int) < (2 : Int) ^ 32
    exact int_of_nat_lt_pow (leWord_lt (List.drop 4 g))
  have ha1n : 0 ≤ a1 := by
    show 0 ≤ ((s.a : Int) + w0 + (s.b : Int)) % 2 ^ 32
    exact Int.emod_nonneg _ (by decide)
  have ha1l : a1 < 2 ^ 32 := by
    show ((s.a : Int) + w0 + (s.b : Int)) % 2 ^ 32 < 2 ^ 32
    exact Int.emod_lt_of_pos _ (by decide)
  have hb1n : 0 ≤ b1 := by
    show 0 ≤ ((s.b : Int) + w1 + a1) % 2 ^ 32
    exact Int.emod_nonneg _ (by decide)
  have hb1l : b1 < 2 ^ 32 := by
    show ((s.b : Int) + w1 + a1) % 2 ^ 32 < 2 ^ 32
    exact Int.emod_lt_of_pos _ (by decide)
  have hle4 : aOff + 8 * j ≤ blk.size :=
    Nat.le_trans (Nat.le_add_right (aOff + 8 * j) 8) hbound
  have hi4 : aOff + 8 * j + 4 ≤ blk.size :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 8) (aOff + 8 * j)) hbound
  have ho4 : (aOff + 8 * j + 4) + 4 ≤ blk.size := by
    rw [show (aOff + 8 * j + 4) + 4 = aOff + 8 * j + 8 by
      rw [Nat.add_assoc, Nat.add_assoc]]
    exact hbound
  have e1s1 : e1 "s1" = some (.int (s.a : Int)) := by
    show (Env.update env "tmp" (.int w0)) "s1" = some (.int (s.a : Int))
    rw [env_update_ne (by decide : "tmp" ≠ "s1")]
    exact hs1
  have e2s1 : e2 "s1" = some (.int (s.a : Int)) := by
    show (Env.update e1 "aData" (.ptr aBlock (aOff + 8 * j + 4))) "s1" = some (.int (s.a : Int))
    rw [env_update_ne (by decide : "aData" ≠ "s1")]
    exact e1s1
  have e2s2 : e2 "s2" = some (.int (s.b : Int)) := by
    show (Env.update e1 "aData" (.ptr aBlock (aOff + 8 * j + 4))) "s2" = some (.int (s.b : Int))
    rw [env_update_ne (by decide : "aData" ≠ "s2")]
    show (Env.update env "tmp" (.int w0)) "s2" = some (.int (s.b : Int))
    rw [env_update_ne (by decide : "tmp" ≠ "s2")]
    exact hs2
  have e2tmp : e2 "tmp" = some (.int w0) := by
    show (Env.update e1 "aData" (.ptr aBlock (aOff + 8 * j + 4))) "tmp" = some (.int w0)
    rw [env_update_ne (by decide : "aData" ≠ "tmp")]
    show (Env.update env "tmp" (.int w0)) "tmp" = some (.int w0)
    rw [env_update_same]
  have e2ad : e2 "aData" = some (.ptr aBlock (aOff + 8 * j + 4)) := by
    show (Env.update e1 "aData" (.ptr aBlock (aOff + 8 * j + 4))) "aData"
      = some (.ptr aBlock (aOff + 8 * j + 4))
    rw [env_update_same]
  have e3ad : e3 "aData" = some (.ptr aBlock (aOff + 8 * j + 4)) := by
    show (Env.update e2 "s1" (.int a1)) "aData" = some (.ptr aBlock (aOff + 8 * j + 4))
    rw [env_update_ne (by decide : "s1" ≠ "aData")]
    exact e2ad
  have e3s1 : e3 "s1" = some (.int a1) := by
    show (Env.update e2 "s1" (.int a1)) "s1" = some (.int a1)
    rw [env_update_same]
  have e3s2 : e3 "s2" = some (.int (s.b : Int)) := by
    show (Env.update e2 "s1" (.int a1)) "s2" = some (.int (s.b : Int))
    rw [env_update_ne (by decide : "s1" ≠ "s2")]
    exact e2s2
  have e4tmp : e4 "tmp" = some (.int w1) := by
    show (Env.update e3 "tmp" (.int w1)) "tmp" = some (.int w1)
    rw [env_update_same]
  have e4ad : e4 "aData" = some (.ptr aBlock (aOff + 8 * j + 4)) := by
    show (Env.update e3 "tmp" (.int w1)) "aData" = some (.ptr aBlock (aOff + 8 * j + 4))
    rw [env_update_ne (by decide : "tmp" ≠ "aData")]
    exact e3ad
  have e4s1 : e4 "s1" = some (.int a1) := by
    show (Env.update e3 "tmp" (.int w1)) "s1" = some (.int a1)
    rw [env_update_ne (by decide : "tmp" ≠ "s1")]
    exact e3s1
  have e4s2 : e4 "s2" = some (.int (s.b : Int)) := by
    show (Env.update e3 "tmp" (.int w1)) "s2" = some (.int (s.b : Int))
    rw [env_update_ne (by decide : "tmp" ≠ "s2")]
    exact e3s2
  have e5ad : e5 "aData" = some (.ptr aBlock (aOff + 8 * (j + 1))) := by
    show (Env.update e4 "aData" (.ptr aBlock (aOff + 8 * (j + 1)))) "aData"
      = some (.ptr aBlock (aOff + 8 * (j + 1)))
    rw [env_update_same]
  have e5s1 : e5 "s1" = some (.int a1) := by
    show (Env.update e4 "aData" (.ptr aBlock (aOff + 8 * (j + 1)))) "s1" = some (.int a1)
    rw [env_update_ne (by decide : "aData" ≠ "s1")]
    exact e4s1
  have e5s2 : e5 "s2" = some (.int (s.b : Int)) := by
    show (Env.update e4 "aData" (.ptr aBlock (aOff + 8 * (j + 1)))) "s2"
      = some (.int (s.b : Int))
    rw [env_update_ne (by decide : "aData" ≠ "s2")]
    exact e4s2
  have e5tmp : e5 "tmp" = some (.int w1) := by
    show (Env.update e4 "aData" (.ptr aBlock (aOff + 8 * (j + 1)))) "tmp" = some (.int w1)
    rw [env_update_ne (by decide : "aData" ≠ "tmp")]
    exact e4tmp
  have e2tmpEval : Sealean.C.Source.evalExpr e2 m (.var "tmp" .u32) = .ok (.int w0) := by
    simp [Sealean.C.Source.evalExpr, e2tmp]
  have e5tmpEval : Sealean.C.Source.evalExpr e5 m (.var "tmp" .u32) = .ok (.int w1) := by
    simp [Sealean.C.Source.evalExpr, e5tmp]
  have hload0 : Sealean.C.Source.evalExpr env m dataWord0 = .ok (.int w0) :=
    pairLoad0Eval (L := w0) hblk hle4 hdata h0
  have hinc0 : Sealean.C.Source.evalExpr env m
      (.addrOfIndex (.var "aData" (.ptr .u32)) (.num 1 .int) (.ptr .u32))
      = .ok (.ptr aBlock (aOff + 8 * j + 4)) :=
    pairIncEval hblk hi4 hdata
  have hs1e2 : Sealean.C.Source.evalExpr e2 m
      (.arith .add (.var "s1" .u32)
        (.arith .add (.var "tmp" .u32) (.var "s2" .u32) .u32) .u32) = .ok (.int a1) :=
    evalExpr_s1_add e2s1 e2s2 e2tmpEval rfl (Int.natCast_nonneg _) ha
      (Int.natCast_nonneg _) hb hw0n hw0l
  have hload1 : Sealean.C.Source.evalExpr e3 m dataWord0 = .ok (.int w1) :=
    pairLoad0Eval (L := w1) hblk hi4 e3ad h1
  have hinc1 : Sealean.C.Source.evalExpr e4 m
      (.addrOfIndex (.var "aData" (.ptr .u32)) (.num 1 .int) (.ptr .u32))
      = .ok (.ptr aBlock (aOff + 8 * (j + 1))) := by
    rw [pairIncEval hblk ho4 e4ad]
    rw [show (aOff + 8 * j + 4) + 4 = aOff + 8 * (j + 1) by omega]
  have hs2e5 : Sealean.C.Source.evalExpr e5 m
      (.arith .add (.var "s2" .u32)
        (.arith .add (.var "tmp" .u32) (.var "s1" .u32) .u32) .u32) = .ok (.int b1) :=
    evalExpr_s2_add e5s2 e5s1 e5tmpEval rfl (Int.natCast_nonneg _) hb ha1n ha1l
      hw1n hw1l
  have hc0 : castVal .u32 .u32 (.int w0) = .ok (.int w0) := castVal_u32_self hw0n hw0l
  have hc1 : castVal .u32 .u32 (.int w1) = .ok (.int w1) := castVal_u32_self hw1n hw1l
  have hcA : castVal .u32 .u32 (.int a1) = .ok (.int a1) := by
    rw [castVal_u32_mod, Int.emod_eq_of_lt ha1n ha1l]
  have hcB : castVal .u32 .u32 (.int b1) = .ok (.int b1) := by
    rw [castVal_u32_mod, Int.emod_eq_of_lt hb1n hb1l]
  have st1 : SStep ⟨env, m, p, rt, pairBody, K⟩
      (.step ⟨env, m, p, rt, pairLoad, .seq r1 K⟩) := SStep.seqStep
  have st2 : SStep ⟨env, m, p, rt, pairLoad, .seq r1 K⟩
      (.step ⟨e1, m, p, rt, r1, K⟩) :=
    SStep.assignLocal (v := .int w0) (v' := .int w0) hload0 hc0 SResume.seq
  have st3 : SStep ⟨e1, m, p, rt, r1, K⟩
      (.step ⟨e1, m, p, rt, pairInc, .seq r2 K⟩) := SStep.seqStep
  have st4 : SStep ⟨e1, m, p, rt, pairInc, .seq r2 K⟩
      (.step ⟨e2, m, p, rt, r2, K⟩) :=
    SStep.assignLocal (v := .ptr aBlock (aOff + 8 * j + 4))
      (v' := .ptr aBlock (aOff + 8 * j + 4)) hinc0 rfl SResume.seq
  have st5 : SStep ⟨e2, m, p, rt, r2, K⟩
      (.step ⟨e2, m, p, rt, pairS1, .seq r3 K⟩) := SStep.seqStep
  have st6 : SStep ⟨e2, m, p, rt, pairS1, .seq r3 K⟩
      (.step ⟨e3, m, p, rt, r3, K⟩) :=
    SStep.assignLocal (v := .int a1) (v' := .int a1) hs1e2 hcA SResume.seq
  have st7 : SStep ⟨e3, m, p, rt, r3, K⟩
      (.step ⟨e3, m, p, rt, pairLoad, .seq r4 K⟩) := SStep.seqStep
  have st8 : SStep ⟨e3, m, p, rt, pairLoad, .seq r4 K⟩
      (.step ⟨e4, m, p, rt, r4, K⟩) :=
    SStep.assignLocal (v := .int w1) (v' := .int w1) hload1 hc1 SResume.seq
  have st9 : SStep ⟨e4, m, p, rt, r4, K⟩
      (.step ⟨e4, m, p, rt, pairInc, .seq r5 K⟩) := SStep.seqStep
  have st10 : SStep ⟨e4, m, p, rt, pairInc, .seq r5 K⟩
      (.step ⟨e5, m, p, rt, r5, K⟩) :=
    SStep.assignLocal (v := .ptr aBlock (aOff + 8 * (j + 1)))
      (v' := .ptr aBlock (aOff + 8 * (j + 1))) hinc1 rfl SResume.seq
  have st11 : SStep ⟨e5, m, p, rt, r5, K⟩
      (.step ⟨e5, m, p, rt, pairS2, .seq .skip K⟩) := SStep.seqStep
  have st12 : SStep ⟨e5, m, p, rt, pairS2, .seq .skip K⟩
      (.step ⟨e6, m, p, rt, .skip, K⟩) :=
    SStep.assignLocal (v := .int b1) (v' := .int b1) hs2e5 hcB SResume.seq
  exact SRunN.step st1 (SRunN.step st2 (SRunN.step st3 (SRunN.step st4
    (SRunN.step st5 (SRunN.step st6 (SRunN.step st7 (SRunN.step st8
    (SRunN.step st9 (SRunN.step st10 (SRunN.step st11 (SRunN.step st12
    (SRunN.zero ⟨e6, m, p, rt, .skip, K⟩))))))))))))

/-! ## The final environment of one swapped iteration -/

/-- The exact final environment of one iteration of the swapped body: the three
assignments write `s1`, `s2`, `aData` in that order. -/
def swapEnvAfter (env : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (s : Checksum) (j : Nat) : Env :=
  let g := List.take 8 (bytes.drop (8 * j))
  let a' := ((s.a : Int) + ((groupWords order g).1 : Int) + (s.b : Int)) % 2 ^ 32
  Env.update (Env.update (Env.update env
    "s1" (.int a'))
    "s2" (.int (((s.b : Int) + ((groupWords order g).2 : Int) + a') % 2 ^ 32)))
    "aData" (.ptr aBlock (aOff + 8 * (j + 1)))

theorem swapEnvAfter_s1 (env : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (s : Checksum) (j : Nat) :
    swapEnvAfter env aBlock aOff bytes order s j "s1" =
      some (.int (((s.a : Int) + ((groupWords order
        (List.take 8 (bytes.drop (8 * j)))).1 : Int) + (s.b : Int)) % 2 ^ 32)) := by
  simp [swapEnvAfter, Env.update]

theorem swapEnvAfter_s2 (env : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (s : Checksum) (j : Nat) :
    swapEnvAfter env aBlock aOff bytes order s j "s2" =
      some (.int (((s.b : Int) + ((groupWords order
        (List.take 8 (bytes.drop (8 * j)))).2 : Int) +
        (((s.a : Int) + ((groupWords order
          (List.take 8 (bytes.drop (8 * j)))).1 : Int) + (s.b : Int)) % 2 ^ 32))
        % 2 ^ 32)) := by
  simp [swapEnvAfter, Env.update]

theorem swapEnvAfter_aData (env : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (s : Checksum) (j : Nat) :
    swapEnvAfter env aBlock aOff bytes order s j "aData" =
      some (.ptr aBlock (aOff + 8 * (j + 1))) := by
  simp [swapEnvAfter, Env.update]

theorem swapEnvAfter_other (env : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (s : Checksum) (j : Nat) {y : VarName}
    (h1 : y ≠ "s1") (h2 : y ≠ "s2") (h3 : y ≠ "aData") :
    swapEnvAfter env aBlock aOff bytes order s j y = env y := by
  simp [swapEnvAfter, Env.update, h1, h2, h3]

/-! ## One iteration of the swapped body -/

theorem swapStep {p : Program} {rt : STy} {env : Env} {K : SCont}
    {m : Mem} {aBlock : Block} {blk : Alloc} {aOff : Nat}
    {bytes : Bytes} {order : ByteOrder} {s : Checksum} {j : Nat}
    (hblk : m.blocks aBlock = some blk)
    (hbound : aOff + 8 * j + 8 ≤ blk.size)
    (h0 : m.load .u32 aBlock (aOff + 8 * j) =
            .ok (.int (leWord (List.take 8 (bytes.drop (8 * j))))))
    (h1 : m.load .u32 aBlock (aOff + 8 * j + 4) =
            .ok (.int (leWord (List.drop 4 (List.take 8 (bytes.drop (8 * j)))))))
    (hdata : env "aData" = some (.ptr aBlock (aOff + 8 * j)))
    (hs1 : env "s1" = some (.int (s.a : Int)))
    (hs2 : env "s2" = some (.int (s.b : Int)))
    (ha : (s.a : Int) < 2 ^ 32) (hb : (s.b : Int) < 2 ^ 32)
    (horder : order = .big) :
    SRunN ⟨env, m, p, rt, swapBody, K⟩ 6
      (.step ⟨swapEnvAfter env aBlock aOff bytes order s j, m, p, rt, .skip, K⟩) := by
  subst horder
  let g : Bytes := List.take 8 (bytes.drop (8 * j))
  let w0 : Int := ((groupWords .big g).1 : Int)
  let w1 : Int := ((groupWords .big g).2 : Int)
  let a1 : Int := ((s.a : Int) + w0 + (s.b : Int)) % 2 ^ 32
  let b1 : Int := ((s.b : Int) + w1 + a1) % 2 ^ 32
  let e1 : Env := Env.update env "s1" (.int a1)
  let e2 : Env := Env.update e1 "s2" (.int b1)
  let e3 : Env := Env.update e2 "aData" (.ptr aBlock (aOff + 8 * (j + 1)))
  let r1 : SStmt := .seq swapS2 (.seq swapInc .skip)
  let r2 : SStmt := .seq swapInc .skip
  have hw0n : 0 ≤ w0 := by
    show (0 : Int) ≤ ((groupWords .big g).1 : Int)
    exact Int.natCast_nonneg _
  have hw0l : w0 < 2 ^ 32 := by
    show ((groupWords .big g).1 : Int) < (2 : Int) ^ 32
    exact int_of_nat_lt_pow (beWord_lt g)
  have hw1n : 0 ≤ w1 := by
    show (0 : Int) ≤ ((groupWords .big g).2 : Int)
    exact Int.natCast_nonneg _
  have hw1l : w1 < 2 ^ 32 := by
    show ((groupWords .big g).2 : Int) < (2 : Int) ^ 32
    exact int_of_nat_lt_pow (beWord_lt (List.drop 4 g))
  have ha1n : 0 ≤ a1 := by
    show 0 ≤ ((s.a : Int) + w0 + (s.b : Int)) % 2 ^ 32
    exact Int.emod_nonneg _ (by decide)
  have ha1l : a1 < 2 ^ 32 := by
    show ((s.a : Int) + w0 + (s.b : Int)) % 2 ^ 32 < 2 ^ 32
    exact Int.emod_lt_of_pos _ (by decide)
  have hb1n : 0 ≤ b1 := by
    show 0 ≤ ((s.b : Int) + w1 + a1) % 2 ^ 32
    exact Int.emod_nonneg _ (by decide)
  have hb1l : b1 < 2 ^ 32 := by
    show ((s.b : Int) + w1 + a1) % 2 ^ 32 < 2 ^ 32
    exact Int.emod_lt_of_pos _ (by decide)
  have hL0n : 0 ≤ (↑(leWord g) : Int) := Int.natCast_nonneg _
  have hL0l : (↑(leWord g) : Int) < 2 ^ 32 := int_of_nat_lt_pow (leWord_lt g)
  have hL1n : 0 ≤ (↑(leWord (List.drop 4 g)) : Int) := Int.natCast_nonneg _
  have hL1l : (↑(leWord (List.drop 4 g)) : Int) < 2 ^ 32 :=
    int_of_nat_lt_pow (leWord_lt (List.drop 4 g))
  have hb0 : Sealean.C.Source.evalExpr env m (bswap32 dataWord0) = .ok (.int w0) := by
    rw [bswapWordEval (hX := pairLoad0Eval (L := (↑(leWord g) : Int)) hblk
      (Nat.le_trans (Nat.le_add_right (aOff + 8 * j) 8) hbound) hdata h0)
      (hXty := rfl) hL0n hL0l]
    rw [Int.toNat_natCast, walBswapNat_take8]
    rfl
  have hb1 : Sealean.C.Source.evalExpr env m (bswap32 dataWord1) = .ok (.int w1) := by
    rw [bswapWordEval (hX := pairLoad1Eval (L := (↑(leWord (List.drop 4 g)) : Int)) hblk
      (Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 8) (aOff + 8 * j)) hbound)
      hdata h1) (hXty := rfl) hL1n hL1l]
    rw [Int.toNat_natCast, walBswapNat_drop4]
    rfl
  have e1s1 : e1 "s1" = some (.int a1) := by
    show (Env.update env "s1" (.int a1)) "s1" = some (.int a1)
    rw [env_update_same]
  have e1s2 : e1 "s2" = some (.int (s.b : Int)) := by
    show (Env.update env "s1" (.int a1)) "s2" = some (.int (s.b : Int))
    rw [env_update_ne (by decide : "s1" ≠ "s2")]
    exact hs2
  have e2ad : e2 "aData" = some (.ptr aBlock (aOff + 8 * j)) := by
    show (Env.update e1 "s2" (.int b1)) "aData" = some (.ptr aBlock (aOff + 8 * j))
    rw [env_update_ne (by decide : "s2" ≠ "aData")]
    show (Env.update env "s1" (.int a1)) "aData" = some (.ptr aBlock (aOff + 8 * j))
    rw [env_update_ne (by decide : "s1" ≠ "aData")]
    exact hdata
  have e1X0 : Sealean.C.Source.evalExpr env m (bswap32 dataWord0) = .ok (.int w0) := hb0
  have hs1e1 : Sealean.C.Source.evalExpr env m
      (.arith .add (.var "s1" .u32)
        (.arith .add (bswap32 dataWord0) (.var "s2" .u32) .u32) .u32) = .ok (.int a1) :=
    evalExpr_s1_add hs1 hs2 hb0 rfl (Int.natCast_nonneg _) ha
      (Int.natCast_nonneg _) hb hw0n hw0l
  have hs2e2 : Sealean.C.Source.evalExpr e1 m
      (.arith .add (.var "s2" .u32)
        (.arith .add (bswap32 dataWord1) (.var "s1" .u32) .u32) .u32) = .ok (.int b1) :=
    evalExpr_s2_add e1s2 e1s1 hb1 rfl (Int.natCast_nonneg _) hb ha1n ha1l hw1n hw1l
  have hinc : Sealean.C.Source.evalExpr e2 m
      (.addrOfIndex (.var "aData" (.ptr .u32)) (.num 2 .int) (.ptr .u32))
      = .ok (.ptr aBlock (aOff + 8 * (j + 1))) := by
    rw [swapIncEval hblk hbound e2ad]
    rw [show (aOff + 8 * j) + 8 = aOff + 8 * (j + 1) by omega]
  have hc1 : castVal .u32 .u32 (.int a1) = .ok (.int a1) := castVal_u32_self ha1n ha1l
  have hc2 : castVal .u32 .u32 (.int b1) = .ok (.int b1) := castVal_u32_self hb1n hb1l
  have st1 : SStep ⟨env, m, p, rt, swapBody, K⟩
      (.step ⟨env, m, p, rt, swapS1, .seq r1 K⟩) := SStep.seqStep
  have st2 : SStep ⟨env, m, p, rt, swapS1, .seq r1 K⟩
      (.step ⟨e1, m, p, rt, r1, K⟩) :=
    SStep.assignLocal (v := .int a1) (v' := .int a1) hs1e1 hc1 SResume.seq
  have st3 : SStep ⟨e1, m, p, rt, r1, K⟩
      (.step ⟨e1, m, p, rt, swapS2, .seq r2 K⟩) := SStep.seqStep
  have st4 : SStep ⟨e1, m, p, rt, swapS2, .seq r2 K⟩
      (.step ⟨e2, m, p, rt, r2, K⟩) :=
    SStep.assignLocal (v := .int b1) (v' := .int b1) hs2e2 hc2 SResume.seq
  have st5 : SStep ⟨e2, m, p, rt, r2, K⟩
      (.step ⟨e2, m, p, rt, swapInc, .seq .skip K⟩) := SStep.seqStep
  have st6 : SStep ⟨e2, m, p, rt, swapInc, .seq .skip K⟩
      (.step ⟨e3, m, p, rt, .skip, K⟩) :=
    SStep.assignLocal (v := .ptr aBlock (aOff + 8 * (j + 1)))
      (v' := .ptr aBlock (aOff + 8 * (j + 1))) hinc rfl SResume.seq
  exact SRunN.step st1 (SRunN.step st2 (SRunN.step st3 (SRunN.step st4
    (SRunN.step st5 (SRunN.step st6 (SRunN.zero ⟨e3, m, p, rt, .skip, K⟩))))))

/-! ## One-group evidence, both serialized orders -/

theorem plainStep_pair_little :
    ∃ env' : Env,
      SRunN ⟨walPairEnv, walPairMem, walChecksumProg, .void, pairBody, .stop⟩ 12
        (.step ⟨env', walPairMem, walChecksumProg, .void, .skip, .stop⟩) ∧
      env' "aData" = some (.ptr 1 8) ∧
      env' "s1" = some (.int ((extend .little ⟨0, 0⟩ walPairBytes).a : Int)) ∧
      env' "s2" = some (.int ((extend .little ⟨0, 0⟩ walPairBytes).b : Int)) := by
  refine ⟨plainEnvAfter walPairEnv 1 0 walPairBytes .little ⟨0, 0⟩ 0, ?_, ?_, ?_, ?_⟩
  · refine plainStep (p := walChecksumProg) (rt := .void) (K := .stop)
      (m := walPairMem) (aBlock := 1) (blk := bytesAlloc walPairBytes) (aOff := 0)
      (bytes := walPairBytes) (order := .little) (s := ⟨0, 0⟩) (j := 0)
      rfl (by decide) ?_ ?_ rfl rfl rfl (by decide) (by decide) rfl
    · rw [walPair_load0]
      rfl
    · rw [walPair_load1]
      rfl
  · rw [plainEnvAfter_aData]
  · rw [plainEnvAfter_s1, extend_pair_little]
    decide
  · rw [plainEnvAfter_s2, extend_pair_little]
    decide

theorem swapStep_pair_big :
    ∃ env' : Env,
      SRunN ⟨walPairEnv, walPairMem, walChecksumProg, .void, swapBody, .stop⟩ 6
        (.step ⟨env', walPairMem, walChecksumProg, .void, .skip, .stop⟩) ∧
      env' "aData" = some (.ptr 1 8) ∧
      env' "s1" = some (.int ((extend .big ⟨0, 0⟩ walPairBytes).a : Int)) ∧
      env' "s2" = some (.int ((extend .big ⟨0, 0⟩ walPairBytes).b : Int)) := by
  refine ⟨swapEnvAfter walPairEnv 1 0 walPairBytes .big ⟨0, 0⟩ 0, ?_, ?_, ?_, ?_⟩
  · refine swapStep (p := walChecksumProg) (rt := .void) (K := .stop)
      (m := walPairMem) (aBlock := 1) (blk := bytesAlloc walPairBytes) (aOff := 0)
      (bytes := walPairBytes) (order := .big) (s := ⟨0, 0⟩) (j := 0)
      rfl (by decide) ?_ ?_ rfl rfl rfl (by decide) (by decide) rfl
    · rw [walPair_load0]
      rfl
    · rw [walPair_load1]
      rfl
  · rw [swapEnvAfter_aData]
  · rw [swapEnvAfter_s1, extend_pair_big]
    decide
  · rw [swapEnvAfter_s2, extend_pair_big]
    decide

/-! ## Reachability and the do-while chain -/

/-- Two finite runs compose. -/
theorem SRun.trans {s s' : SState} {o : SOutcome}
    (h : SRun s (.step s')) (ht : SRun s' o) : SRun s o := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, hm⟩ := ht
  exact ⟨n + m, SRunN_append hn hm⟩

/-- A single step of any outcome is a finite run. -/
theorem SRun.stepAny {s : SState} {o : SOutcome} (h : SStep s o) : SRun s o := by
  cases o with
  | step s' => exact ⟨1, SRunN.step h (SRunN.zero s')⟩
  | ret v m => exact ⟨1, SRunN.ret h⟩
  | fault f => exact ⟨1, SRunN.fault h⟩

/-- The do-while chain: `body` runs `total` times, the test after each run
except the last is true, and the last test leaves the loop. -/
theorem doWhileChain {body : SStmt} {cond : SExpr} {EnvAt : Nat → Env} {K : SCont}
    {m : Mem} {p : Program} {rt : STy} {total : Nat} {oexit : SOutcome}
    (htotal : 1 ≤ total)
    (hbody : ∀ (j : Nat) (K' : SCont), j < total →
      SRun ⟨EnvAt j, m, p, rt, body, K'⟩
        (.step ⟨EnvAt (j + 1), m, p, rt, .skip, K'⟩))
    (hguard : ∀ j, 0 < j → j < total → Sealean.C.Source.evalCond (EnvAt j) m cond = .ok true)
    (hexit : Sealean.C.Source.evalCond (EnvAt total) m cond = .ok false)
    (hresume : SResume (EnvAt total) m p rt K oexit) :
    SRun ⟨EnvAt 0, m, p, rt, .seq body (.loop cond body), K⟩ oexit := by
  have aux : ∀ N j, total - 1 - j = N → 1 ≤ j → j ≤ total - 1 →
      SRun ⟨EnvAt j, m, p, rt, body, .loop cond body K⟩ oexit := by
    intro N
    induction N with
    | zero =>
        intro j hN hj hle
        have hje : j + 1 = total := by omega
        rw [← hje] at hexit hresume
        exact SRun.trans (hbody j (.loop cond body K) (by omega))
          (SRun.stepAny (SStep.skipStep (SResume.loopFalse hexit hresume)))
    | succ n ih =>
        intro j hN hj hle
        have hlt : j + 1 < total := by omega
        have hrun := hbody j (.loop cond body K) (by omega)
        have hstep : SStep ⟨EnvAt (j + 1), m, p, rt, .skip, .loop cond body K⟩
            (.step ⟨EnvAt (j + 1), m, p, rt, body, .loop cond body K⟩) :=
          SStep.skipStep (SResume.loopTrue (hguard (j + 1) (by omega) hlt))
        have hnext : SRun ⟨EnvAt (j + 1), m, p, rt, body, .loop cond body K⟩ oexit :=
          ih (j + 1) (by omega) (by omega) (by omega)
        exact SRun.trans hrun (SRun.trans (SRun.stepAny hstep) hnext)
  have hfirst : SRun ⟨EnvAt 0, m, p, rt, body, .seq (.loop cond body) K⟩
      (.step ⟨EnvAt 1, m, p, rt, .loop cond body, K⟩) := by
    have hrun := hbody 0 (.seq (.loop cond body) K) (by omega)
    exact SRun.trans hrun (SRun.stepAny (SStep.skipStep SResume.seq))
  have hfrom : SRun ⟨EnvAt 1, m, p, rt, .loop cond body, K⟩ oexit := by
    by_cases hone : total = 1
    · have hone' : (1 : Nat) = total := by omega
      rw [← hone'] at hexit hresume
      exact SRun.stepAny (SStep.loopEnter (SResume.loopFalse hexit hresume))
    · have htwo : 2 ≤ total := by omega
      have hstep : SStep ⟨EnvAt 1, m, p, rt, .loop cond body, K⟩
          (.step ⟨EnvAt 1, m, p, rt, body, .loop cond body K⟩) :=
        SStep.loopEnter (SResume.loopTrue (hguard 1 (by omega) (by omega)))
      exact SRun.trans (SRun.stepAny hstep)
        (aux (total - 2) 1 (by omega) (by omega) (by omega))
  exact SRun.trans ⟨1, SRunN.step SStep.seqStep (SRunN.zero _)⟩
    (SRun.trans hfirst hfrom)

/-! ## The fold keeps both words canonical -/

/-- The first word of the fold stays below `2^32` when the seed's does. -/
theorem extend_a_lt (order : ByteOrder) {seed : Checksum} (h : seed.a < 2 ^ 32)
    (bs : Bytes) : (extend order seed bs).a < 2 ^ 32 := by
  have aux : ∀ (n : Nat) (seed : Checksum) (bs : Bytes), bs.length = n →
      seed.a < 2 ^ 32 → (extend order seed bs).a < 2 ^ 32 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro seed bs hlen ha
        match bs with
        | [] => exact ha
        | [_] => exact step_a_lt order seed _
        | [_, _] => exact step_a_lt order seed _
        | [_, _, _] => exact step_a_lt order seed _
        | [_, _, _, _] => exact step_a_lt order seed _
        | [_, _, _, _, _] => exact step_a_lt order seed _
        | [_, _, _, _, _, _] => exact step_a_lt order seed _
        | [_, _, _, _, _, _, _] => exact step_a_lt order seed _
        | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
            have hlt : rest.length < n := by
              rw [← hlen]
              simp only [List.length_cons]
              omega
            have hst : (step order seed [b0, b1, b2, b3, b4, b5, b6, b7]).a < 2 ^ 32 :=
              step_a_lt order seed _
            have hrec := ih rest.length hlt (step order seed [b0, b1, b2, b3, b4, b5, b6, b7])
              rest rfl hst
            simpa [extend] using hrec
  exact aux bs.length seed bs rfl h

/-- The second word of the fold stays below `2^32` when the seed's does. -/
theorem extend_b_lt (order : ByteOrder) {seed : Checksum} (h : seed.b < 2 ^ 32)
    (bs : Bytes) : (extend order seed bs).b < 2 ^ 32 := by
  have aux : ∀ (n : Nat) (seed : Checksum) (bs : Bytes), bs.length = n →
      seed.b < 2 ^ 32 → (extend order seed bs).b < 2 ^ 32 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro seed bs hlen hb
        match bs with
        | [] => exact hb
        | [_] => exact step_b_lt order seed _
        | [_, _] => exact step_b_lt order seed _
        | [_, _, _] => exact step_b_lt order seed _
        | [_, _, _, _] => exact step_b_lt order seed _
        | [_, _, _, _, _] => exact step_b_lt order seed _
        | [_, _, _, _, _, _] => exact step_b_lt order seed _
        | [_, _, _, _, _, _, _] => exact step_b_lt order seed _
        | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
            have hlt : rest.length < n := by
              rw [← hlen]
              simp only [List.length_cons]
              omega
            have hst : (step order seed [b0, b1, b2, b3, b4, b5, b6, b7]).b < 2 ^ 32 :=
              step_b_lt order seed _
            have hrec := ih rest.length hlt (step order seed [b0, b1, b2, b3, b4, b5, b6, b7])
              rest rfl hst
            simpa [extend] using hrec
  exact aux bs.length seed bs rfl h

/-! ## The pair-index loop invariant -/

/-- A fold over exactly one eight-byte group is one step. -/
theorem extend_group (order : ByteOrder) (seed : Checksum) {g : Bytes} (hg : g.length = 8) :
    extend order seed g = step order seed g := by
  rw [extend_eq_step order seed (by rw [hg]; decide)]
  have htake : g.take 8 = g := by rw [← hg]; exact List.take_length
  have hdrop : g.drop 8 = [] := List.drop_eq_nil_of_le (by rw [hg]; decide)
  rw [htake, hdrop, extend_nil]

/-- An `if` guarded by a zero test on a nonzero index takes its else branch. -/
theorem ite_zero_val (k : Nat) (h : k ≠ 0) (v : Val) :
    (if k = 0 then (Val.undef : Val) else v) = v := by
  by_cases hk : k = 0
  · exact absurd hk h
  · rw [if_neg hk]

/-- The environment at pair index `k` of the ordinary native loop: the cursor
is `8*k` bytes in, both accumulators hold the fold over the consumed prefix,
and `tmp` holds the second word of the group the previous iteration read
(undefined before the first iteration). -/
def walLoopEnv (e₀ : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (seed : Checksum) (k : Nat) : Env :=
  let s := extend order seed (bytes.take (8 * k))
  Env.update
    (Env.update
      (Env.update
        (Env.update e₀ "aData" (.ptr aBlock (aOff + 8 * k)))
        "s1" (.int (s.a : Int)))
      "s2" (.int (s.b : Int)))
    "tmp" (if k = 0 then .undef
      else .int ((groupWords order (List.take 8 (bytes.drop (8 * (k - 1))))).2 : Int))

theorem walLoopEnv_aData (e₀ : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (seed : Checksum) (k : Nat) :
    walLoopEnv e₀ aBlock aOff bytes order seed k "aData" =
      some (.ptr aBlock (aOff + 8 * k)) := by
  unfold walLoopEnv
  rw [env_update_ne (by decide : "tmp" ≠ "aData"),
    env_update_ne (by decide : "s2" ≠ "aData"),
    env_update_ne (by decide : "s1" ≠ "aData"), env_update_same]

theorem walLoopEnv_s1 (e₀ : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (seed : Checksum) (k : Nat) :
    walLoopEnv e₀ aBlock aOff bytes order seed k "s1" =
      some (.int ((extend order seed (bytes.take (8 * k))).a : Int)) := by
  unfold walLoopEnv
  rw [env_update_ne (by decide : "tmp" ≠ "s1"),
    env_update_ne (by decide : "s2" ≠ "s1"), env_update_same]

theorem walLoopEnv_s2 (e₀ : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (seed : Checksum) (k : Nat) :
    walLoopEnv e₀ aBlock aOff bytes order seed k "s2" =
      some (.int ((extend order seed (bytes.take (8 * k))).b : Int)) := by
  unfold walLoopEnv
  rw [env_update_ne (by decide : "tmp" ≠ "s2"), env_update_same]

theorem walLoopEnv_tmp (e₀ : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (seed : Checksum) (k : Nat) :
    walLoopEnv e₀ aBlock aOff bytes order seed k "tmp" =
      some (if k = 0 then .undef
        else .int ((groupWords order (List.take 8 (bytes.drop (8 * (k - 1))))).2 : Int)) := by
  unfold walLoopEnv
  rw [env_update_same]

theorem walLoopEnv_other (e₀ : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (seed : Checksum) (k : Nat) {y : VarName}
    (h1 : y ≠ "tmp") (h2 : y ≠ "aData") (h3 : y ≠ "s1") (h4 : y ≠ "s2") :
    walLoopEnv e₀ aBlock aOff bytes order seed k y = e₀ y := by
  unfold walLoopEnv
  rw [env_update_ne (fun hh : "tmp" = y => h1 hh.symm),
    env_update_ne (fun hh : "s2" = y => h4 hh.symm),
    env_update_ne (fun hh : "s1" = y => h3 hh.symm),
    env_update_ne (fun hh : "aData" = y => h2 hh.symm)]

/-- The environment at pair index `k` of the swapped loop: the cursor and the
fold as in `walLoopEnv`, but `tmp` is whatever `e₀` had, because the swapped
body never assigns it. -/
def walSwapEnv (e₀ : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (seed : Checksum) (k : Nat) : Env :=
  let s := extend order seed (bytes.take (8 * k))
  Env.update
    (Env.update
      (Env.update e₀ "aData" (.ptr aBlock (aOff + 8 * k)))
      "s1" (.int (s.a : Int)))
    "s2" (.int (s.b : Int))

theorem walSwapEnv_aData (e₀ : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (seed : Checksum) (k : Nat) :
    walSwapEnv e₀ aBlock aOff bytes order seed k "aData" =
      some (.ptr aBlock (aOff + 8 * k)) := by
  unfold walSwapEnv
  rw [env_update_ne (by decide : "s2" ≠ "aData"),
    env_update_ne (by decide : "s1" ≠ "aData"), env_update_same]

theorem walSwapEnv_s1 (e₀ : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (seed : Checksum) (k : Nat) :
    walSwapEnv e₀ aBlock aOff bytes order seed k "s1" =
      some (.int ((extend order seed (bytes.take (8 * k))).a : Int)) := by
  unfold walSwapEnv
  rw [env_update_ne (by decide : "s2" ≠ "s1"), env_update_same]

theorem walSwapEnv_s2 (e₀ : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (seed : Checksum) (k : Nat) :
    walSwapEnv e₀ aBlock aOff bytes order seed k "s2" =
      some (.int ((extend order seed (bytes.take (8 * k))).b : Int)) := by
  unfold walSwapEnv
  rw [env_update_same]

theorem walSwapEnv_other (e₀ : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (seed : Checksum) (k : Nat) {y : VarName}
    (h1 : y ≠ "s1") (h2 : y ≠ "s2") (h3 : y ≠ "aData") :
    walSwapEnv e₀ aBlock aOff bytes order seed k y = e₀ y := by
  unfold walSwapEnv
  rw [env_update_ne (fun hh : "s2" = y => h2 hh.symm),
    env_update_ne (fun hh : "s1" = y => h1 hh.symm),
    env_update_ne (fun hh : "aData" = y => h3 hh.symm)]

/-- The environment at group index `j` of the 64-byte unrolled loop: eight pair
groups per iteration. -/
def walUnrolledEnv (e₀ : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (seed : Checksum) (j : Nat) : Env :=
  walLoopEnv e₀ aBlock aOff bytes order seed (8 * j)

theorem walUnrolledEnv_aData (e₀ : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (seed : Checksum) (j : Nat) :
    walUnrolledEnv e₀ aBlock aOff bytes order seed j "aData" =
      some (.ptr aBlock (aOff + 64 * j)) := by
  rw [walUnrolledEnv, walLoopEnv_aData, show 8 * (8 * j) = 64 * j by omega]

theorem walUnrolledEnv_s1 (e₀ : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (seed : Checksum) (j : Nat) :
    walUnrolledEnv e₀ aBlock aOff bytes order seed j "s1" =
      some (.int ((extend order seed (bytes.take (64 * j))).a : Int)) := by
  rw [walUnrolledEnv, walLoopEnv_s1, show 8 * (8 * j) = 64 * j by omega]

theorem walUnrolledEnv_s2 (e₀ : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (seed : Checksum) (j : Nat) :
    walUnrolledEnv e₀ aBlock aOff bytes order seed j "s2" =
      some (.int ((extend order seed (bytes.take (64 * j))).b : Int)) := by
  rw [walUnrolledEnv, walLoopEnv_s2, show 8 * (8 * j) = 64 * j by omega]

theorem walUnrolledEnv_other (e₀ : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (seed : Checksum) (j : Nat) {y : VarName}
    (h1 : y ≠ "tmp") (h2 : y ≠ "aData") (h3 : y ≠ "s1") (h4 : y ≠ "s2") :
    walUnrolledEnv e₀ aBlock aOff bytes order seed j y = e₀ y := by
  rw [walUnrolledEnv]
  exact walLoopEnv_other e₀ aBlock aOff bytes order seed (8 * j) h1 h2 h3 h4

/-! ## The accumulator bridge -/

theorem natCast_mod_two_pow (x : Nat) :
    ((x % 2 ^ 32 : Nat) : Int) = (x : Int) % 2 ^ 32 := by
  rw [Int.natCast_emod]
  rfl

/-- The integer sum of one group step's two words is the cast of the word-level
value, once the three components are associated. -/
theorem natCast_add3 (a b c : Nat) :
    (((a + b + c : Nat)) : Int) = (a : Int) + (b : Int) + (c : Int) := by
  rw [Int.natCast_add, Int.natCast_add]

theorem step_a_int (order : ByteOrder) (s : Checksum) (g : Bytes) :
    (((s.a : Int) + ((groupWords order g).1 : Int) + (s.b : Int)) % 2 ^ 32) =
      ((step order s g).a : Int) := by
  unfold step
  rw [natCast_mod_two_pow, natCast_add3]

theorem step_b_int (order : ByteOrder) (s : Checksum) (g : Bytes) :
    (((s.b : Int) + ((groupWords order g).2 : Int) +
        (((s.a : Int) + ((groupWords order g).1 : Int) + (s.b : Int)) % 2 ^ 32)) % 2 ^ 32) =
      ((step order s g).b : Int) := by
  unfold step
  rw [natCast_mod_two_pow, natCast_add3, natCast_mod_two_pow, natCast_add3]

/-! ## One pair step at the invariant -/

theorem plainEnvAfter_walLoopEnv (e₀ : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (seed : Checksum) {j : Nat} (hj : 8 * j + 8 ≤ bytes.length) :
    plainEnvAfter (walLoopEnv e₀ aBlock aOff bytes .little seed j) aBlock aOff bytes
        .little (extend .little seed (bytes.take (8 * j))) j =
      walLoopEnv e₀ aBlock aOff bytes .little seed (j + 1) := by
  have hle : 8 * j ≤ bytes.length := by omega
  have hg : (List.take 8 (bytes.drop (8 * j))).length = 8 := by
    rw [List.length_take, Nat.min_eq_left]
    simp [List.length_drop]
    omega
  have hstep : extend .little seed (bytes.take (8 * (j + 1))) =
      step .little (extend .little seed (bytes.take (8 * j)))
        (List.take 8 (bytes.drop (8 * j))) := by
    rw [show 8 * (j + 1) = 8 * j + 8 by omega, extend_take_step hle]
    exact extend_group .little _ hg
  funext y
  by_cases hy0 : y = "aData"
  · subst hy0
    rw [plainEnvAfter_aData, walLoopEnv_aData]
  · by_cases hy1 : y = "s1"
    · subst hy1
      rw [plainEnvAfter_s1, walLoopEnv_s1]
      refine congrArg (fun z : Int => some (Val.int z)) ?_
      rw [hstep]
      exact step_a_int .little _ _
    · by_cases hy2 : y = "s2"
      · subst hy2
        rw [plainEnvAfter_s2, walLoopEnv_s2]
        refine congrArg (fun z : Int => some (Val.int z)) ?_
        rw [hstep]
        exact step_b_int .little _ _
      · by_cases hy3 : y = "tmp"
        · subst hy3
          rw [plainEnvAfter_tmp, walLoopEnv_tmp,
            show (j + 1) - 1 = j by omega,
            ite_zero_val (j + 1) (by omega) _]
        · rw [plainEnvAfter_other _ _ _ _ _ _ _ hy3 hy0 hy1 hy2]
          exact (walLoopEnv_other e₀ aBlock aOff bytes .little seed j hy3 hy0 hy1 hy2).trans
            (walLoopEnv_other e₀ aBlock aOff bytes .little seed (j + 1) hy3 hy0 hy1 hy2).symm

theorem swapEnvAfter_walSwapEnv (e₀ : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (seed : Checksum) {j : Nat} (hj : 8 * j + 8 ≤ bytes.length) :
    swapEnvAfter (walSwapEnv e₀ aBlock aOff bytes .big seed j) aBlock aOff bytes
        .big (extend .big seed (bytes.take (8 * j))) j =
      walSwapEnv e₀ aBlock aOff bytes .big seed (j + 1) := by
  have hle : 8 * j ≤ bytes.length := by omega
  have hg : (List.take 8 (bytes.drop (8 * j))).length = 8 := by
    rw [List.length_take, Nat.min_eq_left]
    simp [List.length_drop]
    omega
  have hstep : extend .big seed (bytes.take (8 * (j + 1))) =
      step .big (extend .big seed (bytes.take (8 * j)))
        (List.take 8 (bytes.drop (8 * j))) := by
    rw [show 8 * (j + 1) = 8 * j + 8 by omega, extend_take_step hle]
    exact extend_group .big _ hg
  funext y
  by_cases hy0 : y = "aData"
  · subst hy0
    rw [swapEnvAfter_aData, walSwapEnv_aData]
  · by_cases hy1 : y = "s1"
    · subst hy1
      rw [swapEnvAfter_s1, walSwapEnv_s1]
      refine congrArg (fun z : Int => some (Val.int z)) ?_
      rw [hstep]
      exact step_a_int .big _ _
    · by_cases hy2 : y = "s2"
      · subst hy2
        rw [swapEnvAfter_s2, walSwapEnv_s2]
        refine congrArg (fun z : Int => some (Val.int z)) ?_
        rw [hstep]
        exact step_b_int .big _ _
      · rw [swapEnvAfter_other _ _ _ _ _ _ _ hy1 hy2 hy0]
        exact (walSwapEnv_other e₀ aBlock aOff bytes .big seed j hy1 hy2 hy0).trans
          (walSwapEnv_other e₀ aBlock aOff bytes .big seed (j + 1) hy1 hy2 hy0).symm

/-! ## One six-statement pair pass under an arbitrary tail -/

/-- The emitted pair body with an arbitrary following statement `rest`: the
six assignments run and leave the cursor and the accumulators as one group
step, at the same heap. The committed `plainStep` is the case `rest = .skip`. -/
theorem pairPrefixStep {p : Program} {rt : STy} {env : Env} {K : SCont} {rest : SStmt}
    {m : Mem} {aBlock : Block} {blk : Alloc} {aOff : Nat}
    {bytes : Bytes} {order : ByteOrder} {s : Checksum} {j : Nat}
    (hblk : m.blocks aBlock = some blk)
    (hbound : aOff + 8 * j + 8 ≤ blk.size)
    (h0 : m.load .u32 aBlock (aOff + 8 * j) =
            .ok (.int (leWord (List.take 8 (bytes.drop (8 * j))))))
    (h1 : m.load .u32 aBlock (aOff + 8 * j + 4) =
            .ok (.int (leWord (List.drop 4 (List.take 8 (bytes.drop (8 * j)))))))
    (hdata : env "aData" = some (.ptr aBlock (aOff + 8 * j)))
    (hs1 : env "s1" = some (.int (s.a : Int)))
    (hs2 : env "s2" = some (.int (s.b : Int)))
    (ha : (s.a : Int) < 2 ^ 32) (hb : (s.b : Int) < 2 ^ 32)
    (horder : order = .little) :
    SRunN ⟨env, m, p, rt, pairPrefix rest, K⟩ 12
      (.step ⟨plainEnvAfter env aBlock aOff bytes order s j, m, p, rt, rest, K⟩) := by
  subst horder
  let g : Bytes := List.take 8 (bytes.drop (8 * j))
  let w0 : Int := ((groupWords .little g).1 : Int)
  let w1 : Int := ((groupWords .little g).2 : Int)
  let a1 : Int := ((s.a : Int) + w0 + (s.b : Int)) % 2 ^ 32
  let b1 : Int := ((s.b : Int) + w1 + a1) % 2 ^ 32
  let e1 : Env := Env.update env "tmp" (.int w0)
  let e2 : Env := Env.update e1 "aData" (.ptr aBlock (aOff + 8 * j + 4))
  let e3 : Env := Env.update e2 "s1" (.int a1)
  let e4 : Env := Env.update e3 "tmp" (.int w1)
  let e5 : Env := Env.update e4 "aData" (.ptr aBlock (aOff + 8 * (j + 1)))
  let e6 : Env := Env.update e5 "s2" (.int b1)
  let r1 : SStmt := .seq pairInc (.seq pairS1 (.seq pairLoad (.seq pairInc (.seq pairS2 rest))))
  let r2 : SStmt := .seq pairS1 (.seq pairLoad (.seq pairInc (.seq pairS2 rest)))
  let r3 : SStmt := .seq pairLoad (.seq pairInc (.seq pairS2 rest))
  let r4 : SStmt := .seq pairInc (.seq pairS2 rest)
  let r5 : SStmt := .seq pairS2 rest
  have hw0n : 0 ≤ w0 := by
    show (0 : Int) ≤ ((groupWords .little g).1 : Int)
    exact Int.natCast_nonneg _
  have hw0l : w0 < 2 ^ 32 := by
    show ((groupWords .little g).1 : Int) < (2 : Int) ^ 32
    exact int_of_nat_lt_pow (leWord_lt g)
  have hw1n : 0 ≤ w1 := by
    show (0 : Int) ≤ ((groupWords .little g).2 : Int)
    exact Int.natCast_nonneg _
  have hw1l : w1 < 2 ^ 32 := by
    show ((groupWords .little g).2 : Int) < (2 : Int) ^ 32
    exact int_of_nat_lt_pow (leWord_lt (List.drop 4 g))
  have ha1n : 0 ≤ a1 := by
    show 0 ≤ ((s.a : Int) + w0 + (s.b : Int)) % 2 ^ 32
    exact Int.emod_nonneg _ (by decide)
  have ha1l : a1 < 2 ^ 32 := by
    show ((s.a : Int) + w0 + (s.b : Int)) % 2 ^ 32 < 2 ^ 32
    exact Int.emod_lt_of_pos _ (by decide)
  have hb1n : 0 ≤ b1 := by
    show 0 ≤ ((s.b : Int) + w1 + a1) % 2 ^ 32
    exact Int.emod_nonneg _ (by decide)
  have hb1l : b1 < 2 ^ 32 := by
    show ((s.b : Int) + w1 + a1) % 2 ^ 32 < 2 ^ 32
    exact Int.emod_lt_of_pos _ (by decide)
  have hle4 : aOff + 8 * j ≤ blk.size :=
    Nat.le_trans (Nat.le_add_right (aOff + 8 * j) 8) hbound
  have hi4 : aOff + 8 * j + 4 ≤ blk.size :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 8) (aOff + 8 * j)) hbound
  have ho4 : (aOff + 8 * j + 4) + 4 ≤ blk.size := by
    rw [show (aOff + 8 * j + 4) + 4 = aOff + 8 * j + 8 by
      rw [Nat.add_assoc, Nat.add_assoc]]
    exact hbound
  have e1s1 : e1 "s1" = some (.int (s.a : Int)) := by
    show (Env.update env "tmp" (.int w0)) "s1" = some (.int (s.a : Int))
    rw [env_update_ne (by decide : "tmp" ≠ "s1")]
    exact hs1
  have e2s1 : e2 "s1" = some (.int (s.a : Int)) := by
    show (Env.update e1 "aData" (.ptr aBlock (aOff + 8 * j + 4))) "s1" = some (.int (s.a : Int))
    rw [env_update_ne (by decide : "aData" ≠ "s1")]
    exact e1s1
  have e2s2 : e2 "s2" = some (.int (s.b : Int)) := by
    show (Env.update e1 "aData" (.ptr aBlock (aOff + 8 * j + 4))) "s2" = some (.int (s.b : Int))
    rw [env_update_ne (by decide : "aData" ≠ "s2")]
    show (Env.update env "tmp" (.int w0)) "s2" = some (.int (s.b : Int))
    rw [env_update_ne (by decide : "tmp" ≠ "s2")]
    exact hs2
  have e2tmp : e2 "tmp" = some (.int w0) := by
    show (Env.update e1 "aData" (.ptr aBlock (aOff + 8 * j + 4))) "tmp" = some (.int w0)
    rw [env_update_ne (by decide : "aData" ≠ "tmp")]
    show (Env.update env "tmp" (.int w0)) "tmp" = some (.int w0)
    rw [env_update_same]
  have e2ad : e2 "aData" = some (.ptr aBlock (aOff + 8 * j + 4)) := by
    show (Env.update e1 "aData" (.ptr aBlock (aOff + 8 * j + 4))) "aData"
      = some (.ptr aBlock (aOff + 8 * j + 4))
    rw [env_update_same]
  have e3ad : e3 "aData" = some (.ptr aBlock (aOff + 8 * j + 4)) := by
    show (Env.update e2 "s1" (.int a1)) "aData" = some (.ptr aBlock (aOff + 8 * j + 4))
    rw [env_update_ne (by decide : "s1" ≠ "aData")]
    exact e2ad
  have e3s1 : e3 "s1" = some (.int a1) := by
    show (Env.update e2 "s1" (.int a1)) "s1" = some (.int a1)
    rw [env_update_same]
  have e3s2 : e3 "s2" = some (.int (s.b : Int)) := by
    show (Env.update e2 "s1" (.int a1)) "s2" = some (.int (s.b : Int))
    rw [env_update_ne (by decide : "s1" ≠ "s2")]
    exact e2s2
  have e4tmp : e4 "tmp" = some (.int w1) := by
    show (Env.update e3 "tmp" (.int w1)) "tmp" = some (.int w1)
    rw [env_update_same]
  have e4ad : e4 "aData" = some (.ptr aBlock (aOff + 8 * j + 4)) := by
    show (Env.update e3 "tmp" (.int w1)) "aData" = some (.ptr aBlock (aOff + 8 * j + 4))
    rw [env_update_ne (by decide : "tmp" ≠ "aData")]
    exact e3ad
  have e4s1 : e4 "s1" = some (.int a1) := by
    show (Env.update e3 "tmp" (.int w1)) "s1" = some (.int a1)
    rw [env_update_ne (by decide : "tmp" ≠ "s1")]
    exact e3s1
  have e4s2 : e4 "s2" = some (.int (s.b : Int)) := by
    show (Env.update e3 "tmp" (.int w1)) "s2" = some (.int (s.b : Int))
    rw [env_update_ne (by decide : "tmp" ≠ "s2")]
    exact e3s2
  have e5ad : e5 "aData" = some (.ptr aBlock (aOff + 8 * (j + 1))) := by
    show (Env.update e4 "aData" (.ptr aBlock (aOff + 8 * (j + 1)))) "aData"
      = some (.ptr aBlock (aOff + 8 * (j + 1)))
    rw [env_update_same]
  have e5s1 : e5 "s1" = some (.int a1) := by
    show (Env.update e4 "aData" (.ptr aBlock (aOff + 8 * (j + 1)))) "s1" = some (.int a1)
    rw [env_update_ne (by decide : "aData" ≠ "s1")]
    exact e4s1
  have e5s2 : e5 "s2" = some (.int (s.b : Int)) := by
    show (Env.update e4 "aData" (.ptr aBlock (aOff + 8 * (j + 1)))) "s2"
      = some (.int (s.b : Int))
    rw [env_update_ne (by decide : "aData" ≠ "s2")]
    exact e4s2
  have e5tmp : e5 "tmp" = some (.int w1) := by
    show (Env.update e4 "aData" (.ptr aBlock (aOff + 8 * (j + 1)))) "tmp" = some (.int w1)
    rw [env_update_ne (by decide : "aData" ≠ "tmp")]
    exact e4tmp
  have e2tmpEval : Sealean.C.Source.evalExpr e2 m (.var "tmp" .u32) = .ok (.int w0) := by
    simp [Sealean.C.Source.evalExpr, e2tmp]
  have e5tmpEval : Sealean.C.Source.evalExpr e5 m (.var "tmp" .u32) = .ok (.int w1) := by
    simp [Sealean.C.Source.evalExpr, e5tmp]
  have hload0 : Sealean.C.Source.evalExpr env m dataWord0 = .ok (.int w0) :=
    pairLoad0Eval (L := w0) hblk hle4 hdata h0
  have hinc0 : Sealean.C.Source.evalExpr env m
      (.addrOfIndex (.var "aData" (.ptr .u32)) (.num 1 .int) (.ptr .u32))
      = .ok (.ptr aBlock (aOff + 8 * j + 4)) :=
    pairIncEval hblk hi4 hdata
  have hs1e2 : Sealean.C.Source.evalExpr e2 m
      (.arith .add (.var "s1" .u32)
        (.arith .add (.var "tmp" .u32) (.var "s2" .u32) .u32) .u32) = .ok (.int a1) :=
    evalExpr_s1_add e2s1 e2s2 e2tmpEval rfl (Int.natCast_nonneg _) ha
      (Int.natCast_nonneg _) hb hw0n hw0l
  have hload1 : Sealean.C.Source.evalExpr e3 m dataWord0 = .ok (.int w1) :=
    pairLoad0Eval (L := w1) hblk hi4 e3ad h1
  have hinc1 : Sealean.C.Source.evalExpr e4 m
      (.addrOfIndex (.var "aData" (.ptr .u32)) (.num 1 .int) (.ptr .u32))
      = .ok (.ptr aBlock (aOff + 8 * (j + 1))) := by
    rw [pairIncEval hblk ho4 e4ad]
    rw [show (aOff + 8 * j + 4) + 4 = aOff + 8 * (j + 1) by omega]
  have hs2e5 : Sealean.C.Source.evalExpr e5 m
      (.arith .add (.var "s2" .u32)
        (.arith .add (.var "tmp" .u32) (.var "s1" .u32) .u32) .u32) = .ok (.int b1) :=
    evalExpr_s2_add e5s2 e5s1 e5tmpEval rfl (Int.natCast_nonneg _) hb ha1n ha1l
      hw1n hw1l
  have hc0 : castVal .u32 .u32 (.int w0) = .ok (.int w0) := castVal_u32_self hw0n hw0l
  have hc1 : castVal .u32 .u32 (.int w1) = .ok (.int w1) := castVal_u32_self hw1n hw1l
  have hcA : castVal .u32 .u32 (.int a1) = .ok (.int a1) := by
    rw [castVal_u32_mod, Int.emod_eq_of_lt ha1n ha1l]
  have hcB : castVal .u32 .u32 (.int b1) = .ok (.int b1) := by
    rw [castVal_u32_mod, Int.emod_eq_of_lt hb1n hb1l]
  have st1 : SStep ⟨env, m, p, rt, pairPrefix rest, K⟩
      (.step ⟨env, m, p, rt, pairLoad, .seq r1 K⟩) := SStep.seqStep
  have st2 : SStep ⟨env, m, p, rt, pairLoad, .seq r1 K⟩
      (.step ⟨e1, m, p, rt, r1, K⟩) :=
    SStep.assignLocal (v := .int w0) (v' := .int w0) hload0 hc0 SResume.seq
  have st3 : SStep ⟨e1, m, p, rt, r1, K⟩
      (.step ⟨e1, m, p, rt, pairInc, .seq r2 K⟩) := SStep.seqStep
  have st4 : SStep ⟨e1, m, p, rt, pairInc, .seq r2 K⟩
      (.step ⟨e2, m, p, rt, r2, K⟩) :=
    SStep.assignLocal (v := .ptr aBlock (aOff + 8 * j + 4))
      (v' := .ptr aBlock (aOff + 8 * j + 4)) hinc0 rfl SResume.seq
  have st5 : SStep ⟨e2, m, p, rt, r2, K⟩
      (.step ⟨e2, m, p, rt, pairS1, .seq r3 K⟩) := SStep.seqStep
  have st6 : SStep ⟨e2, m, p, rt, pairS1, .seq r3 K⟩
      (.step ⟨e3, m, p, rt, r3, K⟩) :=
    SStep.assignLocal (v := .int a1) (v' := .int a1) hs1e2 hcA SResume.seq
  have st7 : SStep ⟨e3, m, p, rt, r3, K⟩
      (.step ⟨e3, m, p, rt, pairLoad, .seq r4 K⟩) := SStep.seqStep
  have st8 : SStep ⟨e3, m, p, rt, pairLoad, .seq r4 K⟩
      (.step ⟨e4, m, p, rt, r4, K⟩) :=
    SStep.assignLocal (v := .int w1) (v' := .int w1) hload1 hc1 SResume.seq
  have st9 : SStep ⟨e4, m, p, rt, r4, K⟩
      (.step ⟨e4, m, p, rt, pairInc, .seq r5 K⟩) := SStep.seqStep
  have st10 : SStep ⟨e4, m, p, rt, pairInc, .seq r5 K⟩
      (.step ⟨e5, m, p, rt, r5, K⟩) :=
    SStep.assignLocal (v := .ptr aBlock (aOff + 8 * (j + 1)))
      (v' := .ptr aBlock (aOff + 8 * (j + 1))) hinc1 rfl SResume.seq
  have st11 : SStep ⟨e5, m, p, rt, r5, K⟩
      (.step ⟨e5, m, p, rt, pairS2, .seq rest K⟩) := SStep.seqStep
  have st12 : SStep ⟨e5, m, p, rt, pairS2, .seq rest K⟩
      (.step ⟨e6, m, p, rt, rest, K⟩) :=
    SStep.assignLocal (v := .int b1) (v' := .int b1) hs2e5 hcB SResume.seq
  exact SRunN.step st1 (SRunN.step st2 (SRunN.step st3 (SRunN.step st4
    (SRunN.step st5 (SRunN.step st6 (SRunN.step st7 (SRunN.step st8
    (SRunN.step st9 (SRunN.step st10 (SRunN.step st11 (SRunN.step st12
    (SRunN.zero ⟨e6, m, p, rt, rest, K⟩))))))))))))


theorem plainStepAt {p : Program} {rt : STy} {K : SCont} {e₀ : Env} {m : Mem}
    {aBlock : Block} {blk : Alloc} {aOff : Nat} {bytes : Bytes} {seed : Checksum} {j : Nat}
    (hblk : m.blocks aBlock = some blk)
    (hj : j < bytes.length / 8)
    (hbound : aOff + bytes.length ≤ blk.size)
    (halign : aOff % 4 = 0)
    (hdata : ∀ i, i < bytes.length → blk.data (aOff + i) = .byte (bytes.getD i 0))
    (hmod : bytes.length % 8 = 0)
    (hsa : seed.a < 2 ^ 32) (hsb : seed.b < 2 ^ 32) :
    SRun ⟨walLoopEnv e₀ aBlock aOff bytes .little seed j, m, p, rt, pairBody, K⟩
      (.step ⟨walLoopEnv e₀ aBlock aOff bytes .little seed (j + 1), m, p, rt, .skip, K⟩) := by
  have hj8 : 8 * j + 8 ≤ bytes.length := by
    have hle : j + 1 ≤ bytes.length / 8 := hj
    have hmul : (j + 1) * 8 ≤ bytes.length :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 8)).1 hle
    omega
  have hload := plainLoads hblk halign hdata hbound j hj8
  have henv := plainEnvAfter_walLoopEnv e₀ aBlock aOff bytes seed hj8
  have ha : ((extend .little seed (bytes.take (8 * j))).a : Int) < 2 ^ 32 :=
    int_of_nat_lt_pow (extend_a_lt .little hsa _)
  have hb : ((extend .little seed (bytes.take (8 * j))).b : Int) < 2 ^ 32 :=
    int_of_nat_lt_pow (extend_b_lt .little hsb _)
  have hstep := plainStep (p := p) (rt := rt) (K := K) (m := m) (aBlock := aBlock)
    (blk := blk) (aOff := aOff) (bytes := bytes) (order := .little)
    (s := extend .little seed (bytes.take (8 * j))) (j := j)
    hblk (by omega) hload.1 hload.2
    (walLoopEnv_aData e₀ aBlock aOff bytes .little seed j)
    (walLoopEnv_s1 e₀ aBlock aOff bytes .little seed j)
    (walLoopEnv_s2 e₀ aBlock aOff bytes .little seed j)
    ha hb rfl
  exact ⟨12, by simpa [henv] using hstep⟩

theorem swapStepAt {p : Program} {rt : STy} {K : SCont} {e₀ : Env} {m : Mem}
    {aBlock : Block} {blk : Alloc} {aOff : Nat} {bytes : Bytes} {seed : Checksum} {j : Nat}
    (hblk : m.blocks aBlock = some blk)
    (hj : j < bytes.length / 8)
    (hbound : aOff + bytes.length ≤ blk.size)
    (halign : aOff % 4 = 0)
    (hdata : ∀ i, i < bytes.length → blk.data (aOff + i) = .byte (bytes.getD i 0))
    (hmod : bytes.length % 8 = 0)
    (hsa : seed.a < 2 ^ 32) (hsb : seed.b < 2 ^ 32) :
    SRun ⟨walSwapEnv e₀ aBlock aOff bytes .big seed j, m, p, rt, swapBody, K⟩
      (.step ⟨walSwapEnv e₀ aBlock aOff bytes .big seed (j + 1), m, p, rt, .skip, K⟩) := by
  have hj8 : 8 * j + 8 ≤ bytes.length := by
    have hle : j + 1 ≤ bytes.length / 8 := hj
    have hmul : (j + 1) * 8 ≤ bytes.length :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 8)).1 hle
    omega
  have hload := plainLoads hblk halign hdata hbound j hj8
  have henv := swapEnvAfter_walSwapEnv e₀ aBlock aOff bytes seed hj8
  have ha : ((extend .big seed (bytes.take (8 * j))).a : Int) < 2 ^ 32 :=
    int_of_nat_lt_pow (extend_a_lt .big hsa _)
  have hb : ((extend .big seed (bytes.take (8 * j))).b : Int) < 2 ^ 32 :=
    int_of_nat_lt_pow (extend_b_lt .big hsb _)
  have hstep := swapStep (p := p) (rt := rt) (K := K) (m := m) (aBlock := aBlock)
    (blk := blk) (aOff := aOff) (bytes := bytes) (order := .big)
    (s := extend .big seed (bytes.take (8 * j))) (j := j)
    hblk (by omega) hload.1 hload.2
    (walSwapEnv_aData e₀ aBlock aOff bytes .big seed j)
    (walSwapEnv_s1 e₀ aBlock aOff bytes .big seed j)
    (walSwapEnv_s2 e₀ aBlock aOff bytes .big seed j)
    ha hb rfl
  exact ⟨6, by simpa [henv] using hstep⟩

/-! ## The one-past-end pointer at every index -/

theorem walLoopEnv_aEnd (e₀ : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (seed : Checksum) (k : Nat)
    (h : e₀ "aEnd" = some (.ptr aBlock (aOff + bytes.length))) :
    walLoopEnv e₀ aBlock aOff bytes order seed k "aEnd" =
      some (.ptr aBlock (aOff + bytes.length)) := by
  rw [walLoopEnv_other (y := "aEnd") _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
    (by decide)]
  exact h

theorem walSwapEnv_aEnd (e₀ : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (seed : Checksum) (k : Nat)
    (h : e₀ "aEnd" = some (.ptr aBlock (aOff + bytes.length))) :
    walSwapEnv e₀ aBlock aOff bytes order seed k "aEnd" =
      some (.ptr aBlock (aOff + bytes.length)) := by
  rw [walSwapEnv_other (y := "aEnd") _ _ _ _ _ _ _ (by decide) (by decide) (by decide)]
  exact h

theorem walUnrolledEnv_aEnd (e₀ : Env) (aBlock : Block) (aOff : Nat) (bytes : Bytes)
    (order : ByteOrder) (seed : Checksum) (j : Nat)
    (h : e₀ "aEnd" = some (.ptr aBlock (aOff + bytes.length))) :
    walUnrolledEnv e₀ aBlock aOff bytes order seed j "aEnd" =
      some (.ptr aBlock (aOff + bytes.length)) := by
  rw [walUnrolledEnv]
  exact walLoopEnv_aEnd e₀ aBlock aOff bytes order seed (8 * j) h

/-! ## One pair pass with its tail, and the unrolled body's runs -/

theorem pairPrefixStepAt {p : Program} {rt : STy} {K : SCont} {e₀ : Env} {m : Mem}
    {aBlock : Block} {blk : Alloc} {aOff : Nat} {bytes : Bytes} {seed : Checksum} {j : Nat}
    (rest : SStmt)
    (hblk : m.blocks aBlock = some blk)
    (hj : j < bytes.length / 8)
    (hbound : aOff + bytes.length ≤ blk.size)
    (halign : aOff % 4 = 0)
    (hdata : ∀ i, i < bytes.length → blk.data (aOff + i) = .byte (bytes.getD i 0))
    (hmod : bytes.length % 8 = 0)
    (hsa : seed.a < 2 ^ 32) (hsb : seed.b < 2 ^ 32) :
    SRun ⟨walLoopEnv e₀ aBlock aOff bytes .little seed j, m, p, rt, pairPrefix rest, K⟩
      (.step ⟨walLoopEnv e₀ aBlock aOff bytes .little seed (j + 1), m, p, rt, rest, K⟩) := by
  have hj8 : 8 * j + 8 ≤ bytes.length := by
    have hle : j + 1 ≤ bytes.length / 8 := hj
    have hmul : (j + 1) * 8 ≤ bytes.length :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 8)).1 hle
    omega
  have hload := plainLoads hblk halign hdata hbound j hj8
  have henv := plainEnvAfter_walLoopEnv e₀ aBlock aOff bytes seed hj8
  have ha : ((extend .little seed (bytes.take (8 * j))).a : Int) < 2 ^ 32 :=
    int_of_nat_lt_pow (extend_a_lt .little hsa _)
  have hb : ((extend .little seed (bytes.take (8 * j))).b : Int) < 2 ^ 32 :=
    int_of_nat_lt_pow (extend_b_lt .little hsb _)
  have hstep := pairPrefixStep (p := p) (rt := rt) (K := K) (rest := rest) (m := m)
    (aBlock := aBlock) (blk := blk) (aOff := aOff) (bytes := bytes) (order := .little)
    (s := extend .little seed (bytes.take (8 * j))) (j := j)
    hblk (by omega) hload.1 hload.2
    (walLoopEnv_aData e₀ aBlock aOff bytes .little seed j)
    (walLoopEnv_s1 e₀ aBlock aOff bytes .little seed j)
    (walLoopEnv_s2 e₀ aBlock aOff bytes .little seed j)
    ha hb rfl
  exact ⟨12, by simpa [henv] using hstep⟩

/-- The unrolled body's remaining statements after `n` pairs. -/
def unrolledRest : Nat → SStmt
  | 0 => .skip
  | n + 1 => pairPrefix (unrolledRest n)

theorem unrolledRest_zero : unrolledRest 0 = .skip := rfl

theorem unrolledRest_succ (n : Nat) : unrolledRest (n + 1) = pairPrefix (unrolledRest n) := rfl

theorem unrolledRest_eight : unrolledRest 8 = unrolledBody := by decide

/-- `n` consecutive pair passes from pair index `k` run the remaining unrolled
statements to the end. -/
theorem unrolledRest_run {p : Program} {rt : STy} {K : SCont} {e₀ : Env} {m : Mem}
    {aBlock : Block} {blk : Alloc} {aOff : Nat} {bytes : Bytes} {seed : Checksum}
    {k : Nat} (n : Nat)
    (hblk : m.blocks aBlock = some blk)
    (hk : k + n ≤ bytes.length / 8)
    (hbound : aOff + bytes.length ≤ blk.size)
    (halign : aOff % 4 = 0)
    (hdata : ∀ i, i < bytes.length → blk.data (aOff + i) = .byte (bytes.getD i 0))
    (hmod : bytes.length % 8 = 0)
    (hsa : seed.a < 2 ^ 32) (hsb : seed.b < 2 ^ 32) :
    SRun ⟨walLoopEnv e₀ aBlock aOff bytes .little seed k, m, p, rt, unrolledRest n, K⟩
      (.step ⟨walLoopEnv e₀ aBlock aOff bytes .little seed (k + n), m, p, rt, .skip, K⟩) := by
  have aux : ∀ (n : Nat) (k : Nat), k + n ≤ bytes.length / 8 →
      SRun ⟨walLoopEnv e₀ aBlock aOff bytes .little seed k, m, p, rt, unrolledRest n, K⟩
        (.step ⟨walLoopEnv e₀ aBlock aOff bytes .little seed (k + n), m, p, rt, .skip, K⟩) := by
    intro n
    induction n with
    | zero =>
        intro k _
        rw [unrolledRest_zero]
        exact SRun.zero _
    | succ n ih =>
        intro k hk
        rw [unrolledRest_succ]
        have hkn : k < bytes.length / 8 := by omega
        have hk' : (k + 1) + n ≤ bytes.length / 8 := by omega
        have hfirst := pairPrefixStepAt (aOff := aOff) (bytes := bytes) (seed := seed)
          (e₀ := e₀) (m := m) (p := p) (K := K) (rt := rt) (j := k) (unrolledRest n)
          hblk hkn hbound halign hdata hmod hsa hsb
        have hnext := ih (k + 1) hk'
        have hsum : k + 1 + n = k + (n + 1) := by omega
        rw [hsum] at hnext
        exact SRun.trans hfirst hnext
  exact aux n k hk

/-! ## The three loop lemmas -/

theorem plainLoop_halts {p : Program} {K : SCont} {e₀ : Env} {m : Mem}
    {aBlock : Block} {blk : Alloc} {aOff : Nat} {bytes : Bytes} {seed : Checksum}
    (hblk : m.blocks aBlock = some blk)
    (hbound : aOff + bytes.length ≤ blk.size)
    (halign : aOff % 4 = 0)
    (hdata : ∀ i, i < bytes.length → blk.data (aOff + i) = .byte (bytes.getD i 0))
    (hmod : bytes.length % 8 = 0)
    (hpos : 1 ≤ bytes.length / 8)
    (hend : e₀ "aEnd" = some (.ptr aBlock (aOff + bytes.length)))
    (hsa : seed.a < 2 ^ 32) (hsb : seed.b < 2 ^ 32) :
    SRun ⟨walLoopEnv e₀ aBlock aOff bytes .little seed 0, m, p, .void,
          doWhileBlock pairBody, K⟩
      (.step ⟨walLoopEnv e₀ aBlock aOff bytes .little seed (bytes.length / 8),
          m, p, .void, .skip, K⟩) := by
  have hlen : bytes.length = 8 * (bytes.length / 8) := by
    have hd : 8 ∣ bytes.length := Nat.dvd_of_mod_eq_zero hmod
    have h := Nat.div_mul_cancel hd
    omega
  have hguard : ∀ j, 0 < j → j < bytes.length / 8 →
      Sealean.C.Source.evalCond (walLoopEnv e₀ aBlock aOff bytes .little seed j) m loopCond
        = .ok true := by
    intro j _ hj
    have h8 : 8 * j < bytes.length := by
      have hle : j + 1 ≤ bytes.length / 8 := hj
      have hmul : (j + 1) * 8 ≤ bytes.length :=
        (Nat.le_div_iff_mul_le (by decide : 0 < 8)).1 hle
      omega
    change Sealean.C.Source.evalCond (walLoopEnv e₀ aBlock aOff bytes .little seed j) m
      (.ptrCmp .lt (.var "aData" (.ptr .u32)) (.var "aEnd" (.ptr .u32))) = .ok true
    rw [evalCond_ptrCmp_lt (walLoopEnv_aData e₀ aBlock aOff bytes .little seed j)
      (walLoopEnv_aEnd e₀ aBlock aOff bytes .little seed j hend)]
    have hd : decide (aOff + 8 * j < aOff + bytes.length) = true := by
      by_cases h : aOff + 8 * j < aOff + bytes.length
      · simp [h]
      · omega
    rw [hd]
  have hexit : Sealean.C.Source.evalCond
      (walLoopEnv e₀ aBlock aOff bytes .little seed (bytes.length / 8)) m loopCond
        = .ok false := by
    change Sealean.C.Source.evalCond
      (walLoopEnv e₀ aBlock aOff bytes .little seed (bytes.length / 8)) m
      (.ptrCmp .lt (.var "aData" (.ptr .u32)) (.var "aEnd" (.ptr .u32))) = .ok false
    rw [evalCond_ptrCmp_lt
      (walLoopEnv_aData e₀ aBlock aOff bytes .little seed (bytes.length / 8))
      (walLoopEnv_aEnd e₀ aBlock aOff bytes .little seed (bytes.length / 8) hend)]
    have hd : decide (aOff + 8 * (bytes.length / 8) < aOff + bytes.length) = false := by
      have h : ¬ (aOff + 8 * (bytes.length / 8) < aOff + bytes.length) := by omega
      simp [h]
    rw [hd]
  have hstart : SRun ⟨walLoopEnv e₀ aBlock aOff bytes .little seed 0, m, p, .void,
      doWhileBlock pairBody, K⟩
      (.step ⟨walLoopEnv e₀ aBlock aOff bytes .little seed 0, m, p, .void,
        doWhile pairBody, .seq .skip K⟩) :=
    SRun.stepAny SStep.seqStep
  refine SRun.trans hstart (doWhileChain (body := pairBody) (cond := loopCond)
    (EnvAt := walLoopEnv e₀ aBlock aOff bytes .little seed)
    (K := .seq .skip K) (m := m) (p := p) (rt := .void) (total := bytes.length / 8)
    (oexit := .step ⟨walLoopEnv e₀ aBlock aOff bytes .little seed (bytes.length / 8),
      m, p, .void, .skip, K⟩) hpos ?_ hguard hexit SResume.seq)
  intro j K' hj
  exact plainStepAt hblk hj hbound halign hdata hmod hsa hsb

theorem swapLoop_halts {p : Program} {K : SCont} {e₀ : Env} {m : Mem}
    {aBlock : Block} {blk : Alloc} {aOff : Nat} {bytes : Bytes} {seed : Checksum}
    (hblk : m.blocks aBlock = some blk)
    (hbound : aOff + bytes.length ≤ blk.size)
    (halign : aOff % 4 = 0)
    (hdata : ∀ i, i < bytes.length → blk.data (aOff + i) = .byte (bytes.getD i 0))
    (hmod : bytes.length % 8 = 0)
    (hpos : 1 ≤ bytes.length / 8)
    (hend : e₀ "aEnd" = some (.ptr aBlock (aOff + bytes.length)))
    (hsa : seed.a < 2 ^ 32) (hsb : seed.b < 2 ^ 32) :
    SRun ⟨walSwapEnv e₀ aBlock aOff bytes .big seed 0, m, p, .void,
          doWhileBlock swapBody, K⟩
      (.step ⟨walSwapEnv e₀ aBlock aOff bytes .big seed (bytes.length / 8),
          m, p, .void, .skip, K⟩) := by
  have hlen : bytes.length = 8 * (bytes.length / 8) := by
    have hd : 8 ∣ bytes.length := Nat.dvd_of_mod_eq_zero hmod
    have h := Nat.div_mul_cancel hd
    omega
  have hguard : ∀ j, 0 < j → j < bytes.length / 8 →
      Sealean.C.Source.evalCond (walSwapEnv e₀ aBlock aOff bytes .big seed j) m loopCond
        = .ok true := by
    intro j _ hj
    have h8 : 8 * j < bytes.length := by
      have hle : j + 1 ≤ bytes.length / 8 := hj
      have hmul : (j + 1) * 8 ≤ bytes.length :=
        (Nat.le_div_iff_mul_le (by decide : 0 < 8)).1 hle
      omega
    change Sealean.C.Source.evalCond (walSwapEnv e₀ aBlock aOff bytes .big seed j) m
      (.ptrCmp .lt (.var "aData" (.ptr .u32)) (.var "aEnd" (.ptr .u32))) = .ok true
    rw [evalCond_ptrCmp_lt (walSwapEnv_aData e₀ aBlock aOff bytes .big seed j)
      (walSwapEnv_aEnd e₀ aBlock aOff bytes .big seed j hend)]
    have hd : decide (aOff + 8 * j < aOff + bytes.length) = true := by
      by_cases h : aOff + 8 * j < aOff + bytes.length
      · simp [h]
      · omega
    rw [hd]
  have hexit : Sealean.C.Source.evalCond
      (walSwapEnv e₀ aBlock aOff bytes .big seed (bytes.length / 8)) m loopCond
        = .ok false := by
    change Sealean.C.Source.evalCond
      (walSwapEnv e₀ aBlock aOff bytes .big seed (bytes.length / 8)) m
      (.ptrCmp .lt (.var "aData" (.ptr .u32)) (.var "aEnd" (.ptr .u32))) = .ok false
    rw [evalCond_ptrCmp_lt
      (walSwapEnv_aData e₀ aBlock aOff bytes .big seed (bytes.length / 8))
      (walSwapEnv_aEnd e₀ aBlock aOff bytes .big seed (bytes.length / 8) hend)]
    have hd : decide (aOff + 8 * (bytes.length / 8) < aOff + bytes.length) = false := by
      have h : ¬ (aOff + 8 * (bytes.length / 8) < aOff + bytes.length) := by omega
      simp [h]
    rw [hd]
  have hstart : SRun ⟨walSwapEnv e₀ aBlock aOff bytes .big seed 0, m, p, .void,
      doWhileBlock swapBody, K⟩
      (.step ⟨walSwapEnv e₀ aBlock aOff bytes .big seed 0, m, p, .void,
        doWhile swapBody, .seq .skip K⟩) :=
    SRun.stepAny SStep.seqStep
  refine SRun.trans hstart (doWhileChain (body := swapBody) (cond := loopCond)
    (EnvAt := walSwapEnv e₀ aBlock aOff bytes .big seed)
    (K := .seq .skip K) (m := m) (p := p) (rt := .void) (total := bytes.length / 8)
    (oexit := .step ⟨walSwapEnv e₀ aBlock aOff bytes .big seed (bytes.length / 8),
      m, p, .void, .skip, K⟩) hpos ?_ hguard hexit SResume.seq)
  intro j K' hj
  exact swapStepAt hblk hj hbound halign hdata hmod hsa hsb

theorem unrolledLoop_halts {p : Program} {K : SCont} {e₀ : Env} {m : Mem}
    {aBlock : Block} {blk : Alloc} {aOff : Nat} {bytes : Bytes} {seed : Checksum}
    (hblk : m.blocks aBlock = some blk)
    (hbound : aOff + bytes.length ≤ blk.size)
    (halign : aOff % 4 = 0)
    (hdata : ∀ i, i < bytes.length → blk.data (aOff + i) = .byte (bytes.getD i 0))
    (hmod : bytes.length % 64 = 0)
    (hpos : 1 ≤ bytes.length / 64)
    (hend : e₀ "aEnd" = some (.ptr aBlock (aOff + bytes.length)))
    (hsa : seed.a < 2 ^ 32) (hsb : seed.b < 2 ^ 32) :
    SRun ⟨walUnrolledEnv e₀ aBlock aOff bytes .little seed 0, m, p, .void,
          doWhileBlock unrolledBody, K⟩
      (.step ⟨walUnrolledEnv e₀ aBlock aOff bytes .little seed (bytes.length / 64),
          m, p, .void, .skip, K⟩) := by
  have hlen64 : bytes.length = 64 * (bytes.length / 64) := by
    have hd : 64 ∣ bytes.length := Nat.dvd_of_mod_eq_zero hmod
    have h := Nat.div_mul_cancel hd
    omega
  have hlen : bytes.length = 8 * (bytes.length / 8) := by
    have hd : 8 ∣ bytes.length := Nat.dvd_of_mod_eq_zero (by omega)
    have h := Nat.div_mul_cancel hd
    omega
  have hbody : ∀ (j : Nat) (K' : SCont), j < bytes.length / 64 →
      SRun ⟨walUnrolledEnv e₀ aBlock aOff bytes .little seed j, m, p, .void,
          unrolledBody, K'⟩
        (.step ⟨walUnrolledEnv e₀ aBlock aOff bytes .little seed (j + 1), m, p, .void,
          .skip, K'⟩) := by
    intro j K' hj
    have hk : 8 * j + 8 ≤ bytes.length / 8 := by
      refine (Nat.le_div_iff_mul_le (by decide : 0 < 8)).2 ?_
      have hle : j + 1 ≤ bytes.length / 64 := hj
      have hmul : 64 * (j + 1) ≤ bytes.length := by
        rw [hlen64]
        exact Nat.mul_le_mul_left 64 hle
      omega
    have hrun := unrolledRest_run (k := 8 * j) (n := 8) (K := K')
      (e₀ := e₀) (aBlock := aBlock) (aOff := aOff) (bytes := bytes) (seed := seed)
      (m := m) (p := p) (rt := .void) hblk hk hbound halign hdata (by omega) hsa hsb
    rw [unrolledRest_eight] at hrun
    simpa [walUnrolledEnv, show 8 * j + 8 = 8 * (j + 1) by omega] using hrun
  have hguard : ∀ j, 0 < j → j < bytes.length / 64 →
      Sealean.C.Source.evalCond (walUnrolledEnv e₀ aBlock aOff bytes .little seed j) m loopCond
        = .ok true := by
    intro j _ hj
    have h64 : 64 * j < bytes.length := by
      have hle : j + 1 ≤ bytes.length / 64 := hj
      have hmul : (j + 1) * 64 ≤ bytes.length :=
        (Nat.le_div_iff_mul_le (by decide : 0 < 64)).1 hle
      omega
    change Sealean.C.Source.evalCond (walUnrolledEnv e₀ aBlock aOff bytes .little seed j) m
      (.ptrCmp .lt (.var "aData" (.ptr .u32)) (.var "aEnd" (.ptr .u32))) = .ok true
    rw [evalCond_ptrCmp_lt (walUnrolledEnv_aData e₀ aBlock aOff bytes .little seed j)
      (walUnrolledEnv_aEnd e₀ aBlock aOff bytes .little seed j hend)]
    have hd : decide (aOff + 64 * j < aOff + bytes.length) = true := by
      by_cases h : aOff + 64 * j < aOff + bytes.length
      · simp [h]
      · omega
    rw [hd]
  have hexit : Sealean.C.Source.evalCond
      (walUnrolledEnv e₀ aBlock aOff bytes .little seed (bytes.length / 64)) m loopCond
        = .ok false := by
    change Sealean.C.Source.evalCond
      (walUnrolledEnv e₀ aBlock aOff bytes .little seed (bytes.length / 64)) m
      (.ptrCmp .lt (.var "aData" (.ptr .u32)) (.var "aEnd" (.ptr .u32))) = .ok false
    rw [evalCond_ptrCmp_lt
      (walUnrolledEnv_aData e₀ aBlock aOff bytes .little seed (bytes.length / 64))
      (walUnrolledEnv_aEnd e₀ aBlock aOff bytes .little seed (bytes.length / 64) hend)]
    have hd : decide (aOff + 64 * (bytes.length / 64) < aOff + bytes.length) = false := by
      have h : ¬ (aOff + 64 * (bytes.length / 64) < aOff + bytes.length) := by omega
      simp [h]
    rw [hd]
  have hstart : SRun ⟨walUnrolledEnv e₀ aBlock aOff bytes .little seed 0, m, p, .void,
      doWhileBlock unrolledBody, K⟩
      (.step ⟨walUnrolledEnv e₀ aBlock aOff bytes .little seed 0, m, p, .void,
        doWhile unrolledBody, .seq .skip K⟩) :=
    SRun.stepAny SStep.seqStep
  refine SRun.trans hstart (doWhileChain (body := unrolledBody) (cond := loopCond)
    (EnvAt := walUnrolledEnv e₀ aBlock aOff bytes .little seed)
    (K := .seq .skip K) (m := m) (p := p) (rt := .void) (total := bytes.length / 64)
    (oexit := .step ⟨walUnrolledEnv e₀ aBlock aOff bytes .little seed (bytes.length / 64),
      m, p, .void, .skip, K⟩) hpos hbody hguard hexit SResume.seq)


/-! ## Concrete loop evidence -/

/-- The caller's environment at the loop head of the one-group witness: the
cursor at the block's start, the one-past-end pointer bound, both accumulators
zero, and `tmp` undefined. -/
def walPairLoopEnv : Env :=
  Env.update (Env.update (Env.update (Env.update (Env.update (fun _ => none)
    "aData" (.ptr 1 0)) "aEnd" (.ptr 1 8)) "s1" (.int 0)) "s2" (.int 0)) "tmp" .undef

/-- The caller's environment at the loop head of the 64-byte witness. -/
def wal64LoopEnv : Env :=
  Env.update (Env.update (Env.update (Env.update (Env.update (fun _ => none)
    "aData" (.ptr 1 0)) "aEnd" (.ptr 1 64)) "s1" (.int 0)) "s2" (.int 0)) "tmp" .undef

/-- The little-endian fold of the 64-byte witness. -/
theorem extend_64_little :
    extend .little ⟨0, 0⟩ wal64Bytes = ⟨0x4e0bc984, 0xd4b3926c⟩ := by
  decide

/-- One iteration of the ordinary native pair loop on the one-group witness:
the loop runs once, exits at the one-past-end cursor, and leaves the fold's
pair in the accumulators. -/
theorem plainLoop_pair :
    SRun ⟨walLoopEnv walPairLoopEnv 1 0 walPairBytes .little ⟨0, 0⟩ 0,
        walNullMem, walChecksumProg, .void, doWhileBlock pairBody, .stop⟩
      (.step ⟨walLoopEnv walPairLoopEnv 1 0 walPairBytes .little ⟨0, 0⟩
          (walPairBytes.length / 8), walNullMem, walChecksumProg, .void, .skip, .stop⟩) ∧
      (walLoopEnv walPairLoopEnv 1 0 walPairBytes .little ⟨0, 0⟩
          (walPairBytes.length / 8)) "s1" = some (.int (0x03020100 : Int)) ∧
      (walLoopEnv walPairLoopEnv 1 0 walPairBytes .little ⟨0, 0⟩
          (walPairBytes.length / 8)) "s2" = some (.int (0x0A080604 : Int)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine plainLoop_halts (blk := bytesAlloc walPairBytes) rfl (by decide) (by decide)
      ?_ (by decide) (by decide) ?_ (by decide) (by decide)
    · intro i _
      simp [bytesAlloc]
    · simp [walPairLoopEnv, Env.update, walPairBytes]
  · have htake : walPairBytes.take (8 * (walPairBytes.length / 8)) = walPairBytes := by
      decide
    simp [walLoopEnv_s1, htake, extend_pair_little]
  · have htake : walPairBytes.take (8 * (walPairBytes.length / 8)) = walPairBytes := by
      decide
    simp [walLoopEnv_s2, htake, extend_pair_little]

/-- One iteration of the swapped loop on the one-group witness, with the
big-endian fold in the accumulators. -/
theorem swapLoop_pair :
    SRun ⟨walSwapEnv walPairLoopEnv 1 0 walPairBytes .big ⟨0, 0⟩ 0,
        walNullMem, walChecksumProg, .void, doWhileBlock swapBody, .stop⟩
      (.step ⟨walSwapEnv walPairLoopEnv 1 0 walPairBytes .big ⟨0, 0⟩
          (walPairBytes.length / 8), walNullMem, walChecksumProg, .void, .skip, .stop⟩) ∧
      (walSwapEnv walPairLoopEnv 1 0 walPairBytes .big ⟨0, 0⟩
          (walPairBytes.length / 8)) "s1" = some (.int (0x00010203 : Int)) ∧
      (walSwapEnv walPairLoopEnv 1 0 walPairBytes .big ⟨0, 0⟩
          (walPairBytes.length / 8)) "s2" = some (.int (0x0406080A : Int)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine swapLoop_halts (blk := bytesAlloc walPairBytes) rfl (by decide) (by decide)
      ?_ (by decide) (by decide) ?_ (by decide) (by decide)
    · intro i _
      simp [bytesAlloc]
    · simp [walPairLoopEnv, Env.update, walPairBytes]
  · have htake : walPairBytes.take (8 * (walPairBytes.length / 8)) = walPairBytes := by
      decide
    simp [walSwapEnv_s1, htake, extend_pair_big]
  · have htake : walPairBytes.take (8 * (walPairBytes.length / 8)) = walPairBytes := by
      decide
    simp [walSwapEnv_s2, htake, extend_pair_big]

/-- One iteration of the 64-byte unrolled loop on its witness: eight pair
passes in one loop iteration, exiting at the one-past-end cursor with the
fold's pair in the accumulators. -/
theorem unrolledLoop_64 :
    SRun ⟨walUnrolledEnv wal64LoopEnv 1 0 wal64Bytes .little ⟨0, 0⟩ 0,
        walUnrolledMem, walChecksumProg, .void, doWhileBlock unrolledBody, .stop⟩
      (.step ⟨walUnrolledEnv wal64LoopEnv 1 0 wal64Bytes .little ⟨0, 0⟩
          (wal64Bytes.length / 64), walUnrolledMem, walChecksumProg, .void, .skip,
          .stop⟩) ∧
      (walUnrolledEnv wal64LoopEnv 1 0 wal64Bytes .little ⟨0, 0⟩
          (wal64Bytes.length / 64)) "s1" = some (.int (0x4e0bc984 : Int)) ∧
      (walUnrolledEnv wal64LoopEnv 1 0 wal64Bytes .little ⟨0, 0⟩
          (wal64Bytes.length / 64)) "s2" = some (.int (0xd4b3926c : Int)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine unrolledLoop_halts (blk := bytesAlloc wal64Bytes) rfl (by decide) (by decide)
      ?_ (by decide) (by decide) ?_ (by decide) (by decide)
    · intro i _
      simp [bytesAlloc]
    · simp [wal64LoopEnv, Env.update, wal64Bytes, walPairBytes]
  · have htake : wal64Bytes.take (64 * (wal64Bytes.length / 64)) = wal64Bytes := by
      decide
    simp [walUnrolledEnv_s1, htake, extend_64_little]
  · have htake : wal64Bytes.take (64 * (wal64Bytes.length / 64)) = wal64Bytes := by
      decide
    simp [walUnrolledEnv_s2, htake, extend_64_little]


/-! ## S4 groundwork: the caller's parameters and the branch tests -/

/-- The five parameters the emitted function binds, at an admitted call's values. -/
theorem bindParams_walChecksum (native : Bool) (aBlock : Block) (aOff : Nat)
    (nByte : Nat) (aIn : Val) (aOutBlock : Block) (aOutOff : Nat) :
    (Sealean.C.Source.bindParams walChecksumEmittedFunc.params
        [.int (if native then 1 else 0), .ptr aBlock aOff, .int (nByte : Int), aIn,
         .ptr aOutBlock aOutOff]) "nativeCksum" =
        some (.int (if native then 1 else 0)) ∧
      (Sealean.C.Source.bindParams walChecksumEmittedFunc.params
        [.int (if native then 1 else 0), .ptr aBlock aOff, .int (nByte : Int), aIn,
         .ptr aOutBlock aOutOff]) "a" = some (.ptr aBlock aOff) ∧
      (Sealean.C.Source.bindParams walChecksumEmittedFunc.params
        [.int (if native then 1 else 0), .ptr aBlock aOff, .int (nByte : Int), aIn,
         .ptr aOutBlock aOutOff]) "nByte" = some (.int (nByte : Int)) ∧
      (Sealean.C.Source.bindParams walChecksumEmittedFunc.params
        [.int (if native then 1 else 0), .ptr aBlock aOff, .int (nByte : Int), aIn,
         .ptr aOutBlock aOutOff]) "aIn" = some aIn ∧
      (Sealean.C.Source.bindParams walChecksumEmittedFunc.params
        [.int (if native then 1 else 0), .ptr aBlock aOff, .int (nByte : Int), aIn,
         .ptr aOutBlock aOutOff]) "aOut" = some (.ptr aOutBlock aOutOff) := by
  rw [walChecksumEmittedFunc_shape.2.2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Sealean.C.Source.bindParams]

/-- A null pointer tests false. -/
theorem truthy_ptr_null : Val.truthy (Val.ptr 0 0) = .ok false := rfl

/-- A live pointer tests true. -/
theorem truthy_ptr_live {b : Block} {o : Offset} (h : b ≠ 0) :
    Val.truthy (.ptr b o) = .ok true := by
  simp [Val.truthy, h]

/-- The zero integer tests false. -/
theorem truthy_int_zero : Val.truthy (.int 0) = .ok false := rfl

/-- A nonzero integer tests true. -/
theorem truthy_int_ne {x : Int} (h : x ≠ 0) : Val.truthy (.int x) = .ok true := by
  simp [Val.truthy, h]

/-- The emitted `(uint32_t *)` cast preserves the pointer value. -/
theorem castVal_u8_u32_ptr {b : Block} {o : Offset} :
    castVal (.ptr .u8) (.ptr .u32) (.ptr b o) = .ok (.ptr b o) := by
  simp [castVal, Val.cast, STy.target, Ty.isPointer]

/-- The seed test: a value's truthiness. -/
theorem evalCond_seedCond {env : Env} {m : Mem} {v : Val}
    (h : env "aIn" = some v) :
    Sealean.C.Source.evalCond env m seedCond = Val.truthy v := by
  simp [seedCond, Sealean.C.Source.evalCond, Sealean.C.Source.evalExpr, h]

/-- The `!nativeCksum` test: true exactly at the zero selector. -/
theorem evalCond_swapCond {env : Env} {m : Mem} {n : Int}
    (h : env "nativeCksum" = some (.int n)) :
    Sealean.C.Source.evalCond env m swapCond = .ok (decide (n = 0)) := by
  by_cases hn : n = 0
  · subst hn
    simp [swapCond, Sealean.C.Source.evalCond, Sealean.C.Source.evalExpr, h, Val.unary,
      Val.truthy]
  · simp [swapCond, Sealean.C.Source.evalCond, Sealean.C.Source.evalExpr, h, Val.unary,
      Val.truthy, hn]

/-! ## Reassembling a stored word: the `u32` roundtrip -/

theorem encodeInt_u32 (x : Int) :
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

theorem decodeBytes_byte4 (a b c d : UInt8) :
    Chunk.decodeBytes [MemVal.byte a, MemVal.byte b, MemVal.byte c, MemVal.byte d] =
      some ((a.toNat : Int) + 256 * ((b.toNat : Int) + 256 * ((c.toNat : Int) + 256 * (d.toNat : Int)))) := by
  simp [Chunk.decodeBytes]

theorem decodeBytes_encodeInt_u32 {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 32) :
    Chunk.decodeBytes (Chunk.encodeInt .u32 x) = some x := by
  rw [encodeInt_u32, decodeBytes_byte4, Option.some.injEq]
  have hbyte : ∀ n : Nat, (UInt8.ofNat n).toNat = n % 256 := fun n => rfl
  simp only [hbyte]
  have hm : ∀ d : Int, ((x / d) % 256).toNat % 256 = ((x / d) % 256).toNat := by
    intro d
    have hnon : 0 ≤ (x / d) % 256 := Int.emod_nonneg _ (by decide)
    have hcast : ((((x / d) % 256).toNat : Nat) : Int) = (x / d) % 256 :=
      Int.toNat_of_nonneg hnon
    have hnlt : ((x / d) % 256).toNat < 256 := by omega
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
    rw [← hp]; exact h1
  omega

end Sealean.Sqlite.Wal
