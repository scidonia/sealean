/-
The pinned SQLite WAL frame decoder as a source program, its canonical body and
the admission under which its source theorem is stated.

`Sealean/Sqlite/Wal/Decoder.lean` emits `walDecoderProg` from the pinned
`c/sqlite/wal_pin.c` with a trusted reader. This module ties the emitted
decoder body to a term written out of the shared source constructors, names the
helper and checksum entries of the emitted program, and fixes the admission,
the caller frame and the call-free program-transfer vocabulary the correctness
proof uses. The statement of the decoder theorem and its proof live here too;
the emitted term is never assumed, only related to the canonical surface by a
kernel-checked equality.
-/

import Sealean.Sqlite.Wal.Decoder
import Sealean.Sqlite.Wal.Checksum
import Sealean.Sqlite.Wal.Spec
import Sealean.C.Source.Compose
import Sealean.C.Source.Theorem

namespace Sealean.Sqlite.Wal

open Sealean
open Sealean.C.Source

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-! ## The canonical decoder body -/

/-- The pinned type of the WAL context pointer. -/
def walPWalTy : STy := .ptr (.struct "Wal" 144 8)

/-- `&pWal->hdr`. -/
def walHdrPtr : SExpr :=
  .addrOfField (.var "pWal" walPWalTy) "hdr" 72 (.ptr (.struct "WalIndexHdr" 48 4))

/-- `pWal->hdr.aFrameCksum`, the rolling pair. -/
def walCksumPtr : SExpr := .decay walHdrPtr "aFrameCksum" 24 (.ptr .u32)

/-- `&pWal->hdr.aSalt`, the WAL header's eight salt bytes. -/
def walSaltAddr : SExpr := .addrOfField walHdrPtr "aSalt" 32 (.ptr (.array .u32 2))

/-- `pWal->szPage`, the page size the decoder is handed. -/
def walSzPage : SExpr := .fieldLoad (.var "pWal" walPWalTy) "szPage" 56 .u32

/-- `pWal->hdr.bigEndCksum`, the checksum order selector. -/
def walBigEnd : SExpr := .fieldLoad walHdrPtr "bigEndCksum" 13 .u8

/-- `&aFrame[k]`. -/
def walFrameByte (k : Nat) : SExpr :=
  .addrOfIndex (.var "aFrame" (.ptr .u8)) (.num k .int) (.ptr .u8)

/-- `aCksum[k]`, a word of the rolling pair. -/
def walAcksumWord (k : Nat) : SExpr :=
  .index (.var "aCksum" (.ptr .u32)) (.num k .int) .u32

/-- The three hoisted temporaries the reader prepends. -/
def walDecTmpDecls (rest : SStmt) : SStmt :=
  .seq (.decl "tmp" .u32 (.undef .u32))
    (.seq (.decl "tmp2" .u32 (.undef .u32))
      (.seq (.decl "tmp3" .u32 (.undef .u32)) rest))

/-- `int nativeCksum;` -/
def walDecNativeDecl : SStmt := .decl "nativeCksum" .int (.undef .int)

/-- `uint32_t *aCksum = pWal->hdr.aFrameCksum;` -/
def walDecCksumDecl : SStmt := .decl "aCksum" (.ptr .u32) walCksumPtr

/-- `uint32_t pgno;` -/
def walDecPgnoDecl : SStmt := .decl "pgno" .u32 (.undef .u32)

/-- The salt guard: a mismatch returns zero before the checksum. -/
def walDecSaltIf : SStmt :=
  .ite (.cmp .ne (.memcmp walSaltAddr (walFrameByte 8) 8) (.num 0 .int))
    (.ret (some (.num 0 .int))) .skip

/-- `pgno = sqlite3Get4byte(&aFrame[0]);` -/
def walDecPgnoCall : SStmt :=
  .call "sqlite3Get4byte" [walFrameByte 0] (some ("pgno", .u32))

/-- The page-number guard. -/
def walDecPgnoIf : SStmt :=
  .ite (.cmp .eq (.var "pgno" .u32) (.num 0 .int))
    (.ret (some (.num 0 .int))) .skip

/-- The page-size guard. -/
def walDecPageSizeIf : SStmt :=
  .ite (.un .not walSzPage .int) (.ret (some (.num 0 .int))) .skip

/-- `nativeCksum = (pWal->hdr.bigEndCksum == 0);` -/
def walDecNativeAssign : SStmt :=
  .assign (.var "nativeCksum" .int) (.cmp .eq walBigEnd (.num 0 .int))

/-- The first in-place checksum call, over the frame header's first eight bytes. -/
def walDecCksumCall1 : SStmt :=
  .call "walChecksumBytes"
    [.var "nativeCksum" .int, .var "aFrame" (.ptr .u8), .num 8 .int,
     .var "aCksum" (.ptr .u32), .var "aCksum" (.ptr .u32)] none

/-- The second in-place checksum call, over the page. -/
def walDecCksumCall2 : SStmt :=
  .call "walChecksumBytes"
    [.var "nativeCksum" .int, .var "aData" (.ptr .u8), walSzPage,
     .var "aCksum" (.ptr .u32), .var "aCksum" (.ptr .u32)] none

/-- The stored-pair comparison, with the reader's `||` lowering. -/
def walDecMismatchRest : SStmt :=
  .seq (.call "sqlite3Get4byte" [walFrameByte 16] (some ("tmp2", .u32)))
    (.ite (.cmp .ne (walAcksumWord 0) (.var "tmp2" .u32))
      (.ret (some (.num 0 .int)))
      (.seq (.call "sqlite3Get4byte" [walFrameByte 20] (some ("tmp", .u32)))
        (.ite (.cmp .ne (walAcksumWord 1) (.var "tmp" .u32))
          (.ret (some (.num 0 .int))) .skip)))

/-- `*piPage = pgno;` -/
def walDecPiPageStore : SStmt :=
  .assign (.index (.var "piPage" (.ptr .u32)) (.num 0 .int) .u32) (.var "pgno" .u32)

/-- `*pnTruncate = sqlite3Get4byte(&aFrame[4]);` -/
def walDecTruncCall : SStmt :=
  .seq (.call "sqlite3Get4byte" [walFrameByte 4] (some ("tmp3", .u32)))
    (.assign (.index (.var "pnTruncate" (.ptr .u32)) (.num 0 .int) .u32)
      (.var "tmp3" .u32))

/-- `return 1;` -/
def walDecReturn1 : SStmt := .ret (some (.num 1 .int))

/-- The canonical emitted decoder body: the three hoisted temporaries, the
declarations, the guards, the two in-place checksum calls, the stored-pair
comparison and the two output stores. -/
def walDecodeCanonBody : SStmt :=
  walDecTmpDecls
   (.seq walDecNativeDecl
    (.seq walDecCksumDecl
     (.seq walDecPgnoDecl
      (.seq walDecSaltIf
       (.seq walDecPgnoCall
        (.seq walDecPgnoIf
         (.seq walDecPageSizeIf
          (.seq walDecNativeAssign
           (.seq walDecCksumCall1
            (.seq walDecCksumCall2
             (.seq walDecMismatchRest
              (.seq walDecPiPageStore
               (.seq walDecTruncCall walDecReturn1)))))))))))))

/-- The emitted decoder body is the canonical term. -/
theorem walDecoderBody_eq_canon : walDecoderBody = walDecodeCanonBody := by
  decide

/-! ## The emitted program's entries -/

/-- The emitted `walDecodeFrame` definition. -/
noncomputable def walDecoderEmittedFunc : SFunc where
  name := "walDecodeFrame"
  ret := .int
  params := [("pWal", .ptr (.struct "Wal" 144 8)), ("piPage", .ptr .u32),
             ("pnTruncate", .ptr .u32), ("aData", .ptr .u8),
             ("aFrame", .ptr .u8)]
  body := walDecodeCanonBody

/-- The emitted `sqlite3Get4byte` definition. -/
def walGet4byteFunc : SFunc where
  name := "sqlite3Get4byte"
  ret := .u32
  params := [("p", .ptr .u8)]
  body := expectedGet4byteBody

/-- The decoder entry of `walDecoderProg` is the emitted definition. -/
theorem walDecoderProg_lookup :
    walDecoderProg.lookup "walDecodeFrame" = some walDecoderEmittedFunc := by
  decide

/-- The helper entry of `walDecoderProg`. -/
theorem walDecoderProg_lookup_get4byte :
    walDecoderProg.lookup "sqlite3Get4byte" = some walGet4byteFunc := by
  decide

/-- The checksum entry of `walDecoderProg` is G's emitted function. -/
theorem walChecksumDecoder_lookup :
    walDecoderProg.lookup "walChecksumBytes" = some walChecksumEmittedFunc := by
  decide

/-- The decoder entry's body, return type and parameters. -/
theorem walDecoderEmittedFunc_shape :
    walDecoderEmittedFunc.body = walDecodeCanonBody ∧
      walDecoderEmittedFunc.ret = .int ∧
      walDecoderEmittedFunc.params =
        [("pWal", .ptr (.struct "Wal" 144 8)), ("piPage", .ptr .u32),
         ("pnTruncate", .ptr .u32), ("aData", .ptr .u8),
         ("aFrame", .ptr .u8)] :=
  ⟨rfl, rfl, rfl⟩

/-- The helper entry's body is E's emitted helper body. -/
theorem walGet4byteFunc_body : walGet4byteFunc.body = walHelperBody := by
  unfold walGet4byteFunc
  exact walHelperBody_eq.symm

/-- The helper entry's parameters and return type. -/
theorem walGet4byteFunc_params :
    walGet4byteFunc.params = [("p", .ptr .u8)] ∧ walGet4byteFunc.ret = .u32 :=
  ⟨rfl, rfl⟩

/-! ## Argument pointers and the admission -/

/-- The five argument pointers of a decoder call, with the offsets the theorem
names. -/
structure WalDecoderPointers where
  walBlock : Block
  walOff : Offset
  piPageBlock : Block
  piPageOff : Offset
  pnTruncBlock : Block
  pnTruncOff : Offset
  dataBlock : Block
  dataOff : Offset
  frameBlock : Block
  frameOff : Offset

/-- The argument values of a decoder call. -/
def WalDecoderArgs (P : WalDecoderPointers) : List Val :=
  [.ptr P.walBlock P.walOff, .ptr P.piPageBlock P.piPageOff,
   .ptr P.pnTruncBlock P.pnTruncOff, .ptr P.dataBlock P.dataOff,
   .ptr P.frameBlock P.frameOff]

/-- The five argument values bind the decoder's parameter names, and no other
parameter name is bound. -/
theorem bindParams_walDecoder (P : WalDecoderPointers) :
    (Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P)) "pWal" =
        some (.ptr P.walBlock P.walOff) ∧
      (Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P)) "piPage" =
        some (.ptr P.piPageBlock P.piPageOff) ∧
      (Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P)) "pnTruncate" =
        some (.ptr P.pnTruncBlock P.pnTruncOff) ∧
      (Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P)) "aData" =
        some (.ptr P.dataBlock P.dataOff) ∧
      (Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P)) "aFrame" =
        some (.ptr P.frameBlock P.frameOff) ∧
      (Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P)) "aCksum" = none := by
  simp [walDecoderEmittedFunc, WalDecoderArgs, Sealean.C.Source.bindParams]

/-- Two byte ranges are disjoint; an empty range is disjoint from everything. -/
def DisjointRanges (b : Block) (o n : Offset) (b' : Block) (o' n' : Offset) : Prop :=
  n = 0 ∨ n' = 0 ∨ b ≠ b' ∨ o + n ≤ o' ∨ o' + n' ≤ o

/-- The admitted recovery call. Every field is a read, a write permission, a
bound, an alignment, a heap invariant, or a tie between the caller's memory and
B's `Frame`; none is part of the conclusion. -/
def WalDecoderAdmitted (P : WalDecoderPointers) (order : ByteOrder)
    (previous : Checksum) (f : Frame) (m : Mem) : Prop :=
  let wh := decodeWalHeader f.wal
  24 ≤ f.wal.length ∧
  orderOfMagic wh.magic = some order ∧
  f.hdr.length = 24 ∧
  (f.page.length = wh.pageSize ∨ wh.pageSize = 0) ∧
  (wh.pageSize = 0 ∨ HelperLength wh.pageSize) ∧
  m.blocks m.next = none ∧
  (∀ (b : Block) (blk : Alloc), m.blocks b = some blk → b < m.next) ∧
  P.walBlock ≠ 0 ∧ P.piPageBlock ≠ 0 ∧ P.pnTruncBlock ≠ 0 ∧
  P.dataBlock ≠ 0 ∧ P.frameBlock ≠ 0 ∧
  m.inBounds P.walBlock P.walOff 144 = true ∧
  P.walOff % 4 = 0 ∧
  m.load .u32 P.walBlock (P.walOff + 56) = .ok (.int (wh.pageSize : Int)) ∧
  m.load .u8 P.walBlock (P.walOff + 85) =
    .ok (.int (if order = .little then 0 else 1)) ∧
  (∀ j, j < 8 → m.cell? P.walBlock (P.walOff + 104 + j) =
    some (.byte ((walSaltBytes f).getD j 0))) ∧
  m.load .u32 P.walBlock (P.walOff + 96) = .ok (.int (previous.a : Int)) ∧
  m.load .u32 P.walBlock (P.walOff + 100) = .ok (.int (previous.b : Int)) ∧
  previous.a < 2 ^ 32 ∧ previous.b < 2 ^ 32 ∧
  m.writable P.walBlock (P.walOff + 96) 8 = true ∧
  m.inBounds P.frameBlock P.frameOff 24 = true ∧
  P.frameOff % 4 = 0 ∧
  (∀ j, j < 24 → m.cell? P.frameBlock (P.frameOff + j) =
    some (.byte (f.hdr.getD j 0))) ∧
  m.inBounds P.dataBlock P.dataOff f.page.length = true ∧
  P.dataOff % 4 = 0 ∧
  (∀ j, j < f.page.length → m.cell? P.dataBlock (P.dataOff + j) =
    some (.byte (f.page.getD j 0))) ∧
  m.inBounds P.piPageBlock P.piPageOff 4 = true ∧
  m.writable P.piPageBlock P.piPageOff 4 = true ∧
  P.piPageOff % 4 = 0 ∧
  m.inBounds P.pnTruncBlock P.pnTruncOff 4 = true ∧
  m.writable P.pnTruncBlock P.pnTruncOff 4 = true ∧
  P.pnTruncOff % 4 = 0 ∧
  DisjointRanges P.piPageBlock P.piPageOff 4 P.pnTruncBlock P.pnTruncOff 4 ∧
  DisjointRanges P.piPageBlock P.piPageOff 4 P.walBlock P.walOff 144 ∧
  DisjointRanges P.pnTruncBlock P.pnTruncOff 4 P.walBlock P.walOff 144 ∧
  DisjointRanges P.piPageBlock P.piPageOff 4 P.frameBlock P.frameOff 24 ∧
  DisjointRanges P.pnTruncBlock P.pnTruncOff 4 P.frameBlock P.frameOff 24 ∧
  DisjointRanges P.piPageBlock P.piPageOff 4 P.dataBlock P.dataOff f.page.length ∧
  DisjointRanges P.pnTruncBlock P.pnTruncOff 4 P.dataBlock P.dataOff f.page.length ∧
  DisjointRanges P.walBlock P.walOff 144 P.frameBlock P.frameOff 24 ∧
  DisjointRanges P.walBlock P.walOff 144 P.dataBlock P.dataOff f.page.length

/-- The caller's frame after one decoder exit. Fresh blocks are the four-byte
helper cells; the frame constrains only blocks live before the call. -/
def WalDecoderFrame (P : WalDecoderPointers) (m m' : Mem) (checksumRan : Bool) : Prop :=
  (∀ (b : Block) (j : Offset) (blk : Alloc), m.blocks b = some blk →
    (b ≠ P.piPageBlock ∨ j < P.piPageOff ∨ P.piPageOff + 4 ≤ j) →
    (b ≠ P.pnTruncBlock ∨ j < P.pnTruncOff ∨ P.pnTruncOff + 4 ≤ j) →
    (checksumRan = false ∨ b ≠ P.walBlock ∨
      j < P.walOff + 96 ∨ P.walOff + 104 ≤ j) →
    m'.cell? b j = m.cell? b j) ∧
  (∀ (b : Block) (blk : Alloc), m.blocks b = some blk →
    ∃ blk', m'.blocks b = some blk' ∧ blk'.size = blk.size ∧
      blk'.writable = blk.writable) ∧
  (∀ (b : Block) (blk : Alloc), m.blocks b = none → m'.blocks b = some blk →
    blk.size = 4) ∧
  m.next ≤ m'.next ∧ m'.next ≤ m.next + 4

/-! ## A witness memory -/

/-- The four little-endian bytes of `512`, the witness page size. -/
def walWitnessPageSizeBytes : Bytes := [0, 2, 0, 0]

/-- The witness `Wal` context: 144 bytes with the page size, the
little-endian selector, the zero previous pair and the salt bytes in place. -/
def walWitnessWalAlloc : Alloc where
  size := 144
  data := fun j =>
    if j = 85 then .byte 0
    else if 56 ≤ j ∧ j < 60 then .byte (walWitnessPageSizeBytes.getD (j - 56) 0)
    else if 96 ≤ j ∧ j < 104 then .byte 0
    else if 104 ≤ j ∧ j < 112 then .byte ((walSaltBytes witnessFrame).getD (j - 104) 0)
    else .undef
  writable := fun _ => true

/-- The witness frame buffer: the 24-byte header followed directly by the
512-byte page. -/
def walWitnessFrameAlloc : Alloc where
  size := witnessFrame.hdr.length + witnessFrame.page.length
  data := fun j => .byte ((witnessFrame.hdr ++ witnessFrame.page).getD j 0)
  writable := fun _ => true

/-- The witness output block: eight readable, writable `0xaa` bytes. -/
def walWitnessOutAlloc : Alloc where
  size := 8
  data := fun _ => .byte 0xaa
  writable := fun _ => true

/-- The witness heap: the `Wal` context in block 1, the header and page in
block 2, the output sentinels in block 3, and the next identity at 4. -/
def walWitnessMem : Mem where
  blocks := fun b =>
    if b = 1 then some walWitnessWalAlloc
    else if b = 2 then some walWitnessFrameAlloc
    else if b = 3 then some walWitnessOutAlloc
    else none
  next := 4

/-- The witness argument pointers. -/
def walWitnessPointers : WalDecoderPointers where
  walBlock := 1
  walOff := 0
  piPageBlock := 3
  piPageOff := 0
  pnTruncBlock := 3
  pnTruncOff := 4
  dataBlock := 2
  dataOff := 24
  frameBlock := 2
  frameOff := 0

/-- A byte at position `j` of `xs ++ ys` agrees with `xs` inside `xs`. -/
theorem walGetD_append_left {α : Type} (xs ys : List α) (d : α) (j : Nat)
    (hj : j < xs.length) : (xs ++ ys).getD j d = xs.getD j d := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
      cases j with
      | zero => simp
      | succ j =>
          simp only [List.length_cons] at hj
          exact ih j (Nat.lt_of_succ_lt_succ hj)

/-- A byte at position `xs.length + j` of `xs ++ ys` agrees with `ys`. -/
theorem walGetD_append_right {α : Type} (xs ys : List α) (d : α) (j : Nat)
    (hj : j < ys.length) :
    (xs ++ ys).getD (xs.length + j) d = ys.getD j d := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hlen : (x :: xs).length + j = (xs.length + j) + 1 := by
        simp only [List.length_cons]
        omega
      rw [hlen]
      exact ih

/-- The witness memory's live blocks are exactly 1, 2 and 3. -/
theorem walWitnessMem_blocks_cases {b : Block} {blk : Alloc}
    (h : walWitnessMem.blocks b = some blk) : b = 1 ∨ b = 2 ∨ b = 3 := by
  by_cases h1 : b = 1
  · exact Or.inl h1
  by_cases h2 : b = 2
  · exact Or.inr (Or.inl h2)
  by_cases h3 : b = 3
  · exact Or.inr (Or.inr h3)
  · simp [walWitnessMem, h1, h2, h3] at h

/-- A cell of the witness frame buffer at an in-range byte. -/
theorem walWitnessMem_frame_cell {j : Nat}
    (hj : j < witnessFrame.hdr.length + witnessFrame.page.length) :
    walWitnessMem.cell? 2 j =
      some (.byte ((witnessFrame.hdr ++ witnessFrame.page).getD j 0)) := by
  simp [Mem.cell?, walWitnessMem, walWitnessFrameAlloc]
  exact hj

/-- The admission is inhabited on the accepted little-endian witness frame. -/
theorem walDecoderAdmitted_witness :
    WalDecoderAdmitted walWitnessPointers .little ⟨0, 0⟩ witnessFrame walWitnessMem := by
  have hlt : ∀ (b : Block) (blk : Alloc), walWitnessMem.blocks b = some blk → b < 4 := by
    intro b blk h
    rcases walWitnessMem_blocks_cases h with h1 | h2 | h3
    · subst h1; decide
    · subst h2; decide
    · subst h3; decide
  have hsalt : ∀ j, j < 8 →
      walWitnessMem.cell? 1 (0 + 104 + j) =
        some (.byte ((walSaltBytes witnessFrame).getD j 0)) := by
    have hall : ∀ k : Fin 8,
        walWitnessMem.cell? 1 (0 + 104 + k.val) =
          some (.byte ((walSaltBytes witnessFrame).getD k.val 0)) := by decide
    intro j hj
    simpa using hall ⟨j, hj⟩
  have hhdr : ∀ j, j < 24 →
      walWitnessMem.cell? 2 (0 + j) =
        some (.byte (witnessFrame.hdr.getD j 0)) := by
    intro j hj
    have hj' : (0 : Nat) + j < witnessFrame.hdr.length + witnessFrame.page.length := by
      have hp : witnessFrame.page.length = 512 := by decide
      have hd : witnessFrame.hdr.length = 24 := by decide
      rw [hd, hp]
      simpa using Nat.lt_trans hj (by decide : (24 : Nat) < 24 + 512)
    have hcell : walWitnessMem.cell? 2 (0 + j) =
        some (.byte ((witnessFrame.hdr ++ witnessFrame.page).getD (0 + j) 0)) :=
      walWitnessMem_frame_cell hj'
    rw [hcell]
    have hjlen : j < witnessFrame.hdr.length := by
      have hd : witnessFrame.hdr.length = 24 := by decide
      rw [hd]
      exact hj
    have hget := walGetD_append_left witnessFrame.hdr witnessFrame.page (0 : UInt8) j hjlen
    simpa using congrArg (fun v => some (MemVal.byte v)) hget
  have hpage : ∀ j, j < witnessFrame.page.length →
      walWitnessMem.cell? 2 (24 + j) =
        some (.byte (witnessFrame.page.getD j 0)) := by
    intro j hj
    have hj' : 24 + j < witnessFrame.hdr.length + witnessFrame.page.length := by
      have hd : witnessFrame.hdr.length = 24 := by decide
      have hp : witnessFrame.page.length = 512 := by decide
      rw [hd, hp]
      exact Nat.add_lt_add_left hj 24
    have hcell : walWitnessMem.cell? 2 (24 + j) =
        some (.byte ((witnessFrame.hdr ++ witnessFrame.page).getD (24 + j) 0)) :=
      walWitnessMem_frame_cell hj'
    rw [hcell]
    have hd : witnessFrame.hdr.length = 24 := by decide
    have hget := walGetD_append_right witnessFrame.hdr witnessFrame.page (0 : UInt8) j hj
    rw [← hd]
    simpa using congrArg (fun v => some (MemVal.byte v)) hget
  refine ⟨by decide, by decide, by decide, by decide, by decide, rfl, hlt,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    rfl, rfl, hsalt, rfl, rfl, by decide, by decide, by decide, by decide,
    by decide, hhdr, by decide, by decide, hpage, by decide, by decide,
    by decide, by decide, by decide, by decide,
    by unfold DisjointRanges; decide,
    by unfold DisjointRanges; decide,
    by unfold DisjointRanges; decide,
    by unfold DisjointRanges; decide,
    by unfold DisjointRanges; decide,
    by unfold DisjointRanges; decide,
    by unfold DisjointRanges; decide,
    by unfold DisjointRanges; decide,
    by unfold DisjointRanges; decide⟩

/-! ## Syntactic call freedom -/

end Sealean.Sqlite.Wal

namespace Sealean.C.Source

/-- A statement makes no source-function call. -/
def SStmt.callFree : SStmt → Bool
  | .call _ _ _ => false
  | .seq a b => a.callFree && b.callFree
  | .ite _ t e => t.callFree && e.callFree
  | .loop _ body => body.callFree
  | .decl _ _ _ => true
  | .declCell _ _ => true
  | .assign _ _ => true
  | .ret _ => true
  | .externCall _ _ _ => true
  | .skip => true

/-- A continuation makes no source-function call. -/
def SCont.callFree : SCont → Bool
  | .stop => true
  | .seq b k => b.callFree && k.callFree
  | .loop _ body k => body.callFree && k.callFree
  | .frame _ _ _ k => k.callFree

/-- A machine state makes no source-function call. -/
def SState.callFree (s : SState) : Bool := s.stmt.callFree && s.k.callFree

/-- Replace a step outcome's program, leaving a return or fault unchanged. -/
def SOutcome.reprog (p : Program) : SOutcome → SOutcome
  | .step s => .step { s with prog := p }
  | .ret v m => .ret v m
  | .fault f => .fault f

end Sealean.C.Source

namespace Sealean.Sqlite.Wal

open Sealean
open Sealean.C.Source

/-- Resuming a continuation changes only the program field of a step state. -/
theorem sResumeFun_reprog (env : Env) (m : Mem) (rt : STy) (c : SCont)
    (p p' : Program) :
    sResumeFun env m p' rt c = SOutcome.reprog p' (sResumeFun env m p rt c) := by
  induction c with
  | stop => rfl
  | seq b k ih => rfl
  | loop cond body k ih =>
      simp only [sResumeFun]
      split
      · rfl
      · exact ih
      · rfl
  | frame env' dest rt' k ih => rfl

/-- Returning into a continuation changes only the program field of a step
state. -/
theorem sResumeRetFun_reprog (env : Env) (m : Mem) (rt : STy) (c : SCont)
    (v : Val) (p p' : Program) :
    sResumeRetFun env m p' rt c v =
      SOutcome.reprog p' (sResumeRetFun env m p rt c v) := by
  induction c generalizing v with
  | stop => rfl
  | seq b k ih => exact ih v
  | loop cond body k ih => exact ih v
  | frame env' dest rt' k ih =>
      cases dest with
      | none =>
          simp only [sResumeRetFun]
          exact sResumeFun_reprog env' m rt' k p p'
      | some xt =>
          obtain ⟨x, t⟩ := xt
          simp only [sResumeRetFun]
          split
          · exact sResumeFun_reprog _ m rt' k p p'
          · rfl

/-- A resumption survives a program change. -/
theorem SResume_prog_irrel {env : Env} {m : Mem} {p : Program} {rt : STy}
    {c : SCont} {o : SOutcome} (h : SResume env m p rt c o) (p' : Program) :
    SResume env m p' rt c (SOutcome.reprog p' o) := by
  rw [SResume_iff_sResumeFun] at h ⊢
  rw [sResumeFun_reprog, h]

/-- A return resumption survives a program change. -/
theorem SResumeRet_prog_irrel {env : Env} {m : Mem} {p : Program} {rt : STy}
    {c : SCont} {v : Val} {o : SOutcome}
    (h : SResumeRet env m p rt c v o) (p' : Program) :
    SResumeRet env m p' rt c v (SOutcome.reprog p' o) := by
  rw [SResumeRet_iff_sResumeRetFun] at h ⊢
  rw [sResumeRetFun_reprog, h]

/-- A resumption from a call-free continuation reaches a call-free state. -/
theorem SResume_callFree_step {env : Env} {m : Mem} {p : Program} {rt : STy}
    {c : SCont} {o : SOutcome} (h : SResume env m p rt c o) :
    c.callFree = true → ∀ {s' : SState}, o = .step s' → SState.callFree s' = true := by
  rw [SResume_iff_sResumeFun] at h
  revert h
  induction c with
  | stop =>
      intro h _ s' hs
      rw [← h] at hs
      cases hs
  | seq b k ih =>
      intro h hcf s' hs
      rw [← h] at hs
      cases hs
      simpa [SState.callFree, SCont.callFree] using hcf
  | loop cond body k ih =>
      intro h hcf s' hs
      simp only [sResumeFun] at h
      split at h
      · rw [← h] at hs
        cases hs
        simp only [SCont.callFree, Bool.and_eq_true] at hcf
        simp [SState.callFree, SCont.callFree, hcf.1, hcf.2]
      · have hcf' : k.callFree = true := by
          have h := hcf
          simp only [SCont.callFree, Bool.and_eq_true] at h
          exact h.2
        exact ih h hcf' hs
      · rw [← h] at hs
        cases hs
  | frame env' dest rt' k ih =>
      intro h _ s' hs
      rw [← h] at hs
      cases hs

/-- A return resumption from a call-free continuation reaches a call-free
state. -/
theorem SResumeRet_callFree_step {env : Env} {m : Mem} {p : Program} {rt : STy}
    {c : SCont} {v : Val} {o : SOutcome} (h : SResumeRet env m p rt c v o) :
    c.callFree = true → ∀ {s' : SState}, o = .step s' → SState.callFree s' = true := by
  rw [SResumeRet_iff_sResumeRetFun] at h
  revert h
  induction c with
  | stop =>
      intro h _ s' hs
      rw [← h] at hs
      cases hs
  | seq b k ih =>
      intro h hcf s' hs
      have hcf' : k.callFree = true := by
        have h := hcf
        simp only [SCont.callFree, Bool.and_eq_true] at h
        exact h.2
      exact ih h hcf' hs
  | loop cond body k ih =>
      intro h hcf s' hs
      have hcf' : k.callFree = true := by
        have h := hcf
        simp only [SCont.callFree, Bool.and_eq_true] at h
        exact h.2
      exact ih h hcf' hs
  | frame env' dest rt' k ih =>
      cases dest with
      | none =>
          intro h hcf s' hs
          simp only [sResumeRetFun] at h
          exact SResume_callFree_step
            ((Sealean.C.Source.SResume_iff_sResumeFun env' m p rt' k _).2 h) hcf hs
      | some xt =>
          obtain ⟨x, t⟩ := xt
          intro h hcf s' hs
          simp only [sResumeRetFun] at h
          split at h
          · exact SResume_callFree_step
              ((Sealean.C.Source.SResume_iff_sResumeFun _ m p rt' k _).2 h) hcf hs
          · rw [← h] at hs
            cases hs

/-- A step from a call-free state survives a program change. -/
theorem SStep_prog_irrel {s : SState} {o : SOutcome}
    (hcf : SState.callFree s = true) (h : SStep s o) (p' : Program) :
    SStep { s with prog := p' } (SOutcome.reprog p' o) := by
  cases h with
  | skipStep hres =>
      exact SStep.skipStep (SResume_prog_irrel hres p')
  | seqStep => exact SStep.seqStep
  | declOk he hc hres =>
      exact SStep.declOk he hc (SResume_prog_irrel hres p')
  | declFault he => exact SStep.declFault he
  | declCastFault he hc => exact SStep.declCastFault he hc
  | declCell ha hres =>
      exact SStep.declCell ha (SResume_prog_irrel hres p')
  | assignLocal he hc hres =>
      exact SStep.assignLocal he hc (SResume_prog_irrel hres p')
  | assignLocalFault he => exact SStep.assignLocalFault he
  | assignLocalCastFault he hc => exact SStep.assignLocalCastFault he hc
  | assignHeap he hs hres =>
      exact SStep.assignHeap he hs (SResume_prog_irrel hres p')
  | assignHeapEvalFault he => exact SStep.assignHeapEvalFault he
  | assignHeapStoreFault he hs => exact SStep.assignHeapStoreFault he hs
  | iteTrue hc => exact SStep.iteTrue hc
  | iteFalse hc => exact SStep.iteFalse hc
  | iteFault hc => exact SStep.iteFault hc
  | loopEnter hres =>
      exact SStep.loopEnter (SResume_prog_irrel hres p')
  | retNone hrt hres =>
      exact SStep.retNone hrt (SResumeRet_prog_irrel hres p')
  | retSome he hc hres =>
      exact SStep.retSome he hc (SResumeRet_prog_irrel hres p')
  | retFault he => exact SStep.retFault he
  | retCastFault he hc => exact SStep.retCastFault he hc
  | call hfn hargs =>
      exact False.elim (by simpa [SState.callFree, SStmt.callFree] using hcf)
  | callFault hfn hargs =>
      exact False.elim (by simpa [SState.callFree, SStmt.callFree] using hcf)
  | callUnresolved hfn =>
      exact False.elim (by simpa [SState.callFree, SStmt.callFree] using hcf)
  | externOk hsig hx hb hres =>
      exact SStep.externOk hsig hx hb (SResume_prog_irrel hres p')
  | externCallFault hsig hx => exact SStep.externCallFault hsig hx
  | externDestCastFault hsig hx hb => exact SStep.externDestCastFault hsig hx hb
  | externUnresolved hsig => exact SStep.externUnresolved hsig

/-- A continuing step from a call-free state reaches a call-free state. -/
theorem SStep_callFree_step {s s' : SState}
    (hcf : SState.callFree s = true) (h : SStep s (.step s')) :
    SState.callFree s' = true := by
  cases h with
  | skipStep hres =>
      exact SResume_callFree_step hres
        (by simpa [SState.callFree, SStmt.callFree, Bool.and_eq_true] using hcf) rfl
  | seqStep =>
      simp only [SState.callFree, SStmt.callFree, SCont.callFree,
        Bool.and_eq_true] at hcf ⊢
      simp_all
  | declOk he hc hres =>
      exact SResume_callFree_step hres
        (by simpa [SState.callFree, SStmt.callFree, Bool.and_eq_true] using hcf) rfl
  | declCell ha hres =>
      exact SResume_callFree_step hres
        (by simpa [SState.callFree, SStmt.callFree, Bool.and_eq_true] using hcf) rfl
  | assignLocal he hc hres =>
      exact SResume_callFree_step hres
        (by simpa [SState.callFree, SStmt.callFree, Bool.and_eq_true] using hcf) rfl
  | assignHeap he hs hres =>
      exact SResume_callFree_step hres
        (by simpa [SState.callFree, SStmt.callFree, Bool.and_eq_true] using hcf) rfl
  | iteTrue hc =>
      simp only [SState.callFree, SStmt.callFree, SCont.callFree,
        Bool.and_eq_true] at hcf ⊢
      simp_all
  | iteFalse hc =>
      simp only [SState.callFree, SStmt.callFree, SCont.callFree,
        Bool.and_eq_true] at hcf ⊢
      simp_all
  | loopEnter hres =>
      exact SResume_callFree_step hres hcf rfl
  | call hfn hargs =>
      exact False.elim (by simpa [SState.callFree, SStmt.callFree] using hcf)
  | retNone hrt hres =>
      exact SResumeRet_callFree_step hres
        (by simpa [SState.callFree, SStmt.callFree, Bool.and_eq_true] using hcf) rfl
  | retSome he hc hres =>
      exact SResumeRet_callFree_step hres
        (by simpa [SState.callFree, SStmt.callFree, Bool.and_eq_true] using hcf) rfl
  | externOk hsig hx hb hres =>
      exact SResume_callFree_step hres
        (by simpa [SState.callFree, SStmt.callFree, Bool.and_eq_true] using hcf) rfl

/-- A finite run from a call-free state survives a program change. -/
theorem SRunN_prog_irrel {s : SState} {n : Nat} {o : SOutcome}
    (hcf : SState.callFree s = true) (h : SRunN s n o) (p' : Program) :
    SRunN { s with prog := p' } n (SOutcome.reprog p' o) := by
  revert hcf
  induction h with
  | zero s0 => intro _; exact SRunN.zero _
  | ret hstep => intro hcf; exact SRunN.ret (SStep_prog_irrel hcf hstep p')
  | fault hstep => intro hcf; exact SRunN.fault (SStep_prog_irrel hcf hstep p')
  | step hstep _ ih =>
      intro hcf
      exact SRunN.step (SStep_prog_irrel hcf hstep p')
        (ih (SStep_callFree_step hcf hstep))

/-! ## Run splitting and void calls -/

/-- A run ending at a return was preceded by a continuing state and one final
step. -/
theorem SRunN_split_last {s : SState} {n : Nat} {o : SOutcome}
    (h : SRunN s n o) :
    ∀ {v : Val} {m : Mem}, o = .ret v m →
      ∃ (n' : Nat) (s' : SState),
        SRunN s n' (.step s') ∧ SStep s' (.ret v m) ∧ n = n' + 1 := by
  induction h with
  | zero s0 =>
      intro v m heq; cases heq
  | ret hstep =>
      intro v m heq
      cases heq
      exact ⟨0, _, SRunN.zero _, hstep, rfl⟩
  | fault hstep =>
      intro v m heq; cases heq
  | step hstep _ ih =>
      intro v m heq
      obtain ⟨n', s', hrun, hlast, hn⟩ := ih heq
      exact ⟨n' + 1, s', SRunN.step hstep hrun, hlast, by omega⟩

/-- A run ending at a value-less return survives the plugging of its
continuation. -/
theorem SRunN_plug_step_retNone (k : SCont) (n : Nat) :
    ∀ (s : SState) (o : SOutcome), SRunN s n o →
      ∀ (env' : Env) (mem' : Mem) (p : Program) (rt : STy) (kw : SCont),
        o = .step ⟨env', mem', p, rt, .ret none, kw⟩ →
        SRunN { s with k := plugK k s.k } n
          (.step ⟨env', mem', p, rt, .ret none, plugK k kw⟩) := by
  intro s o h
  induction h with
  | zero s0 =>
      intro env' mem' p rt kw heq
      cases heq
      exact SRunN.zero _
  | ret hstep =>
      intro env' mem' p rt kw heq; cases heq
  | fault hstep =>
      intro env' mem' p rt kw heq; cases heq
  | step hstep _ ih =>
      intro env' mem' p rt kw heq
      exact SRunN.step (SStep_plug_step k hstep) (ih env' mem' p rt kw heq)

/-- A void call site: the callee's body run at the caller's frame, ending at
its value-less return, composes with the caller's continuation. -/
theorem sStep_call_retNone
    {p : Program} {fname : String} {f : SFunc} {argsText : List SExpr}
    {env : Env} {m : Mem} {retTy : STy} {rest : SStmt} {k : SCont}
    {vs : List Val} {n : Nat} {env' : Env} {kw : SCont} {m' : Mem}
    (hfn : p.lookup fname = some f)
    (hret : f.ret = .void)
    (hargs : Sealean.C.Source.evalArgs env m argsText (f.params.map (·.2)) = .ok vs)
    (hbody : SRunN ⟨Sealean.C.Source.bindParams f.params vs, m, p, f.ret, f.body,
        .frame env none retTy (.seq rest k)⟩ n
      (.step ⟨env', m', p, f.ret, .ret none, kw⟩))
    (hpass : RetPass kw (.frame env none retTy (.seq rest k))) :
    ∃ n' : Nat,
      SRunN ⟨env, m, p, retTy, .call fname argsText none, .seq rest k⟩ n'
        (.step ⟨env, m', p, retTy, rest, k⟩) := by
  have htail : ∃ n', SRunN ⟨env', m', p, f.ret, .ret none, kw⟩ n'
      (.step ⟨env, m', p, retTy, rest, k⟩) :=
    ⟨_, SRunN.step
      (SStep.retNone hret (hpass (SResumeRet.frameNone SResume.seq)))
      (SRunN.zero _)⟩
  obtain ⟨n', hn'⟩ := htail
  exact ⟨_, SRunN.step (SStep.call hfn hargs) (sRunN_append hbody hn')⟩

/-- A void call site whose body run ends at a value return: the frame without a
destination ignores the value. -/
theorem sStep_call_retSome
    {p : Program} {fname : String} {f : SFunc} {argsText : List SExpr}
    {env : Env} {m : Mem} {retTy : STy} {rest : SStmt} {k : SCont}
    {vs : List Val} {n : Nat} {env' : Env} {kw : SCont} {m' : Mem}
    {e : SExpr} {v vRet : Val}
    (hfn : p.lookup fname = some f)
    (hargs : Sealean.C.Source.evalArgs env m argsText (f.params.map (·.2)) = .ok vs)
    (hbody : SRunN ⟨Sealean.C.Source.bindParams f.params vs, m, p, f.ret, f.body,
        .frame env none retTy (.seq rest k)⟩ n
      (.step ⟨env', m', p, f.ret, .ret (some e), kw⟩))
    (he : Sealean.C.Source.evalExpr env' m' e = .ok v)
    (hc : Sealean.C.Source.castVal e.ty f.ret v = .ok vRet)
    (hpass : RetPass kw (.frame env none retTy (.seq rest k))) :
    ∃ n' : Nat,
      SRunN ⟨env, m, p, retTy, .call fname argsText none, .seq rest k⟩ n'
        (.step ⟨env, m', p, retTy, rest, k⟩) := by
  have htail : ∃ n', SRunN ⟨env', m', p, f.ret, .ret (some e), kw⟩ n'
      (.step ⟨env, m', p, retTy, rest, k⟩) :=
    ⟨_, SRunN.step
      (SStep.retSome he hc (hpass (SResumeRet.frameNone SResume.seq)))
      (SRunN.zero _)⟩
  obtain ⟨n', hn'⟩ := htail
  exact ⟨_, SRunN.step (SStep.call hfn hargs) (sRunN_append hbody hn')⟩

/-- A halting run is a maximal-run result. -/
theorem walAllMaximal_of_halts {p : Program} {entry : String} {f : SFunc}
    {args : List Val} {m : Mem} {v : Val} {m' : Mem}
    (hfn : p.lookup entry = some f)
    (h : SHaltsTo (initState f p args m) (.ret v m')) :
    AllMaximalSourceRunsReturn p entry args m ⟨v, m'⟩ := by
  refine ⟨f, hfn, h, ?_, ?_, ?_⟩
  · intro v' m'' h'
    have heq := SHaltsTo_deterministic h h'
    cases heq
    exact ⟨rfl, rfl⟩
  · intro fl h'
    have heq := SHaltsTo_deterministic h h'
    cases heq
  · intro hd
    exact SDiverges_not_halts hd h

def walFresh4 : Alloc := Alloc.fresh 4
def walByteStage (blk : Alloc) (o : Nat) (v : UInt8) : Alloc := blk.writeRange o [.byte v]
def walCopyBlock (b0 b1 b2 b3 : UInt8) : Alloc :=
  walByteStage (walByteStage (walByteStage (walByteStage walFresh4 0 b0) 1 b1) 2 b2) 3 b3
def walStoreByte (m : Mem) (b : Block) (blk : Alloc) (o : Nat) (v : UInt8) : Mem :=
  { m with blocks := fun x => if x = b then some (walByteStage blk o v) else m.blocks x }
theorem walCopyBlock_size (b0 b1 b2 b3 : UInt8) : (walCopyBlock b0 b1 b2 b3).size = 4 := rfl
theorem walCopyBlock_data0 (b0 b1 b2 b3 : UInt8) : (walCopyBlock b0 b1 b2 b3).data 0 = .byte b0 := rfl
theorem walCopyBlock_data1 (b0 b1 b2 b3 : UInt8) : (walCopyBlock b0 b1 b2 b3).data 1 = .byte b1 := rfl
theorem walCopyBlock_data2 (b0 b1 b2 b3 : UInt8) : (walCopyBlock b0 b1 b2 b3).data 2 = .byte b2 := rfl
theorem walCopyBlock_data3 (b0 b1 b2 b3 : UInt8) : (walCopyBlock b0 b1 b2 b3).data 3 = .byte b3 := rfl
theorem walStoreByte_blocks_self (m b blk o v) :
    (walStoreByte m b blk o v).blocks b = some (walByteStage blk o v) := by
  simp [walStoreByte]
theorem walStoreByte_blocks_other {m b blk o v b'} (hne : b' ≠ b) :
    (walStoreByte m b blk o v).blocks b' = m.blocks b' := by
  simp [walStoreByte, hne]
theorem int_natCast_lt_256 (v : UInt8) : ((v.toNat : Int)) < (256 : Int) := by
  have h := Int.ofNat_lt.mpr v.toNat_lt
  simpa using h
theorem encode_u8_byte (v : UInt8) :
    Chunk.encode .u8 (.int (v.toNat : Int)) = [.byte v] := by
  have hmod : ((v.toNat : Int) % 256) = (v.toNat : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (int_natCast_lt_256 v)
  simp [Chunk.encode, Chunk.encodeInt, Chunk.size_u8, hmod, UInt8.ofNat_toNat]
theorem load_u8_byte {m : Mem} {b : Block} {o : Nat} {blk : Alloc} {v : UInt8}
    (hblk : m.blocks b = some blk) (ho : o < blk.size)
    (hdata : blk.data o = .byte v) :
    m.load .u8 b o = .ok (.int (v.toNat : Int)) := by
  have hnot : ¬ blk.size < o + 1 := by omega
  have hmod : o % 1 = 0 := Nat.mod_one o
  simp [Mem.load, hblk, hnot, hmod, hdata, Chunk.size_u8, Chunk.decode,
    Chunk.decodeBytes, Chunk.interpret, Val.normalize]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (int_natCast_lt_256 v)
theorem store_u8_byte {m : Mem} {b : Block} {o : Nat} {blk : Alloc} {v : UInt8}
    (hblk : m.blocks b = some blk) (ho : o + 1 ≤ blk.size)
    (hw : blk.canWrite o 1 = true) :
    m.store .u8 b o (.int (v.toNat : Int)) = .ok (walStoreByte m b blk o v) := by
  have hnot : ¬ blk.size < o + 1 := by omega
  have hmod : o % 1 = 0 := Nat.mod_one o
  have hcan : blk.canWrite o 1 = true := hw
  simp [Mem.store, walStoreByte, walByteStage, hblk, hnot, hmod, hcan,
    Chunk.size_u8, encode_u8_byte]

theorem walCopyBlock_data (b0 b1 b2 b3 : UInt8) :
    ∀ j, j < 4 → (walCopyBlock b0 b1 b2 b3).data j =
      .byte ([b0, b1, b2, b3].getD j 0) := by
  intro j hj
  by_cases h0 : j = 0
  · subst h0; exact walCopyBlock_data0 b0 b1 b2 b3
  by_cases h1 : j = 1
  · subst h1; exact walCopyBlock_data1 b0 b1 b2 b3
  by_cases h2 : j = 2
  · subst h2; exact walCopyBlock_data2 b0 b1 b2 b3
  by_cases h3 : j = 3
  · subst h3; exact walCopyBlock_data3 b0 b1 b2 b3
  · exfalso; omega

theorem walCopyBytes4
    (m : Mem) (sb : Block) (so : Nat) (blk : Alloc) (bytes4 : Bytes)
    (hlen : bytes4.length = 4)
    (hlive : m.blocks sb = some blk)
    (hb : so + 4 ≤ blk.size)
    (hdata : ∀ j, j < 4 → blk.data (so + j) = .byte (bytes4.getD j 0))
    (hfresh : m.blocks m.next = none) :
    ∃ m2 : Mem,
      copyBytes (m.alloc 4).1 (sb, so) (m.next, 0) 4 = .ok m2 ∧
      m2.next = m.next + 1 ∧
      (∀ j, j < 4 → m2.cell? m.next j = some (.byte (bytes4.getD j 0))) ∧
      (∀ b', b' ≠ m.next → m2.blocks b' = m.blocks b') ∧
      m2.blocks m.next = some (walCopyBlock (bytes4.getD 0 0) (bytes4.getD 1 0)
        (bytes4.getD 2 0) (bytes4.getD 3 0)) := by
  have h4 : ∃ b0 b1 b2 b3, bytes4 = [b0, b1, b2, b3] := by
    match bytes4, hlen with
    | [b0, b1, b2, b3], _ => exact ⟨b0, b1, b2, b3, rfl⟩
    | [], h => simp at h
    | [_], h => simp at h
    | [_, _], h => simp at h
    | [_, _, _], h => simp at h
    | _ :: _ :: _ :: _ :: _ :: _, h => simp at h
  obtain ⟨b0, b1, b2, b3, rfl⟩ := h4
  have hne : sb ≠ m.next := by
    intro h; rw [h, hfresh] at hlive; cases hlive
  have hl0 : (m.alloc 4).1.blocks sb = some blk := by
    simp [Mem.alloc, hne, hlive]
  have hd0 : (m.alloc 4).1.blocks m.next = some walFresh4 := by
    simp [Mem.alloc, walFresh4]
  let l0 : Mem := (m.alloc 4).1
  let blk1 := walByteStage walFresh4 0 b0
  let l1 : Mem := walStoreByte l0 m.next walFresh4 0 b0
  let blk2 := walByteStage blk1 1 b1
  let l2 : Mem := walStoreByte l1 m.next blk1 1 b1
  let blk3 := walByteStage blk2 2 b2
  let l3 : Mem := walStoreByte l2 m.next blk2 2 b2
  let blk4 := walByteStage blk3 3 b3
  let l4 : Mem := walStoreByte l3 m.next blk3 3 b3
  have hs0 : l0.blocks sb = some blk := hl0
  have hs1 : l1.blocks sb = some blk := by
    rw [walStoreByte_blocks_other (blk := walFresh4) (o := 0) (v := b0) hne]; exact hs0
  have hs2 : l2.blocks sb = some blk := by
    rw [walStoreByte_blocks_other (blk := blk1) (o := 1) (v := b1) hne]; exact hs1
  have hs3 : l3.blocks sb = some blk := by
    rw [walStoreByte_blocks_other (blk := blk2) (o := 2) (v := b2) hne]; exact hs2
  have hload0 : l0.load .u8 sb so = .ok (.int (b0.toNat : Int)) :=
    load_u8_byte hs0 (by omega) (by simpa using hdata 0 (by decide))
  have hload1 : l1.load .u8 sb (so + 1) = .ok (.int (b1.toNat : Int)) :=
    load_u8_byte hs1 (by omega) (by simpa using hdata 1 (by decide))
  have hload2 : l2.load .u8 sb (so + 2) = .ok (.int (b2.toNat : Int)) :=
    load_u8_byte hs2 (by omega) (by simpa using hdata 2 (by decide))
  have hload3 : l3.load .u8 sb (so + 3) = .ok (.int (b3.toNat : Int)) :=
    load_u8_byte hs3 (by omega) (by simpa using hdata 3 (by decide))
  have hcanFresh : walFresh4.canWrite 0 1 = true := by decide
  have hcan1 : blk1.canWrite 1 1 = true := rfl
  have hcan2 : blk2.canWrite 2 1 = true := rfl
  have hcan3 : blk3.canWrite 3 1 = true := rfl
  have hsz1 : blk1.size = 4 := rfl
  have hsz2 : blk2.size = 4 := rfl
  have hsz3 : blk3.size = 4 := rfl
  have hst0 : l0.store .u8 m.next 0 (.int (b0.toNat : Int)) = .ok l1 :=
    store_u8_byte hd0 (by decide) hcanFresh
  have hst1 : l1.store .u8 m.next 1 (.int (b1.toNat : Int)) = .ok l2 :=
    store_u8_byte (walStoreByte_blocks_self l0 m.next walFresh4 0 b0) (by rw [hsz1]; decide) hcan1
  have hst2 : l2.store .u8 m.next 2 (.int (b2.toNat : Int)) = .ok l3 :=
    store_u8_byte (walStoreByte_blocks_self l1 m.next blk1 1 b1) (by rw [hsz2]; decide) hcan2
  have hst3 : l3.store .u8 m.next 3 (.int (b3.toNat : Int)) = .ok l4 :=
    store_u8_byte (walStoreByte_blocks_self l2 m.next blk2 2 b2) (by rw [hsz3]; decide) hcan3
  have hcopy : copyBytes (m.alloc 4).1 (sb, so) (m.next, 0) 4 = .ok l4 := by
    simp only [l0, l1, l2, l3, l4, copyBytes, hload0, hst0, hload1, hst1,
      hload2, hst2, hload3, hst3]
  have hblk4 : l4.blocks m.next = some (walCopyBlock b0 b1 b2 b3) := by
    simp [l4, l3, l2, l1, l0, blk4, blk3, blk2, blk1, walStoreByte, walCopyBlock]
  refine ⟨l4, hcopy, ?_, ?_, ?_, ?_⟩
  · simp [l4, l3, l2, l1, l0, walStoreByte, Mem.alloc]
  · intro j hj
    have hcell := walCopyBlock_data b0 b1 b2 b3 j hj
    have hj4 : j < (walCopyBlock b0 b1 b2 b3).size := by
      rw [walCopyBlock_size]; exact hj
    unfold Mem.cell?
    rw [hblk4]
    dsimp only
    rw [if_pos hj4]
    rw [hcell]
  · intro b' hb'
    rw [walStoreByte_blocks_other (blk := blk3) (o := 3) (v := b3) hb']
    rw [walStoreByte_blocks_other (blk := blk2) (o := 2) (v := b2) hb']
    rw [walStoreByte_blocks_other (blk := blk1) (o := 1) (v := b1) hb']
    rw [walStoreByte_blocks_other (blk := walFresh4) (o := 0) (v := b0) hb']
    simp [l0, Mem.alloc, hb']
  · simpa using hblk4
theorem walGet4byte_body_run
    (p : Program) (b : Block) (o : Nat) (bytes4 : Bytes) (m : Mem) (k : SCont)
    (blk : Alloc)
    (hlen : bytes4.length = 4)
    (hlive : m.blocks b = some blk)
    (hfresh : m.blocks m.next = none)
    (hb : o + 4 ≤ blk.size)
    (hdata : ∀ j, j < 4 → blk.data (o + j) = .byte (bytes4.getD j 0)) :
    ∃ (m' : Mem) (env' : Env),
      SRunN ⟨Sealean.C.Source.bindParams walGet4byteFunc.params [.ptr b o], m, p,
        .u32, walHelperBody, k⟩ 4
        (.step ⟨env', m', p, .u32,
          .ret (some (.bswap32 (.index (.var "x" (.ptr .u32)) (.num 0 .int) .u32))), k⟩) ∧
      env' "x" = some (.ptr m.next 0) ∧
      m'.next = m.next + 1 ∧
      (∀ j, j < 4 → m'.cell? m.next j = some (.byte (bytes4.getD j 0))) ∧
      (∀ b', b' ≠ m.next → m'.blocks b' = m.blocks b') ∧
      m'.blocks m.next = some
        (walCopyBlock (bytes4.getD 0 0) (bytes4.getD 1 0)
          (bytes4.getD 2 0) (bytes4.getD 3 0)) := by
  let env0 : Env := Sealean.C.Source.bindParams walGet4byteFunc.params [.ptr b o]
  have hp : env0 "p" = some (.ptr b o) := by
    simp [env0, walGet4byteFunc, Sealean.C.Source.bindParams]
  have hx0 : env0 "x" = none := by
    simp [env0, walGet4byteFunc, Sealean.C.Source.bindParams]
  let env1 : Env := Env.update env0 "x" (.ptr m.next 0)
  have hp1 : env1 "p" = some (.ptr b o) := by
    simp [env1, Env.update, hp]
  have hx1 : env1 "x" = some (.ptr m.next 0) := by
    simp [env1, Env.update]
  obtain ⟨m2, hcopy, hnext, hcells, hblocks, hblk⟩ :=
    walCopyBytes4 m b o blk bytes4 hlen hlive hb hdata hfresh
  have hev : Sealean.C.Source.evalLibArgs env1 (m.alloc 4).1
      [.var "x" (.ptr .u32), .var "p" (.ptr .u8), .num 4 .int]
      [.objPtr, .objPtr, .size] = .ok [.ptr m.next 0, .ptr b o, .int 4] := rfl
  have hargs : Sealean.C.Source.externCallExec env1 (m.alloc 4).1 "memcpy"
      [.var "x" (.ptr .u32), .var "p" (.ptr .u8), .num 4 .int] = .ok (m2, .undef) := by
    unfold Sealean.C.Source.externCallExec
    simp only [libSig, hev, Sealean.C.Source.externExec]
    have htoNat : Int.toNat 4 = 4 := rfl
    rw [htoNat]
    rw [if_neg (by decide : ¬ (4 : Int) < 0)]
    rw [hcopy]
  have hstep1 : SStep ⟨env0, m, p, .u32, expectedGet4byteBody, k⟩
      (.step ⟨env0, m, p, .u32, .declCell "x" .u32,
        .seq (.seq (.externCall "memcpy"
          [.var "x" (.ptr .u32), .var "p" (.ptr .u8), .num 4 .int] none)
          (.ret (some (.bswap32 (.index (.var "x" (.ptr .u32)) (.num 0 .int) .u32))))) k⟩) :=
    SStep.seqStep
  have hstep2 : SStep ⟨env0, m, p, .u32, .declCell "x" .u32,
      .seq (.seq (.externCall "memcpy"
        [.var "x" (.ptr .u32), .var "p" (.ptr .u8), .num 4 .int] none)
        (.ret (some (.bswap32 (.index (.var "x" (.ptr .u32)) (.num 0 .int) .u32))))) k⟩
      (.step ⟨env1, (m.alloc 4).1, p, .u32,
        .seq (.externCall "memcpy"
          [.var "x" (.ptr .u32), .var "p" (.ptr .u8), .num 4 .int] none)
          (.ret (some (.bswap32 (.index (.var "x" (.ptr .u32)) (.num 0 .int) .u32)))), k⟩) :=
    SStep.declCell (m' := (m.alloc 4).1) (b := m.next) rfl SResume.seq
  have hstep3 : SStep ⟨env1, (m.alloc 4).1, p, .u32,
      .seq (.externCall "memcpy"
        [.var "x" (.ptr .u32), .var "p" (.ptr .u8), .num 4 .int] none)
        (.ret (some (.bswap32 (.index (.var "x" (.ptr .u32)) (.num 0 .int) .u32)))), k⟩
      (.step ⟨env1, (m.alloc 4).1, p, .u32,
        .externCall "memcpy"
          [.var "x" (.ptr .u32), .var "p" (.ptr .u8), .num 4 .int] none,
        .seq (.ret (some (.bswap32 (.index (.var "x" (.ptr .u32)) (.num 0 .int) .u32)))) k⟩) :=
    SStep.seqStep
  have hstep4 : SStep ⟨env1, (m.alloc 4).1, p, .u32,
      .externCall "memcpy"
        [.var "x" (.ptr .u32), .var "p" (.ptr .u8), .num 4 .int] none,
      .seq (.ret (some (.bswap32 (.index (.var "x" (.ptr .u32)) (.num 0 .int) .u32)))) k⟩
      (.step ⟨env1, m2, p, .u32,
        .ret (some (.bswap32 (.index (.var "x" (.ptr .u32)) (.num 0 .int) .u32))), k⟩) :=
    SStep.externOk (ps := [.objPtr, .objPtr, .size]) (ret := .void) rfl hargs rfl SResume.seq
  refine ⟨m2, env1, ?_, hx1, hnext, hcells, hblocks, hblk⟩
  rw [walHelperBody_eq]
  exact SRunN.step hstep1 (SRunN.step hstep2 (SRunN.step hstep3
    (SRunN.step hstep4 (SRunN.zero _))))

/-! ## Four-byte words and byte lists -/

/-- The pinned byteswap of a little-endian word is the big-endian word of the
same bytes. -/
theorem bswap32Word_leWord4 (b0 b1 b2 b3 : UInt8) :
    bswap32Word ((leWord [b0, b1, b2, b3] : Nat) : Int)
      = ((beWord [b0, b1, b2, b3] : Nat) : Int) := by
  have hlt : leWord [b0, b1, b2, b3] < 2 ^ 32 := leWord_lt _
  have h0 : (0 : Int) ≤ ((leWord [b0, b1, b2, b3] : Nat) : Int) := Int.natCast_nonneg _
  have hltI : ((leWord [b0, b1, b2, b3] : Nat) : Int) < (2 : Int) ^ 32 := by
    have h : (2 : Int) ^ 32 = ((2 ^ 32 : Nat) : Int) := by decide
    rw [h]
    exact Int.ofNat_lt.mpr hlt
  unfold bswap32Word
  rw [show Val.normalize 32 ((leWord [b0, b1, b2, b3] : Nat) : Int)
        = ((leWord [b0, b1, b2, b3] : Nat) : Int) from by
      unfold Val.normalize
      exact Int.emod_eq_of_lt h0 hltI]
  have hbridge : ((((leWord [b0, b1, b2, b3] : Nat) : Int) % 256) * 2 ^ 24
      + ((((leWord [b0, b1, b2, b3] : Nat) : Int) / 256) % 256) * 2 ^ 16
      + ((((leWord [b0, b1, b2, b3] : Nat) : Int) / 65536) % 256) * 2 ^ 8
      + ((((leWord [b0, b1, b2, b3] : Nat) : Int) / 16777216) % 256))
      = ((walBswapBytes (leWord [b0, b1, b2, b3]) : Nat) : Int) := by
    unfold walBswapBytes
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_emod,
      Int.natCast_ediv, Int.natCast_pow]
    rfl
  rw [hbridge, walBswapBytes_leWord]

/-- The big-endian word reads only the first four bytes of its list. -/
theorem beWord_eq_take4 (bs : Bytes) : beWord bs = beWord (bs.take 4) := by
  unfold beWord
  rw [← walByteAt_take bs 4 0 (by decide), ← walByteAt_take bs 4 1 (by decide),
      ← walByteAt_take bs 4 2 (by decide), ← walByteAt_take bs 4 3 (by decide)]

/-- The big-endian word at an offset is the big-endian word of the four bytes
that start there. -/
theorem beWord_take4_drop (bs : Bytes) (o : Nat) :
    beWord (bs.drop o) =
      beWord [bs.getD o 0, bs.getD (o + 1) 0, bs.getD (o + 2) 0, bs.getD (o + 3) 0] := by
  rw [beWord_eq_take4 (bs.drop o)]
  have htake : (bs.drop o).take 4 = (List.take 8 (bs.drop o)).take 4 := by
    rw [List.take_take]
    rfl
  rw [htake, ← beWord_eq_take4 (List.take 8 (bs.drop o)), beWord_take8_drop]

/-- The little-endian word of a stored 32-bit value's four bytes is that
value. -/
theorem leWord_leBytes4 (w : Int) (h0 : 0 ≤ w) (h1 : w < 2 ^ 32) :
    leWord [UInt8.ofNat ((w / ((256 : Int) ^ 0)) % 256).toNat,
            UInt8.ofNat ((w / ((256 : Int) ^ 1)) % 256).toNat,
            UInt8.ofNat ((w / ((256 : Int) ^ 2)) % 256).toNat,
            UInt8.ofNat ((w / ((256 : Int) ^ 3)) % 256).toNat] = w.toNat := by
  have h := wal_dec_enc_u32 w h0 h1
  have henc : Chunk.encode .u32 (.int w) =
      [MemVal.byte (UInt8.ofNat ((w / ((256 : Int) ^ 0)) % 256).toNat),
       MemVal.byte (UInt8.ofNat ((w / ((256 : Int) ^ 1)) % 256).toNat),
       MemVal.byte (UInt8.ofNat ((w / ((256 : Int) ^ 2)) % 256).toNat),
       MemVal.byte (UInt8.ofNat ((w / ((256 : Int) ^ 3)) % 256).toNat)] := by
    simp only [Chunk.encode, Chunk.encodeInt, Chunk.size,
      show (List.range 4) = [0, 1, 2, 3] from by decide,
      List.map_cons, List.map_nil]
  rw [henc, u32_decode_bytes] at h
  have hval : ((leWord [UInt8.ofNat ((w / ((256 : Int) ^ 0)) % 256).toNat,
            UInt8.ofNat ((w / ((256 : Int) ^ 1)) % 256).toNat,
            UInt8.ofNat ((w / ((256 : Int) ^ 2)) % 256).toNat,
            UInt8.ofNat ((w / ((256 : Int) ^ 3)) % 256).toNat] : Nat) : Int) = w := by
    injection h
  exact Int.natCast_inj.mp (by rw [hval, Int.toNat_of_nonneg h0])

/-! ## Loading a byte run and comparing two -/

/-- A byte cell witnesses its block, bounds and content. -/
theorem walCell_byte_block {m : Mem} {b : Block} {o : Nat} {v : UInt8}
    (h : m.cell? b o = some (.byte v)) :
    ∃ blk : Alloc, m.blocks b = some blk ∧ o < blk.size ∧ blk.data o = .byte v := by
  have hlive : ∃ blk : Alloc, m.blocks b = some blk := by
    cases h' : m.blocks b with
    | none => rw [Mem.cell?, h'] at h; cases h
    | some blk => exact ⟨blk, rfl⟩
  obtain ⟨blk, hblk⟩ := hlive
  by_cases hlt : o < blk.size
  · refine ⟨blk, hblk, hlt, ?_⟩
    have hcell : some (blk.data o) = some (.byte v) := by
      simpa [Mem.cell?, hblk, if_pos hlt] using h
    exact Option.some.inj hcell
  · have hnone : m.cell? b o = none := by simp [Mem.cell?, hblk, if_neg hlt]
    rw [hnone] at h
    cases h

/-- A `u8` load of a byte cell is the byte's value. -/
theorem load_u8_of_cell {m : Mem} {b : Block} {o : Nat} {v : UInt8}
    (h : m.cell? b o = some (.byte v)) :
    m.load .u8 b o = .ok (.int (v.toNat : Int)) := by
  obtain ⟨blk, hblk, hlt, hdata⟩ := walCell_byte_block h
  exact load_u8_byte hblk hlt hdata

/-- A run of initialized bytes loads as the list of their values. -/
theorem walLoadBytes_cells {m : Mem} {b : Block} :
    ∀ (n : Nat) (o : Nat) (d : Nat → UInt8),
      (∀ i, i < n → m.cell? b (o + i) = some (.byte (d i))) →
      loadBytes m b o n =
        .ok ((List.range n).map fun i => .int (((d i).toNat : Nat) : Int))
  | 0, o, d, h => rfl
  | n + 1, o, d, h => by
      rw [show loadBytes m b o (n + 1) =
        (match m.load .u8 b o with
         | Except.error f => Except.error f
         | Except.ok v => match loadBytes m b (o + 1) n with
             | Except.error f => Except.error f
             | Except.ok vs => Except.ok (v :: vs)) from rfl]
      rw [load_u8_of_cell (by simpa using h 0 (by omega))]
      rw [walLoadBytes_cells n (o + 1) (fun i => d (i + 1)) (fun i hi => by
        have hh := h (i + 1) (by omega)
        rwa [show o + (i + 1) = o + 1 + i by omega] at hh)]
      dsimp only
      rw [List.range_succ_eq_map, List.map_cons]
      congr 1
      rw [List.cons.injEq]
      refine ⟨rfl, ?_⟩
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      rfl

/-- The `getD` values of the first `n` bytes are the byte list's prefix. -/
theorem map_range_getD_take (xs : Bytes) :
    ∀ {n : Nat}, n ≤ xs.length →
      (List.range n).map (fun i => xs.getD i 0) = xs.take n
  | 0, _ => rfl
  | n + 1, hn => by
      cases xs with
      | nil => simp at hn
      | cons b rest =>
          rw [List.range_succ_eq_map, List.map_cons]
          congr 1
          rw [List.map_map]
          have htail : List.map ((fun i => (b :: rest).getD i 0) ∘ Nat.succ)
              (List.range n) = List.map (fun i => rest.getD i 0) (List.range n) := by
            apply List.map_congr_left
            intro i _
            simp only [Function.comp, Nat.succ_eq_add_one, List.getD_cons_succ]
          rw [htail]
          exact map_range_getD_take rest (by simpa using hn)

/-- A byte list is its own list of `getD` values. -/
theorem map_range_getD_int (xs : Bytes) :
    (List.range xs.length).map (fun i => Val.int (((xs.getD i 0).toNat : Nat) : Int))
      = xs.map (fun b => Val.int ((b.toNat : Nat) : Int)) := by
  have h : (List.range xs.length).map (fun i => Val.int (((xs.getD i 0).toNat : Nat) : Int))
      = ((List.range xs.length).map (fun i => xs.getD i 0)).map
          (fun b => Val.int ((b.toNat : Nat) : Int)) := by
    rw [List.map_map]
    rfl
  rw [h, map_range_getD_take xs (Nat.le_refl _),
    List.take_of_length_le (Nat.le_refl _)]

/-- The value mapping on bytes is injective. -/
theorem val_int_u8_injective :
    Function.Injective (fun b : UInt8 => Val.int ((b.toNat : Nat) : Int)) := by
  intro a b h
  have h' : ((a.toNat : Nat) : Int) = ((b.toNat : Nat) : Int) := by injection h
  have h'' : a.toNat = b.toNat := Int.natCast_inj.mp h'
  exact UInt8.toNat_inj.mp h''

/-- Lists of `getD` values agree exactly when the lists agree. -/
theorem map_range_getD_int_eq {xs ys : Bytes} {n : Nat}
    (hnx : xs.length = n) (hny : ys.length = n)
    (h : (List.range n).map (fun i => Val.int (((xs.getD i 0).toNat : Nat) : Int))
      = (List.range n).map (fun i => Val.int (((ys.getD i 0).toNat : Nat) : Int))) :
    xs = ys := by
  have h1 := map_range_getD_int xs
  have h2 := map_range_getD_int ys
  rw [hnx] at h1
  rw [hny] at h2
  rw [h1, h2] at h
  exact (List.map_inj_right (l := xs) (l' := ys)
    (fun a b hh => val_int_u8_injective hh)).mp h

/-- Two initialized byte runs compare equal exactly when their byte lists are
equal. -/
theorem walBytesEqual_of_cells {m : Mem} {ba oa bb ob n : Nat} {xs ys : Bytes}
    (hlenx : xs.length = n) (hleny : ys.length = n)
    (ha : ∀ i, i < n → m.cell? ba (oa + i) = some (.byte (xs.getD i 0)))
    (hb : ∀ i, i < n → m.cell? bb (ob + i) = some (.byte (ys.getD i 0))) :
    bytesEqual m (ba, oa) (bb, ob) n = .ok (xs = ys) := by
  unfold bytesEqual
  simp only [walLoadBytes_cells n oa (fun i => xs.getD i 0) ha,
    walLoadBytes_cells n ob (fun i => ys.getD i 0) hb]
  have hiff : ((List.range n).map (fun i => Val.int (((xs.getD i 0).toNat : Nat) : Int))
      = (List.range n).map (fun i => Val.int (((ys.getD i 0).toNat : Nat) : Int)))
      ↔ xs = ys := by
    constructor
    · intro h
      exact map_range_getD_int_eq hlenx hleny h
    · intro h; rw [h]
  congr 1
  rw [decide_eq_decide]
  exact hiff

/-- Two initialized byte runs with different byte lists compare unequal. -/
theorem walBytesEqual_eq_false_of_ne {m : Mem} {ba oa bb ob n : Nat} {xs ys : Bytes}
    (hlenx : xs.length = n) (hleny : ys.length = n)
    (ha : ∀ i, i < n → m.cell? ba (oa + i) = some (.byte (xs.getD i 0)))
    (hb : ∀ i, i < n → m.cell? bb (ob + i) = some (.byte (ys.getD i 0)))
    (hne : xs ≠ ys) :
    bytesEqual m (ba, oa) (bb, ob) n = .ok false := by
  rw [walBytesEqual_of_cells hlenx hleny ha hb]
  have hd : decide (xs = ys) = false := by
    cases hdec : decide (xs = ys) with
    | false => rfl
    | true => exact False.elim (absurd (of_decide_eq_true hdec) hne)
  exact congrArg Except.ok hd

/-! ## Evaluating the decoder's expressions -/

/-- `&x->f` evaluates to the field's address. -/
theorem walEval_addrOfField (env : Env) (m : Mem) (b : Block) (o off : Nat)
    (x : VarName) (t : STy) (fname : String) (t' : STy)
    (h : env x = some (.ptr b o)) :
    Sealean.C.Source.evalExpr env m (.addrOfField (.var x t) fname off t')
      = .ok (.ptr b (o + off)) := by
  show (match Sealean.C.Source.evalExpr env m (.var x t) with
    | Except.error f => Except.error f
    | Except.ok v => match v with
        | Val.ptr b' o' => Except.ok (Val.ptr b' (o' + off))
        | _ => Except.error Fault.undefinedValue) = .ok (.ptr b (o + off))
  rw [walEvalVar h]

/-- `x->f` used as an array decays to the field's address. -/
theorem walEval_decay (env : Env) (m : Mem) (b : Block) (o off : Nat)
    (x : VarName) (t : STy) (fname : String) (t' : STy)
    (h : env x = some (.ptr b o)) :
    Sealean.C.Source.evalExpr env m (.decay (.var x t) fname off t')
      = .ok (.ptr b (o + off)) := by
  show (match Sealean.C.Source.evalExpr env m (.var x t) with
    | Except.error f => Except.error f
    | Except.ok v => match v with
        | Val.ptr b' o' => Except.ok (Val.ptr b' (o' + off))
        | _ => Except.error Fault.undefinedValue) = .ok (.ptr b (o + off))
  rw [walEvalVar h]

/-- A field load reads the chunk at the field's offset. -/
theorem walEval_fieldLoad (env : Env) (m : Mem) (b : Block) (o off : Nat)
    (x : VarName) (t : STy) (fname : String) (t' : STy) (c : Chunk) (v : Val)
    (h : env x = some (.ptr b o))
    (hc : Chunk.ofTy? t'.target = some c)
    (hload : m.load c b (o + off) = .ok v) :
    Sealean.C.Source.evalExpr env m (.fieldLoad (.var x t) fname off t') = .ok v := by
  show (match Sealean.C.Source.evalExpr env m (.var x t) with
    | Except.error f => Except.error f
    | Except.ok val => match val with
        | Val.ptr b' o' => match Chunk.ofTy? t'.target with
            | none => Except.error Fault.badChunk
            | some c' => m.load c' b' (o' + off)
        | _ => Except.error Fault.undefinedValue) = .ok v
  rw [walEvalVar h]
  dsimp only
  rw [hc]
  dsimp only
  exact hload

/-- A byte comparison evaluates to zero exactly when the runs are equal. -/
theorem walEval_memcmp (env : Env) (m : Mem) (a b : SExpr) (n : Nat)
    (ba oa bb ob : Nat) (eq : Bool)
    (ha : Sealean.C.Source.evalExpr env m a = .ok (.ptr ba oa))
    (hb : Sealean.C.Source.evalExpr env m b = .ok (.ptr bb ob))
    (he : bytesEqual m (ba, oa) (bb, ob) n = .ok eq) :
    Sealean.C.Source.evalExpr env m (.memcmp a b n)
      = .ok (.int (if eq then 0 else 1)) := by
  show (match Sealean.C.Source.evalExpr env m a with
    | Except.error f => Except.error f
    | Except.ok va => match Sealean.C.Source.evalExpr env m b with
        | Except.error f => Except.error f
        | Except.ok vb => match va, vb with
            | Val.ptr ba' oa', Val.ptr bb' ob' =>
                match bytesEqual m (ba', oa') (bb', ob') n with
                | Except.error f => Except.error f
                | Except.ok true => Except.ok (Val.int 0)
                | Except.ok false => Except.ok (Val.int 1)
            | _, _ => Except.error Fault.undefinedValue)
      = .ok (.int (if eq then 0 else 1))
  rw [ha]
  dsimp only
  rw [hb]
  dsimp only
  rw [he]
  cases eq <;> rfl

/-- The integer interpretation of a small nonnegative index is the index. -/
theorem tyInterpret_i32_natCast (k : Nat) (hk : k < 2 ^ 31) :
    Ty.interpret .i32 (k : Int) = (k : Int) := by
  unfold Ty.interpret
  simp only [Ty.isSigned, if_true]
  unfold Val.signedValue Val.normalize
  have h0 : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
  have h32 : (2 : Int) ^ Ty.i32.bitWidth = ((2 ^ 32 : Nat) : Int) := by decide
  have h31 : (2 : Int) ^ (Ty.i32.bitWidth - 1) = ((2 ^ 31 : Nat) : Int) := by decide
  rw [Int.emod_eq_of_lt h0 (by rw [h32]; exact Int.ofNat_lt.mpr (by omega : k < 2 ^ 32))]
  rw [if_pos (by rw [h31]; exact Int.ofNat_lt.mpr hk)]

/-- `&x[k]` at a byte element evaluates to the pointer past `k` bytes. -/
theorem walEval_addrOfIndex (env : Env) (m : Mem) (blk : Alloc) (b : Block) (o k : Nat)
    (x : VarName) (t : STy)
    (h : env x = some (.ptr b o))
    (hblk : m.blocks b = some blk) (hb : o + k ≤ blk.size) (hk : k < 2 ^ 31) :
    Sealean.C.Source.evalExpr env m (.addrOfIndex (.var x t) (.num k .int) (.ptr .u8))
      = .ok (.ptr b (o + k)) := by
  apply evalExpr_addrOfIndex_var (ha := walEvalVar h) (hi := rfl)
  have hint : Ty.interpret .i32 (k : Int) = (k : Int) := tyInterpret_i32_natCast k hk
  have hsz : (Ty.sizeOf Ty.u8 : Int) = 1 := rfl
  change m.ptrAdd (.ptr b o) (Ty.interpret .i32 (k : Int) * (Ty.sizeOf Ty.u8 : Int))
    = .ok (.ptr b (o + k))
  rw [hint, hsz, Int.mul_one]
  exact ptrAdd_nat hblk hb

/-- The emitted helper call at one four-byte frame-header window: for any four
initialized bytes at a live pointer the helper body runs to its byteswap
return, allocates exactly one fresh four-byte cell, and the call binds the
destination to the big-endian word there. -/
theorem walGet4byte_call
    (P : WalDecoderPointers) (order : ByteOrder) (previous : Checksum)
    (f : Frame) (m : Mem) (k : Nat) (x : VarName)
    (rest : SStmt) (K : SCont) (env : Env) (retTy : STy)
    (hadm : WalDecoderAdmitted P order previous f m)
    (hk : k + 4 ≤ 24)
    (henv : env "aFrame" = some (.ptr P.frameBlock P.frameOff)) :
    ∃ (m' : Mem) (n : Nat),
      SRunN ⟨env, m, walDecoderProg, retTy,
          .call "sqlite3Get4byte" [walFrameByte k] (some (x, .u32)), .seq rest K⟩ n
        (.step ⟨Env.update env x (.int ((beWordAt f.hdr k : Nat) : Int)), m',
          walDecoderProg, retTy, rest, K⟩) ∧
      m'.next = m.next + 1 ∧
      (∀ j, j < 4 → m'.cell? m.next j = some (.byte (f.hdr.getD (k + j) 0))) ∧
      (∀ b', b' ≠ m.next → m'.blocks b' = m.blocks b') ∧
      (∃ blk : Alloc, m'.blocks m.next = some blk ∧ blk.size = 4) := by
  obtain ⟨_, _, _, _, _, hfresh, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hframeInb, _, hframeCells, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _⟩ := hadm
  obtain ⟨frblk, hfrblk, hfrsize⟩ := wal_inBounds hframeInb
  have hb : (P.frameOff + k) + 4 ≤ frblk.size := by
    rw [Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left hk P.frameOff) hfrsize
  have hlist : ∀ j, j < 4 →
      [f.hdr.getD k 0, f.hdr.getD (k + 1) 0, f.hdr.getD (k + 2) 0,
        f.hdr.getD (k + 3) 0].getD j 0 = f.hdr.getD (k + j) 0 := by
    intro j hj
    cases j with
    | zero => rfl
    | succ j =>
        cases j with
        | zero => rfl
        | succ j =>
            cases j with
            | zero => rfl
            | succ j =>
                cases j with
                | zero => rfl
                | succ j => exfalso; omega
  have hdata : ∀ j, j < 4 → frblk.data (P.frameOff + k + j) =
      .byte ([f.hdr.getD k 0, f.hdr.getD (k + 1) 0, f.hdr.getD (k + 2) 0,
        f.hdr.getD (k + 3) 0].getD j 0) := by
    intro j hj
    have hkj : k + j < 24 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj k) hk
    have hoff : P.frameOff + (k + j) < frblk.size :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkj P.frameOff) hfrsize
    have hcell := hframeCells (k + j) hkj
    have hcell' : some (frblk.data (P.frameOff + (k + j))) =
        some (.byte (f.hdr.getD (k + j) 0)) := by
      simpa [Mem.cell?, hfrblk, if_pos hoff] using hcell
    rw [Nat.add_assoc, hlist j hj]
    exact Option.some.inj hcell'
  obtain ⟨m', env', hrun, hx, hnext, hcells, hblocks, hblk⟩ :=
    walGet4byte_body_run walDecoderProg P.frameBlock (P.frameOff + k)
      [f.hdr.getD k 0, f.hdr.getD (k + 1) 0, f.hdr.getD (k + 2) 0,
        f.hdr.getD (k + 3) 0]
      m (.frame env (some (x, .u32)) retTy (.seq rest K))
      frblk (by simp) hfrblk hfresh hb hdata
  have hargs : Sealean.C.Source.evalArgs env m [walFrameByte k] [.ptr .u8] =
      .ok [.ptr P.frameBlock (P.frameOff + k)] := by
    have hptr : m.ptrAdd (.ptr P.frameBlock P.frameOff)
        (Ty.interpret (SExpr.num k .int).ty.target (k : Int) *
          (Ty.sizeOf STy.u8.target : Int))
        = .ok (.ptr P.frameBlock (P.frameOff + k)) := by
      have hint : Ty.interpret .i32 (k : Int) = (k : Int) :=
        tyInterpret_i32_natCast k (by omega)
      have hsz : (Ty.sizeOf Ty.u8 : Int) = 1 := rfl
      change m.ptrAdd (.ptr P.frameBlock P.frameOff)
        (Ty.interpret .i32 (k : Int) * (Ty.sizeOf Ty.u8 : Int))
        = .ok (.ptr P.frameBlock (P.frameOff + k))
      rw [hint, hsz, Int.mul_one]
      exact ptrAdd_nat hfrblk (Nat.le_trans (Nat.le_add_right (P.frameOff + k) 4) hb)
    have hframe : Sealean.C.Source.evalExpr env m (walFrameByte k) =
        .ok (.ptr P.frameBlock (P.frameOff + k)) := by
      unfold walFrameByte
      exact evalExpr_addrOfIndex_var (ha := walEvalVar henv) (hi := rfl) hptr
    show (match Sealean.C.Source.evalExpr env m (walFrameByte k) with
      | Except.error f => Except.error f
      | Except.ok v => match castVal (walFrameByte k).ty (.ptr .u8) v with
          | Except.error f => Except.error f
          | Except.ok v' => match Sealean.C.Source.evalArgs env m [] [] with
              | Except.error f => Except.error f
              | Except.ok vs => Except.ok (v' :: vs)) = _
    rw [hframe]
    dsimp only [walFrameByte, SExpr.ty]
    rw [walCastPtrPtr]
    rfl
  -- the helper body binds `x` to the fresh cell and returns the byteswap
  obtain ⟨cblk, hcblk, hclt, hcd0⟩ := walCell_byte_block (hcells 0 (by decide))
  have hcsize : 4 ≤ cblk.size := by
    have h3 := hcells 3 (by decide)
    by_cases hlt3 : 3 < cblk.size
    · omega
    · have : m'.cell? m.next 3 = none := by simp [Mem.cell?, hcblk, if_neg hlt3]
      rw [this] at h3
      cases h3
  have hcd : ∀ j, j < 4 → cblk.data j =
      .byte (f.hdr.getD (k + j) 0) := by
    intro j hj
    have hcell := hcells j hj
    by_cases hltj : j < cblk.size
    · have hsome : some (cblk.data j) = some (.byte (f.hdr.getD (k + j) 0)) := by
        have hraw : cblk.data j = .byte ([f.hdr.getD k 0, f.hdr.getD (k + 1) 0,
            f.hdr.getD (k + 2) 0, f.hdr.getD (k + 3) 0].getD j 0) :=
          Option.some.inj (by simpa [Mem.cell?, hcblk, if_pos hltj] using hcell)
        rw [hraw, hlist j hj]
      exact Option.some.inj hsome
    · exfalso
      have : m'.cell? m.next j = none := by simp [Mem.cell?, hcblk, if_neg hltj]
      rw [this] at hcell
      cases hcell
  have hload : m'.load .u32 m.next 0 =
      .ok (.int (leWord [f.hdr.getD k 0, f.hdr.getD (k + 1) 0,
        f.hdr.getD (k + 2) 0, f.hdr.getD (k + 3) 0])) :=
    load_u32_eq_leWord hcblk (Nat.zero_add 4 ▸ hcsize) (by decide) (fun i hi => by
      simpa using hcd i hi)
  have hidx : Sealean.C.Source.evalExpr env' m'
      (.index (.var "x" (.ptr .u32)) (.num 0 .int) .u32) =
      .ok (.int (leWord [f.hdr.getD k 0, f.hdr.getD (k + 1) 0,
        f.hdr.getD (k + 2) 0, f.hdr.getD (k + 3) 0])) := by
    simp only [Sealean.C.Source.evalExpr, hx]
    rw [show ((SExpr.num 0 STy.int).ty.target.interpret ((0 : Nat) : Int) *
        ↑STy.u32.target.sizeOf) = (0 : Int) by decide]
    rw [ptrAdd_zero hcblk (Nat.zero_le _)]
    simp [Chunk.ofTy?, STy.target, hload]
  have he : Sealean.C.Source.evalExpr env' m'
      (.bswap32 (.index (.var "x" (.ptr .u32)) (.num 0 .int) .u32)) =
      .ok (.int ((beWordAt f.hdr k : Nat) : Int)) := by
    show (match Sealean.C.Source.evalExpr env' m'
        (.index (.var "x" (.ptr .u32)) (.num 0 .int) .u32) with
      | Except.error f => Except.error f
      | Except.ok v => match v with
          | Val.int xx => Except.ok (Val.int (bswap32Word xx))
          | _ => Except.error Fault.undefinedValue) = Except.ok (Val.int ((beWordAt f.hdr k : Nat) : Int))
    rw [hidx]
    dsimp only
    rw [bswap32Word_leWord4]
    unfold beWordAt
    rw [beWord_take4_drop f.hdr k]
  have hW : 0 ≤ ((beWordAt f.hdr k : Nat) : Int) := Int.natCast_nonneg _
  have hWlt : ((beWordAt f.hdr k : Nat) : Int) < 2 ^ 32 := by
    have := beWord_lt (f.hdr.drop k)
    unfold beWordAt
    exact Int.ofNat_lt.mpr this
  obtain ⟨n, hn⟩ := sStep_call_body_run_some
    (p := walDecoderProg) (fname := "sqlite3Get4byte") (f := walGet4byteFunc)
    (argsText := [walFrameByte k]) (env := env) (m := m) (retTy := retTy)
    (x := x) (t := .u32) (rest := rest) (k := K)
    (vs := [.ptr P.frameBlock (P.frameOff + k)]) (n := 4)
    (e := .bswap32 (.index (.var "x" (.ptr .u32)) (.num 0 .int) .u32))
    (env' := env') (kw := .frame env (some (x, .u32)) retTy (.seq rest K))
    (v := Val.int ((beWordAt f.hdr k : Nat) : Int))
    (vRet := Val.int ((beWordAt f.hdr k : Nat) : Int))
    (v' := Val.int ((beWordAt f.hdr k : Nat) : Int)) (m' := m')
    walDecoderProg_lookup_get4byte hargs hrun (fun h => h) he
    (castVal_u32_self hW hWlt) (castVal_u32_self hW hWlt)
  have hcells' : ∀ j, j < 4 → m'.cell? m.next j =
      some (.byte (f.hdr.getD (k + j) 0)) := by
    intro j hj
    have := hcells j hj
    rw [hlist j hj] at this
    exact this
  exact ⟨m', n, hn, hnext, hcells', hblocks, ⟨_, hblk, walCopyBlock_size _ _ _ _⟩⟩

/-! ## Block metadata across a run -/

/-- The blocks live before a run keep their extent and write permission. -/
def OldBlocks (m0 m : Mem) : Prop :=
  ∀ (b : Block) (blk : Alloc), m0.blocks b = some blk → b < m0.next →
    ∃ blk', m.blocks b = some blk' ∧ blk'.size = blk.size ∧
      blk'.writable = blk.writable

/-- The heap's next identity never decreases and the blocks live before the
run keep their extent and write permission. -/
def OldMeta (m0 m : Mem) : Prop := m0.next ≤ m.next ∧ OldBlocks m0 m

theorem OldMeta.refl (m : Mem) : OldMeta m m :=
  ⟨Nat.le_refl _, fun _ _ h _ => ⟨_, h, rfl, rfl⟩⟩

theorem OldMeta.trans {m0 m1 m2 : Mem} (h1 : OldMeta m0 m1) (h2 : OldMeta m1 m2) :
    OldMeta m0 m2 := by
  refine ⟨Nat.le_trans h1.1 h2.1, ?_⟩
  intro b blk hb hlt
  obtain ⟨blk1, h1b, hs1, hw1⟩ := h1.2 b blk hb hlt
  obtain ⟨blk2, h2b, hs2, hw2⟩ := h2.2 b blk1 h1b (Nat.lt_of_lt_of_le hlt h1.1)
  exact ⟨blk2, h2b, hs2.trans hs1, hw2.trans hw1⟩

/-- A step outcome preserves the old blocks' metadata. -/
def OldMetaOut (m0 : Mem) : SOutcome → Prop
  | .step s' => OldMeta m0 s'.mem
  | .ret _ m' => OldMeta m0 m'
  | .fault _ => True

/-- The shape of a successful store. -/
theorem store_ok_shape {m : Mem} {c : Chunk} {b : Block} {o : Offset} {v : Val}
    {m' : Mem} (h : m.store c b o v = .ok m') :
    ∃ blk : Alloc, m.blocks b = some blk ∧ m'.next = m.next ∧
      ∀ x, m'.blocks x = (if x = b then some (blk.writeRange o (c.encode v))
        else m.blocks x) := by
  unfold Mem.store at h
  split at h
  · cases h
  · rename_i blk hblk
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · injection h with hm'
          subst hm'
          exact ⟨blk, hblk, rfl, fun _ => rfl⟩

/-- A store preserves the old blocks' extents and permissions. -/
theorem store_oldMeta {m : Mem} {c : Chunk} {b : Block} {o : Offset} {v : Val}
    {m' : Mem} (h : m.store c b o v = .ok m') {m0 : Mem} (hm : OldMeta m0 m) :
    OldMeta m0 m' := by
  obtain ⟨blk, hblk, hnext, hblocks⟩ := store_ok_shape h
  refine ⟨by rw [hnext]; exact hm.1, ?_⟩
  intro b' blk' hb' hlt
  obtain ⟨blk0, hm0b, hs0, hw0⟩ := hm.2 b' blk' hb' hlt
  by_cases hbb : b' = b
  · subst b'
    rw [hblk] at hm0b
    have hbk : blk = blk0 := Option.some.inj hm0b
    refine ⟨blk.writeRange o (c.encode v), ?_, ?_, ?_⟩
    · rw [hblocks]; simp
    · show blk.size = blk'.size
      rw [hbk]; exact hs0
    · show blk.writable = blk'.writable
      rw [hbk]; exact hw0
  · refine ⟨blk0, ?_, hs0, hw0⟩
    rw [hblocks]
    simpa [hbb] using hm0b

/-- An allocation preserves the blocks below the old fresh identity. -/
theorem alloc_oldMeta (m : Mem) (n : Nat) {m0 : Mem} (hm : OldMeta m0 m) :
    OldMeta m0 (m.alloc n).1 := by
  refine ⟨?_, ?_⟩
  · have hnext : (m.alloc n).1.next = m.next + 1 := rfl
    rw [hnext]
    exact Nat.le_succ_of_le hm.1
  · intro b blk hb hlt
    obtain ⟨blk0, hm0b, hs0, hw0⟩ := hm.2 b blk hb hlt
    have hbne : b ≠ m.next := Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt hm.1)
    refine ⟨blk0, ?_, hs0, hw0⟩
    simpa [Mem.alloc, hbne] using hm0b

/-- A byte copy preserves the old blocks' extents and permissions. -/
theorem copyBytes_oldMeta {m : Mem} {src dst : Block × Offset} {n : Nat} {m' : Mem}
    (h : copyBytes m src dst n = .ok m') {m0 : Mem} (hm : OldMeta m0 m) :
    OldMeta m0 m' := by
  induction n generalizing m src dst with
  | zero =>
      unfold copyBytes at h
      injection h with hm'
      subst hm'
      exact hm
  | succ n ih =>
      unfold copyBytes at h
      split at h
      · cases h
      · rename_i v hv
        split at h
        · cases h
        · rename_i m1 hst
          exact ih h (store_oldMeta hst hm)

/-- A library transition preserves the old blocks' extents and permissions. -/
theorem externExec_oldMeta {name : String} {m : Mem} {vs : List Val} {m' : Mem}
    {r : Val} (h : externExec name m vs = .ok (m', r)) {m0 : Mem}
    (hm : OldMeta m0 m) : OldMeta m0 m' := by
  unfold externExec at h
  split at h
  · rename_i db doff sb soff n
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hcopy
        cases h
        exact copyBytes_oldMeta hcopy hm
  · cases h

/-- A library call's heap transition preserves the old blocks' metadata. -/
theorem externCallExec_oldMeta {env : Env} {m : Mem} {name : String}
    {args : List SExpr} {m' : Mem} {r : Val}
    (h : externCallExec env m name args = .ok (m', r)) {m0 : Mem}
    (hm : OldMeta m0 m) : OldMeta m0 m' := by
  unfold externCallExec at h
  split at h
  · cases h
  · rename_i ps ret hsig
    split at h
    · cases h
    · exact externExec_oldMeta h hm

/-- A heap store through an lvalue preserves the old blocks' metadata. -/
theorem storeLValue_oldMeta {env : Env} {m : Mem} {lv : SLValue} {src : STy}
    {v : Val} {m' : Mem}
    (h : Sealean.C.Source.storeLValue env m lv src v = .ok m') {m0 : Mem}
    (hm : OldMeta m0 m) : OldMeta m0 m' := by
  unfold Sealean.C.Source.storeLValue at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i b o heval
      split at h
      · cases h
      · exact store_oldMeta h hm

/-- A resumption's continuing outcome keeps the heap it started from. -/
theorem sResumeFun_mem (env : Env) (m : Mem) (p : Program) (rt : STy) :
    ∀ (k : SCont) {s' : SState}, sResumeFun env m p rt k = .step s' → s'.mem = m := by
  intro k
  induction k with
  | stop => intro s' h; cases h
  | seq b k ih => intro s' h; cases h; rfl
  | loop c body k ih =>
      intro s' h
      simp only [sResumeFun] at h
      split at h
      · cases h; rfl
      · exact ih h
      · cases h
  | frame env' d rt' k ih => intro s' h; cases h

/-- A resumption never returns. -/
theorem sResumeFun_not_ret (env : Env) (m : Mem) (p : Program) (rt : STy) :
    ∀ (k : SCont) {v : Val} {m' : Mem},
      sResumeFun env m p rt k = .ret v m' → False := by
  intro k
  induction k with
  | stop => intro v m' h; cases h
  | seq b k ih => intro v m' h; cases h
  | loop c body k ih =>
      intro v m' h
      simp only [sResumeFun] at h
      split at h
      · cases h
      · exact ih h
      · cases h
  | frame env' d rt' k ih => intro v m' h; cases h

/-- A return resumption's return outcome keeps the heap it started from. -/
theorem sResumeRetFun_mem_ret (env : Env) (m : Mem) (p : Program) (rt : STy) :
    ∀ (k : SCont) (v : Val) {v' : Val} {m' : Mem},
      sResumeRetFun env m p rt k v = .ret v' m' → m' = m := by
  intro k
  induction k with
  | stop => intro v v' m' h; cases h; rfl
  | seq b k ih => intro v v' m' h; exact ih v h
  | loop c body k ih => intro v v' m' h; exact ih v h
  | frame env' d rt' k ih =>
      cases d with
      | none => intro v v' m' h; exact (sResumeFun_not_ret env' m p rt' k h).elim
      | some xt =>
          obtain ⟨x, t⟩ := xt
          intro v v' m' h
          simp only [sResumeRetFun] at h
          split at h
          · exact (sResumeFun_not_ret (Env.update env' x _) m p rt' k h).elim
          · cases h

/-- A resumption's outcome preserves the old blocks' metadata. -/
theorem sResumeFun_oldMeta (env : Env) (m : Mem) (p : Program) (rt : STy)
    {m0 : Mem} (hm : OldMeta m0 m) :
    ∀ k : SCont, OldMetaOut m0 (sResumeFun env m p rt k) := by
  intro k
  induction k with
  | stop => trivial
  | seq b k ih => exact hm
  | loop c body k ih =>
      simp only [sResumeFun]
      split
      · exact hm
      · exact ih
      · trivial
  | frame env' d rt' k ih => trivial

/-- A return resumption's outcome preserves the old blocks' metadata. -/
theorem sResumeRetFun_oldMeta (env : Env) (m : Mem) (p : Program) (rt : STy)
    {m0 : Mem} (hm : OldMeta m0 m) :
    ∀ (k : SCont) (v : Val), OldMetaOut m0 (sResumeRetFun env m p rt k v) := by
  intro k
  induction k with
  | stop => intro v; exact hm
  | seq b k ih => intro v; exact ih v
  | loop c body k ih => intro v; exact ih v
  | frame env' d rt' k ih =>
      cases d with
      | none => intro v; exact sResumeFun_oldMeta env' m p rt' hm k
      | some xt =>
          obtain ⟨x, t⟩ := xt
          intro v
          simp only [sResumeRetFun]
          split
          · exact sResumeFun_oldMeta (Env.update env' x _) m p rt' hm k
          · trivial

/-- A resumption's continuing outcome keeps the heap it started from. -/
theorem SResume_mem_step {env : Env} {m : Mem} {p : Program} {rt : STy}
    {k : SCont} {o : SOutcome} (h : SResume env m p rt k o) {s' : SState}
    (he : o = .step s') : s'.mem = m := by
  rw [SResume_iff_sResumeFun] at h
  rw [he] at h
  exact sResumeFun_mem env m p rt k h

/-- A resumption never returns. -/
theorem SResume_not_ret {env : Env} {m : Mem} {p : Program} {rt : STy} {k : SCont} :
    ∀ {v : Val} {m' : Mem}, ¬ SResume env m p rt k (.ret v m') := by
  intro v m' h
  rw [SResume_iff_sResumeFun] at h
  exact sResumeFun_not_ret env m p rt k h

/-- A return resumption's return outcome keeps the heap it started from. -/
theorem SResumeRet_mem_ret {env : Env} {m : Mem} {p : Program} {rt : STy}
    {k : SCont} {v : Val} {o : SOutcome} (h : SResumeRet env m p rt k v o)
    {v' : Val} {m' : Mem} (he : o = .ret v' m') : m' = m := by
  rw [SResumeRet_iff_sResumeRetFun] at h
  rw [he] at h
  exact sResumeRetFun_mem_ret env m p rt k v h

/-- A resumption preserves the old blocks' metadata. -/
theorem SResume_oldMeta {env : Env} {m : Mem} {p : Program} {rt : STy}
    {k : SCont} {o : SOutcome} (h : SResume env m p rt k o) {m0 : Mem}
    (hm : OldMeta m0 m) : OldMetaOut m0 o := by
  rw [SResume_iff_sResumeFun] at h
  rw [← h]
  exact sResumeFun_oldMeta env m p rt hm k

/-- A return resumption preserves the old blocks' metadata. -/
theorem SResumeRet_oldMeta {env : Env} {m : Mem} {p : Program} {rt : STy}
    {k : SCont} {v : Val} {o : SOutcome} (h : SResumeRet env m p rt k v o)
    {m0 : Mem} (hm : OldMeta m0 m) : OldMetaOut m0 o := by
  rw [SResumeRet_iff_sResumeRetFun] at h
  rw [← h]
  exact sResumeRetFun_oldMeta env m p rt hm k v

/-- Every step preserves the old blocks' metadata and never decreases the next
identity. -/
theorem SStep_oldMeta {s : SState} {o : SOutcome} (h : SStep s o) {m0 : Mem}
    (hm : OldMeta m0 s.mem) : OldMetaOut m0 o := by
  cases h with
  | skipStep hres => exact SResume_oldMeta hres hm
  | seqStep => exact hm
  | declOk he hc hres => exact SResume_oldMeta hres hm
  | declFault he => trivial
  | declCastFault he hc => trivial
  | declCell ha hres =>
      injection ha with hm' hb'
      rw [← hm'] at hres
      exact SResume_oldMeta hres (alloc_oldMeta _ _ hm)
  | assignLocal he hc hres => exact SResume_oldMeta hres hm
  | assignLocalFault he => trivial
  | assignLocalCastFault he hc => trivial
  | assignHeap he hs hres => exact SResume_oldMeta hres (storeLValue_oldMeta hs hm)
  | assignHeapEvalFault he => trivial
  | assignHeapStoreFault he hs => trivial
  | iteTrue hc => exact hm
  | iteFalse hc => exact hm
  | iteFault hc => trivial
  | loopEnter hres => exact SResume_oldMeta hres hm
  | retNone hrt hres => exact SResumeRet_oldMeta hres hm
  | retSome he hc hres => exact SResumeRet_oldMeta hres hm
  | retFault he => trivial
  | retCastFault he hc => trivial
  | call hfn hargs => exact hm
  | callFault hfn hargs => trivial
  | callUnresolved hfn => trivial
  | externOk hsig hx hb hres =>
      exact SResume_oldMeta hres (externCallExec_oldMeta hx hm)
  | externCallFault hsig hx => trivial
  | externDestCastFault hsig hx hb => trivial
  | externUnresolved hsig => trivial

/-- A finite run preserves the old blocks' metadata. -/
theorem SRunN_oldMeta {s : SState} {n : Nat} {o : SOutcome} (h : SRunN s n o)
    {m0 : Mem} (hm : OldMeta m0 s.mem) : OldMetaOut m0 o := by
  induction h with
  | zero s0 => exact hm
  | ret hstep => exact SStep_oldMeta hstep hm
  | fault hstep => exact SStep_oldMeta hstep hm
  | step hstep _ ih => exact ih (SStep_oldMeta hstep hm)

/-! ## The decoder's checksum admissions -/

/-- The `getD` of a `take` is the original list's byte. -/
theorem getD_take_of_lt (xs : Bytes) :
    ∀ (n j : Nat), j < n → (xs.take n).getD j 0 = xs.getD j 0
  | 0, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, j, hj => by
      cases xs with
      | nil => simp
      | cons b rest =>
          cases j with
          | zero => rfl
          | succ j =>
              rw [List.take_succ_cons, List.getD_cons_succ, List.getD_cons_succ]
              exact getD_take_of_lt rest n j (Nat.lt_of_succ_lt_succ hj)

/-- A range in a live block is in bounds. -/
theorem inBounds_of_le {m : Mem} {b : Block} {o n : Nat} {blk : Alloc}
    (hblk : m.blocks b = some blk) (h : o + n ≤ blk.size) :
    m.inBounds b o n = true := by
  simp [Mem.inBounds, hblk, h]

/-- A writable block range is a writable memory range. -/
theorem writable_of_canWrite {m : Mem} {b : Block} {o n : Nat} {blk : Alloc}
    (hblk : m.blocks b = some blk) (h : blk.canWrite o n = true) :
    m.writable b o n = true := by
  simp [Mem.writable, hblk, h]

/-- The rolling pair is four-byte aligned when the context is. -/
theorem walRollingAlign {P : WalDecoderPointers} (h : P.walOff % 4 = 0) :
    (P.walOff + 96) % 4 = 0 := by
  rw [Nat.add_mod, h]

/-- A live seed pointer satisfies the checksum helper's seed case. -/
theorem walSeed_live {sb : Block} {so : Offset} {seed : Checksum} {m : Mem}
    (hb : sb ≠ 0) (hal : so % 4 = 0)
    (h0 : m.load .u32 sb so = .ok (.int (seed.a : Int)))
    (h1 : m.load .u32 sb (so + 4) = .ok (.int (seed.b : Int))) :
    (match (Val.ptr sb so : Val) with
     | .ptr 0 0 => seed = ⟨0, 0⟩
     | .ptr sb' so' => sb' ≠ 0 ∧ so' % 4 = 0 ∧
         m.load .u32 sb' so' = .ok (.int (seed.a : Int)) ∧
         m.load .u32 sb' (so' + 4) = .ok (.int (seed.b : Int))
     | _ => False) := by
  cases sb with
  | zero => exact absurd rfl hb
  | succ n => exact ⟨by simp, hal, h0, h1⟩

/-- The frame header's first eight bytes are clear of the rolling pair. -/
theorem walFrame_outside_output {P : WalDecoderPointers}
    (hd : DisjointRanges P.walBlock P.walOff 144 P.frameBlock P.frameOff 24)
    (ho : P.frameBlock = P.walBlock) :
    P.frameOff + 8 ≤ P.walOff + 96 ∨ P.walOff + 96 + 8 ≤ P.frameOff := by
  unfold DisjointRanges at hd
  rcases hd with h | h | h | h | h
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd ho.symm h
  · right
    show P.walOff + 104 ≤ P.frameOff
    exact Nat.le_trans (Nat.add_le_add_left (by decide : 104 ≤ 144) P.walOff) h
  · left
    exact Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 24) P.frameOff)
      (Nat.le_trans h (Nat.le_add_right P.walOff 96))

/-- The page is clear of the rolling pair. -/
theorem walPage_outside_output {P : WalDecoderPointers} {f : Frame}
    (hd : DisjointRanges P.walBlock P.walOff 144 P.dataBlock P.dataOff f.page.length)
    (ho : P.dataBlock = P.walBlock) (hpos : 0 < f.page.length) :
    P.dataOff + f.page.length ≤ P.walOff + 96 ∨
      P.walOff + 96 + 8 ≤ P.dataOff := by
  unfold DisjointRanges at hd
  rcases hd with h | h | h | h | h
  · exact absurd h (by decide)
  · exact absurd h (Nat.ne_of_gt hpos)
  · exact absurd ho.symm h
  · right
    show P.walOff + 104 ≤ P.dataOff
    exact Nat.le_trans (Nat.add_le_add_left (by decide : 104 ≤ 144) P.walOff) h
  · left
    exact Nat.le_trans h (Nat.le_add_right P.walOff 96)

/-- A page cell is outside the rolling pair. -/
theorem walPage_cell_outside {P : WalDecoderPointers} {f : Frame}
    (hd : DisjointRanges P.walBlock P.walOff 144 P.dataBlock P.dataOff f.page.length)
    (hpos : 0 < f.page.length) (j : Nat) (hj : j < f.page.length) :
    P.dataBlock ≠ P.walBlock ∨ P.dataOff + j < P.walOff + 96 ∨
      P.walOff + 96 + 8 ≤ P.dataOff + j := by
  unfold DisjointRanges at hd
  rcases hd with h | h | h | h | h
  · exact absurd h (by decide)
  · exact absurd (h ▸ hj) (Nat.not_lt_zero j)
  · exact Or.inl (Ne.symm h)
  · right; right
    show P.walOff + 104 ≤ P.dataOff + j
    exact Nat.le_trans (Nat.add_le_add_left (by decide : 104 ≤ 144) P.walOff)
      (Nat.le_trans h (Nat.le_add_right P.dataOff j))
  · right; left
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj P.dataOff)
      (Nat.le_trans h (Nat.le_add_right P.walOff 96))

/-- The decoder's first checksum call is admitted: the frame header's first
eight bytes against the rolling pair in place. -/
theorem walChecksumAdmitted_hdr (P : WalDecoderPointers) (order : ByteOrder)
    (previous : Checksum) (f : Frame) (m : Mem)
    (h : WalDecoderAdmitted P order previous f m) :
    WalChecksumAdmitted (order = .little) P.frameBlock P.frameOff 8
      (f.hdr.take 8) (.ptr P.walBlock (P.walOff + 96)) previous
      P.walBlock (P.walOff + 96) m := by
  obtain ⟨_, _, hhdrLen, _, _, _, hlive, hwalNe, _, _, _, _, hwalInb, hwalAl, _, _, _,
    hprevA, hprevB, _, _, hwalWr, hframeInb, hframeAl, hframeCells, hdataInb, hdataAl,
    hdataCells, _, _, _, _, _, _, _, _, _, _, _, _, _, hwf, hwd⟩ := h
  obtain ⟨walblk, hwalblk, hwalsize⟩ := wal_inBounds hwalInb
  obtain ⟨frblk, hfrblk, hfrsize⟩ := wal_inBounds hframeInb
  have hal96 : (P.walOff + 96) % 4 = 0 := walRollingAlign hwalAl
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, hframeAl, ?_, ?_, ?_, hal96,
    ?_, hwalWr, ?_⟩
  · rw [List.length_take, hhdrLen]
    decide
  · exact inBounds_of_le hfrblk
      (Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 24) P.frameOff) hfrsize)
  · intro j hj
    rw [getD_take_of_lt f.hdr 8 j hj]
    exact hframeCells j (Nat.lt_trans hj (by decide : 8 < 24))
  · exact walSeed_live hwalNe hal96 hprevA (by simpa using hprevB)
  · exact inBounds_of_le hwalblk
      (Nat.le_trans (Nat.add_le_add_left (by decide : 104 ≤ 144) P.walOff) hwalsize)
  · intro ho
    exact walFrame_outside_output hwf ho

/-- The decoder's second checksum call is admitted: the page against the
rolling pair, whose seed the first call left in place. -/
theorem walChecksumAdmitted_page (P : WalDecoderPointers) (order : ByteOrder)
    (previous : Checksum) (f : Frame) (m m₁ : Mem) (seed : Checksum)
    (h : WalDecoderAdmitted P order previous f m)
    (hsz : (decodeWalHeader f.wal).pageSize ≠ 0)
    (hmeta : OldMeta m m₁)
    (hload0 : m₁.load .u32 P.walBlock (P.walOff + 96) = .ok (.int (seed.a : Int)))
    (hload1 : m₁.load .u32 P.walBlock (P.walOff + 100) = .ok (.int (seed.b : Int)))
    (hframe : OutsideOutputFrame m m₁ P.walBlock (P.walOff + 96)) :
    WalChecksumAdmitted (order = .little) P.dataBlock P.dataOff
      (decodeWalHeader f.wal).pageSize f.page
      (.ptr P.walBlock (P.walOff + 96)) seed P.walBlock (P.walOff + 96) m₁ := by
  obtain ⟨_, _, _, hpageEq, hpageHelper, _, hlive, hwalNe, _, _, _, _, hwalInb, hwalAl,
    _, _, _, _, _, _, _, hwalWr, _, _, _, hdataInb, hdataAl, hdataCells, _, _, _,
    _, _, _, _, _, _, _, _, _, _, hwf, hwd⟩ := h
  obtain ⟨walblk, hwalblk, hwalsize⟩ := wal_inBounds hwalInb
  obtain ⟨datablk, hdatablk, hdatasize⟩ := wal_inBounds hdataInb
  have hpageLen : f.page.length = (decodeWalHeader f.wal).pageSize := by
    rcases hpageEq with heq | hzero
    · exact heq
    · exact absurd hzero hsz
  have hpos : 0 < f.page.length := by
    rw [hpageLen]; exact Nat.pos_of_ne_zero hsz
  have hhelper : HelperLength (decodeWalHeader f.wal).pageSize := by
    rcases hpageHelper with hzero | hh
    · exact absurd hzero hsz
    · exact hh
  obtain ⟨dblk, hdblk, hdsize, hdw⟩ :=
    hmeta.2 P.dataBlock datablk hdatablk (hlive P.dataBlock datablk hdatablk)
  obtain ⟨wblk, hwblk, hwsize, hww⟩ :=
    hmeta.2 P.walBlock walblk hwalblk (hlive P.walBlock walblk hwalblk)
  have hal96 : (P.walOff + 96) % 4 = 0 := walRollingAlign hwalAl
  have houtInb : m₁.inBounds P.walBlock (P.walOff + 96) 8 = true :=
    inBounds_of_le hwblk (by
      rw [hwsize]
      exact Nat.le_trans (Nat.add_le_add_left (by decide : 104 ≤ 144) P.walOff) hwalsize)
  have hwalCan : walblk.canWrite (P.walOff + 96) 8 = true := by
    simpa [Mem.writable, hwalblk] using hwalWr
  have houtWr : m₁.writable P.walBlock (P.walOff + 96) 8 = true :=
    writable_of_canWrite hwblk (by simpa [Alloc.canWrite, hww] using hwalCan)
  refine ⟨hhelper, hpageLen, hdataAl, ?_, ?_, ?_, hal96, houtInb, houtWr, ?_⟩
  · exact inBounds_of_le hdblk (by rw [hdsize, ← hpageLen]; exact hdatasize)
  · intro j hj
    rw [hframe P.dataBlock (P.dataOff + j)
      (walPage_cell_outside hwd hpos j (by rw [hpageLen]; exact hj))]
    exact hdataCells j (by rw [hpageLen]; exact hj)
  · exact walSeed_live hwalNe hal96 hload0 (by simpa using hload1)
  · intro ho
    simpa [← hpageLen] using walPage_outside_output hwd ho hpos

/-! ## The program of a run -/

/-- A step outcome keeps the program it started from. -/
def ProgOut (p : Program) : SOutcome → Prop
  | .step s' => s'.prog = p
  | .ret _ _ => True
  | .fault _ => True

theorem sResumeFun_progOut (env : Env) (m : Mem) (p : Program) (rt : STy) :
    ∀ k : SCont, ProgOut p (sResumeFun env m p rt k) := by
  intro k
  induction k with
  | stop => trivial
  | seq b k ih => rfl
  | loop c body k ih =>
      simp only [sResumeFun]
      split
      · rfl
      · exact ih
      · trivial
  | frame env' d rt' k ih => trivial

theorem sResumeRetFun_progOut (env : Env) (m : Mem) (p : Program) (rt : STy) :
    ∀ (k : SCont) (v : Val), ProgOut p (sResumeRetFun env m p rt k v) := by
  intro k
  induction k with
  | stop => intro v; trivial
  | seq b k ih => intro v; exact ih v
  | loop c body k ih => intro v; exact ih v
  | frame env' d rt' k ih =>
      cases d with
      | none => intro v; exact sResumeFun_progOut env' m p rt' k
      | some xt =>
          obtain ⟨x, t⟩ := xt
          intro v
          simp only [sResumeRetFun]
          split
          · exact sResumeFun_progOut (Env.update env' x _) m p rt' k
          · trivial

theorem SResume_progOut {env : Env} {m : Mem} {p : Program} {rt : STy}
    {k : SCont} {o : SOutcome} (h : SResume env m p rt k o) : ProgOut p o := by
  rw [SResume_iff_sResumeFun] at h
  rw [← h]
  exact sResumeFun_progOut env m p rt k

theorem SResumeRet_progOut {env : Env} {m : Mem} {p : Program} {rt : STy}
    {k : SCont} {v : Val} {o : SOutcome} (h : SResumeRet env m p rt k v o) :
    ProgOut p o := by
  rw [SResumeRet_iff_sResumeRetFun] at h
  rw [← h]
  exact sResumeRetFun_progOut env m p rt k v

theorem SStep_progOut {s : SState} {o : SOutcome} (h : SStep s o) :
    ProgOut s.prog o := by
  cases h with
  | skipStep hres => exact SResume_progOut hres
  | seqStep => rfl
  | declOk he hc hres => exact SResume_progOut hres
  | declFault he => trivial
  | declCastFault he hc => trivial
  | declCell ha hres => exact SResume_progOut hres
  | assignLocal he hc hres => exact SResume_progOut hres
  | assignLocalFault he => trivial
  | assignLocalCastFault he hc => trivial
  | assignHeap he hs hres => exact SResume_progOut hres
  | assignHeapEvalFault he => trivial
  | assignHeapStoreFault he hs => trivial
  | iteTrue hc => rfl
  | iteFalse hc => rfl
  | iteFault hc => trivial
  | loopEnter hres => exact SResume_progOut hres
  | retNone hrt hres => exact SResumeRet_progOut hres
  | retSome he hc hres => exact SResumeRet_progOut hres
  | retFault he => trivial
  | retCastFault he hc => trivial
  | call hfn hargs => rfl
  | callFault hfn hargs => trivial
  | callUnresolved hfn => trivial
  | externOk hsig hx hb hres => exact SResume_progOut hres
  | externCallFault hsig hx => trivial
  | externDestCastFault hsig hx hb => trivial
  | externUnresolved hsig => trivial

theorem SRunN_progOut {s : SState} {n : Nat} {o : SOutcome} (h : SRunN s n o) :
    ProgOut s.prog o := by
  induction h with
  | zero s0 => rfl
  | ret hstep => exact SStep_progOut hstep
  | fault hstep => exact SStep_progOut hstep
  | step hstep ht ih =>
      have hp := SStep_progOut hstep
      change _ = _ at hp
      exact hp ▸ ih

/-! ## A checksum call at the decoder's call site -/

/-- A return resumption's outcome value is the resumed value. -/
theorem SResumeRet_ret_value {env : Env} {m : Mem} {p : Program} {rt : STy}
    {k : SCont} {v : Val} {o : SOutcome} (h : SResumeRet env m p rt k v o)
    {v' : Val} {m' : Mem} (he : o = .ret v' m') : v' = v := by
  rw [SResumeRet_iff_sResumeRetFun] at h
  rw [he] at h
  revert h
  induction k with
  | stop =>
      intro h
      cases h
      rfl
  | seq b k ih => intro h; exact ih h
  | loop c body k ih => intro h; exact ih h
  | frame env' d rt' k ih =>
      cases d with
      | none =>
          intro h
          simp only [sResumeRetFun] at h
          exact absurd h (sResumeFun_not_ret env' m p rt' k)
      | some xt =>
          obtain ⟨x, t⟩ := xt
          intro h
          simp only [sResumeRetFun] at h
          split at h
          · exact absurd h (sResumeFun_not_ret (Env.update env' x _) m p rt' k)
          · cases h

/-- A continuation that returns to the function's end passes returns on to the
function's end. -/
theorem retPass_stop_of_resumeRet_stop {env : Env} {m : Mem} {p : Program}
    {rt : STy} {k : SCont} {v : Val}
    (h : SResumeRet env m p rt k v (.ret v m)) : RetPass k .stop := by
  induction k with
  | stop =>
      intro env' m' p' rt' v' o hstop
      cases hstop
      exact SResumeRet.stop v'
  | seq b k ih =>
      cases h with
      | seq h' =>
          intro env' m' p' rt' v' o hstop
          exact SResumeRet.seq (ih h' hstop)
  | loop c body k ih =>
      cases h with
      | loop h' =>
          intro env' m' p' rt' v' o hstop
          exact SResumeRet.loop (ih h' hstop)
  | frame env' d rt' k ih =>
      cases h with
      | frameNone hk => exact False.elim (SResume_not_ret hk)
      | frameSome hc hk => exact False.elim (SResume_not_ret hk)

/-- A void checksum call at the decoder call site: the body run up to its
value-less return, plugged into the caller's frame. -/
theorem walChecksum_call_run_retNone
    {m : Mem} {env : Env} {retTy : STy} {rest : SStmt} {K : SCont}
    {argsText : List SExpr} {vs : List Val}
    {env0 : Env} {mem0 : Mem} {rt0 : STy} {k0 : SCont} {n' : Nat}
    (hargs : Sealean.C.Source.evalArgs env m argsText
      (walChecksumEmittedFunc.params.map (·.2)) = .ok vs)
    (hrunSep : SRunN ⟨Sealean.C.Source.bindParams walChecksumEmittedFunc.params vs,
        m, walDecoderProg, walChecksumEmittedFunc.ret, walChecksumEmittedFunc.body,
        .stop⟩ n' (.step ⟨env0, mem0, walDecoderProg, rt0, .ret none, k0⟩))
    (hrt : rt0 = .void)
    (hres : SResumeRet env0 mem0 walDecoderProg rt0 k0 .undef (.ret .undef mem0)) :
    ∃ n, SRunN ⟨env, m, walDecoderProg, retTy,
        .call "walChecksumBytes" argsText none, .seq rest K⟩ n
      (.step ⟨env, mem0, walDecoderProg, retTy, rest, K⟩) := by
  let k : SCont := .frame env none retTy (.seq rest K)
  have hplug := SRunN_plug_step_retNone k n' _ _ hrunSep env0 mem0 walDecoderProg
    rt0 k0 rfl
  have hpass : RetPass (plugK k k0) k :=
    plugK_retpass k0 (retPass_stop_of_resumeRet_stop hres) k
  have htail : SStep ⟨env0, mem0, walDecoderProg, rt0, .ret none, plugK k k0⟩
      (.step ⟨env, mem0, walDecoderProg, retTy, rest, K⟩) :=
    SStep.retNone hrt (hpass (SResumeRet.frameNone SResume.seq))
  exact ⟨_, SRunN.step (SStep.call walChecksumDecoder_lookup hargs)
    (sRunN_append hplug (SRunN.step htail (SRunN.zero _)))⟩

/-- A value-returning checksum call at the decoder call site: the frame carries
no destination, so the value is discarded. -/
theorem walChecksum_call_run_retSome
    {m : Mem} {env : Env} {retTy : STy} {rest : SStmt} {K : SCont}
    {argsText : List SExpr} {vs : List Val}
    {env0 : Env} {mem0 : Mem} {rt0 : STy} {k0 : SCont} {n' : Nat}
    {e : SExpr} {v vRet : Val}
    (hargs : Sealean.C.Source.evalArgs env m argsText
      (walChecksumEmittedFunc.params.map (·.2)) = .ok vs)
    (hrunSep : SRunN ⟨Sealean.C.Source.bindParams walChecksumEmittedFunc.params vs,
        m, walDecoderProg, walChecksumEmittedFunc.ret, walChecksumEmittedFunc.body,
        .stop⟩ n' (.step ⟨env0, mem0, walDecoderProg, rt0, .ret (some e), k0⟩))
    (he : Sealean.C.Source.evalExpr env0 mem0 e = .ok v)
    (hc : castVal e.ty rt0 v = .ok vRet)
    (hres : SResumeRet env0 mem0 walDecoderProg rt0 k0 vRet (.ret vRet mem0)) :
    ∃ n, SRunN ⟨env, m, walDecoderProg, retTy,
        .call "walChecksumBytes" argsText none, .seq rest K⟩ n
      (.step ⟨env, mem0, walDecoderProg, retTy, rest, K⟩) := by
  let k : SCont := .frame env none retTy (.seq rest K)
  have hplug := SRunN_plug_step k n' _ _ hrunSep env0 mem0 walDecoderProg rt0
    e k0 rfl
  have hpass : RetPass (plugK k k0) k :=
    plugK_retpass k0 (retPass_stop_of_resumeRet_stop hres) k
  have htail : SStep ⟨env0, mem0, walDecoderProg, rt0, .ret (some e), plugK k k0⟩
      (.step ⟨env, mem0, walDecoderProg, retTy, rest, K⟩) :=
    SStep.retSome he hc (hpass (SResumeRet.frameNone SResume.seq))
  exact ⟨_, SRunN.step (SStep.call walChecksumDecoder_lookup hargs)
    (sRunN_append hplug (SRunN.step htail (SRunN.zero _)))⟩

/-! ## Allocation-free runs -/

/-- Two heaps agree on the next identity and on which blocks are live. -/
def HeapSame (m m' : Mem) : Prop :=
  m'.next = m.next ∧ (∀ b : Block, m'.blocks b = none ↔ m.blocks b = none)

theorem HeapSame.refl (m : Mem) : HeapSame m m :=
  ⟨rfl, fun _ => Iff.rfl⟩

theorem HeapSame.trans {m0 m1 m2 : Mem} (h1 : HeapSame m0 m1) (h2 : HeapSame m1 m2) :
    HeapSame m0 m2 :=
  ⟨h2.1.trans h1.1, fun b => (h2.2 b).trans (h1.2 b)⟩

/-- The memory after a step, for the properties that no allocation changes. -/
def HeapOutSame (m : Mem) : SOutcome → Prop
  | .step s' => HeapSame m s'.mem
  | .ret _ m' => HeapSame m m'
  | .fault _ => True

theorem HeapSame.heapOut {m0 m1 : Mem} (h : HeapSame m0 m1) {o : SOutcome}
    (ho : HeapOutSame m1 o) : HeapOutSame m0 o := by
  cases o with
  | step s' => exact h.trans ho
  | ret v m' => exact h.trans ho
  | fault f => exact trivial

/-- A successful store keeps the next identity and the live blocks. -/
theorem store_heapSame {m : Mem} {c : Chunk} {b : Block} {o : Offset} {v : Val}
    {m' : Mem} (h : m.store c b o v = .ok m') : HeapSame m m' := by
  unfold Mem.store at h
  split at h
  · cases h
  · rename_i blk hblk
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h
          refine ⟨rfl, ?_⟩
          intro x
          by_cases hx : x = b
          · subst hx
            simp [hblk]
          · simp [hx]

/-- A successful byte copy keeps the next identity and the live blocks. -/
theorem copyBytes_heapSame {m : Mem} {src dst : Block × Offset} {n : Nat}
    {m' : Mem} (h : copyBytes m src dst n = .ok m') : HeapSame m m' := by
  induction n generalizing m src dst with
  | zero =>
      unfold copyBytes at h
      cases h
      exact HeapSame.refl _
  | succ n ih =>
      unfold copyBytes at h
      split at h
      · cases h
      · rename_i v hv
        split at h
        · cases h
        · rename_i m1 hst
          exact (store_heapSame hst).trans (ih h)

/-- A successful library transition keeps the next identity and live blocks. -/
theorem externExec_heapSame {name : String} {m : Mem} {vs : List Val} {m' : Mem}
    {r : Val} (h : externExec name m vs = .ok (m', r)) : HeapSame m m' := by
  unfold externExec at h
  split at h
  · rename_i db doff sb soff n
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hcopy
        cases h
        exact copyBytes_heapSame hcopy
  · cases h

/-- A successful library call keeps the next identity and live blocks. -/
theorem externCallExec_heapSame {env : Env} {m : Mem} {name : String}
    {args : List SExpr} {m' : Mem} {r : Val}
    (h : externCallExec env m name args = .ok (m', r)) : HeapSame m m' := by
  unfold externCallExec at h
  split at h
  · cases h
  · rename_i ps ret hsig
    split at h
    · cases h
    · exact externExec_heapSame h

/-- A heap store through an lvalue keeps the next identity and live blocks. -/
theorem storeLValue_heapSame {env : Env} {m : Mem} {lv : SLValue} {src : STy}
    {v : Val} {m' : Mem}
    (h : Sealean.C.Source.storeLValue env m lv src v = .ok m') : HeapSame m m' := by
  unfold Sealean.C.Source.storeLValue at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i b o heval
      split at h
      · cases h
      · exact store_heapSame h

/-- A return resumption's continuing outcome keeps the heap it started from. -/
theorem sResumeRetFun_mem_step (env : Env) (m : Mem) (p : Program) (rt : STy) :
    ∀ (k : SCont) (v : Val) {s' : SState},
      sResumeRetFun env m p rt k v = .step s' → s'.mem = m := by
  intro k
  induction k with
  | stop =>
      intro v s' h
      cases h
  | seq b k ih =>
      intro v s' h
      exact ih v h
  | loop c body k ih =>
      intro v s' h
      exact ih v h
  | frame env' dest rt' k ih =>
      intro v s' h
      cases dest with
      | none =>
          simp only [sResumeRetFun] at h
          exact sResumeFun_mem env' m p rt' k h
      | some xt =>
          obtain ⟨x, t⟩ := xt
          simp only [sResumeRetFun] at h
          split at h
          · exact sResumeFun_mem (Env.update env' x _) m p rt' k h
          · cases h

/-- A resumption keeps the next identity and the live blocks. -/
theorem SResume_heapSame {env : Env} {m : Mem} {p : Program} {rt : STy}
    {k : SCont} {o : SOutcome} (h : SResume env m p rt k o) :
    HeapOutSame m o := by
  rw [SResume_iff_sResumeFun] at h
  cases o with
  | step s' =>
      change HeapSame m s'.mem
      rw [sResumeFun_mem env m p rt k h]
      exact HeapSame.refl m
  | ret v m' => exact False.elim (sResumeFun_not_ret env m p rt k h)
  | fault f => exact trivial

/-- A return resumption keeps the next identity and the live blocks. -/
theorem SResumeRet_heapSame {env : Env} {m : Mem} {p : Program} {rt : STy}
    {k : SCont} {v : Val} {o : SOutcome}
    (h : SResumeRet env m p rt k v o) : HeapOutSame m o := by
  rw [SResumeRet_iff_sResumeRetFun] at h
  cases o with
  | step s' =>
      change HeapSame m s'.mem
      rw [sResumeRetFun_mem_step env m p rt k v h]
      exact HeapSame.refl m
  | ret v' m' =>
      change HeapSame m m'
      rw [sResumeRetFun_mem_ret env m p rt k v h]
      exact HeapSame.refl m
  | fault f => exact trivial

/-- A step from a state that allocates no cell keeps the next identity and the
live blocks. -/
theorem SStep_heapSame {s : SState} {o : SOutcome}
    (hcell : SState.cellFree s = true) (h : SStep s o) :
    HeapOutSame s.mem o := by
  cases h with
  | skipStep hres => exact SResume_heapSame hres
  | seqStep => exact HeapSame.refl _
  | declOk he hc hres => exact SResume_heapSame hres
  | declFault he => exact trivial
  | declCastFault he hc => exact trivial
  | declCell ha hres =>
      exact False.elim (by
        simpa [SState.cellFree, SStmt.cellFree] using hcell)
  | assignLocal he hc hres => exact SResume_heapSame hres
  | assignLocalFault he => exact trivial
  | assignLocalCastFault he hc => exact trivial
  | assignHeap he hs hres =>
      exact (storeLValue_heapSame hs).heapOut (SResume_heapSame hres)
  | assignHeapEvalFault he => exact trivial
  | assignHeapStoreFault he hs => exact trivial
  | iteTrue hc => exact HeapSame.refl _
  | iteFalse hc => exact HeapSame.refl _
  | iteFault hc => exact trivial
  | loopEnter hres => exact SResume_heapSame hres
  | retNone hrt hres => exact SResumeRet_heapSame hres
  | retSome he hc hres => exact SResumeRet_heapSame hres
  | retFault he => exact trivial
  | retCastFault he hc => exact trivial
  | call hfn hargs => exact HeapSame.refl _
  | callFault hfn hargs => exact trivial
  | callUnresolved hfn => exact trivial
  | externOk hsig hx hb hres =>
      exact (externCallExec_heapSame hx).heapOut (SResume_heapSame hres)
  | externCallFault hsig hx => exact trivial
  | externDestCastFault hsig hx hb => exact trivial
  | externUnresolved hsig => exact trivial

/-- A resumption from a cell-free continuation reaches a cell-free state. -/
theorem SResume_cellFree_step {env : Env} {m : Mem} {p : Program} {rt : STy}
    {c : SCont} {o : SOutcome} (h : SResume env m p rt c o) :
    c.cellFree = true → ∀ {s' : SState}, o = .step s' → SState.cellFree s' = true := by
  rw [SResume_iff_sResumeFun] at h
  revert h
  induction c with
  | stop =>
      intro h _ s' hs
      rw [← h] at hs
      cases hs
  | seq b k ih =>
      intro h hcf s' hs
      rw [← h] at hs
      cases hs
      simpa [SState.cellFree, SCont.cellFree] using hcf
  | loop cond body k ih =>
      intro h hcf s' hs
      simp only [sResumeFun] at h
      split at h
      · rw [← h] at hs
        cases hs
        simp only [SCont.cellFree, Bool.and_eq_true] at hcf
        simp [SState.cellFree, SCont.cellFree, hcf.1, hcf.2]
      · have hcf' : k.cellFree = true := by
          have h := hcf
          simp only [SCont.cellFree, Bool.and_eq_true] at h
          exact h.2
        exact ih h hcf' hs
      · rw [← h] at hs
        cases hs
  | frame env' dest rt' k ih =>
      intro h _ s' hs
      rw [← h] at hs
      cases hs

/-- A return resumption from a cell-free continuation reaches a cell-free
state. -/
theorem SResumeRet_cellFree_step {env : Env} {m : Mem} {p : Program} {rt : STy}
    {c : SCont} {v : Val} {o : SOutcome} (h : SResumeRet env m p rt c v o) :
    c.cellFree = true → ∀ {s' : SState}, o = .step s' → SState.cellFree s' = true := by
  rw [SResumeRet_iff_sResumeRetFun] at h
  revert h
  induction c with
  | stop =>
      intro h _ s' hs
      rw [← h] at hs
      cases hs
  | seq b k ih =>
      intro h hcf s' hs
      have hcf' : k.cellFree = true := by
        have h := hcf
        simp only [SCont.cellFree, Bool.and_eq_true] at h
        exact h.2
      exact ih h hcf' hs
  | loop cond body k ih =>
      intro h hcf s' hs
      have hcf' : k.cellFree = true := by
        have h := hcf
        simp only [SCont.cellFree, Bool.and_eq_true] at h
        exact h.2
      exact ih h hcf' hs
  | frame env' dest rt' k ih =>
      cases dest with
      | none =>
          intro h hcf s' hs
          simp only [sResumeRetFun] at h
          exact SResume_cellFree_step
            ((Sealean.C.Source.SResume_iff_sResumeFun env' m p rt' k _).2 h) hcf hs
      | some xt =>
          obtain ⟨x, t⟩ := xt
          intro h hcf s' hs
          simp only [sResumeRetFun] at h
          split at h
          · exact SResume_cellFree_step
              ((Sealean.C.Source.SResume_iff_sResumeFun _ m p rt' k _).2 h) hcf hs
          · rw [← h] at hs
            cases hs

/-- A continuing step from a call-free and cell-free state reaches a cell-free
state. -/
theorem SStep_cellFree_step {s s' : SState}
    (hcall : SState.callFree s = true) (hcell : SState.cellFree s = true)
    (h : SStep s (.step s')) : SState.cellFree s' = true := by
  cases h with
  | skipStep hres =>
      exact SResume_cellFree_step hres
        (by simpa [SState.cellFree, SStmt.cellFree, Bool.and_eq_true] using hcell) rfl
  | seqStep =>
      simp only [SState.cellFree, SStmt.cellFree, SCont.cellFree,
        Bool.and_eq_true] at hcell ⊢
      simp_all
  | declOk he hc hres =>
      exact SResume_cellFree_step hres
        (by simpa [SState.cellFree, SStmt.cellFree, Bool.and_eq_true] using hcell) rfl
  | declCell ha hres =>
      exact False.elim (by simpa [SState.cellFree, SStmt.cellFree] using hcell)
  | assignLocal he hc hres =>
      exact SResume_cellFree_step hres
        (by simpa [SState.cellFree, SStmt.cellFree, Bool.and_eq_true] using hcell) rfl
  | assignHeap he hs hres =>
      exact SResume_cellFree_step hres
        (by simpa [SState.cellFree, SStmt.cellFree, Bool.and_eq_true] using hcell) rfl
  | iteTrue hc =>
      simp only [SState.cellFree, SStmt.cellFree, SCont.cellFree,
        Bool.and_eq_true] at hcell ⊢
      simp_all
  | iteFalse hc =>
      simp only [SState.cellFree, SStmt.cellFree, SCont.cellFree,
        Bool.and_eq_true] at hcell ⊢
      simp_all
  | loopEnter hres =>
      exact SResume_cellFree_step hres hcell rfl
  | call hfn hargs =>
      exact False.elim (by simpa [SState.callFree, SStmt.callFree] using hcall)
  | retNone hrt hres =>
      exact SResumeRet_cellFree_step hres
        (by simpa [SState.cellFree, SStmt.cellFree, Bool.and_eq_true] using hcell) rfl
  | retSome he hc hres =>
      exact SResumeRet_cellFree_step hres
        (by simpa [SState.cellFree, SStmt.cellFree, Bool.and_eq_true] using hcell) rfl
  | externOk hsig hx hb hres =>
      exact SResume_cellFree_step hres
        (by simpa [SState.cellFree, SStmt.cellFree, Bool.and_eq_true] using hcell) rfl

/-- A finite run from a call-free and cell-free state keeps the next identity
and the live blocks. -/
theorem SRunN_heapSame {s : SState} {n : Nat} {o : SOutcome}
    (h : SRunN s n o) (hcall : SState.callFree s = true)
    (hcell : SState.cellFree s = true) : HeapOutSame s.mem o := by
  revert hcall hcell
  induction h with
  | zero s0 => intro _ _; exact HeapSame.refl _
  | ret hstep =>
      intro hcall hcell
      exact SStep_heapSame hcell hstep
  | fault hstep =>
      intro hcall hcell
      exact trivial
  | step hstep _ ih =>
      intro hcall hcell
      have hs := SStep_heapSame hcell hstep
      have hcall' := SStep_callFree_step hcall hstep
      have hcell' := SStep_cellFree_step hcall hcell hstep
      exact hs.heapOut (ih hcall' hcell')


/-- One decoder checksum call: the emitted void body runs at the caller's
frame, and the rolling pair is the extended seed. -/
theorem walChecksumDecoder_call
    (aBlock : Block) (aOff : Nat) (nByte : Nat) (bytes : Bytes)
    (aIn : Val) (seed : Checksum) (aOutBlock : Block) (aOutOff : Nat)
    (native : Bool) (order : ByteOrder)
    (m : Mem) (env : Env) (retTy : STy) (rest : SStmt) (K : SCont)
    (argsText : List SExpr)
    (hW : WalChecksumAdmitted native aBlock aOff nByte bytes aIn seed
      aOutBlock aOutOff m)
    (hord : orderOfSelector native = order)
    (hargs : Sealean.C.Source.evalArgs env m argsText
        (walChecksumEmittedFunc.params.map (·.2)) =
      .ok [.int (if native then 1 else 0), .ptr aBlock aOff, .int (nByte : Int),
        aIn, .ptr aOutBlock aOutOff]) :
    ∃ (m' : Mem) (n : Nat),
      SRunN ⟨env, m, walDecoderProg, retTy,
          .call "walChecksumBytes" argsText none, .seq rest K⟩ n
        (.step ⟨env, m', walDecoderProg, retTy, rest, K⟩) ∧
      m'.load .u32 aOutBlock aOutOff = .ok (.int ((extend order seed bytes).a : Int)) ∧
      m'.load .u32 aOutBlock (aOutOff + 4) =
        .ok (.int ((extend order seed bytes).b : Int)) ∧
      OutsideOutputFrame m m' aOutBlock aOutOff ∧
      m'.next = m.next ∧
      (∀ b : Block, m'.blocks b = none ↔ m.blocks b = none) := by
  let args : List Val :=
    [.int (if native then 1 else 0), .ptr aBlock aOff, .int (nByte : Int),
      aIn, .ptr aOutBlock aOutOff]
  let body : SFunc := { walChecksumEmittedFunc with body := walCanonPrefix walBodyTail }
  obtain ⟨m', hall, h1, h2, h3⟩ :=
    walChecksum_correct_of_tail walBodyTail
      (by rw [walBodyTail_eq]; exact retTail_retNone)
      native aBlock aOff nByte bytes aIn seed aOutBlock aOutOff m hW
  obtain ⟨f, hfn, hhalts, -, -, -⟩ := hall
  have hf : f = body := by
    rw [walChecksumProgWithTail_lookup walBodyTail] at hfn
    exact (Option.some.inj hfn).symm
  have hrunE : ∃ nRun, SRunN (Sealean.C.Source.initState f
      (walChecksumProgWithTail walBodyTail) args m) nRun (.ret .undef m') := by
    cases hhalts with
    | ret h => exact ⟨_, h⟩
  obtain ⟨nRun, hrun⟩ := hrunE
  rw [hf] at hrun
  have hcf : SState.callFree (Sealean.C.Source.initState body
      (walChecksumProgWithTail walBodyTail) args m) = true := rfl
  have hcell : SState.cellFree (Sealean.C.Source.initState body
      (walChecksumProgWithTail walBodyTail) args m) = true := rfl
  have hheap : HeapSame m m' := SRunN_heapSame hrun hcf hcell
  have hrun' := SRunN_prog_irrel hcf hrun walDecoderProg
  obtain ⟨n', s', hrunSep, hlast, hn⟩ := SRunN_split_last hrun' rfl
  cases hlast with
  | skipStep hres => exact False.elim (SResume_not_ret hres)
  | declOk he hc hres => exact False.elim (SResume_not_ret hres)
  | declCell ha hres => exact False.elim (SResume_not_ret hres)
  | assignLocal he hc hres => exact False.elim (SResume_not_ret hres)
  | assignHeap he hs hres => exact False.elim (SResume_not_ret hres)
  | loopEnter hres => exact False.elim (SResume_not_ret hres)
  | externOk hsig hx hb hres => exact False.elim (SResume_not_ret hres)
  | retNone hrt hres =>
      have hm' := SResumeRet_mem_ret hres rfl
      rw [hm'] at hres h1 h2 h3 hheap
      simp only [Sealean.C.Source.initState, body] at hrunSep
      rw [← walChecksumEmittedFunc_shape.1] at hrunSep
      have hprog := SRunN_progOut hrunSep
      simp only [ProgOut, Sealean.C.Source.initState] at hprog
      rw [hprog] at hres hrunSep
      obtain ⟨n, hnrun⟩ := walChecksum_call_run_retNone
        (vs := args) hargs hrunSep hrt hres
      refine ⟨_, n, hnrun, ?_, ?_, ?_, hheap.1, hheap.2⟩
      · exact (by simpa [hord] using h1)
      · exact (by simpa [hord] using h2)
      · exact h3
  | retSome he hc hres =>
      have hm' := SResumeRet_mem_ret hres rfl
      have hv : (Val.undef : Val) = _ := SResumeRet_ret_value hres rfl
      rw [hm'] at hres h1 h2 h3 hheap
      rw [← hv] at hc hres
      simp only [Sealean.C.Source.initState, body] at hrunSep
      rw [← walChecksumEmittedFunc_shape.1] at hrunSep
      have hprog := SRunN_progOut hrunSep
      simp only [ProgOut, Sealean.C.Source.initState] at hprog
      rw [hprog] at hres hrunSep
      obtain ⟨n, hnrun⟩ := walChecksum_call_run_retSome
        (vs := args) hargs hrunSep he hc hres
      refine ⟨_, n, hnrun, ?_, ?_, ?_, hheap.1, hheap.2⟩
      · exact (by simpa [hord] using h1)
      · exact (by simpa [hord] using h2)
      · exact h3


/-! ## The decoder's stage boundaries -/

/-- The salt guard's condition: the WAL header's eight salt bytes and the frame
header's eight salt bytes differ. -/
def walDecSaltCond : SExpr :=
  .cmp .ne (.memcmp walSaltAddr (walFrameByte 8) 8) (.num 0 .int)

/-- The page-number guard's condition: `pgno == 0`. -/
def walDecPgnoCond : SExpr := .cmp .eq (.var "pgno" .u32) (.num 0 .int)

/-- The page-size guard's condition: `!pWal->szPage`. -/
def walDecPageSizeCond : SExpr := .un .not walSzPage .int

/-- The body after the page-number store. -/
def walDecBodyPostPiStore : SStmt := .seq walDecTruncCall walDecReturn1

/-- The body after the stored-pair comparison. -/
def walDecBodyPostMismatch : SStmt := .seq walDecPiPageStore walDecBodyPostPiStore

/-- The body after the second checksum call. -/
def walDecBodyPostCksum2 : SStmt := .seq walDecMismatchRest walDecBodyPostMismatch

/-- The body after the first checksum call. -/
def walDecBodyPostCksum1 : SStmt := .seq walDecCksumCall2 walDecBodyPostCksum2

/-- The body after the selector assignment. -/
def walDecBodyPostSelector : SStmt := .seq walDecCksumCall1 walDecBodyPostCksum1

/-- The body after the page-size guard. -/
def walDecBodyPostPageSize : SStmt := .seq walDecNativeAssign walDecBodyPostSelector

/-- The body after the page-number guard. -/
def walDecBodyPostPgnoGuard : SStmt := .seq walDecPageSizeIf walDecBodyPostPageSize

/-- The body after the page-number call. -/
def walDecBodyPostPgnoCall : SStmt := .seq walDecPgnoIf walDecBodyPostPgnoGuard

/-- The body after the salt guard: the page-number call and everything after it. -/
def walDecBodyPostSalt : SStmt := .seq walDecPgnoCall walDecBodyPostPgnoCall

/-- The body after the six declarations: the salt guard first. -/
def walDecBodyPostDecl : SStmt := .seq walDecSaltIf walDecBodyPostSalt

/-- The canonical body written as the six-declaration chain. -/
def walDecDeclChain : SStmt :=
  .seq (.decl "tmp" .u32 (.undef .u32))
    (.seq (.decl "tmp2" .u32 (.undef .u32))
      (.seq (.decl "tmp3" .u32 (.undef .u32))
        (.seq walDecNativeDecl
          (.seq walDecCksumDecl
            (.seq walDecPgnoDecl walDecBodyPostDecl)))))

/-- The canonical body is the declaration chain. -/
theorem walDecodeCanonBody_eq_chain : walDecodeCanonBody = walDecDeclChain := rfl

/-- The environment after the six declarations. -/
def walDecEnv (env : Env) (P : WalDecoderPointers) : Env :=
  Env.update
    (Env.update
      (Env.update
        (Env.update
          (Env.update
            (Env.update env "tmp" .undef) "tmp2" .undef)
            "tmp3" .undef)
          "nativeCksum" .undef)
        "aCksum" (.ptr P.walBlock (P.walOff + 96)))
      "pgno" .undef

theorem walDecEnv_tmp (env : Env) (P : WalDecoderPointers) :
    (walDecEnv env P) "tmp" = some .undef := by
  simp [walDecEnv, Env.update]

theorem walDecEnv_tmp2 (env : Env) (P : WalDecoderPointers) :
    (walDecEnv env P) "tmp2" = some .undef := by
  simp [walDecEnv, Env.update]

theorem walDecEnv_tmp3 (env : Env) (P : WalDecoderPointers) :
    (walDecEnv env P) "tmp3" = some .undef := by
  simp [walDecEnv, Env.update]

theorem walDecEnv_native (env : Env) (P : WalDecoderPointers) :
    (walDecEnv env P) "nativeCksum" = some .undef := by
  simp [walDecEnv, Env.update]

/-- The `aCksum` local is the address of the rolling pair. -/
theorem walDecEnv_aCksum (env : Env) (P : WalDecoderPointers) :
    (walDecEnv env P) "aCksum" = some (.ptr P.walBlock (P.walOff + 96)) := by
  simp [walDecEnv, Env.update]

theorem walDecEnv_pgno (env : Env) (P : WalDecoderPointers) :
    (walDecEnv env P) "pgno" = some .undef := by
  simp [walDecEnv, Env.update]

/-- The declarations leave a parameter binding unchanged. -/
theorem walDecEnv_other {env : Env} {P : WalDecoderPointers} {y : VarName}
    (h1 : y ≠ "tmp") (h2 : y ≠ "tmp2") (h3 : y ≠ "tmp3")
    (h4 : y ≠ "nativeCksum") (h5 : y ≠ "aCksum") (h6 : y ≠ "pgno") :
    (walDecEnv env P) y = env y := by
  simp [walDecEnv, Env.update, h1, h2, h3, h4, h5, h6]

theorem walDecEnv_pWal {env : Env} {P : WalDecoderPointers} {v : Val}
    (h : env "pWal" = some v) : (walDecEnv env P) "pWal" = some v := by
  rw [walDecEnv_other (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)]
  exact h

theorem walDecEnv_aFrame {env : Env} {P : WalDecoderPointers} {v : Val}
    (h : env "aFrame" = some v) : (walDecEnv env P) "aFrame" = some v := by
  rw [walDecEnv_other (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)]
  exact h

theorem walDecEnv_aData {env : Env} {P : WalDecoderPointers} {v : Val}
    (h : env "aData" = some v) : (walDecEnv env P) "aData" = some v := by
  rw [walDecEnv_other (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)]
  exact h

/-! ## Expression and byte-list helpers -/

/-- `&base->f` adds the field offset to the base pointer. -/
theorem evalExpr_addrOfField_of {env : Env} {m : Mem} {base : SExpr}
    {b : Block} {o off : Nat} {fname : String} {t' : STy}
    (h : Sealean.C.Source.evalExpr env m base = .ok (.ptr b o)) :
    Sealean.C.Source.evalExpr env m (.addrOfField base fname off t') =
      .ok (.ptr b (o + off)) := by
  show (match Sealean.C.Source.evalExpr env m base with
    | Except.error f => Except.error f
    | Except.ok v => match v with
        | Val.ptr b' o' => Except.ok (Val.ptr b' (o' + off))
        | _ => Except.error Fault.undefinedValue) = .ok (.ptr b (o + off))
  rw [h]

/-- `base->f` used as an array decays to the field's address. -/
theorem evalExpr_decay_of {env : Env} {m : Mem} {base : SExpr}
    {b : Block} {o off : Nat} {fname : String} {t' : STy}
    (h : Sealean.C.Source.evalExpr env m base = .ok (.ptr b o)) :
    Sealean.C.Source.evalExpr env m (.decay base fname off t') =
      .ok (.ptr b (o + off)) := by
  show (match Sealean.C.Source.evalExpr env m base with
    | Except.error f => Except.error f
    | Except.ok v => match v with
        | Val.ptr b' o' => Except.ok (Val.ptr b' (o' + off))
        | _ => Except.error Fault.undefinedValue) = .ok (.ptr b (o + off))
  rw [h]

/-- `&pWal->hdr` is `pWal + 72`. -/
theorem walEval_hdrPtr {env : Env} {m : Mem} {P : WalDecoderPointers}
    (h : env "pWal" = some (.ptr P.walBlock P.walOff)) :
    Sealean.C.Source.evalExpr env m walHdrPtr =
      .ok (.ptr P.walBlock (P.walOff + 72)) :=
  walEval_addrOfField env m P.walBlock P.walOff 72 "pWal" walPWalTy "hdr"
    (.ptr (.struct "WalIndexHdr" 48 4)) h

/-- `&pWal->hdr.aSalt` is `pWal + 104`. -/
theorem walEval_saltAddr {env : Env} {m : Mem} {P : WalDecoderPointers}
    (h : env "pWal" = some (.ptr P.walBlock P.walOff)) :
    Sealean.C.Source.evalExpr env m walSaltAddr =
      .ok (.ptr P.walBlock (P.walOff + 104)) := by
  have h1 : Sealean.C.Source.evalExpr env m walHdrPtr =
      .ok (.ptr P.walBlock (P.walOff + 72)) := walEval_hdrPtr h
  have h2 : Sealean.C.Source.evalExpr env m
      (.addrOfField walHdrPtr "aSalt" 32 (.ptr (.array .u32 2))) =
      .ok (.ptr P.walBlock ((P.walOff + 72) + 32)) :=
    evalExpr_addrOfField_of (b := P.walBlock) (o := P.walOff + 72) h1
  simpa [walSaltAddr, Nat.add_assoc] using h2

/-- The `aCksum` initializer is the rolling pair's address. -/
theorem walEval_cksumPtr {env : Env} {m : Mem} {P : WalDecoderPointers}
    (h : env "pWal" = some (.ptr P.walBlock P.walOff)) :
    Sealean.C.Source.evalExpr env m walCksumPtr =
      .ok (.ptr P.walBlock (P.walOff + 96)) := by
  have h1 : Sealean.C.Source.evalExpr env m walHdrPtr =
      .ok (.ptr P.walBlock (P.walOff + 72)) := walEval_hdrPtr h
  have h2 : Sealean.C.Source.evalExpr env m
      (.decay walHdrPtr "aFrameCksum" 24 (.ptr .u32)) =
      .ok (.ptr P.walBlock ((P.walOff + 72) + 24)) :=
    evalExpr_decay_of (b := P.walBlock) (o := P.walOff + 72) h1
  simpa [walCksumPtr, Nat.add_assoc] using h2

/-- The `getD` of a `drop` is the original list's later byte. -/
theorem getD_drop {α : Type} (d : α) :
    ∀ (xs : List α) (n j : Nat), (xs.drop n).getD j d = xs.getD (n + j) d
  | [], _, _ => by simp
  | _ :: _, 0, _ => by simp
  | _ :: rest, n + 1, j => by
      rw [List.drop_succ_cons, getD_drop d rest n j]
      rw [show n + 1 + j = (n + j) + 1 by omega, List.getD_cons_succ]

/-- The WAL header's eight salt bytes are eight bytes. -/
theorem walSaltBytes_length {f : Frame} (h : 24 ≤ f.wal.length) :
    (walSaltBytes f).length = 8 := by
  rw [walSaltBytes, List.length_take, List.length_drop]
  exact Nat.min_eq_left (by omega)

/-- The frame header's eight salt bytes are eight bytes. -/
theorem frameSaltBytes_length {f : Frame} (h : f.hdr.length = 24) :
    (frameSaltBytes f).length = 8 := by
  rw [frameSaltBytes, List.length_take, List.length_drop, h]
  exact Nat.min_eq_left (by decide)

/-- A frame-salt byte is the frame header's byte eight positions later. -/
theorem frameSaltBytes_getD {f : Frame} {i : Nat} (hi : i < 8) :
    (frameSaltBytes f).getD i 0 = f.hdr.getD (8 + i) 0 := by
  rw [frameSaltBytes, getD_take_of_lt _ 8 i hi, getD_drop 0]

/-- A nonnegative `int` below `2^31` is its own signed 32-bit value. -/
theorem signedValue_small {a : Int} (h0 : 0 ≤ a) (h1 : a < 2 ^ 31) :
    Val.signedValue 32 a = a := by
  unfold Val.signedValue Val.normalize
  rw [Int.emod_eq_of_lt h0 (by omega)]
  rw [if_pos h1]

/-- The identity `int`-to-`int` conversion of zero. -/
theorem castVal_int_zero : castVal .int .int (.int 0) = .ok (.int 0) :=
  castVal_int_self (signedValue_small (by decide) (by decide)) (by decide) (by decide)

/-- The identity `int`-to-`int` conversion of one. -/
theorem castVal_int_one : castVal .int .int (.int 1) = .ok (.int 1) :=
  castVal_int_self (signedValue_small (by decide) (by decide)) (by decide) (by decide)

/-- The identity `int`-to-`int` conversion of eight. -/
theorem castVal_int_eight : castVal .int .int (.int 8) = .ok (.int 8) :=
  castVal_int_self (signedValue_small (by decide) (by decide)) (by decide) (by decide)

/-- The conversion of the literal zero to the unsigned comparison type. -/
theorem castVal_int_u32_zero : castVal .int .u32 (.int 0) = .ok (.int 0) := by
  simp [castVal, Val.cast, STy.target, Ty.isInteger, Ty.isPointer, Ty.isSigned,
    Ty.interpret, Val.signedValue, Val.normalize, Ty.bitWidth]

/-- The `u32`-to-`int` conversion is the identity on an in-range word. -/
theorem castVal_u32_int_self {a : Int} (h0 : 0 ≤ a) (h1 : a < 2 ^ 32) :
    castVal .u32 .int (.int a) = .ok (.int a) := by
  have h : Val.normalize 32 (Val.normalize 32 a) = a := by
    simp only [Val.normalize]
    rw [Int.emod_eq_of_lt h0 h1, Int.emod_eq_of_lt h0 h1]
  show Except.ok (Val.int (Val.normalize 32 (Val.normalize 32 a))) = Except.ok (Val.int a)
  rw [h]

/-- The C selector `(bigEndCksum == 0)` selects the WAL magic's order. -/
theorem orderOfSelector_eq_self (order : ByteOrder) :
    orderOfSelector (order = .little) = order := by
  cases order <;> rfl

/-- Two heaps with the same block at a block have the same cells there. -/
theorem wal_cell_blocks_eq {m m' : Mem} {b : Block} {j : Offset}
    (h : m'.blocks b = m.blocks b) : m'.cell? b j = m.cell? b j := by
  unfold Mem.cell?
  rw [h]

/-- Two heaps with the same block at a block have the same loads there. -/
theorem wal_load_blocks_eq {m m' : Mem} {c : Chunk} {b : Block} {o : Offset}
    (h : m'.blocks b = m.blocks b) : m'.load c b o = m.load c b o := by
  unfold Mem.load
  rw [h]

/-- A `u32` load depends only on the block's extent and the four bytes read. -/
theorem load_u32_congr {m m' : Mem} {b : Block} {o : Offset} {blk blk' : Alloc}
    (hb : m.blocks b = some blk) (hb' : m'.blocks b = some blk')
    (hsize : blk'.size = blk.size)
    (hdata : ∀ i, i < 4 → blk'.data (o + i) = blk.data (o + i)) :
    m'.load .u32 b o = m.load .u32 b o := by
  have hcells : (List.range Chunk.u32.size).map (fun i => blk'.data (o + i)) =
      (List.range Chunk.u32.size).map (fun i => blk.data (o + i)) := by
    apply List.map_congr_left
    intro i hi
    exact hdata i (by have := List.mem_range.mp hi; rw [Chunk.size_u32] at this; exact this)
  unfold Mem.load
  rw [hb, hb']
  dsimp only
  rw [hsize, hcells]

/-- The page-size word is unchanged by a checksum call that only writes the
rolling pair. -/
theorem walLoad_szPage_of_frame {P : WalDecoderPointers} {m m₁ : Mem}
    (hmeta : OldMeta m m₁)
    (hlive : ∀ (b : Block) (blk : Alloc), m.blocks b = some blk → b < m.next)
    (hframe : OutsideOutputFrame m m₁ P.walBlock (P.walOff + 96))
    (hwalInb : m.inBounds P.walBlock P.walOff 144 = true) :
    m₁.load .u32 P.walBlock (P.walOff + 56) =
      m.load .u32 P.walBlock (P.walOff + 56) := by
  obtain ⟨walblk, hwalblk, hwalsize⟩ := wal_inBounds hwalInb
  obtain ⟨wblk, hwblk, hwsize, -⟩ :=
    hmeta.2 P.walBlock walblk hwalblk (hlive P.walBlock walblk hwalblk)
  refine load_u32_congr hwalblk hwblk hwsize ?_
  intro i hi
  have h96 : 56 + i < 96 := by
    have h1 : 56 + i < 56 + 4 := Nat.add_lt_add_left hi 56
    exact Nat.lt_of_lt_of_le h1 (by decide)
  have h144 : 56 + i < 144 := by
    have h1 : 56 + i < 56 + 4 := Nat.add_lt_add_left hi 56
    exact Nat.lt_of_lt_of_le h1 (by decide)
  have hoff : P.walOff + 56 + i < P.walOff + 96 := by
    have h1 : P.walOff + (56 + i) < P.walOff + 96 :=
      Nat.add_lt_add_left h96 P.walOff
    simpa [Nat.add_assoc] using h1
  have hcell := hframe P.walBlock (P.walOff + 56 + i) (Or.inr (Or.inl hoff))
  have hb1 : P.walOff + 56 + i < walblk.size := by
    have h1 : P.walOff + (56 + i) < P.walOff + 144 :=
      Nat.add_lt_add_left h144 P.walOff
    exact Nat.lt_of_lt_of_le (by simpa [Nat.add_assoc] using h1) hwalsize
  have hb2 : P.walOff + 56 + i < wblk.size := by
    rw [hwsize]
    exact hb1
  have h1 : some (wblk.data (P.walOff + 56 + i)) =
      some (walblk.data (P.walOff + 56 + i)) := by
    simpa [Mem.cell?, hwblk, hwalblk, if_pos hb1, if_pos hb2] using hcell
  exact Option.some.inj h1

/-- The frame relation composes. -/
theorem OutsideOutputFrame.trans {m0 m1 m2 : Mem} {b : Block} {o : Offset}
    (h1 : OutsideOutputFrame m0 m1 b o) (h2 : OutsideOutputFrame m1 m2 b o) :
    OutsideOutputFrame m0 m2 b o := by
  intro b' j hc
  rw [h2 b' j hc, h1 b' j hc]


/-- The salt guard's condition is false when the two salt byte lists agree. -/
theorem walEval_saltCond_false {P : WalDecoderPointers} {order : ByteOrder}
    {previous : Checksum} {f : Frame} {m : Mem} {env : Env}
    (h : WalDecoderAdmitted P order previous f m)
    (hpWal : env "pWal" = some (.ptr P.walBlock P.walOff))
    (haFrame : env "aFrame" = some (.ptr P.frameBlock P.frameOff))
    (hsalt : walSaltBytes f = frameSaltBytes f) :
    Sealean.C.Source.evalCond env m walDecSaltCond = .ok false := by
  obtain ⟨hwalLen, hmagic, hhdrLen, hpageEq, hpageHelper, hfresh, hlive, hwalNe, hpiNe, hpnNe, hdataNe, hframeNe, hwalInb, hwalAl, hszLoad, hbigEnd, hsaltCells, hprevA, hprevB, hprevAlt, hprevBlt, hwalWr, hframeInb, hframeAl, hframeCells, hdataInb, hdataAl, hdataCells, hpiInb, hpiWr, hpiAl, hpnInb, hpnWr, hpnAl, hdisjPiPn, hdisjPiWal, hdisjPnWal, hdisjPiFrame, hdisjPnFrame, hdisjPiData, hdisjPnData, hdisjWalFrame, hdisjWalData⟩ := h
  obtain ⟨frblk, hfrblk, hfrsize⟩ := wal_inBounds hframeInb
  have ha : Sealean.C.Source.evalExpr env m walSaltAddr =
      .ok (.ptr P.walBlock (P.walOff + 104)) := walEval_saltAddr hpWal
  have hb : Sealean.C.Source.evalExpr env m (walFrameByte 8) =
      .ok (.ptr P.frameBlock (P.frameOff + 8)) := by
    unfold walFrameByte
    exact walEval_addrOfIndex env m frblk P.frameBlock P.frameOff 8 "aFrame" (.ptr .u8)
      haFrame hfrblk
      (Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 24) P.frameOff) hfrsize)
      (by decide)
  have hbeq0 := walBytesEqual_of_cells (n := 8) (xs := walSaltBytes f)
    (ys := frameSaltBytes f) (walSaltBytes_length hwalLen)
    (frameSaltBytes_length hhdrLen) hsaltCells
    (fun i hi => by
      have h8i : 8 + i < 24 := by
        have h1 : 8 + i < 8 + 8 := Nat.add_lt_add_left hi 8
        exact Nat.lt_of_lt_of_le h1 (by decide)
      have hcell := hframeCells (8 + i) h8i
      rw [← Nat.add_assoc] at hcell
      rw [frameSaltBytes_getD hi]
      exact hcell)
  have hbeq : bytesEqual m (P.walBlock, P.walOff + 104)
      (P.frameBlock, P.frameOff + 8) 8 = .ok true := by
    simpa [hsalt] using hbeq0
  simp [walDecSaltCond, Sealean.C.Source.evalCond, Sealean.C.Source.evalExpr, ha, hb,
    hbeq, castVal_int_zero, castVal_int_one, Val.compare, Val.truthy, cmpOpToVal,
    SExpr.ty, STy.usualConversion, STy.usualArith, STy.promote, STy.rank,
    STy.isIntegral, STy.isSigned, STy.isPointer]

/-- The salt guard's condition is true when the salt byte lists differ. -/
theorem walEval_saltCond_true {P : WalDecoderPointers} {order : ByteOrder}
    {previous : Checksum} {f : Frame} {m : Mem} {env : Env}
    (h : WalDecoderAdmitted P order previous f m)
    (hpWal : env "pWal" = some (.ptr P.walBlock P.walOff))
    (haFrame : env "aFrame" = some (.ptr P.frameBlock P.frameOff))
    (hne : walSaltBytes f ≠ frameSaltBytes f) :
    Sealean.C.Source.evalCond env m walDecSaltCond = .ok true := by
  obtain ⟨hwalLen, hmagic, hhdrLen, hpageEq, hpageHelper, hfresh, hlive, hwalNe, hpiNe, hpnNe, hdataNe, hframeNe, hwalInb, hwalAl, hszLoad, hbigEnd, hsaltCells, hprevA, hprevB, hprevAlt, hprevBlt, hwalWr, hframeInb, hframeAl, hframeCells, hdataInb, hdataAl, hdataCells, hpiInb, hpiWr, hpiAl, hpnInb, hpnWr, hpnAl, hdisjPiPn, hdisjPiWal, hdisjPnWal, hdisjPiFrame, hdisjPnFrame, hdisjPiData, hdisjPnData, hdisjWalFrame, hdisjWalData⟩ := h
  obtain ⟨frblk, hfrblk, hfrsize⟩ := wal_inBounds hframeInb
  have ha : Sealean.C.Source.evalExpr env m walSaltAddr =
      .ok (.ptr P.walBlock (P.walOff + 104)) := walEval_saltAddr hpWal
  have hb : Sealean.C.Source.evalExpr env m (walFrameByte 8) =
      .ok (.ptr P.frameBlock (P.frameOff + 8)) := by
    unfold walFrameByte
    exact walEval_addrOfIndex env m frblk P.frameBlock P.frameOff 8 "aFrame" (.ptr .u8)
      haFrame hfrblk
      (Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 24) P.frameOff) hfrsize)
      (by decide)
  have hbeq := walBytesEqual_eq_false_of_ne (n := 8) (xs := walSaltBytes f)
    (ys := frameSaltBytes f) (walSaltBytes_length hwalLen)
    (frameSaltBytes_length hhdrLen) hsaltCells
    (fun i hi => by
      have h8i : 8 + i < 24 := by
        have h1 : 8 + i < 8 + 8 := Nat.add_lt_add_left hi 8
        exact Nat.lt_of_lt_of_le h1 (by decide)
      have hcell := hframeCells (8 + i) h8i
      rw [← Nat.add_assoc] at hcell
      rw [frameSaltBytes_getD hi]
      exact hcell) hne
  simp [walDecSaltCond, Sealean.C.Source.evalCond, Sealean.C.Source.evalExpr, ha, hb,
    hbeq, castVal_int_zero, castVal_int_one, Val.compare, Val.truthy, cmpOpToVal,
    SExpr.ty, STy.usualConversion, STy.usualArith, STy.promote, STy.rank,
    STy.isIntegral, STy.isSigned, STy.isPointer]

/-- The page-number guard's condition at a bound page number. -/
theorem evalCond_pgno {env : Env} {m : Mem} {v : Int}
    (hu : env "pgno" = some (.int v)) (hv0 : 0 ≤ v) (hv1 : v < 2 ^ 32) :
    Sealean.C.Source.evalCond env m walDecPgnoCond = .ok (decide (v = 0)) := by
  have hcast : castVal .u32 .u32 (.int v) = .ok (.int v) :=
    castVal_u32_self hv0 hv1
  by_cases h : v = 0
  · subst h
    simp [walDecPgnoCond, Sealean.C.Source.evalCond, Sealean.C.Source.evalExpr, hu,
      hcast, castVal_int_u32_zero, Val.compare, Val.truthy, cmpOpToVal,
      SExpr.ty, STy.usualConversion, STy.usualArith, STy.promote, STy.rank,
      STy.isIntegral, STy.isSigned, STy.isPointer]
  · simp [walDecPgnoCond, Sealean.C.Source.evalCond, Sealean.C.Source.evalExpr, hu,
      hcast, castVal_int_u32_zero, Val.compare, Val.truthy, cmpOpToVal,
      SExpr.ty, STy.usualConversion, STy.usualArith, STy.promote, STy.rank,
      STy.isIntegral, STy.isSigned, STy.isPointer, h]

/-- The page-number guard is true exactly at a zero page number. -/
theorem walEval_pgnoCond {f : Frame} {m : Mem} {env : Env}
    (hu : env "pgno" = some (.int ((beWordAt f.hdr 0 : Nat) : Int))) :
    Sealean.C.Source.evalCond env m walDecPgnoCond =
      .ok ((decodeFrameHeader f.hdr).pageNo = 0) := by
  have hv0 : 0 ≤ ((beWordAt f.hdr 0 : Nat) : Int) := Int.natCast_nonneg _
  have hv1 : ((beWordAt f.hdr 0 : Nat) : Int) < 2 ^ 32 := by
    have hnat : beWordAt f.hdr 0 < 2 ^ 32 := by
      unfold beWordAt
      simpa using beWord_lt (f.hdr.drop 0)
    simpa using Int.ofNat_lt.mpr hnat
  rw [evalCond_pgno hu hv0 hv1]
  congr 1
  rw [decide_eq_decide]
  unfold decodeFrameHeader
  exact Int.ofNat_inj

/-- The page-size guard's condition at a bound page-size word. -/
theorem evalCond_pageSize {env : Env} {m : Mem} {n : Nat}
    (he : Sealean.C.Source.evalExpr env m walSzPage = .ok (.int (n : Int))) :
    Sealean.C.Source.evalCond env m walDecPageSizeCond = .ok (decide (n = 0)) := by
  by_cases h : n = 0
  · subst h
    simp [walDecPageSizeCond, Sealean.C.Source.evalCond, Sealean.C.Source.evalExpr, he,
      Val.unary, Val.truthy, SExpr.ty, STy.rank, STy.isIntegral, STy.isSigned]
  · have hzi : ((n : Int)) ≠ 0 := by
      intro hh; exact h (Int.ofNat_inj.mp hh)
    simp [walDecPageSizeCond, Sealean.C.Source.evalCond, Sealean.C.Source.evalExpr, he,
      Val.unary, Val.truthy, SExpr.ty, STy.rank, STy.isIntegral, STy.isSigned, h, hzi]

/-- The page-size guard is true exactly at a zero page size. -/
theorem walEval_pageSizeCond {P : WalDecoderPointers} {f : Frame} {m : Mem}
    {env : Env}
    (hpWal : env "pWal" = some (.ptr P.walBlock P.walOff))
    (hload : m.load .u32 P.walBlock (P.walOff + 56) =
      .ok (.int ((decodeWalHeader f.wal).pageSize : Int))) :
    Sealean.C.Source.evalCond env m walDecPageSizeCond =
      .ok ((decodeWalHeader f.wal).pageSize = 0) := by
  have he : Sealean.C.Source.evalExpr env m walSzPage =
      .ok (.int ((decodeWalHeader f.wal).pageSize : Int)) := by
    unfold walSzPage
    exact walEval_fieldLoad env m P.walBlock P.walOff 56 "pWal" walPWalTy "szPage"
      .u32 (c := .u32) (v := .int ((decodeWalHeader f.wal).pageSize : Int))
      hpWal (by decide) hload
  exact evalCond_pageSize he

/-- The first checksum call's argument list evaluates at the decoder's frame. -/
theorem walEvalArgs_cksum1 {P : WalDecoderPointers} {order : ByteOrder}
    {m : Mem} {env : Env}
    (hnative : env "nativeCksum" = some (.int (if order = .little then 1 else 0)))
    (haFrame : env "aFrame" = some (.ptr P.frameBlock P.frameOff))
    (haCksum : env "aCksum" = some (.ptr P.walBlock (P.walOff + 96))) :
    Sealean.C.Source.evalArgs env m
      [.var "nativeCksum" .int, .var "aFrame" (.ptr .u8), .num 8 .int,
       .var "aCksum" (.ptr .u32), .var "aCksum" (.ptr .u32)]
      [.int, .ptr .u8, .int, .ptr .u32, .ptr .u32] =
      .ok [.int (if order = .little then 1 else 0),
        .ptr P.frameBlock P.frameOff, .int 8,
        .ptr P.walBlock (P.walOff + 96), .ptr P.walBlock (P.walOff + 96)] := by
  cases order <;>
    simp [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr, hnative,
      haFrame, haCksum, walCastPtrPtr, castVal_int_zero, castVal_int_one,
      castVal_int_eight, SExpr.ty]

/-- The second checksum call's argument list evaluates at the decoder's frame. -/
theorem walEvalArgs_cksum2 {P : WalDecoderPointers} {order : ByteOrder}
    {f : Frame} {m : Mem} {env : Env}
    (hnative : env "nativeCksum" = some (.int (if order = .little then 1 else 0)))
    (hpWal : env "pWal" = some (.ptr P.walBlock P.walOff))
    (haData : env "aData" = some (.ptr P.dataBlock P.dataOff))
    (haCksum : env "aCksum" = some (.ptr P.walBlock (P.walOff + 96)))
    (hload : m.load .u32 P.walBlock (P.walOff + 56) =
      .ok (.int ((decodeWalHeader f.wal).pageSize : Int)))
    (hpgLt : (decodeWalHeader f.wal).pageSize < 2 ^ 31) :
    Sealean.C.Source.evalArgs env m
      [.var "nativeCksum" .int, .var "aData" (.ptr .u8), walSzPage,
       .var "aCksum" (.ptr .u32), .var "aCksum" (.ptr .u32)]
      [.int, .ptr .u8, .int, .ptr .u32, .ptr .u32] =
      .ok [.int (if order = .little then 1 else 0),
        .ptr P.dataBlock P.dataOff,
        .int ((decodeWalHeader f.wal).pageSize : Int),
        .ptr P.walBlock (P.walOff + 96), .ptr P.walBlock (P.walOff + 96)] := by
  have he : Sealean.C.Source.evalExpr env m walSzPage =
      .ok (.int ((decodeWalHeader f.wal).pageSize : Int)) := by
    unfold walSzPage
    exact walEval_fieldLoad env m P.walBlock P.walOff 56 "pWal" walPWalTy "szPage"
      .u32 (c := .u32) (v := .int ((decodeWalHeader f.wal).pageSize : Int))
      hpWal (by decide) hload
  have hpgLt32 : ((decodeWalHeader f.wal).pageSize : Int) < 2 ^ 32 := by omega
  have hcast : castVal .u32 .int (.int ((decodeWalHeader f.wal).pageSize : Int)) =
      .ok (.int ((decodeWalHeader f.wal).pageSize : Int)) :=
    castVal_u32_int_self (Int.natCast_nonneg _) hpgLt32
  cases order <;>
    simp [Sealean.C.Source.evalArgs, Sealean.C.Source.evalExpr, hnative, hpWal,
      haData, haCksum, he, hcast, walCastPtrPtr, castVal_int_zero, castVal_int_one,
      SExpr.ty, walSzPage, STy.target, Chunk.ofTy?, hload]

/-- The degenerate frame: the heap is unchanged and the checksum did not run. -/
theorem WalDecoderFrame.refl (P : WalDecoderPointers) (m : Mem) :
    WalDecoderFrame P m m false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b j blk _ _ _ _; rfl
  · intro b blk hb; exact ⟨blk, hb, rfl, rfl⟩
  · intro b blk hnone hsome; rw [hnone] at hsome; cases hsome
  · exact ⟨Nat.le_refl _, Nat.le_add_right _ _⟩

/-- The frame after one four-byte helper allocation. -/
theorem walDecoderFrame_one {P : WalDecoderPointers} {m m' : Mem}
    (hlive : ∀ (b : Block) (blk : Alloc), m.blocks b = some blk → b < m.next)
    (hnext : m'.next = m.next + 1)
    (hblocks : ∀ b' : Block, b' ≠ m.next → m'.blocks b' = m.blocks b')
    (hnew : ∃ blk : Alloc, m'.blocks m.next = some blk ∧ blk.size = 4) :
    WalDecoderFrame P m m' false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b j blk hb _ _ _
    have hlt := hlive b blk hb
    have hne : b ≠ m.next := Nat.ne_of_lt hlt
    exact wal_cell_blocks_eq (hblocks b hne)
  · intro b blk hb
    have hlt := hlive b blk hb
    have hne : b ≠ m.next := Nat.ne_of_lt hlt
    exact ⟨blk, by rw [hblocks b hne]; exact hb, rfl, rfl⟩
  · intro b blk hnone hsome
    by_cases hb : b = m.next
    · subst hb
      obtain ⟨blk', hblk', hsize⟩ := hnew
      rw [hblk'] at hsome
      rw [← Option.some.inj hsome]
      exact hsize
    · rw [hblocks b hb, hnone] at hsome
      cases hsome
  · rw [hnext]
    exact ⟨Nat.le_succ _, Nat.add_le_add_left (by decide : 1 ≤ 4) m.next⟩

/-! ## The declaration stage -/

/-- The six declarations run in thirteen steps to the salt guard: three
temporaries, the selector's local, the rolling-pair pointer and the page
number, leaving the five arguments bound and `aCksum` holding the rolling
pair's address. -/
theorem walDec_declRun (P : WalDecoderPointers) {env : Env} {m : Mem}
    {p : Program} {K : SCont}
    (hpWal : env "pWal" = some (.ptr P.walBlock P.walOff)) :
    SRunN ⟨env, m, p, .int, walDecDeclChain, K⟩ 13
      (.step ⟨walDecEnv env P, m, p, .int, walDecSaltIf,
        .seq walDecBodyPostSalt K⟩) := by
  let e1 : Env := Env.update env "tmp" .undef
  let e2 : Env := Env.update e1 "tmp2" .undef
  let e3 : Env := Env.update e2 "tmp3" .undef
  let e4 : Env := Env.update e3 "nativeCksum" .undef
  let e5 : Env := Env.update e4 "aCksum" (.ptr P.walBlock (P.walOff + 96))
  let e6 : Env := Env.update e5 "pgno" .undef
  let R6 : SStmt := walDecBodyPostDecl
  let R5 : SStmt := .seq walDecPgnoDecl R6
  let R4 : SStmt := .seq walDecCksumDecl R5
  let R3 : SStmt := .seq walDecNativeDecl R4
  let R2 : SStmt := .seq (.decl "tmp3" .u32 (.undef .u32)) R3
  let R1 : SStmt := .seq (.decl "tmp2" .u32 (.undef .u32)) R2
  have hpWal4 : e4 "pWal" = some (.ptr P.walBlock P.walOff) := by
    simp [e4, e3, e2, e1, Env.update, hpWal]
  have hd5 : Sealean.C.Source.evalExpr e4 m walCksumPtr =
      .ok (.ptr P.walBlock (P.walOff + 96)) := walEval_cksumPtr hpWal4
  have h0 : SStep ⟨env, m, p, .int, walDecDeclChain, K⟩
      (.step ⟨env, m, p, .int, .decl "tmp" .u32 (.undef .u32), .seq R1 K⟩) :=
    SStep.seqStep
  have h1 : SStep ⟨env, m, p, .int, .decl "tmp" .u32 (.undef .u32), .seq R1 K⟩
      (.step ⟨e1, m, p, .int, R1, K⟩) :=
    SStep.declOk (v := .undef) (v' := .undef) rfl rfl SResume.seq
  have h2 : SStep ⟨e1, m, p, .int, R1, K⟩
      (.step ⟨e1, m, p, .int, .decl "tmp2" .u32 (.undef .u32), .seq R2 K⟩) :=
    SStep.seqStep
  have h3 : SStep ⟨e1, m, p, .int, .decl "tmp2" .u32 (.undef .u32), .seq R2 K⟩
      (.step ⟨e2, m, p, .int, R2, K⟩) :=
    SStep.declOk (v := .undef) (v' := .undef) rfl rfl SResume.seq
  have h4 : SStep ⟨e2, m, p, .int, R2, K⟩
      (.step ⟨e2, m, p, .int, .decl "tmp3" .u32 (.undef .u32), .seq R3 K⟩) :=
    SStep.seqStep
  have h5 : SStep ⟨e2, m, p, .int, .decl "tmp3" .u32 (.undef .u32), .seq R3 K⟩
      (.step ⟨e3, m, p, .int, R3, K⟩) :=
    SStep.declOk (v := .undef) (v' := .undef) rfl rfl SResume.seq
  have h6 : SStep ⟨e3, m, p, .int, R3, K⟩
      (.step ⟨e3, m, p, .int, walDecNativeDecl, .seq R4 K⟩) :=
    SStep.seqStep
  have h7 : SStep ⟨e3, m, p, .int, walDecNativeDecl, .seq R4 K⟩
      (.step ⟨e4, m, p, .int, R4, K⟩) :=
    SStep.declOk (v := .undef) (v' := .undef) rfl rfl SResume.seq
  have h8 : SStep ⟨e4, m, p, .int, R4, K⟩
      (.step ⟨e4, m, p, .int, walDecCksumDecl, .seq R5 K⟩) :=
    SStep.seqStep
  have h9 : SStep ⟨e4, m, p, .int, walDecCksumDecl, .seq R5 K⟩
      (.step ⟨e5, m, p, .int, R5, K⟩) :=
    SStep.declOk (v := .ptr P.walBlock (P.walOff + 96))
      (v' := .ptr P.walBlock (P.walOff + 96)) hd5 walCastPtrPtr SResume.seq
  have h10 : SStep ⟨e5, m, p, .int, R5, K⟩
      (.step ⟨e5, m, p, .int, walDecPgnoDecl, .seq R6 K⟩) :=
    SStep.seqStep
  have h11 : SStep ⟨e5, m, p, .int, walDecPgnoDecl, .seq R6 K⟩
      (.step ⟨e6, m, p, .int, R6, K⟩) :=
    SStep.declOk (v := .undef) (v' := .undef) rfl rfl SResume.seq
  have h12 : SStep ⟨e6, m, p, .int, R6, K⟩
      (.step ⟨e6, m, p, .int, walDecSaltIf, .seq walDecBodyPostSalt K⟩) :=
    SStep.seqStep
  exact SRunN.step h0 (SRunN.step h1 (SRunN.step h2 (SRunN.step h3
    (SRunN.step h4 (SRunN.step h5 (SRunN.step h6 (SRunN.step h7
    (SRunN.step h8 (SRunN.step h9 (SRunN.step h10 (SRunN.step h11
    (SRunN.step h12 (SRunN.zero _)))))))))))))


/-! ## The guard stages -/

/-- The salt guard with equal salt byte lists skips its return and continues at
the page-number call. -/
theorem walDec_saltRun_continue {P : WalDecoderPointers} {order : ByteOrder}
    {previous : Checksum} {f : Frame} {m : Mem} {env : Env} {p : Program}
    {K : SCont}
    (hAdm : WalDecoderAdmitted P order previous f m)
    (hpWal : env "pWal" = some (.ptr P.walBlock P.walOff))
    (haFrame : env "aFrame" = some (.ptr P.frameBlock P.frameOff))
    (hsalt : walSaltBytes f = frameSaltBytes f) :
    SRunN ⟨env, m, p, .int, walDecSaltIf, .seq walDecBodyPostSalt K⟩ 2
      (.step ⟨env, m, p, .int, walDecBodyPostSalt, K⟩) := by
  have hc := walEval_saltCond_false (m := m) hAdm hpWal haFrame hsalt
  exact SRunN.step (SStep.iteFalse hc)
    (SRunN.step (SStep.skipStep SResume.seq) (SRunN.zero _))

/-- The salt guard with unequal salt byte lists returns zero before the
page-number call. -/
theorem walDec_saltRun_reject {P : WalDecoderPointers} {order : ByteOrder}
    {previous : Checksum} {f : Frame} {m : Mem} {env : Env} {p : Program}
    (hAdm : WalDecoderAdmitted P order previous f m)
    (hpWal : env "pWal" = some (.ptr P.walBlock P.walOff))
    (haFrame : env "aFrame" = some (.ptr P.frameBlock P.frameOff))
    (hne : walSaltBytes f ≠ frameSaltBytes f) :
    SRunN ⟨env, m, p, .int, walDecSaltIf, .seq walDecBodyPostSalt .stop⟩ 2
      (.ret (.int 0) m) := by
  have hc := walEval_saltCond_true (m := m) hAdm hpWal haFrame hne
  refine SRunN.step (SStep.iteTrue hc)
    (SRunN.ret (SStep.retSome (v := .int 0) (v' := .int 0) rfl ?_
      (SResumeRet.seq (SResumeRet.stop (.int 0)))))
  exact castVal_int_self (signedValue_small (by decide) (by decide))
    (by decide) (by decide)

/-- The emitted helper call at frame offset zero: it reuses the committed
`walGet4byte_call` at `k = 0`, `x = "pgno"`, and exposes the fresh four-byte
block and the untouched live blocks. -/
theorem walDec_pgnoRun {P : WalDecoderPointers} {order : ByteOrder}
    {previous : Checksum} {f : Frame} {m : Mem} {env : Env} {K : SCont}
    (hAdm : WalDecoderAdmitted P order previous f m)
    (haFrame : env "aFrame" = some (.ptr P.frameBlock P.frameOff)) :
    ∃ (m₁ : Mem) (n : Nat),
      SRunN ⟨env, m, walDecoderProg, .int, walDecBodyPostSalt, K⟩ n
        (.step ⟨Env.update env "pgno" (.int ((beWordAt f.hdr 0 : Nat) : Int)),
          m₁, walDecoderProg, .int, walDecBodyPostPgnoCall, K⟩) ∧
      m₁.next = m.next + 1 ∧
      (∃ blk : Alloc, m₁.blocks m.next = some blk ∧ blk.size = 4) ∧
      (∀ b' : Block, b' ≠ m.next → m₁.blocks b' = m.blocks b') := by
  obtain ⟨m₁, n, hrun, hnext, -, hblocks, hnew⟩ :=
    walGet4byte_call P order previous f m 0 "pgno" walDecBodyPostPgnoCall K
      env .int hAdm (by decide) haFrame
  exact ⟨m₁, 1 + n, sRunN_append (SRunN.step SStep.seqStep (SRunN.zero _)) hrun,
    hnext, hnew, hblocks⟩

/-- The page-number guard returns zero at page number zero. -/
theorem walDec_pgnoTest_zero {f : Frame} {m : Mem} {env : Env} {p : Program}
    (hu : env "pgno" = some (.int ((beWordAt f.hdr 0 : Nat) : Int)))
    (hpg : (decodeFrameHeader f.hdr).pageNo = 0) :
    SRunN ⟨env, m, p, .int, walDecBodyPostPgnoCall, .stop⟩ 3
      (.ret (.int 0) m) := by
  have hc := walEval_pgnoCond (m := m) hu
  rw [hpg] at hc
  refine SRunN.step SStep.seqStep (SRunN.step (SStep.iteTrue hc)
    (SRunN.ret (SStep.retSome (v := .int 0) (v' := .int 0) rfl ?_
      (SResumeRet.seq (SResumeRet.stop (.int 0))))))
  exact castVal_int_self (signedValue_small (by decide) (by decide))
    (by decide) (by decide)

/-- The page-number guard skips its return at a nonzero page number. -/
theorem walDec_pgnoTest_nonzero {f : Frame} {m : Mem} {env : Env} {p : Program}
    {K : SCont}
    (hu : env "pgno" = some (.int ((beWordAt f.hdr 0 : Nat) : Int)))
    (hpg : (decodeFrameHeader f.hdr).pageNo ≠ 0) :
    SRunN ⟨env, m, p, .int, walDecBodyPostPgnoCall, K⟩ 3
      (.step ⟨env, m, p, .int, walDecBodyPostPgnoGuard, K⟩) := by
  have hc := walEval_pgnoCond (m := m) hu
  have hcf : Sealean.C.Source.evalCond env m walDecPgnoCond = .ok false := by
    rw [hc]
    simp [hpg]
  exact SRunN.step SStep.seqStep (SRunN.step (SStep.iteFalse hcf)
    (SRunN.step (SStep.skipStep SResume.seq) (SRunN.zero _)))

/-- The page-size guard returns zero at a zero page size. -/
theorem walDec_pageSizeTest_zero {P : WalDecoderPointers} {f : Frame}
    {m : Mem} {env : Env} {p : Program}
    (hpWal : env "pWal" = some (.ptr P.walBlock P.walOff))
    (hload : m.load .u32 P.walBlock (P.walOff + 56) =
      .ok (.int ((decodeWalHeader f.wal).pageSize : Int)))
    (hsz : (decodeWalHeader f.wal).pageSize = 0) :
    SRunN ⟨env, m, p, .int, walDecBodyPostPgnoGuard, .stop⟩ 3
      (.ret (.int 0) m) := by
  have hc := walEval_pageSizeCond (m := m) hpWal hload
  rw [hsz] at hc
  refine SRunN.step SStep.seqStep (SRunN.step (SStep.iteTrue hc)
    (SRunN.ret (SStep.retSome (v := .int 0) (v' := .int 0) rfl ?_
      (SResumeRet.seq (SResumeRet.stop (.int 0))))))
  exact castVal_int_self (signedValue_small (by decide) (by decide))
    (by decide) (by decide)

/-- The page-size guard skips its return at a nonzero page size. -/
theorem walDec_pageSizeTest_nonzero {P : WalDecoderPointers} {f : Frame}
    {m : Mem} {env : Env} {p : Program} {K : SCont}
    (hpWal : env "pWal" = some (.ptr P.walBlock P.walOff))
    (hload : m.load .u32 P.walBlock (P.walOff + 56) =
      .ok (.int ((decodeWalHeader f.wal).pageSize : Int)))
    (hsz : (decodeWalHeader f.wal).pageSize ≠ 0) :
    SRunN ⟨env, m, p, .int, walDecBodyPostPgnoGuard, K⟩ 3
      (.step ⟨env, m, p, .int, walDecBodyPostPageSize, K⟩) := by
  have hc := walEval_pageSizeCond (m := m) hpWal hload
  have hcf : Sealean.C.Source.evalCond env m walDecPageSizeCond = .ok false := by
    rw [hc]
    simp [hsz]
  exact SRunN.step SStep.seqStep (SRunN.step (SStep.iteFalse hcf)
    (SRunN.step (SStep.skipStep SResume.seq) (SRunN.zero _)))


/-! ## The checksum pair -/

/-- The first in-place checksum call at the decoder's call site: the frame
header's first eight bytes against the rolling pair, leaving the pair at
`extend order previous (f.hdr.take 8)`. -/
theorem walDec_cksumCall1 {P : WalDecoderPointers} {order : ByteOrder}
    {previous : Checksum} {f : Frame} {m : Mem} {env : Env} {retTy : STy}
    {rest : SStmt} {K : SCont}
    (hAdm : WalDecoderAdmitted P order previous f m)
    (hnative : env "nativeCksum" = some (.int (if order = .little then 1 else 0)))
    (haFrame : env "aFrame" = some (.ptr P.frameBlock P.frameOff))
    (haCksum : env "aCksum" = some (.ptr P.walBlock (P.walOff + 96))) :
    ∃ (m₁ : Mem) (n : Nat),
      SRunN ⟨env, m, walDecoderProg, retTy, walDecCksumCall1, .seq rest K⟩ n
        (.step ⟨env, m₁, walDecoderProg, retTy, rest, K⟩) ∧
      m₁.load .u32 P.walBlock (P.walOff + 96) =
        .ok (.int ((extend order previous (f.hdr.take 8)).a : Int)) ∧
      m₁.load .u32 P.walBlock (P.walOff + 100) =
        .ok (.int ((extend order previous (f.hdr.take 8)).b : Int)) ∧
      OutsideOutputFrame m m₁ P.walBlock (P.walOff + 96) ∧
      m₁.next = m.next ∧
      (∀ b : Block, m₁.blocks b = none ↔ m.blocks b = none) := by
  have hW := walChecksumAdmitted_hdr P order previous f m hAdm
  have hord : orderOfSelector (order = .little) = order :=
    orderOfSelector_eq_self order
  have hargs := walEvalArgs_cksum1 (m := m) hnative haFrame haCksum
  have hpars : walChecksumEmittedFunc.params.map (·.2) =
      [.int, .ptr .u8, .int, .ptr .u32, .ptr .u32] := by
    rw [walChecksumEmittedFunc_shape.2.2]
    rfl
  have hargs' : Sealean.C.Source.evalArgs env m
      [.var "nativeCksum" .int, .var "aFrame" (.ptr .u8), .num 8 .int,
       .var "aCksum" (.ptr .u32), .var "aCksum" (.ptr .u32)]
      (walChecksumEmittedFunc.params.map (·.2)) =
      .ok [.int (if decide (order = .little) = true then 1 else 0),
        .ptr P.frameBlock P.frameOff, .int 8,
        .ptr P.walBlock (P.walOff + 96), .ptr P.walBlock (P.walOff + 96)] := by
    rw [hpars]
    simpa only [decide_eq_true_eq] using hargs
  exact walChecksumDecoder_call P.frameBlock P.frameOff 8 (f.hdr.take 8)
    (.ptr P.walBlock (P.walOff + 96)) previous P.walBlock (P.walOff + 96)
    (order = .little) order m env retTy rest K _ hW hord hargs'

/-- The second in-place checksum call: the page against the pair the first call
left, seeded at the extended pair. -/
theorem walDec_cksumCall2 {P : WalDecoderPointers} {order : ByteOrder}
    {previous : Checksum} {f : Frame} {m m₁ : Mem} {env : Env} {retTy : STy}
    {rest : SStmt} {K : SCont}
    (hAdm : WalDecoderAdmitted P order previous f m)
    (hsz : (decodeWalHeader f.wal).pageSize ≠ 0)
    (hmeta : OldMeta m m₁)
    (hseed0 : m₁.load .u32 P.walBlock (P.walOff + 96) =
      .ok (.int ((extend order previous (f.hdr.take 8)).a : Int)))
    (hseed1 : m₁.load .u32 P.walBlock (P.walOff + 100) =
      .ok (.int ((extend order previous (f.hdr.take 8)).b : Int)))
    (hframe : OutsideOutputFrame m m₁ P.walBlock (P.walOff + 96))
    (hsizPage : m₁.load .u32 P.walBlock (P.walOff + 56) =
      .ok (.int ((decodeWalHeader f.wal).pageSize : Int)))
    (hnative : env "nativeCksum" = some (.int (if order = .little then 1 else 0)))
    (hpWal : env "pWal" = some (.ptr P.walBlock P.walOff))
    (haData : env "aData" = some (.ptr P.dataBlock P.dataOff))
    (haCksum : env "aCksum" = some (.ptr P.walBlock (P.walOff + 96))) :
    ∃ (m₂ : Mem) (n : Nat),
      SRunN ⟨env, m₁, walDecoderProg, retTy, walDecCksumCall2, .seq rest K⟩ n
        (.step ⟨env, m₂, walDecoderProg, retTy, rest, K⟩) ∧
      m₂.load .u32 P.walBlock (P.walOff + 96) =
        .ok (.int ((extend order
          (extend order previous (f.hdr.take 8)) f.page).a : Int)) ∧
      m₂.load .u32 P.walBlock (P.walOff + 100) =
        .ok (.int ((extend order
          (extend order previous (f.hdr.take 8)) f.page).b : Int)) ∧
      OutsideOutputFrame m₁ m₂ P.walBlock (P.walOff + 96) ∧
      m₂.next = m₁.next ∧
      (∀ b : Block, m₂.blocks b = none ↔ m₁.blocks b = none) := by
  have hAdmKeep : WalDecoderAdmitted P order previous f m := hAdm
  obtain ⟨hwalLen, hmagic, hhdrLen, hpageEq, hpageHelper, hfresh, hlive, hwalNe, hpiNe, hpnNe, hdataNe, hframeNe, hwalInb, hwalAl, hszLoad, hbigEnd, hsaltCells, hprevA, hprevB, hprevAlt, hprevBlt, hwalWr, hframeInb, hframeAl, hframeCells, hdataInb, hdataAl, hdataCells, hpiInb, hpiWr, hpiAl, hpnInb, hpnWr, hpnAl, hdisjPiPn, hdisjPiWal, hdisjPnWal, hdisjPiFrame, hdisjPnFrame, hdisjPiData, hdisjPnData, hdisjWalFrame, hdisjWalData⟩ := hAdm
  have hpageLen : f.page.length = (decodeWalHeader f.wal).pageSize := by
    rcases hpageEq with heq | hzero
    · exact heq
    · exact absurd hzero hsz
  have hhelper : HelperLength (decodeWalHeader f.wal).pageSize := by
    rcases hpageHelper with hzero | hh
    · exact absurd hzero hsz
    · exact hh
  have hpgLt : (decodeWalHeader f.wal).pageSize < 2 ^ 31 := by
    obtain ⟨-, hle, -⟩ := hhelper
    omega
  have hW := walChecksumAdmitted_page P order previous f m m₁
    (extend order previous (f.hdr.take 8)) hAdmKeep hsz hmeta hseed0 hseed1 hframe
  have hord := orderOfSelector_eq_self order
  have hargs := walEvalArgs_cksum2 (m := m₁) hnative hpWal haData haCksum hsizPage hpgLt
  have hpars : walChecksumEmittedFunc.params.map (·.2) =
      [.int, .ptr .u8, .int, .ptr .u32, .ptr .u32] := by
    rw [walChecksumEmittedFunc_shape.2.2]
    rfl
  have hargs' : Sealean.C.Source.evalArgs env m₁
      [.var "nativeCksum" .int, .var "aData" (.ptr .u8), walSzPage,
       .var "aCksum" (.ptr .u32), .var "aCksum" (.ptr .u32)]
      (walChecksumEmittedFunc.params.map (·.2)) =
      .ok [.int (if decide (order = .little) = true then 1 else 0), .ptr P.dataBlock P.dataOff,
        .int ((decodeWalHeader f.wal).pageSize : Int),
        .ptr P.walBlock (P.walOff + 96), .ptr P.walBlock (P.walOff + 96)] := by
    rw [hpars]
    simpa only [decide_eq_true_eq] using hargs
  exact walChecksumDecoder_call P.dataBlock P.dataOff
    (decodeWalHeader f.wal).pageSize f.page
    (.ptr P.walBlock (P.walOff + 96)) (extend order previous (f.hdr.take 8))
    P.walBlock (P.walOff + 96) (order = .little) order m₁ env retTy rest K _
    hW hord hargs'

/-- The two in-place checksum calls, composed: the rolling pair becomes the
candidate `extend order previous (f.hdr.take 8 ++ f.page)` by `extend_append`,
and the frame holds over both calls. -/
theorem walDec_cksumPair {P : WalDecoderPointers} {order : ByteOrder}
    {previous : Checksum} {f : Frame} {m : Mem} {env : Env} {retTy : STy}
    {rest : SStmt} {K : SCont}
    (hAdm : WalDecoderAdmitted P order previous f m)
    (hsz : (decodeWalHeader f.wal).pageSize ≠ 0)
    (hnative : env "nativeCksum" = some (.int (if order = .little then 1 else 0)))
    (hpWal : env "pWal" = some (.ptr P.walBlock P.walOff))
    (haFrame : env "aFrame" = some (.ptr P.frameBlock P.frameOff))
    (haCksum : env "aCksum" = some (.ptr P.walBlock (P.walOff + 96)))
    (haData : env "aData" = some (.ptr P.dataBlock P.dataOff)) :
    ∃ (m₂ : Mem) (n : Nat),
      SRunN ⟨env, m, walDecoderProg, retTy,
          .seq walDecCksumCall1 (.seq walDecCksumCall2 rest), K⟩ n
        (.step ⟨env, m₂, walDecoderProg, retTy, rest, K⟩) ∧
      m₂.load .u32 P.walBlock (P.walOff + 96) =
        .ok (.int ((candidate order previous f).a : Int)) ∧
      m₂.load .u32 P.walBlock (P.walOff + 100) =
        .ok (.int ((candidate order previous f).b : Int)) ∧
      OutsideOutputFrame m m₂ P.walBlock (P.walOff + 96) ∧
      m₂.next = m.next ∧
      (∀ b : Block, m₂.blocks b = none ↔ m.blocks b = none) := by
  have hAdmKeep : WalDecoderAdmitted P order previous f m := hAdm
  obtain ⟨hwalLen, hmagic, hhdrLen, hpageEq, hpageHelper, hfresh, hlive, hwalNe, hpiNe, hpnNe, hdataNe, hframeNe, hwalInb, hwalAl, hszLoad, hbigEnd, hsaltCells, hprevA, hprevB, hprevAlt, hprevBlt, hwalWr, hframeInb, hframeAl, hframeCells, hdataInb, hdataAl, hdataCells, hpiInb, hpiWr, hpiAl, hpnInb, hpnWr, hpnAl, hdisjPiPn, hdisjPiWal, hdisjPnWal, hdisjPiFrame, hdisjPnFrame, hdisjPiData, hdisjPnData, hdisjWalFrame, hdisjWalData⟩ := hAdm
  have htakeLen : (f.hdr.take 8).length = 8 := by
    rw [List.length_take, hhdrLen]; decide
  have htakeMod : (f.hdr.take 8).length % 8 = 0 := by rw [htakeLen]
  obtain ⟨m₁, n₁, hrun₁, hcell₁a, hcell₁b, hframe₁, hnext₁, hpres₁⟩ :=
    walDec_cksumCall1 (rest := .seq walDecCksumCall2 rest) (K := K)
      hAdmKeep hnative haFrame haCksum
  have hrun₁' : SRunN ⟨env, m, walDecoderProg, retTy,
      .seq walDecCksumCall1 (.seq walDecCksumCall2 rest), K⟩ (1 + n₁)
      (.step ⟨env, m₁, walDecoderProg, retTy,
        .seq walDecCksumCall2 rest, K⟩) :=
    sRunN_append (SRunN.step SStep.seqStep (SRunN.zero _)) hrun₁
  have hmeta := SRunN_oldMeta hrun₁ (OldMeta.refl m)
  have hsizPage₀ := walLoad_szPage_of_frame hmeta hlive hframe₁ hwalInb
  have hsizPage : m₁.load .u32 P.walBlock (P.walOff + 56) =
      .ok (.int ((decodeWalHeader f.wal).pageSize : Int)) := by
    rw [hsizPage₀]
    exact hszLoad
  obtain ⟨m₂, n₂, hrun₂, hcell₂a, hcell₂b, hframe₂, hnext₂, hpres₂⟩ :=
    walDec_cksumCall2 (rest := rest) (K := K)
      hAdmKeep hsz hmeta hcell₁a hcell₁b hframe₁ hsizPage
      hnative hpWal haData haCksum
  refine ⟨m₂, (1 + n₁) + (1 + n₂), ?_, ?_, ?_,
    OutsideOutputFrame.trans hframe₁ hframe₂, ?_, ?_⟩
  · exact sRunN_append hrun₁'
      (sRunN_append (SRunN.step SStep.seqStep (SRunN.zero _)) hrun₂)
  · rw [← extend_append order previous (f.hdr.take 8) f.page htakeMod] at hcell₂a
    simpa [candidate] using hcell₂a
  · rw [← extend_append order previous (f.hdr.take 8) f.page htakeMod] at hcell₂b
    simpa [candidate] using hcell₂b
  · rw [hnext₂, hnext₁]
  · intro b
    exact (hpres₂ b).trans (hpres₁ b)


/-! ## The early exit rows -/

/-- The salt-mismatch row: the decoder returns zero before any helper call, the
rolling pair and the two output words are untouched, no block is allocated and
the caller's frame and inputs are preserved. -/
theorem walDecodeFrame_early_salt (P : WalDecoderPointers) (order : ByteOrder)
    (previous : Checksum) (f : Frame) (m : Mem)
    (h : WalDecoderAdmitted P order previous f m)
    (hne : walSaltBytes f ≠ frameSaltBytes f) :
    ∃ m' : Mem,
      SHaltsTo (initState walDecoderEmittedFunc walDecoderProg (WalDecoderArgs P) m)
        (.ret (.int 0) m') ∧
      m'.load .u32 P.piPageBlock P.piPageOff =
        m.load .u32 P.piPageBlock P.piPageOff ∧
      m'.load .u32 P.pnTruncBlock P.pnTruncOff =
        m.load .u32 P.pnTruncBlock P.pnTruncOff ∧
      m'.load .u32 P.walBlock (P.walOff + 96) = .ok (.int (previous.a : Int)) ∧
      m'.load .u32 P.walBlock (P.walOff + 100) = .ok (.int (previous.b : Int)) ∧
      m'.next = m.next ∧
      WalDecoderFrame P m m' false ∧
      (∀ j, j < 24 →
        m'.cell? P.frameBlock (P.frameOff + j) =
          m.cell? P.frameBlock (P.frameOff + j)) ∧
      (∀ j, j < f.page.length →
        m'.cell? P.dataBlock (P.dataOff + j) =
          m.cell? P.dataBlock (P.dataOff + j)) := by
  have hadm : WalDecoderAdmitted P order previous f m := h
  obtain ⟨hwalLen, hmagic, hhdrLen, hpageEq, hpageHelper, hfresh, hlive, hwalNe, hpiNe, hpnNe, hdataNe, hframeNe, hwalInb, hwalAl, hszLoad, hbigEnd, hsaltCells, hprevA, hprevB, hprevAlt, hprevBlt, hwalWr, hframeInb, hframeAl, hframeCells, hdataInb, hdataAl, hdataCells, hpiInb, hpiWr, hpiAl, hpnInb, hpnWr, hpnAl, hdisjPiPn, hdisjPiWal, hdisjPnWal, hdisjPiFrame, hdisjPnFrame, hdisjPiData, hdisjPnData, hdisjWalFrame, hdisjWalData⟩ := h
  obtain ⟨hpWal, -, -, haData, haFrame, -⟩ := bindParams_walDecoder P
  have hinit : initState walDecoderEmittedFunc walDecoderProg (WalDecoderArgs P) m =
      ⟨Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P),
        m, walDecoderProg, .int, walDecDeclChain, .stop⟩ := by
    simp [Sealean.C.Source.initState, walDecoderEmittedFunc, walDecodeCanonBody_eq_chain]
  have hdecl := walDec_declRun (P := P)
    (env := Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P))
    (m := m) (p := walDecoderProg) (K := .stop) hpWal
  have hsalt := walDec_saltRun_reject
    (env := walDecEnv
      (Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P)) P)
    (p := walDecoderProg) hadm (walDecEnv_pWal hpWal) (walDecEnv_aFrame haFrame) hne
  have hrunAll : ∃ nf, SRunN (initState walDecoderEmittedFunc walDecoderProg
      (WalDecoderArgs P) m) nf (.ret (.int 0) m) := by
    rw [hinit]
    exact ⟨_, sRunN_append hdecl hsalt⟩
  obtain ⟨nf, hrunAll⟩ := hrunAll
  exact ⟨m, SHaltsTo.ret hrunAll, rfl, rfl, hprevA, hprevB, rfl,
    WalDecoderFrame.refl P m, (fun _ _ => rfl), (fun _ _ => rfl)⟩

/-- The zero-page-number row: the helper call at frame offset zero ran, so one
four-byte block was allocated; the decoder returns zero before the checksum, and
the pair, outputs, frame and inputs are the caller's. -/
theorem walDecodeFrame_early_pageZero (P : WalDecoderPointers) (order : ByteOrder)
    (previous : Checksum) (f : Frame) (m : Mem)
    (h : WalDecoderAdmitted P order previous f m)
    (hsalt : walSaltBytes f = frameSaltBytes f)
    (hpg : (decodeFrameHeader f.hdr).pageNo = 0) :
    ∃ m' : Mem,
      SHaltsTo (initState walDecoderEmittedFunc walDecoderProg (WalDecoderArgs P) m)
        (.ret (.int 0) m') ∧
      m'.load .u32 P.piPageBlock P.piPageOff =
        m.load .u32 P.piPageBlock P.piPageOff ∧
      m'.load .u32 P.pnTruncBlock P.pnTruncOff =
        m.load .u32 P.pnTruncBlock P.pnTruncOff ∧
      m'.load .u32 P.walBlock (P.walOff + 96) = .ok (.int (previous.a : Int)) ∧
      m'.load .u32 P.walBlock (P.walOff + 100) = .ok (.int (previous.b : Int)) ∧
      m'.next = m.next + 1 ∧
      WalDecoderFrame P m m' false ∧
      (∀ j, j < 24 →
        m'.cell? P.frameBlock (P.frameOff + j) =
          m.cell? P.frameBlock (P.frameOff + j)) ∧
      (∀ j, j < f.page.length →
        m'.cell? P.dataBlock (P.dataOff + j) =
          m.cell? P.dataBlock (P.dataOff + j)) := by
  have hadm : WalDecoderAdmitted P order previous f m := h
  obtain ⟨hwalLen, hmagic, hhdrLen, hpageEq, hpageHelper, hfresh, hlive, hwalNe, hpiNe, hpnNe, hdataNe, hframeNe, hwalInb, hwalAl, hszLoad, hbigEnd, hsaltCells, hprevA, hprevB, hprevAlt, hprevBlt, hwalWr, hframeInb, hframeAl, hframeCells, hdataInb, hdataAl, hdataCells, hpiInb, hpiWr, hpiAl, hpnInb, hpnWr, hpnAl, hdisjPiPn, hdisjPiWal, hdisjPnWal, hdisjPiFrame, hdisjPnFrame, hdisjPiData, hdisjPnData, hdisjWalFrame, hdisjWalData⟩ := h
  obtain ⟨hpWal, -, -, haData, haFrame, -⟩ := bindParams_walDecoder P
  have hinit : initState walDecoderEmittedFunc walDecoderProg (WalDecoderArgs P) m =
      ⟨Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P),
        m, walDecoderProg, .int, walDecDeclChain, .stop⟩ := by
    simp [Sealean.C.Source.initState, walDecoderEmittedFunc, walDecodeCanonBody_eq_chain]
  have hdecl := walDec_declRun (P := P)
    (env := Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P))
    (m := m) (p := walDecoderProg) (K := .stop) hpWal
  have hsalt := walDec_saltRun_continue (env := walDecEnv
      (Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P)) P)
    (p := walDecoderProg) (K := .stop) hadm (walDecEnv_pWal hpWal)
    (walDecEnv_aFrame haFrame) hsalt
  obtain ⟨m₁, n₁, hrun, hnext, hnew, hblocks⟩ :=
    walDec_pgnoRun (env := walDecEnv
      (Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P)) P)
      (K := .stop) hadm (walDecEnv_aFrame haFrame)
  have hu : (Env.update (walDecEnv
        (Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P)) P)
        "pgno" (.int ((beWordAt f.hdr 0 : Nat) : Int))) "pgno" =
      some (.int ((beWordAt f.hdr 0 : Nat) : Int)) := by
    simp [Env.update]
  have htest := walDec_pgnoTest_zero (m := m₁) (p := walDecoderProg) (env := Env.update (walDecEnv
      (Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P)) P)
      "pgno" (.int ((beWordAt f.hdr 0 : Nat) : Int))) hu hpg
  have hpiNe : P.piPageBlock ≠ m.next := by
    obtain ⟨blk, hblk, -⟩ := wal_inBounds hpiInb
    exact Nat.ne_of_lt (hlive P.piPageBlock blk hblk)
  have hpnNe : P.pnTruncBlock ≠ m.next := by
    obtain ⟨blk, hblk, -⟩ := wal_inBounds hpnInb
    exact Nat.ne_of_lt (hlive P.pnTruncBlock blk hblk)
  have hwalNe : P.walBlock ≠ m.next := by
    obtain ⟨blk, hblk, -⟩ := wal_inBounds hwalInb
    exact Nat.ne_of_lt (hlive P.walBlock blk hblk)
  have hframeNe : P.frameBlock ≠ m.next := by
    obtain ⟨blk, hblk, -⟩ := wal_inBounds hframeInb
    exact Nat.ne_of_lt (hlive P.frameBlock blk hblk)
  have hdataNe : P.dataBlock ≠ m.next := by
    obtain ⟨blk, hblk, -⟩ := wal_inBounds hdataInb
    exact Nat.ne_of_lt (hlive P.dataBlock blk hblk)
  have hrunAll : ∃ nf, SRunN (initState walDecoderEmittedFunc walDecoderProg
      (WalDecoderArgs P) m) nf (.ret (.int 0) m₁) := by
    rw [hinit]
    exact ⟨_, sRunN_append hdecl (sRunN_append hsalt (sRunN_append hrun htest))⟩
  obtain ⟨nf, hrunAll⟩ := hrunAll
  have hpiEq : m₁.load .u32 P.piPageBlock P.piPageOff =
      m.load .u32 P.piPageBlock P.piPageOff :=
    wal_load_blocks_eq (hblocks P.piPageBlock hpiNe)
  have hpnEq : m₁.load .u32 P.pnTruncBlock P.pnTruncOff =
      m.load .u32 P.pnTruncBlock P.pnTruncOff :=
    wal_load_blocks_eq (hblocks P.pnTruncBlock hpnNe)
  have hw96 : m₁.load .u32 P.walBlock (P.walOff + 96) =
      .ok (.int (previous.a : Int)) := by
    rw [wal_load_blocks_eq (c := .u32) (o := P.walOff + 96)
      (hblocks P.walBlock hwalNe)]
    exact hprevA
  have hw100 : m₁.load .u32 P.walBlock (P.walOff + 100) =
      .ok (.int (previous.b : Int)) := by
    rw [wal_load_blocks_eq (c := .u32) (o := P.walOff + 100)
      (hblocks P.walBlock hwalNe)]
    exact hprevB
  exact ⟨m₁, SHaltsTo.ret hrunAll, hpiEq, hpnEq, hw96, hw100, hnext,
    walDecoderFrame_one hlive hnext hblocks hnew,
    (fun j hj => wal_cell_blocks_eq (hblocks P.frameBlock hframeNe)),
    (fun j hj => wal_cell_blocks_eq (hblocks P.dataBlock hdataNe))⟩

/-- The zero-page-size row: the helper call at frame offset zero ran and the
decoder returns zero at the page-size guard, before the checksum; the pair,
outputs, frame and inputs are the caller's. -/
theorem walDecodeFrame_early_pageSizeZero (P : WalDecoderPointers)
    (order : ByteOrder) (previous : Checksum) (f : Frame) (m : Mem)
    (h : WalDecoderAdmitted P order previous f m)
    (hsalt : walSaltBytes f = frameSaltBytes f)
    (hpg : (decodeFrameHeader f.hdr).pageNo ≠ 0)
    (hsize : (decodeWalHeader f.wal).pageSize = 0) :
    ∃ m' : Mem,
      SHaltsTo (initState walDecoderEmittedFunc walDecoderProg (WalDecoderArgs P) m)
        (.ret (.int 0) m') ∧
      m'.load .u32 P.piPageBlock P.piPageOff =
        m.load .u32 P.piPageBlock P.piPageOff ∧
      m'.load .u32 P.pnTruncBlock P.pnTruncOff =
        m.load .u32 P.pnTruncBlock P.pnTruncOff ∧
      m'.load .u32 P.walBlock (P.walOff + 96) = .ok (.int (previous.a : Int)) ∧
      m'.load .u32 P.walBlock (P.walOff + 100) = .ok (.int (previous.b : Int)) ∧
      m'.next = m.next + 1 ∧
      WalDecoderFrame P m m' false ∧
      (∀ j, j < 24 →
        m'.cell? P.frameBlock (P.frameOff + j) =
          m.cell? P.frameBlock (P.frameOff + j)) ∧
      (∀ j, j < f.page.length →
        m'.cell? P.dataBlock (P.dataOff + j) =
          m.cell? P.dataBlock (P.dataOff + j)) := by
  have hadm : WalDecoderAdmitted P order previous f m := h
  obtain ⟨hwalLen, hmagic, hhdrLen, hpageEq, hpageHelper, hfresh, hlive, hwalNe, hpiNe, hpnNe, hdataNe, hframeNe, hwalInb, hwalAl, hszLoad, hbigEnd, hsaltCells, hprevA, hprevB, hprevAlt, hprevBlt, hwalWr, hframeInb, hframeAl, hframeCells, hdataInb, hdataAl, hdataCells, hpiInb, hpiWr, hpiAl, hpnInb, hpnWr, hpnAl, hdisjPiPn, hdisjPiWal, hdisjPnWal, hdisjPiFrame, hdisjPnFrame, hdisjPiData, hdisjPnData, hdisjWalFrame, hdisjWalData⟩ := h
  obtain ⟨hpWal, -, -, haData, haFrame, -⟩ := bindParams_walDecoder P
  have hinit : initState walDecoderEmittedFunc walDecoderProg (WalDecoderArgs P) m =
      ⟨Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P),
        m, walDecoderProg, .int, walDecDeclChain, .stop⟩ := by
    simp [Sealean.C.Source.initState, walDecoderEmittedFunc, walDecodeCanonBody_eq_chain]
  have hdecl := walDec_declRun (P := P)
    (env := Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P))
    (m := m) (p := walDecoderProg) (K := .stop) hpWal
  have hsaltRun := walDec_saltRun_continue (env := walDecEnv
      (Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P)) P)
    (p := walDecoderProg) (K := .stop) hadm (walDecEnv_pWal hpWal)
    (walDecEnv_aFrame haFrame) hsalt
  obtain ⟨m₁, n₁, hrun, hnext, hnew, hblocks⟩ :=
    walDec_pgnoRun (env := walDecEnv
      (Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P)) P)
      (K := .stop) hadm (walDecEnv_aFrame haFrame)
  have hu : (Env.update (walDecEnv
        (Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P)) P)
        "pgno" (.int ((beWordAt f.hdr 0 : Nat) : Int))) "pgno" =
      some (.int ((beWordAt f.hdr 0 : Nat) : Int)) := by
    simp [Env.update]
  have htest1 := walDec_pgnoTest_nonzero (m := m₁) (p := walDecoderProg) (env := Env.update (walDecEnv
      (Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P)) P)
      "pgno" (.int ((beWordAt f.hdr 0 : Nat) : Int)))
      (K := .stop) hu hpg
  have hwalNe : P.walBlock ≠ m.next := by
    obtain ⟨blk, hblk, -⟩ := wal_inBounds hwalInb
    exact Nat.ne_of_lt (hlive P.walBlock blk hblk)
  have hpiNe : P.piPageBlock ≠ m.next := by
    obtain ⟨blk, hblk, -⟩ := wal_inBounds hpiInb
    exact Nat.ne_of_lt (hlive P.piPageBlock blk hblk)
  have hpnNe : P.pnTruncBlock ≠ m.next := by
    obtain ⟨blk, hblk, -⟩ := wal_inBounds hpnInb
    exact Nat.ne_of_lt (hlive P.pnTruncBlock blk hblk)
  have hframeNe : P.frameBlock ≠ m.next := by
    obtain ⟨blk, hblk, -⟩ := wal_inBounds hframeInb
    exact Nat.ne_of_lt (hlive P.frameBlock blk hblk)
  have hdataNe : P.dataBlock ≠ m.next := by
    obtain ⟨blk, hblk, -⟩ := wal_inBounds hdataInb
    exact Nat.ne_of_lt (hlive P.dataBlock blk hblk)
  have hszLoad₁ : m₁.load .u32 P.walBlock (P.walOff + 56) =
      .ok (.int ((decodeWalHeader f.wal).pageSize : Int)) := by
    rw [wal_load_blocks_eq (c := .u32) (o := P.walOff + 56)
      (hblocks P.walBlock hwalNe)]
    exact hszLoad
  have hpWal1 : (Env.update (walDecEnv
        (Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P)) P)
        "pgno" (.int ((beWordAt f.hdr 0 : Nat) : Int))) "pWal" =
      some (.ptr P.walBlock P.walOff) := by
    rw [show (Env.update (walDecEnv
        (Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P)) P)
        "pgno" (.int ((beWordAt f.hdr 0 : Nat) : Int))) "pWal" =
        (walDecEnv (Sealean.C.Source.bindParams walDecoderEmittedFunc.params
          (WalDecoderArgs P)) P) "pWal" from by simp [Env.update]]
    exact walDecEnv_pWal hpWal
  have htest2 := walDec_pageSizeTest_zero (p := walDecoderProg) (env := Env.update (walDecEnv
      (Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P)) P)
      "pgno" (.int ((beWordAt f.hdr 0 : Nat) : Int)))
      hpWal1 hszLoad₁ hsize
  have hrunAll : ∃ nf, SRunN (initState walDecoderEmittedFunc walDecoderProg
      (WalDecoderArgs P) m) nf (.ret (.int 0) m₁) := by
    rw [hinit]
    exact ⟨_, sRunN_append hdecl
      (sRunN_append hsaltRun (sRunN_append hrun (sRunN_append htest1 htest2)))⟩
  obtain ⟨nf, hrunAll⟩ := hrunAll
  have hpiEq : m₁.load .u32 P.piPageBlock P.piPageOff =
      m.load .u32 P.piPageBlock P.piPageOff :=
    wal_load_blocks_eq (hblocks P.piPageBlock hpiNe)
  have hpnEq : m₁.load .u32 P.pnTruncBlock P.pnTruncOff =
      m.load .u32 P.pnTruncBlock P.pnTruncOff :=
    wal_load_blocks_eq (hblocks P.pnTruncBlock hpnNe)
  have hw96 : m₁.load .u32 P.walBlock (P.walOff + 96) =
      .ok (.int (previous.a : Int)) := by
    rw [wal_load_blocks_eq (c := .u32) (o := P.walOff + 96)
      (hblocks P.walBlock hwalNe)]
    exact hprevA
  have hw100 : m₁.load .u32 P.walBlock (P.walOff + 100) =
      .ok (.int (previous.b : Int)) := by
    rw [wal_load_blocks_eq (c := .u32) (o := P.walOff + 100)
      (hblocks P.walBlock hwalNe)]
    exact hprevB
  exact ⟨m₁, SHaltsTo.ret hrunAll, hpiEq, hpnEq, hw96, hw100, hnext,
    walDecoderFrame_one hlive hnext hblocks hnew,
    (fun j hj => wal_cell_blocks_eq (hblocks P.frameBlock hframeNe)),
    (fun j hj => wal_cell_blocks_eq (hblocks P.dataBlock hdataNe))⟩

/-! ## The selector stage -/

/-- `base->f` on a non-variable base. -/
theorem evalExpr_fieldLoad_of {env : Env} {m : Mem} {base : SExpr}
    {b : Block} {o off : Nat} {fname : String} {t' : STy} {c : Chunk} {v : Val}
    (h : Sealean.C.Source.evalExpr env m base = .ok (.ptr b o))
    (hc : Chunk.ofTy? t'.target = some c)
    (hload : m.load c b (o + off) = .ok v) :
    Sealean.C.Source.evalExpr env m (.fieldLoad base fname off t') = .ok v := by
  show (match Sealean.C.Source.evalExpr env m base with
    | Except.error f => Except.error f
    | Except.ok v => match v with
        | Val.ptr b' o' => match Chunk.ofTy? t'.target with
            | none => Except.error Fault.badChunk
            | some c' => m.load c' b' (o' + off)
        | _ => Except.error Fault.undefinedValue) = .ok v
  rw [h]
  dsimp only
  rw [hc]
  exact hload

/-- The `u8`-to-`int` conversion is the identity on a byte value. -/
theorem castVal_u8_int_self {a : Int} (h0 : 0 ≤ a) (h1 : a < 256) :
    castVal .u8 .int (.int a) = .ok (.int a) := by
  have h : Val.normalize 32 (Val.normalize 8 a) = a := by
    simp only [Val.normalize]
    rw [Int.emod_eq_of_lt h0 (by omega), Int.emod_eq_of_lt h0 (by omega)]
  show Except.ok (Val.int (Val.normalize 32 (Val.normalize 8 a))) = Except.ok (Val.int a)
  rw [h]

/-- `pWal->hdr.bigEndCksum` loads the selector byte at `walOff + 85`. -/
theorem walEval_bigEnd {P : WalDecoderPointers} {order : ByteOrder}
    {previous : Checksum} {f : Frame} {m : Mem} {env : Env}
    (h : WalDecoderAdmitted P order previous f m)
    (hpWal : env "pWal" = some (.ptr P.walBlock P.walOff)) :
    Sealean.C.Source.evalExpr env m walBigEnd =
      .ok (.int (if order = .little then 0 else 1)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbigEnd, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := h
  have h1 : Sealean.C.Source.evalExpr env m walHdrPtr =
      .ok (.ptr P.walBlock (P.walOff + 72)) := walEval_hdrPtr hpWal
  unfold walBigEnd
  refine evalExpr_fieldLoad_of (b := P.walBlock) (o := P.walOff + 72)
    (off := 13) (c := .u8) h1 (by decide) ?_
  simpa [Nat.add_assoc] using hbigEnd

/-- The selector assignment's condition value. -/
theorem walEval_nativeCond {P : WalDecoderPointers} {order : ByteOrder}
    {previous : Checksum} {f : Frame} {m : Mem} {env : Env}
    (h : WalDecoderAdmitted P order previous f m)
    (hpWal : env "pWal" = some (.ptr P.walBlock P.walOff)) :
    Sealean.C.Source.evalExpr env m (.cmp .eq walBigEnd (.num 0 .int)) =
      .ok (.int (if order = .little then 1 else 0)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbigEnd, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := h
  have h1 : Sealean.C.Source.evalExpr env m walHdrPtr =
      .ok (.ptr P.walBlock (P.walOff + 72)) := walEval_hdrPtr hpWal
  cases order with
  | little =>
      have hc : castVal .u8 .int (.int 0) = .ok (.int 0) :=
        castVal_u8_int_self (by decide) (by decide)
      change Sealean.C.Source.evalExpr env m
        (.cmp .eq (.fieldLoad walHdrPtr "bigEndCksum" 13 .u8) (.num 0 .int)) =
        .ok (.int 1)
      simp [Sealean.C.Source.evalExpr, h1, hbigEnd, Chunk.ofTy?, STy.target,
        Nat.add_assoc, hc, castVal_int_zero, Val.compare, cmpOpToVal,
        STy.usualConversion, STy.usualArith, STy.promote, STy.rank,
        STy.isIntegral, STy.isSigned, SExpr.ty]
  | big =>
      have hc : castVal .u8 .int (.int 1) = .ok (.int 1) :=
        castVal_u8_int_self (by decide) (by decide)
      change Sealean.C.Source.evalExpr env m
        (.cmp .eq (.fieldLoad walHdrPtr "bigEndCksum" 13 .u8) (.num 0 .int)) =
        .ok (.int 0)
      simp [Sealean.C.Source.evalExpr, h1, hbigEnd, Chunk.ofTy?, STy.target,
        Nat.add_assoc, hc, castVal_int_zero, Val.compare, cmpOpToVal,
        STy.usualConversion, STy.usualArith, STy.promote, STy.rank,
        STy.isIntegral, STy.isSigned, SExpr.ty]

/-- The selector assignment: `nativeCksum` becomes `(bigEndCksum == 0)`, i.e.
one exactly for the little-endian magic. -/
theorem walDec_nativeRun {P : WalDecoderPointers} {order : ByteOrder}
    {previous : Checksum} {f : Frame} {m : Mem} {env : Env} {p : Program}
    {K : SCont}
    (hAdm : WalDecoderAdmitted P order previous f m)
    (hpWal : env "pWal" = some (.ptr P.walBlock P.walOff)) :
    SRunN ⟨env, m, p, .int, walDecBodyPostPageSize, K⟩ 2
      (.step ⟨Env.update env "nativeCksum"
          (.int (if order = .little then 1 else 0)),
        m, p, .int, walDecBodyPostSelector, K⟩) := by
  have he := walEval_nativeCond hAdm hpWal
  have hc : castVal .int .int
      (.int (if order = .little then 1 else 0)) =
      .ok (.int (if order = .little then 1 else 0)) :=
    castVal_int_self (signedValue_small (by cases order <;> decide)
      (by cases order <;> decide)) (by cases order <;> decide)
      (by cases order <;> decide)
  exact SRunN.step SStep.seqStep
    (SRunN.step (SStep.assignLocal (v := .int (if order = .little then 1 else 0))
      (v' := .int (if order = .little then 1 else 0)) he hc SResume.seq)
      (SRunN.zero _))

/-! ## Cell preservation, fresh blocks and the late evaluation facts -/

/-- `WalDecoderFrame`'s cell clause, named so stages can compose it. -/
def WalDecCellsPres (P : WalDecoderPointers) (m m' : Mem) (ran : Bool) : Prop :=
  ∀ (b : Block) (j : Offset) (blk : Alloc), m.blocks b = some blk →
    (b ≠ P.piPageBlock ∨ j < P.piPageOff ∨ P.piPageOff + 4 ≤ j) →
    (b ≠ P.pnTruncBlock ∨ j < P.pnTruncOff ∨ P.pnTruncOff + 4 ≤ j) →
    (ran = false ∨ b ≠ P.walBlock ∨
      j < P.walOff + 96 ∨ P.walOff + 104 ≤ j) →
    m'.cell? b j = m.cell? b j

/-- The checksum frame is a cell-preservation fact with `ran = true`. -/
theorem WalDecCellsPres.of_outside {P : WalDecoderPointers} {m m' : Mem}
    (h : OutsideOutputFrame m m' P.walBlock (P.walOff + 96)) :
    WalDecCellsPres P m m' true := by
  intro b j blk _ _ _ hran
  rcases hran with hf | hw | hw | hw
  · cases hf
  · exact h b j (Or.inl hw)
  · exact h b j (Or.inr (Or.inl hw))
  · exact h b j (Or.inr (Or.inr (by omega)))

/-- A fresh allocation at `id` leaves the live cells of `m` unchanged. -/
theorem WalDecCellsPres.fresh {P : WalDecoderPointers} {m m' : Mem} {ran : Bool}
    {id : Block}
    (hblocks : ∀ b : Block, b ≠ id → m'.blocks b = m.blocks b)
    (hne : ∀ (b : Block) (blk : Alloc), m.blocks b = some blk → b ≠ id) :
    WalDecCellsPres P m m' ran := by
  intro b j blk hb _ _ _
  exact wal_cell_blocks_eq (hblocks b (hne b blk hb))

theorem WalDecCellsPres.trans {P : WalDecoderPointers} {m0 m1 m2 : Mem} {ran : Bool}
    (hpres : ∀ (b : Block) (blk : Alloc), m0.blocks b = some blk →
      ∃ blk', m1.blocks b = some blk')
    (h1 : WalDecCellsPres P m0 m1 ran) (h2 : WalDecCellsPres P m1 m2 ran) :
    WalDecCellsPres P m0 m2 ran := by
  intro b j blk hb hpi hpn hran
  obtain ⟨blk', hb'⟩ := hpres b blk hb
  rw [h2 b j blk' hb' hpi hpn hran, h1 b j blk hb hpi hpn hran]

/-- A `u32` store at one range leaves a live cell outside that range alone. -/
theorem walStoredU32_cell_other {m : Mem} {blk : Alloc} {b : Block}
    {o : Offset} {w : Int} {b' : Block} {j : Offset}
    (hblk : m.blocks b = some blk)
    (h : b' ≠ b ∨ j < o ∨ o + 4 ≤ j) :
    (walStoredU32 m blk b o w).cell? b' j = m.cell? b' j := by
  have hlen : (Chunk.encode .u32 (.int w)).length = 4 := by
    rw [Sealean.C.Source.Fragment.frag_chunk_encode_length .u32 (.int w)]
    rw [Chunk.size_u32]
  by_cases hb : b' = b
  · have hblk2 : m.blocks b = some blk := hblk
    have hnot : ¬ (o ≤ j ∧ j < o + (Chunk.encode .u32 (.int w)).length) := by
      rcases h with h | h | h
      · exact absurd hb h
      · intro hc
        exact absurd hc.1 (Nat.not_le.mpr h)
      · intro hc
        have hlt : j < o + 4 := by rw [hlen] at hc; exact hc.2
        exact absurd hlt (Nat.not_lt.mpr h)
    by_cases hj : j < blk.size
    · have h1 : (walStoredU32 m blk b o w).cell? b' j =
          some ((blk.writeRange o (Chunk.encode .u32 (.int w))).data j) := by
        rw [hb]
        simp [Mem.cell?, walStoredU32, hblk2, hj, Alloc.writeRange_size]
      have h2 : m.cell? b' j = some (blk.data j) := by
        rw [hb]
        simp [Mem.cell?, hblk2, hj]
      rw [h1, h2, Alloc.writeRange_out _ _ _ hnot]
    · have h1 : (walStoredU32 m blk b o w).cell? b' j = none := by
        rw [hb]
        simp [Mem.cell?, walStoredU32, hblk2, hj, Alloc.writeRange_size]
      have h2 : m.cell? b' j = none := by
        rw [hb]
        simp [Mem.cell?, hblk2, hj]
      rw [h1, h2]
  · have hb' : (walStoredU32 m blk b o w).blocks b' = m.blocks b' := by
      simp [walStoredU32, hb]
    exact wal_cell_blocks_eq hb'

/-- The `*piPage` store, as a cell-preservation step. -/
theorem WalDecCellsPres.piPageStore {P : WalDecoderPointers} {m m' : Mem}
    {ran : Bool} {blk : Alloc} {w : Int}
    (hblk : m.blocks P.piPageBlock = some blk)
    (hstore : m' = walStoredU32 m blk P.piPageBlock P.piPageOff w) :
    WalDecCellsPres P m m' ran := by
  subst hstore
  intro b j blk' _ hpi _ _
  exact walStoredU32_cell_other hblk hpi

/-- The `*pnTruncate` store, as a cell-preservation step. -/
theorem WalDecCellsPres.pnTruncStore {P : WalDecoderPointers} {m m' : Mem}
    {ran : Bool} {blk : Alloc} {w : Int}
    (hblk : m.blocks P.pnTruncBlock = some blk)
    (hstore : m' = walStoredU32 m blk P.pnTruncBlock P.pnTruncOff w) :
    WalDecCellsPres P m m' ran := by
  subst hstore
  intro b j blk' _ _ hpn _
  exact walStoredU32_cell_other hblk hpn

/-- A `DisjointRanges` fact excludes a point of its first range from the
second. -/
theorem DisjointRanges.not_mem_left {b o n b' o' n' : Nat}
    (h : DisjointRanges b o n b' o' n') {j : Offset}
    (hj : o ≤ j ∧ j < o + n) :
    b ≠ b' ∨ j < o' ∨ o' + n' ≤ j := by
  by_cases hbb : b = b'
  · unfold DisjointRanges at h
    rcases h with h0 | h0 | h0 | h0 | h0
    · exfalso
      exact absurd (by simpa [h0] using hj.2) (Nat.not_lt.mpr hj.1)
    · right
      by_cases hjo : j < o'
      · exact Or.inl hjo
      · exact Or.inr (by simpa [h0] using Nat.le_of_not_lt hjo)
    · exact absurd hbb h0
    · exact Or.inr (Or.inl (Nat.lt_of_lt_of_le hj.2 h0))
    · exact Or.inr (Or.inr (Nat.le_trans h0 hj.1))
  · exact Or.inl hbb

/-- A `DisjointRanges` fact excludes a point of its second range from the
first. -/
theorem DisjointRanges.not_mem_right {b o n b' o' n' : Nat}
    (h : DisjointRanges b o n b' o' n') {j : Offset}
    (hj : o' ≤ j ∧ j < o' + n') :
    b ≠ b' ∨ j < o ∨ o + n ≤ j := by
  by_cases hbb : b = b'
  · unfold DisjointRanges at h
    rcases h with h0 | h0 | h0 | h0 | h0
    · right
      by_cases hjo : j < o
      · exact Or.inl hjo
      · exact Or.inr (by simpa [h0] using Nat.le_of_not_lt hjo)
    · exfalso
      exact absurd (by simpa [h0] using hj.2) (Nat.not_lt.mpr hj.1)
    · exact absurd hbb h0
    · exact Or.inr (Or.inr (Nat.le_trans h0 hj.1))
    · exact Or.inr (Or.inl (Nat.lt_of_lt_of_le hj.2 h0))
  · exact Or.inl hbb

/-- A store preserves the live-block set. -/
theorem store_blocks_live {m m' : Mem} {c : Chunk} {b : Block} {o : Offset}
    {v : Val} (h : m.store c b o v = .ok m') :
    ∀ b' : Block, m'.blocks b' = none ↔ m.blocks b' = none := by
  obtain ⟨blk, hblk, hnext, hblocks⟩ := store_ok_shape h
  intro b'
  rw [hblocks]
  by_cases hbb : b' = b
  · subst hbb; simp [hblk]
  · simp [hbb]

/-- Every block live in `m` but not in `m0` is a four-byte cell. -/
def Fresh4 (m0 m : Mem) : Prop :=
  ∀ (b : Block) (blk : Alloc), m0.blocks b = none → m.blocks b = some blk →
    blk.size = 4

theorem Fresh4.refl (m : Mem) : Fresh4 m m := by
  intro b blk hnone hsome
  rw [hnone] at hsome
  cases hsome

theorem Fresh4.alloc {m0 m m' : Mem} {id : Block} {blk : Alloc}
    (h : Fresh4 m0 m)
    (hother : ∀ b : Block, b ≠ id → m'.blocks b = m.blocks b)
    (hnew : m'.blocks id = some blk) (hsize : blk.size = 4) :
    Fresh4 m0 m' := by
  intro b blk' hnone hsome
  by_cases hb : b = id
  · subst hb
    have hbeq : blk' = blk := by
      rw [hnew] at hsome
      exact (Option.some.inj hsome).symm
    rw [hbeq]; exact hsize
  · rw [hother b hb] at hsome
    exact h b blk' hnone hsome

theorem Fresh4.pres {m0 m m' : Mem} (h : Fresh4 m0 m)
    (hpres : ∀ b : Block, m'.blocks b = none ↔ m.blocks b = none)
    (hsize : ∀ (b : Block) (blk : Alloc), m.blocks b = some blk →
      ∃ blk', m'.blocks b = some blk' ∧ blk'.size = blk.size) :
    Fresh4 m0 m' := by
  intro b blk hnone hsome
  have hne : m.blocks b ≠ none := by
    intro hmn
    have h' := (hpres b).mpr hmn
    rw [hsome] at h'
    cases h'
  obtain ⟨blk', hsome'⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨blk'', hsome'', hsz''⟩ := hsize b blk' hsome'
  rw [hsome''] at hsome
  have hblk : blk = blk'' := (Option.some.inj hsome).symm
  rw [hblk, hsz'']
  exact h b blk' hnone hsome'

/-- The guards' three consequences. -/
theorem guardsHold_parts {f : Frame} (h : guardsHold f = true) :
    walSaltBytes f = frameSaltBytes f ∧
      (decodeFrameHeader f.hdr).pageNo ≠ 0 ∧
      (decodeWalHeader f.wal).pageSize ≠ 0 := by
  unfold guardsHold formatGuards contextPageSizeGuard at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨beq_iff_eq.mp h.1.1, bne_iff_ne.mp h.1.2, bne_iff_ne.mp h.2⟩

/-- `aCksum[0]` reads the `u32` at the pointer. -/
theorem walEval_acksWord_zero {env : Env} {m : Mem} {b : Block} {o : Offset}
    {v : Int}
    (hx : env "aCksum" = some (.ptr b o))
    (hload : m.load .u32 b o = .ok (.int v)) :
    Sealean.C.Source.evalExpr env m (walAcksumWord 0) = .ok (.int v) := by
  obtain ⟨blk, hblk, hb⟩ := wal_load_blocks hload
  have ho : o ≤ blk.size := by
    have hb' : o + 4 ≤ blk.size := by simpa [Chunk.size_u32] using hb
    exact Nat.le_trans (Nat.le_add_right o 4) hb'
  simp only [walAcksumWord, Sealean.C.Source.evalExpr, hx]
  rw [show ((SExpr.num 0 STy.int).ty.target.interpret ((0 : Nat) : Int) *
      ↑STy.u32.target.sizeOf) = (0 : Int) by decide]
  rw [ptrAdd_zero hblk ho]
  simp [Chunk.ofTy?, STy.target, hload]

/-- `aCksum[1]` reads the `u32` one element past the pointer. -/
theorem walEval_acksWord_one {env : Env} {m : Mem} {b : Block} {o : Offset}
    {v : Int}
    (hx : env "aCksum" = some (.ptr b o))
    (hload : m.load .u32 b (o + 4) = .ok (.int v)) :
    Sealean.C.Source.evalExpr env m (walAcksumWord 1) = .ok (.int v) := by
  obtain ⟨blk, hblk, hb⟩ := wal_load_blocks hload
  have ho : o + 4 ≤ blk.size := by
    have hb' : o + 4 + 4 ≤ blk.size := by simpa [Chunk.size_u32] using hb
    exact Nat.le_trans (Nat.le_add_right (o + 4) 4) hb'
  simp only [walAcksumWord, Sealean.C.Source.evalExpr, hx]
  rw [show ((SExpr.num 1 STy.int).ty.target.interpret ((1 : Nat) : Int) *
      ↑STy.u32.target.sizeOf) = (((4 : Nat) : Int)) by decide]
  rw [ptrAdd_nat hblk ho]
  simp [Chunk.ofTy?, STy.target, hload]

/-- The store address `*p = v` at index zero. -/
theorem walEvalAddr_index_zero {env : Env} {m : Mem} {blk : Alloc}
    {b : Block} {o : Offset} {x : VarName}
    (hx : env x = some (.ptr b o)) (hblk : m.blocks b = some blk)
    (hb : o + 4 ≤ blk.size) :
    Sealean.C.Source.evalAddr env m
      (.index (.var x (.ptr .u32)) (.num 0 .int) .u32) = .ok (b, o) := by
  unfold Sealean.C.Source.evalAddr
  simp only [Sealean.C.Source.evalExpr, hx]
  simp [SExpr.ty, STy.target, Ty.isSigned, Ty.sizeOf, Ty.interpret,
    Val.signedValue, Val.normalize, Ty.bitWidth]
  unfold Mem.ptrAdd
  dsimp only
  rw [if_neg (by omega : ¬ (o : Int) + 0 < 0)]
  rw [hblk]
  dsimp only
  simp only [Int.add_zero]
  rw [Int.toNat_natCast]
  have ho : o ≤ blk.size := Nat.le_trans (Nat.le_add_right o 4) hb
  rw [ite_eq_left ho]

/-- The stored pair's word-A condition. -/
theorem walEval_mismatchCondA {P : WalDecoderPointers}
    {f : Frame} {m : Mem} {env : Env} {candA : Nat}
    (haCksum : env "aCksum" = some (.ptr P.walBlock (P.walOff + 96)))
    (hcandA : m.load .u32 P.walBlock (P.walOff + 96) = .ok (.int (candA : Int)))
    (htmp2 : env "tmp2" = some (.int ((beWordAt f.hdr 16 : Nat) : Int)))
    (hbnd : candA < 2 ^ 32) :
    Sealean.C.Source.evalCond env m
      (.cmp .ne (walAcksumWord 0) (.var "tmp2" .u32)) =
      .ok (candA ≠ (decodeFrameHeader f.hdr).checksum.a) := by
  have heL : Sealean.C.Source.evalExpr env m (walAcksumWord 0) =
      .ok (.int (candA : Int)) :=
    walEval_acksWord_zero haCksum hcandA
  have heR : Sealean.C.Source.evalExpr env m (.var "tmp2" .u32) =
      .ok (.int ((beWordAt f.hdr 16 : Nat) : Int)) := walEvalVar htmp2
  have hcL : castVal .u32 .u32 (.int (candA : Int)) = .ok (.int (candA : Int)) :=
    castVal_u32_self (Int.natCast_nonneg _) (by
      have hpow : ((2 : Int) ^ 32) = ((2 ^ 32 : Nat) : Int) := by decide
      rw [hpow]; exact Int.ofNat_lt.mpr hbnd)
  have hcR : castVal .u32 .u32 (.int ((beWordAt f.hdr 16 : Nat) : Int)) =
      .ok (.int ((beWordAt f.hdr 16 : Nat) : Int)) :=
    castVal_u32_self (Int.natCast_nonneg _) (by
      have hlt : beWordAt f.hdr 16 < 2 ^ 32 := by
        unfold beWordAt; simpa using beWord_lt (f.hdr.drop 16)
      have hpow : ((2 : Int) ^ 32) = ((2 ^ 32 : Nat) : Int) := by decide
      rw [hpow]; exact Int.ofNat_lt.mpr hlt)
  have hgoal : Sealean.C.Source.evalExpr env m
      (.cmp .ne (walAcksumWord 0) (.var "tmp2" .u32)) =
      .ok (.int (if decide ((candA : Int) ≠ ((beWordAt f.hdr 16 : Nat) : Int))
        then 1 else 0)) := by
    show (match STy.usualConversion (walAcksumWord 0).ty (SExpr.var "tmp2" STy.u32).ty with
      | none => Except.error Fault.undefinedValue
      | some tc =>
          match Sealean.C.Source.evalExpr env m (walAcksumWord 0) with
          | Except.error f => Except.error f
          | Except.ok va =>
              match Sealean.C.Source.evalExpr env m (SExpr.var "tmp2" STy.u32) with
              | Except.error f => Except.error f
              | Except.ok vb =>
                  match castVal (walAcksumWord 0).ty tc va,
                      castVal (SExpr.var "tmp2" STy.u32).ty tc vb with
                  | Except.ok va', Except.ok vb' => Val.compare tc.target (cmpOpToVal SCmpOp.ne) va' vb'
                  | Except.error f, _ => Except.error f
                  | _, Except.error f => Except.error f) = _
    rw [show (walAcksumWord 0).ty = .u32 from rfl,
        show (SExpr.var "tmp2" STy.u32).ty = .u32 from rfl,
        show STy.usualConversion .u32 .u32 = some .u32 from rfl]
    simp only [heL, heR, hcL, hcR, Val.compare, cmpOpToVal]
    rfl
  rw [Sealean.C.Source.evalCond, hgoal]
  simp only [Val.truthy]
  congr 1
  rw [decide_eq_decide]
  by_cases hX : (candA : Int) ≠ ((beWordAt f.hdr 16 : Nat) : Int)
  · have hY : candA ≠ (decodeFrameHeader f.hdr).checksum.a := by
      simpa [show (decodeFrameHeader f.hdr).checksum.a = beWordAt f.hdr 16 from rfl,
        Int.ofNat_inj] using hX
    simp [hX, hY]
  · have hY : ¬ (candA ≠ (decodeFrameHeader f.hdr).checksum.a) := by
      simpa [show (decodeFrameHeader f.hdr).checksum.a = beWordAt f.hdr 16 from rfl,
        Int.ofNat_inj] using hX
    simp [hX, hY]

/-- The stored pair's word-B condition. -/
theorem walEval_mismatchCondB {P : WalDecoderPointers}
    {f : Frame} {m : Mem} {env : Env} {candB : Nat}
    (haCksum : env "aCksum" = some (.ptr P.walBlock (P.walOff + 96)))
    (hcandB : m.load .u32 P.walBlock (P.walOff + 100) = .ok (.int (candB : Int)))
    (htmp : env "tmp" = some (.int ((beWordAt f.hdr 20 : Nat) : Int)))
    (hbnd : candB < 2 ^ 32) :
    Sealean.C.Source.evalCond env m
      (.cmp .ne (walAcksumWord 1) (.var "tmp" .u32)) =
      .ok (candB ≠ (decodeFrameHeader f.hdr).checksum.b) := by
  have hcandB' : m.load .u32 P.walBlock (P.walOff + 96 + 4) =
      .ok (.int (candB : Int)) := by
    have hoff : P.walOff + 96 + 4 = P.walOff + 100 := by rw [Nat.add_assoc]
    rw [hoff]; exact hcandB
  have heL : Sealean.C.Source.evalExpr env m (walAcksumWord 1) =
      .ok (.int (candB : Int)) :=
    walEval_acksWord_one haCksum hcandB'
  have heR : Sealean.C.Source.evalExpr env m (.var "tmp" .u32) =
      .ok (.int ((beWordAt f.hdr 20 : Nat) : Int)) := walEvalVar htmp
  have hcL : castVal .u32 .u32 (.int (candB : Int)) = .ok (.int (candB : Int)) :=
    castVal_u32_self (Int.natCast_nonneg _) (by
      have hpow : ((2 : Int) ^ 32) = ((2 ^ 32 : Nat) : Int) := by decide
      rw [hpow]; exact Int.ofNat_lt.mpr hbnd)
  have hcR : castVal .u32 .u32 (.int ((beWordAt f.hdr 20 : Nat) : Int)) =
      .ok (.int ((beWordAt f.hdr 20 : Nat) : Int)) :=
    castVal_u32_self (Int.natCast_nonneg _) (by
      have hlt : beWordAt f.hdr 20 < 2 ^ 32 := by
        unfold beWordAt; simpa using beWord_lt (f.hdr.drop 20)
      have hpow : ((2 : Int) ^ 32) = ((2 ^ 32 : Nat) : Int) := by decide
      rw [hpow]; exact Int.ofNat_lt.mpr hlt)
  have hgoal : Sealean.C.Source.evalExpr env m
      (.cmp .ne (walAcksumWord 1) (.var "tmp" .u32)) =
      .ok (.int (if decide ((candB : Int) ≠ ((beWordAt f.hdr 20 : Nat) : Int))
        then 1 else 0)) := by
    show (match STy.usualConversion (walAcksumWord 1).ty (SExpr.var "tmp" STy.u32).ty with
      | none => Except.error Fault.undefinedValue
      | some tc =>
          match Sealean.C.Source.evalExpr env m (walAcksumWord 1) with
          | Except.error f => Except.error f
          | Except.ok va =>
              match Sealean.C.Source.evalExpr env m (SExpr.var "tmp" STy.u32) with
              | Except.error f => Except.error f
              | Except.ok vb =>
                  match castVal (walAcksumWord 1).ty tc va,
                      castVal (SExpr.var "tmp" STy.u32).ty tc vb with
                  | Except.ok va', Except.ok vb' => Val.compare tc.target (cmpOpToVal SCmpOp.ne) va' vb'
                  | Except.error f, _ => Except.error f
                  | _, Except.error f => Except.error f) = _
    rw [show (walAcksumWord 1).ty = .u32 from rfl,
        show (SExpr.var "tmp" STy.u32).ty = .u32 from rfl,
        show STy.usualConversion .u32 .u32 = some .u32 from rfl]
    simp only [heL, heR, hcL, hcR, Val.compare, cmpOpToVal]
    rfl
  rw [Sealean.C.Source.evalCond, hgoal]
  simp only [Val.truthy]
  congr 1
  rw [decide_eq_decide]
  by_cases hX : (candB : Int) ≠ ((beWordAt f.hdr 20 : Nat) : Int)
  · have hY : candB ≠ (decodeFrameHeader f.hdr).checksum.b := by
      simpa [show (decodeFrameHeader f.hdr).checksum.b = beWordAt f.hdr 20 from rfl,
        Int.ofNat_inj] using hX
    simp [hX, hY]
  · have hY : ¬ (candB ≠ (decodeFrameHeader f.hdr).checksum.b) := by
      simpa [show (decodeFrameHeader f.hdr).checksum.b = beWordAt f.hdr 20 from rfl,
        Int.ofNat_inj] using hX
    simp [hX, hY]

/-- A `u32` store preserves the live-block set and the extents of the blocks
it leaves in place. -/
theorem walStoredU32_pres {m : Mem} {blk : Alloc} {b : Block} {o : Offset} {w : Int}
    (hblk : m.blocks b = some blk) :
    (∀ b', (walStoredU32 m blk b o w).blocks b' = none ↔ m.blocks b' = none) ∧
    (∀ (b' : Block) (blk' : Alloc), m.blocks b' = some blk' →
      ∃ blk'', (walStoredU32 m blk b o w).blocks b' = some blk'' ∧
        blk''.size = blk'.size) := by
  have hblocks : ∀ x, (walStoredU32 m blk b o w).blocks x =
      if x = b then some (blk.writeRange o (Chunk.encode .u32 (.int w))) else m.blocks x :=
    fun x => rfl
  constructor
  · intro b'
    rw [hblocks]
    by_cases hb : b' = b
    · subst hb; simp [hblk]
    · simp [hb]
  · intro b' blk' hb'
    by_cases hbb : b' = b
    · subst hbb
      have hbk : blk' = blk := Option.some.inj (hb'.symm.trans hblk)
      refine ⟨blk.writeRange o (Chunk.encode .u32 (.int w)), by simp [walStoredU32], ?_⟩
      rw [Alloc.writeRange_size, hbk]
    · rw [hblocks]; simp only [if_neg hbb]
      exact ⟨blk', hb', rfl⟩

/-- A `u32` load inside a block reads the same after a `u32` store at a
disjoint range of the same block, and is untouched at another block. -/
theorem walStoredU32_load_other {m : Mem} {blk : Alloc} {b : Block}
    {o : Offset} {w : Int} {b' : Block} {o' : Offset}
    (hblk : m.blocks b = some blk)
    (hbound : b' ≠ b ∨ o' + 4 ≤ blk.size) (halign : b' ≠ b ∨ o' % 4 = 0)
    (h : b' ≠ b ∨ o' + 4 ≤ o ∨ o + 4 ≤ o') :
    (walStoredU32 m blk b o w).load .u32 b' o' = m.load .u32 b' o' := by
  by_cases hb : b' = b
  · subst hb
    have hbnd : o' + 4 ≤ blk.size := hbound.resolve_left (by intro hh; exact hh rfl)
    have hal : o' % 4 = 0 := halign.resolve_left (by intro hh; exact hh rfl)
    rcases h with h | h | h
    · exact absurd rfl h
    · exact wal_load_stored_out hblk hbnd hal (Or.inl h)
    · exact wal_load_stored_out hblk hbnd hal (Or.inr h)
  · have hbb : (walStoredU32 m blk b o w).blocks b' = m.blocks b' := by
      simp [walStoredU32, hb]
    exact wal_load_blocks_eq hbb

/-- A `u32` load clear of the checksum output reads the same on both sides. -/
theorem walLoad4_outside {P : WalDecoderPointers} {m m' : Mem} {b : Block}
    {o : Offset} {blk : Alloc}
    (hout : OutsideOutputFrame m m' P.walBlock (P.walOff + 96))
    (hmeta : OldMeta m m')
    (hlive : ∀ (c : Block) (blk : Alloc), m.blocks c = some blk → c < m.next)
    (hd : DisjointRanges b o 4 P.walBlock P.walOff 144)
    (hblk : m.blocks b = some blk) (hbound : o + 4 ≤ blk.size) :
    m'.load .u32 b o = m.load .u32 b o := by
  obtain ⟨blk', hblk', hsize', -⟩ := hmeta.2 b blk hblk (hlive b blk hblk)
  refine load_u32_congr hblk hblk' hsize' ?_
  intro i hi
  have hlt : o + i < blk.size :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi o) hbound
  have hlt' : o + i < blk'.size := by rw [hsize']; exact hlt
  have hdis : b ≠ P.walBlock ∨ o + i < P.walOff + 96 ∨
      P.walOff + 96 + 8 ≤ o + i := by
    rcases DisjointRanges.not_mem_left hd
      ⟨Nat.le_add_right o i, Nat.add_lt_add_left hi o⟩ with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Nat.lt_of_lt_of_le h (Nat.le_add_right P.walOff 96)))
    · have h104 : P.walOff + 104 ≤ o + i :=
        Nat.le_trans (Nat.add_le_add_left (by decide : 104 ≤ 144) P.walOff) h
      have heq : P.walOff + 96 + 8 = P.walOff + 104 := by rw [Nat.add_assoc]
      exact Or.inr (Or.inr (heq ▸ h104))
  have hcell := hout b (o + i) hdis
  have h1 : m'.cell? b (o + i) = some (blk'.data (o + i)) := by
    simp [Mem.cell?, hblk', hlt']
  have h2 : m.cell? b (o + i) = some (blk.data (o + i)) := by
    simp [Mem.cell?, hblk, hlt]
  rw [h1, h2] at hcell
  exact Option.some.inj hcell

/-- The frame cells clear of the checksum output read the same on both sides. -/
theorem walFrame_cell_preserved {P : WalDecoderPointers} {f : Frame} {m m' : Mem}
    (hout : OutsideOutputFrame m m' P.walBlock (P.walOff + 96))
    (hd : DisjointRanges P.walBlock P.walOff 144 P.frameBlock P.frameOff 24) :
    (∀ j, j < 24 → m.cell? P.frameBlock (P.frameOff + j) =
      some (.byte (f.hdr.getD j 0))) →
    ∀ j, j < 24 → m'.cell? P.frameBlock (P.frameOff + j) =
      some (.byte (f.hdr.getD j 0)) := by
  intro hcells j hj
  rw [show m'.cell? P.frameBlock (P.frameOff + j) =
      m.cell? P.frameBlock (P.frameOff + j) from ?_]
  · exact hcells j hj
  · by_cases hbb : P.frameBlock = P.walBlock
    · rw [hbb] at ⊢
      apply hout
      unfold DisjointRanges at hd
      rcases hd with h0 | h0 | h0 | h0 | h0
      · exact absurd h0 (by decide)
      · exact absurd h0 (by decide)
      · exact absurd hbb.symm h0
      · have h1 : P.walOff + 104 ≤ P.frameOff :=
          Nat.le_trans (Nat.add_le_add_left (by decide : 104 ≤ 144) P.walOff) h0
        have h2 : P.frameOff ≤ P.frameOff + j := Nat.le_add_right _ _
        have h3 : P.walOff + 96 + 8 = P.walOff + 104 := by rw [Nat.add_assoc]
        exact Or.inr (Or.inr (h3 ▸ Nat.le_trans h1 h2))
      · have h1 : P.frameOff + j < P.frameOff + 24 := Nat.add_lt_add_left hj P.frameOff
        have h2 : P.frameOff + 24 ≤ P.walOff := h0
        have h3 : P.walOff ≤ P.walOff + 96 := Nat.le_add_right _ _
        exact Or.inr (Or.inl (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1 h2) h3))
    · exact hout _ _ (Or.inl hbb)

/-- The page cells clear of the checksum output read the same on both sides. -/
theorem walPage_cell_preserved {P : WalDecoderPointers} {f : Frame} {m m' : Mem}
    (hout : OutsideOutputFrame m m' P.walBlock (P.walOff + 96))
    (hd : DisjointRanges P.walBlock P.walOff 144 P.dataBlock P.dataOff f.page.length) :
    (∀ j, j < f.page.length → m.cell? P.dataBlock (P.dataOff + j) =
      some (.byte (f.page.getD j 0))) →
    ∀ j, j < f.page.length → m'.cell? P.dataBlock (P.dataOff + j) =
      some (.byte (f.page.getD j 0)) := by
  intro hcells j hj
  rw [show m'.cell? P.dataBlock (P.dataOff + j) =
      m.cell? P.dataBlock (P.dataOff + j) from ?_]
  · exact hcells j hj
  · by_cases hbb : P.dataBlock = P.walBlock
    · rw [hbb] at ⊢
      apply hout
      unfold DisjointRanges at hd
      rcases hd with h0 | h0 | h0 | h0 | h0
      · exact absurd h0 (by decide)
      · exact absurd h0 (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le j) hj))
      · exact absurd hbb.symm h0
      · have h1 : P.walOff + 104 ≤ P.dataOff :=
          Nat.le_trans (Nat.add_le_add_left (by decide : 104 ≤ 144) P.walOff) h0
        have h2 : P.dataOff ≤ P.dataOff + j := Nat.le_add_right _ _
        have h3 : P.walOff + 96 + 8 = P.walOff + 104 := by rw [Nat.add_assoc]
        exact Or.inr (Or.inr (h3 ▸ Nat.le_trans h1 h2))
      · have h1 : P.dataOff + j < P.dataOff + f.page.length :=
          Nat.add_lt_add_left hj P.dataOff
        have h2 : P.dataOff + f.page.length ≤ P.walOff := h0
        have h3 : P.walOff ≤ P.walOff + 96 := Nat.le_add_right _ _
        exact Or.inr (Or.inl (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1 h2) h3))
    · exact hout _ _ (Or.inl hbb)

/-- One four-byte allocation at the fresh identity keeps the admission. -/
theorem WalDecoderAdmitted.alloc {P : WalDecoderPointers} {order : ByteOrder}
    {previous : Checksum} {f : Frame} {m m' : Mem} {blk : Alloc}
    (h : WalDecoderAdmitted P order previous f m)
    (hnext : m'.next = m.next + 1)
    (hblocks : ∀ b : Block, b ≠ m.next → m'.blocks b = m.blocks b)
    (hnew : m'.blocks m.next = some blk) (hsize : blk.size = 4) :
    WalDecoderAdmitted P order previous f m' := by
  have hadm : WalDecoderAdmitted P order previous f m := h
  obtain ⟨hwalLen, hmagic, hhdrLen, hpageEq, hpageHelper, hfresh, hlive, hwalNe0,
    hpiNe0, hpnNe0, hdataNe0, hframeNe0, hwalInb, hwalAl, hszLoad, hbigEnd,
    hsaltCells, hprevA, hprevB, hprevAlt, hprevBlt, hwalWr, hframeInb, hframeAl,
    hframeCells, hdataInb, hdataAl, hdataCells, hpiInb, hpiWr, hpiAl, hpnInb,
    hpnWr, hpnAl, hdisjPiPn, hdisjPiWal, hdisjPnWal, hdisjPiFrame, hdisjPnFrame,
    hdisjPiData, hdisjPnData, hdisjWalFrame, hdisjWalData⟩ := hadm
  have hBne : ∀ (b : Block) (o n : Nat), m.inBounds b o n = true → b ≠ m.next := by
    intro b o n hb
    obtain ⟨blk0, hblk0, -⟩ := wal_inBounds hb
    exact Nat.ne_of_lt (hlive b blk0 hblk0)
  have hwalBne : P.walBlock ≠ m.next := hBne P.walBlock P.walOff 144 hwalInb
  have hpiBne : P.piPageBlock ≠ m.next := hBne P.piPageBlock P.piPageOff 4 hpiInb
  have hpnBne : P.pnTruncBlock ≠ m.next := hBne P.pnTruncBlock P.pnTruncOff 4 hpnInb
  have hframeBne : P.frameBlock ≠ m.next := hBne P.frameBlock P.frameOff 24 hframeInb
  have hdataBne : P.dataBlock ≠ m.next := hBne P.dataBlock P.dataOff f.page.length hdataInb
  have hinbEq : ∀ (b : Block) (o n : Nat), b ≠ m.next →
      m'.inBounds b o n = m.inBounds b o n := by
    intro b o n hbne
    unfold Mem.inBounds
    rw [hblocks b hbne]
  have hwrEq : ∀ (b : Block) (o n : Nat), b ≠ m.next →
      m'.writable b o n = m.writable b o n := by
    intro b o n hbne
    unfold Mem.writable
    rw [hblocks b hbne]
  have hloadEq : ∀ (b : Block) (c : Chunk) (o : Offset), b ≠ m.next →
      m'.load c b o = m.load c b o := by
    intro b c o hbne
    unfold Mem.load
    rw [hblocks b hbne]
  have hcellEq : ∀ (b : Block) (j : Offset), b ≠ m.next →
      m'.cell? b j = m.cell? b j := by
    intro b j hbne
    unfold Mem.cell?
    rw [hblocks b hbne]
  have hnextNone : m'.blocks m'.next = none := by
    rw [hnext]
    rw [hblocks (m.next + 1) (Nat.succ_ne_self _)]
    cases hb : m.blocks (m.next + 1) with
    | none => rfl
    | some b => exact absurd (hlive _ b hb) (Nat.not_lt.mpr (Nat.le_succ _))
  refine ⟨hwalLen, hmagic, hhdrLen, hpageEq, hpageHelper, hnextNone, ?_, hwalNe0,
    hpiNe0, hpnNe0, hdataNe0, hframeNe0, ?_, hwalAl, ?_, ?_, ?_, ?_, ?_, hprevAlt,
    hprevBlt, ?_, ?_, hframeAl, ?_, ?_, hdataAl, ?_, ?_, ?_, hpiAl, ?_, ?_, hpnAl,
    hdisjPiPn, hdisjPiWal, hdisjPnWal, hdisjPiFrame, hdisjPnFrame, hdisjPiData,
    hdisjPnData, hdisjWalFrame, hdisjWalData⟩
  · intro b blk' hb'
    by_cases hb : b = m.next
    · subst hb
      rw [hnext]
      exact Nat.lt_succ_self _
    · rw [hblocks b hb] at hb'
      rw [hnext]
      exact Nat.lt_of_lt_of_le (hlive b blk' hb') (Nat.le_succ _)
  · rw [hinbEq P.walBlock P.walOff 144 hwalBne]; exact hwalInb
  · rw [hloadEq P.walBlock .u32 (P.walOff + 56) hwalBne]; exact hszLoad
  · rw [hloadEq P.walBlock .u8 (P.walOff + 85) hwalBne]; exact hbigEnd
  · intro j hj
    rw [hcellEq P.walBlock (P.walOff + 104 + j) hwalBne]; exact hsaltCells j hj
  · rw [hloadEq P.walBlock .u32 (P.walOff + 96) hwalBne]; exact hprevA
  · rw [hloadEq P.walBlock .u32 (P.walOff + 100) hwalBne]; exact hprevB
  · rw [hwrEq P.walBlock (P.walOff + 96) 8 hwalBne]; exact hwalWr
  · rw [hinbEq P.frameBlock P.frameOff 24 hframeBne]; exact hframeInb
  · intro j hj
    rw [hcellEq P.frameBlock (P.frameOff + j) hframeBne]; exact hframeCells j hj
  · rw [hinbEq P.dataBlock P.dataOff f.page.length hdataBne]; exact hdataInb
  · intro j hj
    rw [hcellEq P.dataBlock (P.dataOff + j) hdataBne]; exact hdataCells j hj
  · rw [hinbEq P.piPageBlock P.piPageOff 4 hpiBne]; exact hpiInb
  · rw [hwrEq P.piPageBlock P.piPageOff 4 hpiBne]; exact hpiWr
  · rw [hinbEq P.pnTruncBlock P.pnTruncOff 4 hpnBne]; exact hpnInb
  · rw [hwrEq P.pnTruncBlock P.pnTruncOff 4 hpnBne]; exact hpnWr

/-- The emitted helper call at one four-byte frame-header window, from the
frame facts it needs rather than the whole admission. -/
theorem walGet4byte_call_frame
    (P : WalDecoderPointers)
    (f : Frame) (m : Mem) (k : Nat) (x : VarName)
    (rest : SStmt) (K : SCont) (env : Env) (retTy : STy)
    (hframeInb : m.inBounds P.frameBlock P.frameOff 24 = true)
    (hframeCells : ∀ j, j < 24 →
      m.cell? P.frameBlock (P.frameOff + j) = some (.byte (f.hdr.getD j 0)))
    (hfresh : m.blocks m.next = none)
    (hk : k + 4 ≤ 24)
    (henv : env "aFrame" = some (.ptr P.frameBlock P.frameOff)) :
    ∃ (m' : Mem) (n : Nat),
      SRunN ⟨env, m, walDecoderProg, retTy,
          .call "sqlite3Get4byte" [walFrameByte k] (some (x, .u32)), .seq rest K⟩ n
        (.step ⟨Env.update env x (.int ((beWordAt f.hdr k : Nat) : Int)), m',
          walDecoderProg, retTy, rest, K⟩) ∧
      m'.next = m.next + 1 ∧
      (∀ j, j < 4 → m'.cell? m.next j = some (.byte (f.hdr.getD (k + j) 0))) ∧
      (∀ b', b' ≠ m.next → m'.blocks b' = m.blocks b') ∧
      (∃ blk : Alloc, m'.blocks m.next = some blk ∧ blk.size = 4) := by
  obtain ⟨frblk, hfrblk, hfrsize⟩ := wal_inBounds hframeInb
  have hb : (P.frameOff + k) + 4 ≤ frblk.size := by
    rw [Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left hk P.frameOff) hfrsize
  have hlist : ∀ j, j < 4 →
      [f.hdr.getD k 0, f.hdr.getD (k + 1) 0, f.hdr.getD (k + 2) 0,
        f.hdr.getD (k + 3) 0].getD j 0 = f.hdr.getD (k + j) 0 := by
    intro j hj
    cases j with
    | zero => rfl
    | succ j =>
        cases j with
        | zero => rfl
        | succ j =>
            cases j with
            | zero => rfl
            | succ j =>
                cases j with
                | zero => rfl
                | succ j => exfalso; omega
  have hdata : ∀ j, j < 4 → frblk.data (P.frameOff + k + j) =
      .byte ([f.hdr.getD k 0, f.hdr.getD (k + 1) 0, f.hdr.getD (k + 2) 0,
        f.hdr.getD (k + 3) 0].getD j 0) := by
    intro j hj
    have hkj : k + j < 24 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj k) hk
    have hoff : P.frameOff + (k + j) < frblk.size :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkj P.frameOff) hfrsize
    have hcell := hframeCells (k + j) hkj
    have hcell' : some (frblk.data (P.frameOff + (k + j))) =
        some (.byte (f.hdr.getD (k + j) 0)) := by
      simpa [Mem.cell?, hfrblk, if_pos hoff] using hcell
    rw [Nat.add_assoc, hlist j hj]
    exact Option.some.inj hcell'
  obtain ⟨m', env', hrun, hx, hnext, hcells, hblocks, hblk⟩ :=
    walGet4byte_body_run walDecoderProg P.frameBlock (P.frameOff + k)
      [f.hdr.getD k 0, f.hdr.getD (k + 1) 0, f.hdr.getD (k + 2) 0,
        f.hdr.getD (k + 3) 0]
      m (.frame env (some (x, .u32)) retTy (.seq rest K))
      frblk (by simp) hfrblk hfresh hb hdata
  have hargs : Sealean.C.Source.evalArgs env m [walFrameByte k] [.ptr .u8] =
      .ok [.ptr P.frameBlock (P.frameOff + k)] := by
    have hptr : m.ptrAdd (.ptr P.frameBlock P.frameOff)
        (Ty.interpret (SExpr.num k .int).ty.target (k : Int) *
          (Ty.sizeOf STy.u8.target : Int))
        = .ok (.ptr P.frameBlock (P.frameOff + k)) := by
      have hint : Ty.interpret .i32 (k : Int) = (k : Int) :=
        tyInterpret_i32_natCast k (by omega)
      have hsz : (Ty.sizeOf Ty.u8 : Int) = 1 := rfl
      change m.ptrAdd (.ptr P.frameBlock P.frameOff)
        (Ty.interpret .i32 (k : Int) * (Ty.sizeOf Ty.u8 : Int))
        = .ok (.ptr P.frameBlock (P.frameOff + k))
      rw [hint, hsz, Int.mul_one]
      exact ptrAdd_nat hfrblk (Nat.le_trans (Nat.le_add_right (P.frameOff + k) 4) hb)
    have hframe : Sealean.C.Source.evalExpr env m (walFrameByte k) =
        .ok (.ptr P.frameBlock (P.frameOff + k)) := by
      unfold walFrameByte
      exact evalExpr_addrOfIndex_var (ha := walEvalVar henv) (hi := rfl) hptr
    show (match Sealean.C.Source.evalExpr env m (walFrameByte k) with
      | Except.error f => Except.error f
      | Except.ok v => match castVal (walFrameByte k).ty (.ptr .u8) v with
          | Except.error f => Except.error f
          | Except.ok v' => match Sealean.C.Source.evalArgs env m [] [] with
              | Except.error f => Except.error f
              | Except.ok vs => Except.ok (v' :: vs)) = _
    rw [hframe]
    dsimp only [walFrameByte, SExpr.ty]
    rw [walCastPtrPtr]
    rfl
  obtain ⟨cblk, hcblk, hclt, hcd0⟩ := walCell_byte_block (hcells 0 (by decide))
  have hcsize : 4 ≤ cblk.size := by
    have h3 := hcells 3 (by decide)
    by_cases hlt3 : 3 < cblk.size
    · omega
    · have : m'.cell? m.next 3 = none := by simp [Mem.cell?, hcblk, if_neg hlt3]
      rw [this] at h3
      cases h3
  have hcd : ∀ j, j < 4 → cblk.data j =
      .byte (f.hdr.getD (k + j) 0) := by
    intro j hj
    have hcell := hcells j hj
    by_cases hltj : j < cblk.size
    · have hsome : some (cblk.data j) = some (.byte (f.hdr.getD (k + j) 0)) := by
        have hraw : cblk.data j = .byte ([f.hdr.getD k 0, f.hdr.getD (k + 1) 0,
            f.hdr.getD (k + 2) 0, f.hdr.getD (k + 3) 0].getD j 0) :=
          Option.some.inj (by simpa [Mem.cell?, hcblk, if_pos hltj] using hcell)
        rw [hraw, hlist j hj]
      exact Option.some.inj hsome
    · exfalso
      have : m'.cell? m.next j = none := by simp [Mem.cell?, hcblk, if_neg hltj]
      rw [this] at hcell
      cases hcell
  have hload : m'.load .u32 m.next 0 =
      .ok (.int (leWord [f.hdr.getD k 0, f.hdr.getD (k + 1) 0,
        f.hdr.getD (k + 2) 0, f.hdr.getD (k + 3) 0])) :=
    load_u32_eq_leWord hcblk (Nat.zero_add 4 ▸ hcsize) (by decide) (fun i hi => by
      simpa using hcd i hi)
  have hidx : Sealean.C.Source.evalExpr env' m'
      (.index (.var "x" (.ptr .u32)) (.num 0 .int) .u32) =
      .ok (.int (leWord [f.hdr.getD k 0, f.hdr.getD (k + 1) 0,
        f.hdr.getD (k + 2) 0, f.hdr.getD (k + 3) 0])) := by
    simp only [Sealean.C.Source.evalExpr, hx]
    rw [show ((SExpr.num 0 STy.int).ty.target.interpret ((0 : Nat) : Int) *
        ↑STy.u32.target.sizeOf) = (0 : Int) by decide]
    rw [ptrAdd_zero hcblk (Nat.zero_le _)]
    simp [Chunk.ofTy?, STy.target, hload]
  have he : Sealean.C.Source.evalExpr env' m'
      (.bswap32 (.index (.var "x" (.ptr .u32)) (.num 0 .int) .u32)) =
      .ok (.int ((beWordAt f.hdr k : Nat) : Int)) := by
    show (match Sealean.C.Source.evalExpr env' m'
        (.index (.var "x" (.ptr .u32)) (.num 0 .int) .u32) with
      | Except.error f => Except.error f
      | Except.ok v => match v with
          | Val.int xx => Except.ok (Val.int (bswap32Word xx))
          | _ => Except.error Fault.undefinedValue) = Except.ok (Val.int ((beWordAt f.hdr k : Nat) : Int))
    rw [hidx]
    dsimp only
    rw [bswap32Word_leWord4]
    unfold beWordAt
    rw [beWord_take4_drop f.hdr k]
  have hW : 0 ≤ ((beWordAt f.hdr k : Nat) : Int) := Int.natCast_nonneg _
  have hWlt : ((beWordAt f.hdr k : Nat) : Int) < 2 ^ 32 := by
    have := beWord_lt (f.hdr.drop k)
    unfold beWordAt
    exact Int.ofNat_lt.mpr this
  obtain ⟨n, hn⟩ := sStep_call_body_run_some
    (p := walDecoderProg) (fname := "sqlite3Get4byte") (f := walGet4byteFunc)
    (argsText := [walFrameByte k]) (env := env) (m := m) (retTy := retTy)
    (x := x) (t := .u32) (rest := rest) (k := K)
    (vs := [.ptr P.frameBlock (P.frameOff + k)]) (n := 4)
    (e := .bswap32 (.index (.var "x" (.ptr .u32)) (.num 0 .int) .u32))
    (env' := env') (kw := .frame env (some (x, .u32)) retTy (.seq rest K))
    (v := Val.int ((beWordAt f.hdr k : Nat) : Int))
    (vRet := Val.int ((beWordAt f.hdr k : Nat) : Int))
    (v' := Val.int ((beWordAt f.hdr k : Nat) : Int)) (m' := m')
    walDecoderProg_lookup_get4byte hargs hrun (fun h => h) he
    (castVal_u32_self hW hWlt) (castVal_u32_self hW hWlt)
  have hcells' : ∀ j, j < 4 → m'.cell? m.next j =
      some (.byte (f.hdr.getD (k + j) 0)) := by
    intro j hj
    have := hcells j hj
    rw [hlist j hj] at this
    exact this
  exact ⟨m', n, hn, hnext, hcells', hblocks, ⟨_, hblk, walCopyBlock_size _ _ _ _⟩⟩

/-! The stored-pair comparison's two conditional tails. -/

abbrev walDecMismatchRest2 : SStmt :=
  .ite (.cmp .ne (walAcksumWord 1) (.var "tmp" .u32))
    (.ret (some (.num 0 .int))) .skip

abbrev walDecMismatchRest1 : SStmt :=
  .ite (.cmp .ne (walAcksumWord 0) (.var "tmp2" .u32))
    (.ret (some (.num 0 .int)))
    (.seq (.call "sqlite3Get4byte" [walFrameByte 20] (some ("tmp", .u32)))
      walDecMismatchRest2)

/-! ## The stored-pair comparison runs -/

/-- The stored pair's first word differs: the offset-16 helper call runs and
the decoder returns zero; the offset-20 call is skipped. -/
theorem walDec_mismatchRunA {P : WalDecoderPointers} {order : ByteOrder}
    {previous : Checksum} {f : Frame} {m m0 : Mem} {env : Env}
    (hframeInb : m.inBounds P.frameBlock P.frameOff 24 = true)
    (hframeCells : ∀ j, j < 24 →
      m.cell? P.frameBlock (P.frameOff + j) = some (.byte (f.hdr.getD j 0)))
    (hfresh : m.blocks m.next = none)
    (hlive : ∀ (b : Block) (blk : Alloc), m.blocks b = some blk → b < m.next)
    (hprevA : previous.a < 2 ^ 32) (hprevB : previous.b < 2 ^ 32)
    (h4 : Fresh4 m0 m)
    (haFrame : env "aFrame" = some (.ptr P.frameBlock P.frameOff))
    (haCksum : env "aCksum" = some (.ptr P.walBlock (P.walOff + 96)))
    (hcandA : m.load .u32 P.walBlock (P.walOff + 96) =
      .ok (.int ((candidate order previous f).a : Int)))
    (hcandB : m.load .u32 P.walBlock (P.walOff + 100) =
      .ok (.int ((candidate order previous f).b : Int)))
    (hne : (candidate order previous f).a ≠
      (decodeFrameHeader f.hdr).checksum.a) :
    ∃ (m' : Mem) (n : Nat),
      SRunN ⟨env, m, walDecoderProg, .int, walDecBodyPostCksum2, .stop⟩ n
        (.ret (.int 0) m') ∧
      m'.next = m.next + 1 ∧
      (∃ blk : Alloc, m'.blocks m.next = some blk ∧ blk.size = 4) ∧
      (∀ b' : Block, b' ≠ m.next → m'.blocks b' = m.blocks b') ∧
      m'.load .u32 P.walBlock (P.walOff + 96) =
        .ok (.int ((candidate order previous f).a : Int)) ∧
      m'.load .u32 P.walBlock (P.walOff + 100) =
        .ok (.int ((candidate order previous f).b : Int)) ∧
      WalDecCellsPres P m m' true ∧
      (∀ (b : Block) (blk : Alloc), m.blocks b = some blk →
        ∃ blk', m'.blocks b = some blk') ∧
      Fresh4 m0 m' := by
  obtain ⟨m₁, n16, hrun16, hnext16, hcells16, hblocks16, hnew16⟩ :=
    walGet4byte_call_frame P f m 16 "tmp2" walDecMismatchRest1 (.seq walDecBodyPostMismatch .stop)
      env .int hframeInb hframeCells hfresh (by decide) haFrame
  have hpre : SRunN ⟨env, m, walDecoderProg, .int, walDecBodyPostCksum2, .stop⟩
      (2 + n16)
      (.step ⟨Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int)),
        m₁, walDecoderProg, .int, walDecMismatchRest1, .seq walDecBodyPostMismatch .stop⟩) :=
    sRunN_append (SRunN.step SStep.seqStep (SRunN.step SStep.seqStep (SRunN.zero _)))
      hrun16
  have htmp2 : (Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int)))
      "tmp2" = some (.int ((beWordAt f.hdr 16 : Nat) : Int)) := by
    simp [Env.update]
  have haCksum' :
      (Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int))) "aCksum" =
        some (.ptr P.walBlock (P.walOff + 96)) := by
    simp [Env.update, haCksum]
  obtain ⟨wblk, hwblk, -⟩ := wal_load_blocks hcandA
  have hwalNe : P.walBlock ≠ m.next := Nat.ne_of_lt (hlive P.walBlock wblk hwblk)
  have hcandA1 : m₁.load .u32 P.walBlock (P.walOff + 96) =
      .ok (.int ((candidate order previous f).a : Int)) := by
    rw [wal_load_blocks_eq (c := .u32) (o := P.walOff + 96)
      (hblocks16 P.walBlock hwalNe)]
    exact hcandA
  have hcandB1 : m₁.load .u32 P.walBlock (P.walOff + 100) =
      .ok (.int ((candidate order previous f).b : Int)) := by
    rw [wal_load_blocks_eq (c := .u32) (o := P.walOff + 100)
      (hblocks16 P.walBlock hwalNe)]
    exact hcandB
  have hltA : (candidate order previous f).a < 2 ^ 32 :=
    extend_a_lt order hprevA _
  have hcondA := walEval_mismatchCondA (m := m₁)
    (env := Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int)))
    (candA := (candidate order previous f).a) haCksum' hcandA1 htmp2 hltA
  have hcondT : Sealean.C.Source.evalCond
      (Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int))) m₁
      (.cmp .ne (walAcksumWord 0) (.var "tmp2" .u32)) = .ok true := by
    rw [hcondA]
    simp [hne]
  have hite : SRunN ⟨Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int)),
      m₁, walDecoderProg, .int, walDecMismatchRest1, .seq walDecBodyPostMismatch .stop⟩ 1
      (.step ⟨Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int)),
        m₁, walDecoderProg, .int, .ret (some (.num 0 .int)),
        .seq walDecBodyPostMismatch .stop⟩) :=
    SRunN.step (SStep.iteTrue hcondT) (SRunN.zero _)
  have hret : SRunN ⟨Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int)),
      m₁, walDecoderProg, .int, .ret (some (.num 0 .int)),
      .seq walDecBodyPostMismatch .stop⟩ 1 (.ret (.int 0) m₁) :=
    SRunN.ret (SStep.retSome (v := .int 0) (v' := .int 0) rfl
      (castVal_int_self (signedValue_small (by decide) (by decide))
        (by decide) (by decide))
      (SResumeRet.seq (SResumeRet.stop (.int 0))))
  have hcellsPres : WalDecCellsPres P m m₁ true :=
    WalDecCellsPres.fresh hblocks16
      (fun b blk hb => Nat.ne_of_lt (hlive b blk hb))
  have hpres : ∀ (b : Block) (blk : Alloc), m.blocks b = some blk →
      ∃ blk', m₁.blocks b = some blk' := by
    intro b blk hb
    have hbne : b ≠ m.next := Nat.ne_of_lt (hlive b blk hb)
    exact ⟨blk, by rw [hblocks16 b hbne]; exact hb⟩
  obtain ⟨fblk, hfblk, hfsz⟩ := hnew16
  have hfresh4 : Fresh4 m0 m₁ := Fresh4.alloc h4 hblocks16 hfblk hfsz
  refine ⟨m₁, (2 + n16) + 2, ?_, hnext16, ⟨fblk, hfblk, hfsz⟩, hblocks16,
    hcandA1, hcandB1, hcellsPres, hpres, hfresh4⟩
  exact sRunN_append hpre (sRunN_append hite hret)

/-- The stored pair's first word agrees and the second differs: both helper
calls run and the decoder returns zero. -/
theorem walDec_mismatchRunB {P : WalDecoderPointers} {order : ByteOrder}
    {previous : Checksum} {f : Frame} {m m0 : Mem} {env : Env}
    (hframeInb : m.inBounds P.frameBlock P.frameOff 24 = true)
    (hframeCells : ∀ j, j < 24 →
      m.cell? P.frameBlock (P.frameOff + j) = some (.byte (f.hdr.getD j 0)))
    (hfresh : m.blocks m.next = none)
    (hlive : ∀ (b : Block) (blk : Alloc), m.blocks b = some blk → b < m.next)
    (hprevA : previous.a < 2 ^ 32) (hprevB : previous.b < 2 ^ 32)
    (h4 : Fresh4 m0 m)
    (haFrame : env "aFrame" = some (.ptr P.frameBlock P.frameOff))
    (haCksum : env "aCksum" = some (.ptr P.walBlock (P.walOff + 96)))
    (hcandA : m.load .u32 P.walBlock (P.walOff + 96) =
      .ok (.int ((candidate order previous f).a : Int)))
    (hcandB : m.load .u32 P.walBlock (P.walOff + 100) =
      .ok (.int ((candidate order previous f).b : Int)))
    (ha : (candidate order previous f).a =
      (decodeFrameHeader f.hdr).checksum.a)
    (hne : (candidate order previous f).b ≠
      (decodeFrameHeader f.hdr).checksum.b) :
    ∃ (m' : Mem) (n : Nat),
      SRunN ⟨env, m, walDecoderProg, .int, walDecBodyPostCksum2, .stop⟩ n
        (.ret (.int 0) m') ∧
      m'.next = m.next + 2 ∧
      (∃ blk : Alloc, m'.blocks m.next = some blk ∧ blk.size = 4) ∧
      (∃ blk : Alloc, m'.blocks (m.next + 1) = some blk ∧ blk.size = 4) ∧
      (∀ b' : Block, b' ≠ m.next → b' ≠ m.next + 1 →
        m'.blocks b' = m.blocks b') ∧
      m'.load .u32 P.walBlock (P.walOff + 96) =
        .ok (.int ((candidate order previous f).a : Int)) ∧
      m'.load .u32 P.walBlock (P.walOff + 100) =
        .ok (.int ((candidate order previous f).b : Int)) ∧
      WalDecCellsPres P m m' true ∧
      (∀ (b : Block) (blk : Alloc), m.blocks b = some blk →
        ∃ blk', m'.blocks b = some blk') ∧
      Fresh4 m0 m' := by
  obtain ⟨m₁, n16, hrun16, hnext16, hcells16, hblocks16, hnew16⟩ :=
    walGet4byte_call_frame P f m 16 "tmp2" walDecMismatchRest1 (.seq walDecBodyPostMismatch .stop)
      env .int hframeInb hframeCells hfresh (by decide) haFrame
  have hpre : SRunN ⟨env, m, walDecoderProg, .int, walDecBodyPostCksum2, .stop⟩
      (2 + n16)
      (.step ⟨Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int)),
        m₁, walDecoderProg, .int, walDecMismatchRest1, .seq walDecBodyPostMismatch .stop⟩) :=
    sRunN_append (SRunN.step SStep.seqStep (SRunN.step SStep.seqStep (SRunN.zero _)))
      hrun16
  have htmp2 : (Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int)))
      "tmp2" = some (.int ((beWordAt f.hdr 16 : Nat) : Int)) := by
    simp [Env.update]
  have haCksum' :
      (Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int))) "aCksum" =
        some (.ptr P.walBlock (P.walOff + 96)) := by
    simp [Env.update, haCksum]
  obtain ⟨wblk, hwblk, -⟩ := wal_load_blocks hcandA
  have hwalNe : P.walBlock ≠ m.next := Nat.ne_of_lt (hlive P.walBlock wblk hwblk)
  have hcandA1 : m₁.load .u32 P.walBlock (P.walOff + 96) =
      .ok (.int ((candidate order previous f).a : Int)) := by
    rw [wal_load_blocks_eq (c := .u32) (o := P.walOff + 96)
      (hblocks16 P.walBlock hwalNe)]
    exact hcandA
  have hcandB1 : m₁.load .u32 P.walBlock (P.walOff + 100) =
      .ok (.int ((candidate order previous f).b : Int)) := by
    rw [wal_load_blocks_eq (c := .u32) (o := P.walOff + 100)
      (hblocks16 P.walBlock hwalNe)]
    exact hcandB
  have hltA : (candidate order previous f).a < 2 ^ 32 :=
    extend_a_lt order hprevA _
  have hcondA := walEval_mismatchCondA (m := m₁)
    (env := Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int)))
    (candA := (candidate order previous f).a) haCksum' hcandA1 htmp2 hltA
  have hcondAF : Sealean.C.Source.evalCond
      (Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int))) m₁
      (.cmp .ne (walAcksumWord 0) (.var "tmp2" .u32)) = .ok false := by
    rw [hcondA]
    simp [ha]
  have hstepF : SRunN ⟨Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int)),
      m₁, walDecoderProg, .int, walDecMismatchRest1, .seq walDecBodyPostMismatch .stop⟩ 1
      (.step ⟨Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int)),
        m₁, walDecoderProg, .int, .seq (.call "sqlite3Get4byte"
          [walFrameByte 20] (some ("tmp", .u32))) walDecMismatchRest2,
        .seq walDecBodyPostMismatch .stop⟩) :=
    SRunN.step (SStep.iteFalse hcondAF) (SRunN.zero _)
  have hstepSeq : SRunN ⟨Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int)),
      m₁, walDecoderProg, .int, .seq (.call "sqlite3Get4byte"
        [walFrameByte 20] (some ("tmp", .u32))) walDecMismatchRest2,
      .seq walDecBodyPostMismatch .stop⟩ 1
      (.step ⟨Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int)),
        m₁, walDecoderProg, .int,
        .call "sqlite3Get4byte" [walFrameByte 20] (some ("tmp", .u32)),
        .seq walDecMismatchRest2 (.seq walDecBodyPostMismatch .stop)⟩) :=
    SRunN.step SStep.seqStep (SRunN.zero _)
  have hframeBne : P.frameBlock ≠ m.next := by
    intro heq
    obtain ⟨frblk, hfrblk, -⟩ := wal_inBounds hframeInb
    rw [heq, hfresh] at hfrblk
    cases hfrblk
  have hframeInb1 : m₁.inBounds P.frameBlock P.frameOff 24 = true := by
    unfold Mem.inBounds
    rw [hblocks16 P.frameBlock hframeBne]
    unfold Mem.inBounds at hframeInb
    exact hframeInb
  have hframeCells1 : ∀ j, j < 24 →
      m₁.cell? P.frameBlock (P.frameOff + j) = some (.byte (f.hdr.getD j 0)) := by
    intro j hj
    rw [wal_cell_blocks_eq (hblocks16 P.frameBlock hframeBne)]
    exact hframeCells j hj
  have hnoneNext : m.blocks (m.next + 1) = none := by
    cases hb : m.blocks (m.next + 1) with
    | none => rfl
    | some blk => exact absurd (hlive _ blk hb) (Nat.not_lt.mpr (Nat.le_succ _))
  have hfresh1 : m₁.blocks m₁.next = none := by
    rw [hnext16, hblocks16 (m.next + 1) (Nat.succ_ne_self _)]
    exact hnoneNext
  have haFrame1 :
      (Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int))) "aFrame" =
        some (.ptr P.frameBlock P.frameOff) := by
    simp [Env.update, haFrame]
  obtain ⟨m₂, n20, hrun20, hnext20, hcells20, hblocks20, hnew20⟩ :=
    walGet4byte_call_frame P f m₁ 20 "tmp" walDecMismatchRest2
      (.seq walDecBodyPostMismatch .stop)
      (Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int)))
      .int hframeInb1 hframeCells1 hfresh1 (by decide) haFrame1
  have htmp : (Env.update (Env.update env "tmp2"
      (.int ((beWordAt f.hdr 16 : Nat) : Int))) "tmp"
      (.int ((beWordAt f.hdr 20 : Nat) : Int))) "tmp" =
      some (.int ((beWordAt f.hdr 20 : Nat) : Int)) := by
    simp [Env.update]
  have haCksum'' : (Env.update (Env.update env "tmp2"
      (.int ((beWordAt f.hdr 16 : Nat) : Int))) "tmp"
      (.int ((beWordAt f.hdr 20 : Nat) : Int))) "aCksum" =
      some (.ptr P.walBlock (P.walOff + 96)) := by
    simp [Env.update, haCksum]
  have hwalNe20 : P.walBlock ≠ m₁.next := by
    rw [hnext16]
    exact Nat.ne_of_lt (Nat.lt_trans (hlive P.walBlock wblk hwblk) (Nat.lt_succ_self _))
  have hb2 : m₂.blocks P.walBlock = m₁.blocks P.walBlock :=
    hblocks20 P.walBlock hwalNe20
  have hb1 : m₁.blocks P.walBlock = m.blocks P.walBlock :=
    hblocks16 P.walBlock hwalNe
  have hcandA2 : m₂.load .u32 P.walBlock (P.walOff + 96) =
      .ok (.int ((candidate order previous f).a : Int)) := by
    rw [wal_load_blocks_eq (c := .u32) (o := P.walOff + 96) hb2,
        wal_load_blocks_eq (c := .u32) (o := P.walOff + 96) hb1]
    exact hcandA
  have hcandB2 : m₂.load .u32 P.walBlock (P.walOff + 100) =
      .ok (.int ((candidate order previous f).b : Int)) := by
    rw [wal_load_blocks_eq (c := .u32) (o := P.walOff + 100) hb2,
        wal_load_blocks_eq (c := .u32) (o := P.walOff + 100) hb1]
    exact hcandB
  have hltB : (candidate order previous f).b < 2 ^ 32 :=
    extend_b_lt order hprevB _
  have hcondB := walEval_mismatchCondB (m := m₂)
    (env := Env.update (Env.update env "tmp2"
      (.int ((beWordAt f.hdr 16 : Nat) : Int))) "tmp"
      (.int ((beWordAt f.hdr 20 : Nat) : Int)))
    (candB := (candidate order previous f).b) haCksum'' hcandB2 htmp hltB
  have hcondT : Sealean.C.Source.evalCond (Env.update (Env.update env "tmp2"
      (.int ((beWordAt f.hdr 16 : Nat) : Int))) "tmp"
      (.int ((beWordAt f.hdr 20 : Nat) : Int))) m₂
      (.cmp .ne (walAcksumWord 1) (.var "tmp" .u32)) = .ok true := by
    rw [hcondB]
    simp [hne]
  have hite : SRunN ⟨Env.update (Env.update env "tmp2"
      (.int ((beWordAt f.hdr 16 : Nat) : Int))) "tmp"
      (.int ((beWordAt f.hdr 20 : Nat) : Int)), m₂, walDecoderProg, .int,
      walDecMismatchRest2, .seq walDecBodyPostMismatch .stop⟩ 1
      (.step ⟨Env.update (Env.update env "tmp2"
        (.int ((beWordAt f.hdr 16 : Nat) : Int))) "tmp"
        (.int ((beWordAt f.hdr 20 : Nat) : Int)), m₂, walDecoderProg, .int,
        .ret (some (.num 0 .int)), .seq walDecBodyPostMismatch .stop⟩) :=
    SRunN.step (SStep.iteTrue hcondT) (SRunN.zero _)
  have hret : SRunN ⟨Env.update (Env.update env "tmp2"
      (.int ((beWordAt f.hdr 16 : Nat) : Int))) "tmp"
      (.int ((beWordAt f.hdr 20 : Nat) : Int)), m₂, walDecoderProg, .int,
      .ret (some (.num 0 .int)), .seq walDecBodyPostMismatch .stop⟩ 1
      (.ret (.int 0) m₂) :=
    SRunN.ret (SStep.retSome (v := .int 0) (v' := .int 0) rfl
      (castVal_int_self (signedValue_small (by decide) (by decide))
        (by decide) (by decide))
      (SResumeRet.seq (SResumeRet.stop (.int 0))))
  have hcells1 : WalDecCellsPres P m m₁ true :=
    WalDecCellsPres.fresh hblocks16
      (fun b blk hb => Nat.ne_of_lt (hlive b blk hb))
  have hcells2 : WalDecCellsPres P m₁ m₂ true :=
    WalDecCellsPres.fresh hblocks20
      (fun b blk hb => by
        intro heq
        rw [heq, hfresh1] at hb
        cases hb)
  have hpres1 : ∀ (b : Block) (blk : Alloc), m.blocks b = some blk →
      ∃ blk', m₁.blocks b = some blk' := by
    intro b blk hb
    have hbne : b ≠ m.next := Nat.ne_of_lt (hlive b blk hb)
    exact ⟨blk, by rw [hblocks16 b hbne]; exact hb⟩
  have hcells : WalDecCellsPres P m m₂ true :=
    WalDecCellsPres.trans hpres1 hcells1 hcells2
  have hpres : ∀ (b : Block) (blk : Alloc), m.blocks b = some blk →
      ∃ blk', m₂.blocks b = some blk' := by
    intro b blk hb
    obtain ⟨blk1, hb1'⟩ := hpres1 b blk hb
    have hbne20 : b ≠ m₁.next := by
      rw [hnext16]
      exact Nat.ne_of_lt (Nat.lt_trans (hlive b blk hb) (Nat.lt_succ_self _))
    exact ⟨blk1, by rw [hblocks20 b hbne20]; exact hb1'⟩
  obtain ⟨fblk0, hfblk0, hfsz0⟩ := hnew16
  obtain ⟨fblk1, hfblk1, hfsz1⟩ := hnew20
  have hfresh4 : Fresh4 m0 m₂ :=
    Fresh4.alloc (Fresh4.alloc h4 hblocks16 hfblk0 hfsz0)
      (m := m₁) hblocks20 hfblk1 hfsz1
  have hblocksB : ∀ b' : Block, b' ≠ m.next → b' ≠ m.next + 1 →
      m₂.blocks b' = m.blocks b' := by
    intro b' hb1' hb2'
    rw [hblocks20 b' (by rw [hnext16]; exact hb2')]
    exact hblocks16 b' hb1'
  refine ⟨m₂, (2 + n16) + (1 + (1 + (n20 + 2))), ?_, ?_, ⟨fblk0, ?_, hfsz0⟩,
    ⟨fblk1, ?_, hfsz1⟩, hblocksB, hcandA2, hcandB2, hcells, hpres, hfresh4⟩
  · exact sRunN_append hpre
      (sRunN_append hstepF (sRunN_append hstepSeq (sRunN_append hrun20
        (sRunN_append hite hret))))
  · rw [hnext20, hnext16]
  · rw [hblocks20 m.next (by rw [hnext16]; exact (Nat.succ_ne_self _).symm)]
    exact hfblk0
  · rw [← hnext16]; exact hfblk1

/-- Both stored words agree: the decoder continues at the accept prefix after
two helper calls. -/
theorem walDec_mismatchRunOk {P : WalDecoderPointers} {order : ByteOrder}
    {previous : Checksum} {f : Frame} {m m0 : Mem} {env : Env}
    (hframeInb : m.inBounds P.frameBlock P.frameOff 24 = true)
    (hframeCells : ∀ j, j < 24 →
      m.cell? P.frameBlock (P.frameOff + j) = some (.byte (f.hdr.getD j 0)))
    (hfresh : m.blocks m.next = none)
    (hlive : ∀ (b : Block) (blk : Alloc), m.blocks b = some blk → b < m.next)
    (hprevA : previous.a < 2 ^ 32) (hprevB : previous.b < 2 ^ 32)
    (h4 : Fresh4 m0 m)
    (haFrame : env "aFrame" = some (.ptr P.frameBlock P.frameOff))
    (haCksum : env "aCksum" = some (.ptr P.walBlock (P.walOff + 96)))
    (hcandA : m.load .u32 P.walBlock (P.walOff + 96) =
      .ok (.int ((candidate order previous f).a : Int)))
    (hcandB : m.load .u32 P.walBlock (P.walOff + 100) =
      .ok (.int ((candidate order previous f).b : Int)))
    (ha : (candidate order previous f).a =
      (decodeFrameHeader f.hdr).checksum.a)
    (hb : (candidate order previous f).b =
      (decodeFrameHeader f.hdr).checksum.b) :
    ∃ (m' : Mem) (n : Nat),
      SRunN ⟨env, m, walDecoderProg, .int, walDecBodyPostCksum2, .stop⟩ n
        (.step ⟨Env.update (Env.update env "tmp2"
          (.int ((beWordAt f.hdr 16 : Nat) : Int)))
          "tmp" (.int ((beWordAt f.hdr 20 : Nat) : Int)),
          m', walDecoderProg, .int, walDecBodyPostMismatch, .stop⟩) ∧
      m'.next = m.next + 2 ∧
      (∃ blk : Alloc, m'.blocks m.next = some blk ∧ blk.size = 4) ∧
      (∃ blk : Alloc, m'.blocks (m.next + 1) = some blk ∧ blk.size = 4) ∧
      (∀ b' : Block, b' ≠ m.next → b' ≠ m.next + 1 →
        m'.blocks b' = m.blocks b') ∧
      m'.load .u32 P.walBlock (P.walOff + 96) =
        .ok (.int ((candidate order previous f).a : Int)) ∧
      m'.load .u32 P.walBlock (P.walOff + 100) =
        .ok (.int ((candidate order previous f).b : Int)) ∧
      WalDecCellsPres P m m' true ∧
      (∀ (b : Block) (blk : Alloc), m.blocks b = some blk →
        ∃ blk', m'.blocks b = some blk') ∧
      Fresh4 m0 m' := by
  obtain ⟨m₁, n16, hrun16, hnext16, hcells16, hblocks16, hnew16⟩ :=
    walGet4byte_call_frame P f m 16 "tmp2" walDecMismatchRest1 (.seq walDecBodyPostMismatch .stop)
      env .int hframeInb hframeCells hfresh (by decide) haFrame
  have hpre : SRunN ⟨env, m, walDecoderProg, .int, walDecBodyPostCksum2, .stop⟩
      (2 + n16)
      (.step ⟨Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int)),
        m₁, walDecoderProg, .int, walDecMismatchRest1, .seq walDecBodyPostMismatch .stop⟩) :=
    sRunN_append (SRunN.step SStep.seqStep (SRunN.step SStep.seqStep (SRunN.zero _)))
      hrun16
  have htmp2 : (Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int)))
      "tmp2" = some (.int ((beWordAt f.hdr 16 : Nat) : Int)) := by
    simp [Env.update]
  have haCksum' :
      (Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int))) "aCksum" =
        some (.ptr P.walBlock (P.walOff + 96)) := by
    simp [Env.update, haCksum]
  obtain ⟨wblk, hwblk, -⟩ := wal_load_blocks hcandA
  have hwalNe : P.walBlock ≠ m.next := Nat.ne_of_lt (hlive P.walBlock wblk hwblk)
  have hcandA1 : m₁.load .u32 P.walBlock (P.walOff + 96) =
      .ok (.int ((candidate order previous f).a : Int)) := by
    rw [wal_load_blocks_eq (c := .u32) (o := P.walOff + 96)
      (hblocks16 P.walBlock hwalNe)]
    exact hcandA
  have hcandB1 : m₁.load .u32 P.walBlock (P.walOff + 100) =
      .ok (.int ((candidate order previous f).b : Int)) := by
    rw [wal_load_blocks_eq (c := .u32) (o := P.walOff + 100)
      (hblocks16 P.walBlock hwalNe)]
    exact hcandB
  have hltA : (candidate order previous f).a < 2 ^ 32 :=
    extend_a_lt order hprevA _
  have hcondA := walEval_mismatchCondA (m := m₁)
    (env := Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int)))
    (candA := (candidate order previous f).a) haCksum' hcandA1 htmp2 hltA
  have hcondAF : Sealean.C.Source.evalCond
      (Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int))) m₁
      (.cmp .ne (walAcksumWord 0) (.var "tmp2" .u32)) = .ok false := by
    rw [hcondA]
    simp [ha]
  have hstepF : SRunN ⟨Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int)),
      m₁, walDecoderProg, .int, walDecMismatchRest1, .seq walDecBodyPostMismatch .stop⟩ 1
      (.step ⟨Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int)),
        m₁, walDecoderProg, .int, .seq (.call "sqlite3Get4byte"
          [walFrameByte 20] (some ("tmp", .u32))) walDecMismatchRest2,
        .seq walDecBodyPostMismatch .stop⟩) :=
    SRunN.step (SStep.iteFalse hcondAF) (SRunN.zero _)
  have hstepSeq : SRunN ⟨Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int)),
      m₁, walDecoderProg, .int, .seq (.call "sqlite3Get4byte"
        [walFrameByte 20] (some ("tmp", .u32))) walDecMismatchRest2,
      .seq walDecBodyPostMismatch .stop⟩ 1
      (.step ⟨Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int)),
        m₁, walDecoderProg, .int,
        .call "sqlite3Get4byte" [walFrameByte 20] (some ("tmp", .u32)),
        .seq walDecMismatchRest2 (.seq walDecBodyPostMismatch .stop)⟩) :=
    SRunN.step SStep.seqStep (SRunN.zero _)
  have hframeBne : P.frameBlock ≠ m.next := by
    intro heq
    obtain ⟨frblk, hfrblk, -⟩ := wal_inBounds hframeInb
    rw [heq, hfresh] at hfrblk
    cases hfrblk
  have hframeInb1 : m₁.inBounds P.frameBlock P.frameOff 24 = true := by
    unfold Mem.inBounds
    rw [hblocks16 P.frameBlock hframeBne]
    unfold Mem.inBounds at hframeInb
    exact hframeInb
  have hframeCells1 : ∀ j, j < 24 →
      m₁.cell? P.frameBlock (P.frameOff + j) = some (.byte (f.hdr.getD j 0)) := by
    intro j hj
    rw [wal_cell_blocks_eq (hblocks16 P.frameBlock hframeBne)]
    exact hframeCells j hj
  have hnoneNext : m.blocks (m.next + 1) = none := by
    cases hb' : m.blocks (m.next + 1) with
    | none => rfl
    | some blk => exact absurd (hlive _ blk hb') (Nat.not_lt.mpr (Nat.le_succ _))
  have hfresh1 : m₁.blocks m₁.next = none := by
    rw [hnext16, hblocks16 (m.next + 1) (Nat.succ_ne_self _)]
    exact hnoneNext
  have haFrame1 :
      (Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int))) "aFrame" =
        some (.ptr P.frameBlock P.frameOff) := by
    simp [Env.update, haFrame]
  obtain ⟨m₂, n20, hrun20, hnext20, hcells20, hblocks20, hnew20⟩ :=
    walGet4byte_call_frame P f m₁ 20 "tmp" walDecMismatchRest2
      (.seq walDecBodyPostMismatch .stop)
      (Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int)))
      .int hframeInb1 hframeCells1 hfresh1 (by decide) haFrame1
  have htmp : (Env.update (Env.update env "tmp2"
      (.int ((beWordAt f.hdr 16 : Nat) : Int))) "tmp"
      (.int ((beWordAt f.hdr 20 : Nat) : Int))) "tmp" =
      some (.int ((beWordAt f.hdr 20 : Nat) : Int)) := by
    simp [Env.update]
  have haCksum'' : (Env.update (Env.update env "tmp2"
      (.int ((beWordAt f.hdr 16 : Nat) : Int))) "tmp"
      (.int ((beWordAt f.hdr 20 : Nat) : Int))) "aCksum" =
      some (.ptr P.walBlock (P.walOff + 96)) := by
    simp [Env.update, haCksum]
  have hwalNe20 : P.walBlock ≠ m₁.next := by
    rw [hnext16]
    exact Nat.ne_of_lt (Nat.lt_trans (hlive P.walBlock wblk hwblk) (Nat.lt_succ_self _))
  have hb2 : m₂.blocks P.walBlock = m₁.blocks P.walBlock :=
    hblocks20 P.walBlock hwalNe20
  have hb1 : m₁.blocks P.walBlock = m.blocks P.walBlock :=
    hblocks16 P.walBlock hwalNe
  have hcandA2 : m₂.load .u32 P.walBlock (P.walOff + 96) =
      .ok (.int ((candidate order previous f).a : Int)) := by
    rw [wal_load_blocks_eq (c := .u32) (o := P.walOff + 96) hb2,
        wal_load_blocks_eq (c := .u32) (o := P.walOff + 96) hb1]
    exact hcandA
  have hcandB2 : m₂.load .u32 P.walBlock (P.walOff + 100) =
      .ok (.int ((candidate order previous f).b : Int)) := by
    rw [wal_load_blocks_eq (c := .u32) (o := P.walOff + 100) hb2,
        wal_load_blocks_eq (c := .u32) (o := P.walOff + 100) hb1]
    exact hcandB
  have hltB : (candidate order previous f).b < 2 ^ 32 :=
    extend_b_lt order hprevB _
  have hcondB := walEval_mismatchCondB (m := m₂)
    (env := Env.update (Env.update env "tmp2"
      (.int ((beWordAt f.hdr 16 : Nat) : Int))) "tmp"
      (.int ((beWordAt f.hdr 20 : Nat) : Int)))
    (candB := (candidate order previous f).b) haCksum'' hcandB2 htmp hltB
  have hcondF : Sealean.C.Source.evalCond (Env.update (Env.update env "tmp2"
      (.int ((beWordAt f.hdr 16 : Nat) : Int))) "tmp"
      (.int ((beWordAt f.hdr 20 : Nat) : Int))) m₂
      (.cmp .ne (walAcksumWord 1) (.var "tmp" .u32)) = .ok false := by
    rw [hcondB]
    simp [hb]
  have hite : SRunN ⟨Env.update (Env.update env "tmp2"
      (.int ((beWordAt f.hdr 16 : Nat) : Int))) "tmp"
      (.int ((beWordAt f.hdr 20 : Nat) : Int)), m₂, walDecoderProg, .int,
      walDecMismatchRest2, .seq walDecBodyPostMismatch .stop⟩ 1
      (.step ⟨Env.update (Env.update env "tmp2"
        (.int ((beWordAt f.hdr 16 : Nat) : Int))) "tmp"
        (.int ((beWordAt f.hdr 20 : Nat) : Int)), m₂, walDecoderProg, .int,
        .skip, .seq walDecBodyPostMismatch .stop⟩) :=
    SRunN.step (SStep.iteFalse hcondF) (SRunN.zero _)
  have hskip : SRunN ⟨Env.update (Env.update env "tmp2"
      (.int ((beWordAt f.hdr 16 : Nat) : Int))) "tmp"
      (.int ((beWordAt f.hdr 20 : Nat) : Int)), m₂, walDecoderProg, .int,
      .skip, .seq walDecBodyPostMismatch .stop⟩ 1
      (.step ⟨Env.update (Env.update env "tmp2"
        (.int ((beWordAt f.hdr 16 : Nat) : Int))) "tmp"
        (.int ((beWordAt f.hdr 20 : Nat) : Int)), m₂, walDecoderProg, .int,
        walDecBodyPostMismatch, .stop⟩) :=
    SRunN.step (SStep.skipStep SResume.seq) (SRunN.zero _)
  have hcells1 : WalDecCellsPres P m m₁ true :=
    WalDecCellsPres.fresh hblocks16
      (fun b blk hb' => Nat.ne_of_lt (hlive b blk hb'))
  have hcells2 : WalDecCellsPres P m₁ m₂ true :=
    WalDecCellsPres.fresh hblocks20
      (fun b blk hb' => by
        intro heq
        rw [heq, hfresh1] at hb'
        cases hb')
  have hpres1 : ∀ (b : Block) (blk : Alloc), m.blocks b = some blk →
      ∃ blk', m₁.blocks b = some blk' := by
    intro b blk hb'
    have hbne : b ≠ m.next := Nat.ne_of_lt (hlive b blk hb')
    exact ⟨blk, by rw [hblocks16 b hbne]; exact hb'⟩
  have hcells : WalDecCellsPres P m m₂ true :=
    WalDecCellsPres.trans hpres1 hcells1 hcells2
  have hpres : ∀ (b : Block) (blk : Alloc), m.blocks b = some blk →
      ∃ blk', m₂.blocks b = some blk' := by
    intro b blk hb'
    obtain ⟨blk1, hb1'⟩ := hpres1 b blk hb'
    have hbne : b ≠ m.next := Nat.ne_of_lt (hlive b blk hb')
    have hbne20 : b ≠ m₁.next := by
      rw [hnext16]
      exact Nat.ne_of_lt (Nat.lt_trans (hlive b blk hb') (Nat.lt_succ_self _))
    exact ⟨blk1, by rw [hblocks20 b hbne20]; exact hb1'⟩
  obtain ⟨fblk0, hfblk0, hfsz0⟩ := hnew16
  obtain ⟨fblk1, hfblk1, hfsz1⟩ := hnew20
  have hfresh4 : Fresh4 m0 m₂ :=
    Fresh4.alloc (Fresh4.alloc h4 hblocks16 hfblk0 hfsz0)
      (m := m₁) hblocks20 hfblk1 hfsz1
  have hblocksOk : ∀ b' : Block, b' ≠ m.next → b' ≠ m.next + 1 →
      m₂.blocks b' = m.blocks b' := by
    intro b' hb1' hb2'
    rw [hblocks20 b' (by rw [hnext16]; exact hb2')]
    exact hblocks16 b' hb1'
  refine ⟨m₂, (2 + n16) + (1 + (1 + (n20 + 2))), ?_, ?_, ⟨fblk0, ?_, hfsz0⟩,
    ⟨fblk1, ?_, hfsz1⟩, hblocksOk, hcandA2, hcandB2, hcells, hpres, hfresh4⟩
  · exact sRunN_append hpre
      (sRunN_append hstepF (sRunN_append hstepSeq (sRunN_append hrun20
        (sRunN_append hite hskip))))
  · rw [hnext20, hnext16]
  · rw [hblocks20 m.next (by rw [hnext16]; exact (Nat.succ_ne_self _).symm)]
    exact hfblk0
  · rw [← hnext16]; exact hfblk1

/-! ## The accept stage -/

/-- The page number as the word the decoder stores. -/
abbrev walPageNo (f : Frame) : Int := ((decodeFrameHeader f.hdr).pageNo : Int)

/-- The database size as the word the decoder stores. -/
abbrev walDbSize (f : Frame) : Int := ((decodeFrameHeader f.hdr).dbSize : Int)

/-- The heap after the `*piPage` store. -/
abbrev walPiStoreMem (m : Mem) (P : WalDecoderPointers) (blk : Alloc) (w : Int) : Mem :=
  walStoredU32 m blk P.piPageBlock P.piPageOff w

/-- The heap after the `*pnTruncate` store. -/
abbrev walPnStoreMem (m : Mem) (P : WalDecoderPointers) (blk : Alloc) (w : Int) : Mem :=
  walStoredU32 m blk P.pnTruncBlock P.pnTruncOff w

/-- The accept prefix: `*piPage = pgno`, `*pnTruncate = get4byte(&aFrame[4])`,
`return 1`. -/
theorem walDec_acceptRun {P : WalDecoderPointers} {f : Frame} {m m0 : Mem}
    {env : Env}
    (hframeInb : m.inBounds P.frameBlock P.frameOff 24 = true)
    (hframeCells : ∀ j, j < 24 →
      m.cell? P.frameBlock (P.frameOff + j) = some (.byte (f.hdr.getD j 0)))
    (hdataInb : m.inBounds P.dataBlock P.dataOff f.page.length = true)
    (hfresh : m.blocks m.next = none)
    (hlive : ∀ (b : Block) (blk : Alloc), m.blocks b = some blk → b < m.next)
    (h4 : Fresh4 m0 m)
    (hwalInb : m.inBounds P.walBlock P.walOff 144 = true)
    (hwalAl : P.walOff % 4 = 0)
    (hpiInb : m.inBounds P.piPageBlock P.piPageOff 4 = true)
    (hpiWr : m.writable P.piPageBlock P.piPageOff 4 = true)
    (hpiAl : P.piPageOff % 4 = 0)
    (hpnInb : m.inBounds P.pnTruncBlock P.pnTruncOff 4 = true)
    (hpnWr : m.writable P.pnTruncBlock P.pnTruncOff 4 = true)
    (hpnAl : P.pnTruncOff % 4 = 0)
    (hdisjPiPn : DisjointRanges P.piPageBlock P.piPageOff 4 P.pnTruncBlock P.pnTruncOff 4)
    (hdisjPiFrame : DisjointRanges P.piPageBlock P.piPageOff 4 P.frameBlock P.frameOff 24)
    (hdisjPnFrame : DisjointRanges P.pnTruncBlock P.pnTruncOff 4 P.frameBlock P.frameOff 24)
    (hdisjPiData : DisjointRanges P.piPageBlock P.piPageOff 4 P.dataBlock P.dataOff f.page.length)
    (hdisjPnData : DisjointRanges P.pnTruncBlock P.pnTruncOff 4 P.dataBlock P.dataOff f.page.length)
    (hdisjPiWal : DisjointRanges P.piPageBlock P.piPageOff 4 P.walBlock P.walOff 144)
    (hdisjPnWal : DisjointRanges P.pnTruncBlock P.pnTruncOff 4 P.walBlock P.walOff 144)
    (haFrame : env "aFrame" = some (.ptr P.frameBlock P.frameOff))
    (hpiPage : env "piPage" = some (.ptr P.piPageBlock P.piPageOff))
    (hpnTrunc : env "pnTruncate" = some (.ptr P.pnTruncBlock P.pnTruncOff))
    (hpgno : env "pgno" = some (.int ((decodeFrameHeader f.hdr).pageNo : Int))) :
    ∃ (m' : Mem) (n : Nat),
      SRunN ⟨env, m, walDecoderProg, .int, walDecBodyPostMismatch, .stop⟩ n
        (.ret (.int 1) m') ∧
      m'.next = m.next + 1 ∧
      (∃ blk : Alloc, m'.blocks m.next = some blk ∧ blk.size = 4) ∧
      (∀ (b : Block) (blk : Alloc), m.blocks b = some blk →
        ∃ blk', m'.blocks b = some blk') ∧
      WalDecCellsPres P m m' true ∧
      Fresh4 m0 m' ∧
      m'.load .u32 P.piPageBlock P.piPageOff = .ok (.int (walPageNo f)) ∧
      m'.load .u32 P.pnTruncBlock P.pnTruncOff = .ok (.int (walDbSize f)) ∧
      m'.load .u32 P.walBlock (P.walOff + 96) =
        m.load .u32 P.walBlock (P.walOff + 96) ∧
      m'.load .u32 P.walBlock (P.walOff + 100) =
        m.load .u32 P.walBlock (P.walOff + 100) ∧
      (∀ j, j < 24 → m'.cell? P.frameBlock (P.frameOff + j) =
        m.cell? P.frameBlock (P.frameOff + j)) ∧
      (∀ j, j < f.page.length → m'.cell? P.dataBlock (P.dataOff + j) =
        m.cell? P.dataBlock (P.dataOff + j)) := by
  have hpgNoLt : (decodeFrameHeader f.hdr).pageNo < 2 ^ 32 := by
    show beWordAt f.hdr 0 < 2 ^ 32
    unfold beWordAt; simpa using beWord_lt (f.hdr.drop 0)
  have hdbLt : (decodeFrameHeader f.hdr).dbSize < 2 ^ 32 := by
    show beWordAt f.hdr 4 < 2 ^ 32
    unfold beWordAt; simpa using beWord_lt (f.hdr.drop 4)
  have hpgNoCast : 0 ≤ walPageNo f := Int.natCast_nonneg _
  have hpgNoCanon : walPageNo f < 2 ^ 32 := by
    have hpow : ((2 : Int) ^ 32) = ((2 ^ 32 : Nat) : Int) := by decide
    rw [hpow]; exact Int.ofNat_lt.mpr hpgNoLt
  have hdbCast : 0 ≤ walDbSize f := Int.natCast_nonneg _
  have hdbCanon : walDbSize f < 2 ^ 32 := by
    have hpow : ((2 : Int) ^ 32) = ((2 ^ 32 : Nat) : Int) := by decide
    rw [hpow]; exact Int.ofNat_lt.mpr hdbLt
  obtain ⟨blkPi, hblkPi, hszPi⟩ := wal_inBounds hpiInb
  obtain ⟨blkPi', hblkPi', hcanPi⟩ := wal_writable hpiWr
  have hPiEq : blkPi' = blkPi := Option.some.inj (hblkPi'.symm.trans hblkPi)
  rw [hPiEq] at hcanPi
  have hcastPi : castVal .u32 .u32 (.int (walPageNo f)) = .ok (.int (walPageNo f)) :=
    castVal_u32_self hpgNoCast hpgNoCanon
  have haddrPi : Sealean.C.Source.evalAddr env m
      (.index (.var "piPage" (.ptr .u32)) (.num 0 .int) .u32) =
      .ok (P.piPageBlock, P.piPageOff) :=
    walEvalAddr_index_zero hpiPage hblkPi hszPi
  have hePi : Sealean.C.Source.evalExpr env m (.var "pgno" .u32) =
      .ok (.int (walPageNo f)) := walEvalVar (m := m) hpgno
  have hstorePi : Sealean.C.Source.storeLValue env m
      (.index (.var "piPage" (.ptr .u32)) (.num 0 .int) .u32)
      (SLValue.var "pgno" STy.u32).ty (.int (walPageNo f)) =
      .ok (walPiStoreMem m P blkPi (walPageNo f)) := by
    simp only [Sealean.C.Source.storeLValue, hcastPi, haddrPi, SLValue.ty, SExpr.ty,
      STy.target, Chunk.ofTy?]
    exact wal_store_u32 hblkPi hszPi hpiAl hcanPi
  have hstepPi : SRunN ⟨env, m, walDecoderProg, .int, walDecBodyPostMismatch, .stop⟩ 2
      (.step ⟨env, walPiStoreMem m P blkPi (walPageNo f), walDecoderProg, .int,
        walDecBodyPostPiStore, .stop⟩) :=
    SRunN.step SStep.seqStep
      (SRunN.step (SStep.assignHeap hePi hstorePi SResume.seq) (SRunN.zero _))
  have hframeBne : P.frameBlock ≠ m.next := by
    intro heq
    obtain ⟨frblk, hfrblk, -⟩ := wal_inBounds hframeInb
    rw [heq, hfresh] at hfrblk
    cases hfrblk
  have hinbStore : ∀ (b : Block) (o n : Nat), m.inBounds b o n = true →
      (walPiStoreMem m P blkPi (walPageNo f)).inBounds b o n = true := by
    intro b o n hb
    by_cases hbb : b = P.piPageBlock
    · subst hbb
      unfold Mem.inBounds at hb ⊢
      rw [hblkPi] at hb
      simp only [walPiStoreMem, walStoredU32, if_pos rfl, Alloc.writeRange_size]
      exact hb
    · unfold Mem.inBounds at hb ⊢
      simp only [walPiStoreMem, walStoredU32, if_neg hbb]
      exact hb
  have hwrStore : ∀ (b : Block) (o n : Nat), m.writable b o n = true →
      (walPiStoreMem m P blkPi (walPageNo f)).writable b o n = true := by
    intro b o n hb
    by_cases hbb : b = P.piPageBlock
    · subst hbb
      unfold Mem.writable at hb ⊢
      rw [hblkPi] at hb
      simp only [walPiStoreMem, walStoredU32, if_pos rfl]
      simpa [Alloc.writeRange, Alloc.canWrite] using hb
    · unfold Mem.writable at hb ⊢
      simp only [walPiStoreMem, walStoredU32, if_neg hbb]
      exact hb
  have hframeInb1 : (walPiStoreMem m P blkPi (walPageNo f)).inBounds
      P.frameBlock P.frameOff 24 = true :=
    hinbStore P.frameBlock P.frameOff 24 hframeInb
  have hframeCells1 : ∀ j, j < 24 →
      (walPiStoreMem m P blkPi (walPageNo f)).cell? P.frameBlock
          (P.frameOff + j) = some (.byte (f.hdr.getD j 0)) := by
    intro j hj
    rw [walStoredU32_cell_other hblkPi ?_]
    · exact hframeCells j hj
    · rcases DisjointRanges.not_mem_right hdisjPiFrame
        ⟨Nat.le_add_right P.frameOff j, Nat.add_lt_add_left hj P.frameOff⟩ with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have hfresh1 : (walPiStoreMem m P blkPi (walPageNo f)).blocks m.next = none := by
    by_cases hb : m.next = P.piPageBlock
    · rw [hb, hblkPi] at hfresh
      cases hfresh
    · simp [walPiStoreMem, walStoredU32, hb, hfresh]
  have hnextPi : (walPiStoreMem m P blkPi (walPageNo f)).next = m.next := rfl
  have hstepTr : SRunN ⟨env, walPiStoreMem m P blkPi (walPageNo f),
      walDecoderProg, .int, walDecBodyPostPiStore, .stop⟩ 2
      (.step ⟨env, walPiStoreMem m P blkPi (walPageNo f), walDecoderProg, .int,
        .call "sqlite3Get4byte" [walFrameByte 4] (some ("tmp3", .u32)),
        .seq (.assign (.index (.var "pnTruncate" (.ptr .u32)) (.num 0 .int) .u32)
          (.var "tmp3" .u32)) (.seq walDecReturn1 .stop)⟩) :=
    SRunN.step SStep.seqStep (SRunN.step SStep.seqStep (SRunN.zero _))
  obtain ⟨m₂, n4, hrun4, hnext4, hcells4, hblocks4, hnew4⟩ :=
    walGet4byte_call_frame P f (walPiStoreMem m P blkPi (walPageNo f)) 4 "tmp3"
      (.assign (.index (.var "pnTruncate" (.ptr .u32)) (.num 0 .int) .u32)
        (.var "tmp3" .u32))
      (.seq walDecReturn1 .stop) env .int hframeInb1 hframeCells1 hfresh1
      (by decide) haFrame
  have hpnNe : P.pnTruncBlock ≠ m.next := by
    intro heq
    obtain ⟨pblk, hpblk, -⟩ := wal_inBounds hpnInb
    rw [heq, hfresh] at hpblk
    cases hpblk
  have hpiNe1 : P.piPageBlock ≠ (walPiStoreMem m P blkPi (walPageNo f)).next := by
    rw [hnextPi]
    exact Nat.ne_of_lt (hlive P.piPageBlock blkPi hblkPi)
  have hpnNe1 : P.pnTruncBlock ≠ (walPiStoreMem m P blkPi (walPageNo f)).next := by
    rw [hnextPi]; exact hpnNe
  have hpnInb1 : (walPiStoreMem m P blkPi (walPageNo f)).inBounds
      P.pnTruncBlock P.pnTruncOff 4 = true :=
    hinbStore P.pnTruncBlock P.pnTruncOff 4 hpnInb
  have hpnWr1 : (walPiStoreMem m P blkPi (walPageNo f)).writable
      P.pnTruncBlock P.pnTruncOff 4 = true :=
    hwrStore P.pnTruncBlock P.pnTruncOff 4 hpnWr
  obtain ⟨blkPn, hblkPn1, hszPn⟩ := wal_inBounds hpnInb1
  have hblkPn2 : m₂.blocks P.pnTruncBlock = some blkPn := by
    rw [hblocks4 P.pnTruncBlock hpnNe1]; exact hblkPn1
  have hwrPn2 : m₂.writable P.pnTruncBlock P.pnTruncOff 4 = true := by
    unfold Mem.writable
    rw [show m₂.blocks P.pnTruncBlock =
      (walPiStoreMem m P blkPi (walPageNo f)).blocks P.pnTruncBlock
      from hblocks4 P.pnTruncBlock hpnNe1]
    unfold Mem.writable at hpnWr1
    exact hpnWr1
  obtain ⟨blkPnW, hblkPnW, hcanPnW⟩ := wal_writable hwrPn2
  have hblkPnEq : blkPnW = blkPn := Option.some.inj (hblkPnW.symm.trans hblkPn2)
  rw [hblkPnEq] at hcanPnW
  have hePn : Sealean.C.Source.evalExpr (Env.update env "tmp3"
      (.int ((beWordAt f.hdr 4 : Nat) : Int))) m₂ (.var "tmp3" .u32) =
      .ok (.int (walDbSize f)) := by
    have hu : (Env.update env "tmp3" (.int ((beWordAt f.hdr 4 : Nat) : Int))) "tmp3" =
        some (.int ((beWordAt f.hdr 4 : Nat) : Int)) := by simp [Env.update]
    have h := walEvalVar (m := m₂) (env := Env.update env "tmp3"
      (.int ((beWordAt f.hdr 4 : Nat) : Int))) (x := "tmp3") (t := .u32) hu
    simpa [walDbSize, decodeFrameHeader] using h
  have hpnTrunc' : (Env.update env "tmp3" (.int ((beWordAt f.hdr 4 : Nat) : Int)))
      "pnTruncate" = some (.ptr P.pnTruncBlock P.pnTruncOff) := by
    simp [Env.update, hpnTrunc]
  have hcastPn : castVal .u32 .u32 (.int (walDbSize f)) = .ok (.int (walDbSize f)) :=
    castVal_u32_self hdbCast hdbCanon
  have haddrPn : Sealean.C.Source.evalAddr
      (Env.update env "tmp3" (.int ((beWordAt f.hdr 4 : Nat) : Int))) m₂
      (.index (.var "pnTruncate" (.ptr .u32)) (.num 0 .int) .u32) =
      .ok (P.pnTruncBlock, P.pnTruncOff) :=
    walEvalAddr_index_zero hpnTrunc' hblkPn2 hszPn
  have hstorePn : Sealean.C.Source.storeLValue
      (Env.update env "tmp3" (.int ((beWordAt f.hdr 4 : Nat) : Int))) m₂
      (.index (.var "pnTruncate" (.ptr .u32)) (.num 0 .int) .u32)
      (SLValue.var "tmp3" STy.u32).ty (.int (walDbSize f)) =
      .ok (walPnStoreMem m₂ P blkPn (walDbSize f)) := by
    simp only [Sealean.C.Source.storeLValue, hcastPn, haddrPn, SLValue.ty, SExpr.ty,
      STy.target, Chunk.ofTy?]
    exact wal_store_u32 hblkPn2 hszPn hpnAl hcanPnW
  have hstepPn : SRunN ⟨Env.update env "tmp3" (.int ((beWordAt f.hdr 4 : Nat) : Int)),
      m₂, walDecoderProg, .int,
      .assign (.index (.var "pnTruncate" (.ptr .u32)) (.num 0 .int) .u32)
        (.var "tmp3" .u32), .seq walDecReturn1 .stop⟩ 1
      (.step ⟨Env.update env "tmp3" (.int ((beWordAt f.hdr 4 : Nat) : Int)),
        walPnStoreMem m₂ P blkPn (walDbSize f), walDecoderProg, .int,
        walDecReturn1, .stop⟩) :=
    SRunN.step (SStep.assignHeap hePn hstorePn SResume.seq) (SRunN.zero _)
  have hret : SRunN ⟨Env.update env "tmp3" (.int ((beWordAt f.hdr 4 : Nat) : Int)),
      walPnStoreMem m₂ P blkPn (walDbSize f), walDecoderProg, .int,
      walDecReturn1, .stop⟩ 1
      (.ret (.int 1) (walPnStoreMem m₂ P blkPn (walDbSize f))) :=
    SRunN.ret (SStep.retSome (v := .int 1) (v' := .int 1) rfl
      (castVal_int_self (signedValue_small (by decide) (by decide))
        (by decide) (by decide))
      (SResumeRet.stop (.int 1)))
  -- the final heap
  have hnext3 : (walPnStoreMem m₂ P blkPn (walDbSize f)).next = m.next + 1 := by
    show m₂.next = m.next + 1
    rw [hnext4, hnextPi]
  obtain ⟨fblk, hfblk, hfsz⟩ := hnew4
  have hfblk' : m₂.blocks m.next = some fblk := by
    rw [← hnextPi]; exact hfblk
  have hfblk3 : (walPnStoreMem m₂ P blkPn (walDbSize f)).blocks m.next = some fblk := by
    show (walStoredU32 m₂ blkPn P.pnTruncBlock P.pnTruncOff (walDbSize f)).blocks
      m.next = some fblk
    rw [show (walStoredU32 m₂ blkPn P.pnTruncBlock P.pnTruncOff (walDbSize f)).blocks
        m.next = m₂.blocks m.next from by
          simp only [walStoredU32]
          rw [if_neg (show ¬ (m.next = P.pnTruncBlock) from fun h => hpnNe h.symm)]]
    exact hfblk'
  have hpres1 : ∀ (b : Block) (blk : Alloc), m.blocks b = some blk →
      ∃ blk', (walPiStoreMem m P blkPi (walPageNo f)).blocks b = some blk' := by
    intro b blk hb
    by_cases hbPi : b = P.piPageBlock
    · subst hbPi
      refine ⟨blkPi.writeRange P.piPageOff (Chunk.encode .u32 (.int (walPageNo f))), ?_⟩
      show (walStoredU32 m blkPi P.piPageBlock P.piPageOff (walPageNo f)).blocks
        P.piPageBlock = _
      simp [walStoredU32]
    · refine ⟨blk, ?_⟩
      show (walStoredU32 m blkPi P.piPageBlock P.piPageOff (walPageNo f)).blocks b =
        some blk
      simp [walStoredU32, hbPi]; exact hb
  have hpres2 : ∀ (b : Block) (blk : Alloc),
      (walPiStoreMem m P blkPi (walPageNo f)).blocks b = some blk →
      ∃ blk', m₂.blocks b = some blk' := by
    intro b blk hb
    have hbne : b ≠ (walPiStoreMem m P blkPi (walPageNo f)).next := by
      intro heq
      rw [heq, hnextPi, hfresh1] at hb
      cases hb
    exact ⟨blk, by rw [hblocks4 b hbne]; exact hb⟩
  have hpres3 : ∀ (b : Block) (blk : Alloc), m₂.blocks b = some blk →
      ∃ blk', (walPnStoreMem m₂ P blkPn (walDbSize f)).blocks b = some blk' := by
    intro b blk hb
    have hpres := (walStoredU32_pres (m := m₂) (blk := blkPn)
      (b := P.pnTruncBlock) (o := P.pnTruncOff) (w := walDbSize f) hblkPn2).1 b
    cases h3 : (walPnStoreMem m₂ P blkPn (walDbSize f)).blocks b with
    | none =>
        rw [h3] at hpres
        rw [hpres.mp rfl] at hb
        cases hb
    | some blk' => exact ⟨blk', rfl⟩
  have hcellsA : WalDecCellsPres P m (walPiStoreMem m P blkPi (walPageNo f)) true :=
    WalDecCellsPres.piPageStore hblkPi rfl
  have hcellsB : WalDecCellsPres P (walPiStoreMem m P blkPi (walPageNo f)) m₂ true :=
    WalDecCellsPres.fresh hblocks4
      (fun b blk hb => by
        intro heq
        rw [heq, hnextPi, hfresh1] at hb
        cases hb)
  have hcellsC : WalDecCellsPres P m₂ (walPnStoreMem m₂ P blkPn (walDbSize f)) true :=
    WalDecCellsPres.pnTruncStore hblkPn2 rfl
  have hcells : WalDecCellsPres P m (walPnStoreMem m₂ P blkPn (walDbSize f)) true :=
    WalDecCellsPres.trans hpres1 hcellsA
      (WalDecCellsPres.trans hpres2 hcellsB hcellsC)
  have hfresh4A : Fresh4 m0 (walPiStoreMem m P blkPi (walPageNo f)) :=
    Fresh4.pres h4 (walStoredU32_pres hblkPi).1 (walStoredU32_pres hblkPi).2
  have hfresh4B : Fresh4 m0 m₂ := Fresh4.alloc hfresh4A hblocks4 hfblk' hfsz
  have hfresh4 : Fresh4 m0 (walPnStoreMem m₂ P blkPn (walDbSize f)) :=
    Fresh4.pres hfresh4B (walStoredU32_pres hblkPn2).1 (walStoredU32_pres hblkPn2).2
  -- the output loads
  have hpi_m1 : (walPiStoreMem m P blkPi (walPageNo f)).load .u32
      P.piPageBlock P.piPageOff = .ok (.int (walPageNo f)) :=
    wal_load_stored hblkPi hszPi hpiAl hpgNoCast hpgNoCanon
  have hpi_m2 : m₂.load .u32 P.piPageBlock P.piPageOff =
      (walPiStoreMem m P blkPi (walPageNo f)).load .u32 P.piPageBlock P.piPageOff :=
    wal_load_blocks_eq (c := .u32) (o := P.piPageOff)
      (hblocks4 P.piPageBlock hpiNe1)
  have hpi_m3 : (walPnStoreMem m₂ P blkPn (walDbSize f)).load .u32
      P.piPageBlock P.piPageOff = m₂.load .u32 P.piPageBlock P.piPageOff := by
    apply walStoredU32_load_other hblkPn2
    · by_cases hb : P.piPageBlock = P.pnTruncBlock
      · right
        have hinb2 : m₂.inBounds P.piPageBlock P.piPageOff 4 = true := by
          have h1 : (walPiStoreMem m P blkPi (walPageNo f)).inBounds
              P.piPageBlock P.piPageOff 4 = true :=
            hinbStore P.piPageBlock P.piPageOff 4 hpiInb
          unfold Mem.inBounds at h1 ⊢
          rw [show m₂.blocks P.piPageBlock =
            (walPiStoreMem m P blkPi (walPageNo f)).blocks P.piPageBlock
            from hblocks4 P.piPageBlock hpiNe1]
          exact h1
        obtain ⟨b2, hb2, hsz2⟩ := wal_inBounds hinb2
        rw [hb] at hb2
        have : b2 = blkPn := Option.some.inj (hb2.symm.trans hblkPn2)
        rw [this] at hsz2; exact hsz2
      · exact Or.inl hb
    · by_cases hb : P.piPageBlock = P.pnTruncBlock
      · right; exact hpiAl
      · exact Or.inl hb
    · by_cases hb : P.piPageBlock = P.pnTruncBlock
      · right
        unfold DisjointRanges at hdisjPiPn
        rcases hdisjPiPn with h0 | h0 | h0 | h0 | h0
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
        · exact absurd hb h0
        · exact Or.inl h0
        · exact Or.inr h0
      · exact Or.inl hb
  have hpn_m3 : (walPnStoreMem m₂ P blkPn (walDbSize f)).load .u32
      P.pnTruncBlock P.pnTruncOff = .ok (.int (walDbSize f)) :=
    wal_load_stored hblkPn2 hszPn hpnAl hdbCast hdbCanon
  -- the rolling pair is untouched
  have hwal96_pi : (walPiStoreMem m P blkPi (walPageNo f)).load .u32
      P.walBlock (P.walOff + 96) = m.load .u32 P.walBlock (P.walOff + 96) := by
    apply walStoredU32_load_other hblkPi
    · by_cases hb : P.walBlock = P.piPageBlock
      · right
        rw [hb] at hwalInb
        obtain ⟨wblk, hwblk, hwsz⟩ := wal_inBounds hwalInb
        have : wblk = blkPi := Option.some.inj (hwblk.symm.trans hblkPi)
        rw [this] at hwsz
        have h100 : P.walOff + 100 ≤ P.walOff + 144 :=
          Nat.add_le_add_left (by decide : 100 ≤ 144) P.walOff
        have heq : P.walOff + 96 + 4 = P.walOff + 100 := by rw [Nat.add_assoc]
        exact heq ▸ Nat.le_trans h100 hwsz
      · exact Or.inl hb
    · by_cases hb : P.walBlock = P.piPageBlock
      · right; exact walRollingAlign hwalAl
      · exact Or.inl hb
    · by_cases hb : P.walBlock = P.piPageBlock
      · right
        unfold DisjointRanges at hdisjPiWal
        rcases hdisjPiWal with h0 | h0 | h0 | h0 | h0
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
        · exact absurd hb.symm h0
        · exact Or.inr (Nat.le_trans h0 (Nat.le_add_right _ _))
        · have heq : P.walOff + 96 + 4 = P.walOff + 100 := by rw [Nat.add_assoc]
          exact Or.inl (heq ▸ Nat.le_trans
            (Nat.add_le_add_left (by decide : 100 ≤ 144) P.walOff) h0)
      · exact Or.inl hb
  have hwal100_pi : (walPiStoreMem m P blkPi (walPageNo f)).load .u32
      P.walBlock (P.walOff + 100) = m.load .u32 P.walBlock (P.walOff + 100) := by
    apply walStoredU32_load_other hblkPi
    · by_cases hb : P.walBlock = P.piPageBlock
      · right
        rw [hb] at hwalInb
        obtain ⟨wblk, hwblk, hwsz⟩ := wal_inBounds hwalInb
        have : wblk = blkPi := Option.some.inj (hwblk.symm.trans hblkPi)
        rw [this] at hwsz
        have h104 : P.walOff + 104 ≤ P.walOff + 144 :=
          Nat.add_le_add_left (by decide : 104 ≤ 144) P.walOff
        exact Nat.le_trans h104 hwsz
      · exact Or.inl hb
    · by_cases hb : P.walBlock = P.piPageBlock
      · right
        have heq : P.walOff + 100 = P.walOff + 96 + 4 := by rw [Nat.add_assoc]
        rw [heq, Nat.add_mod, walRollingAlign hwalAl]
      · exact Or.inl hb
    · by_cases hb : P.walBlock = P.piPageBlock
      · right
        unfold DisjointRanges at hdisjPiWal
        rcases hdisjPiWal with h0 | h0 | h0 | h0 | h0
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
        · exact absurd hb.symm h0
        · exact Or.inr (Nat.le_trans h0 (Nat.le_add_right _ _))
        · have heq : P.walOff + 100 + 4 = P.walOff + 104 := by rw [Nat.add_assoc]
          exact Or.inl (heq ▸ Nat.le_trans
            (Nat.add_le_add_left (by decide : 104 ≤ 144) P.walOff) h0)
      · exact Or.inl hb

  have hwalNe1 : P.walBlock ≠ (walPiStoreMem m P blkPi (walPageNo f)).next := by
    rw [hnextPi]
    obtain ⟨wblk, hwblk, -⟩ := wal_inBounds hwalInb
    exact Nat.ne_of_lt (hlive P.walBlock wblk hwblk)
  have hwalInb2 : m₂.inBounds P.walBlock P.walOff 144 = true := by
    have h1 : (walPiStoreMem m P blkPi (walPageNo f)).inBounds
        P.walBlock P.walOff 144 = true :=
      hinbStore P.walBlock P.walOff 144 hwalInb
    unfold Mem.inBounds at h1 ⊢
    rw [show m₂.blocks P.walBlock =
      (walPiStoreMem m P blkPi (walPageNo f)).blocks P.walBlock
      from hblocks4 P.walBlock hwalNe1]
    exact h1
  have hwal96_m2 : m₂.load .u32 P.walBlock (P.walOff + 96) =
      (walPiStoreMem m P blkPi (walPageNo f)).load .u32 P.walBlock (P.walOff + 96) :=
    wal_load_blocks_eq (c := .u32) (o := P.walOff + 96)
      (hblocks4 P.walBlock hwalNe1)
  have hwal100_m2 : m₂.load .u32 P.walBlock (P.walOff + 100) =
      (walPiStoreMem m P blkPi (walPageNo f)).load .u32 P.walBlock (P.walOff + 100) :=
    wal_load_blocks_eq (c := .u32) (o := P.walOff + 100)
      (hblocks4 P.walBlock hwalNe1)
  have hwal96_m3 : (walPnStoreMem m₂ P blkPn (walDbSize f)).load .u32
      P.walBlock (P.walOff + 96) = m₂.load .u32 P.walBlock (P.walOff + 96) := by
    apply walStoredU32_load_other hblkPn2
    · by_cases hb : P.walBlock = P.pnTruncBlock
      · right
        rw [hb] at hwalInb2
        obtain ⟨wblk, hwblk, hwsz⟩ := wal_inBounds hwalInb2
        have : wblk = blkPn := Option.some.inj (hwblk.symm.trans hblkPn2)
        rw [this] at hwsz
        have h100 : P.walOff + 100 ≤ P.walOff + 144 :=
          Nat.add_le_add_left (by decide : 100 ≤ 144) P.walOff
        have heq : P.walOff + 96 + 4 = P.walOff + 100 := by rw [Nat.add_assoc]
        exact heq ▸ Nat.le_trans h100 hwsz
      · exact Or.inl hb
    · by_cases hb : P.walBlock = P.pnTruncBlock
      · right; exact walRollingAlign hwalAl
      · exact Or.inl hb
    · by_cases hb : P.walBlock = P.pnTruncBlock
      · right
        unfold DisjointRanges at hdisjPnWal
        rcases hdisjPnWal with h0 | h0 | h0 | h0 | h0
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
        · exact absurd hb.symm h0
        · exact Or.inr (Nat.le_trans h0 (Nat.le_add_right _ _))
        · have heq : P.walOff + 96 + 4 = P.walOff + 100 := by rw [Nat.add_assoc]
          exact Or.inl (heq ▸ Nat.le_trans
            (Nat.add_le_add_left (by decide : 100 ≤ 144) P.walOff) h0)
      · exact Or.inl hb
  have hwal100_m3 : (walPnStoreMem m₂ P blkPn (walDbSize f)).load .u32
      P.walBlock (P.walOff + 100) = m₂.load .u32 P.walBlock (P.walOff + 100) := by
    apply walStoredU32_load_other hblkPn2
    · by_cases hb : P.walBlock = P.pnTruncBlock
      · right
        rw [hb] at hwalInb2
        obtain ⟨wblk, hwblk, hwsz⟩ := wal_inBounds hwalInb2
        have : wblk = blkPn := Option.some.inj (hwblk.symm.trans hblkPn2)
        rw [this] at hwsz
        have h104 : P.walOff + 104 ≤ P.walOff + 144 :=
          Nat.add_le_add_left (by decide : 104 ≤ 144) P.walOff
        exact Nat.le_trans h104 hwsz
      · exact Or.inl hb
    · by_cases hb : P.walBlock = P.pnTruncBlock
      · right
        have heq : P.walOff + 100 = P.walOff + 96 + 4 := by rw [Nat.add_assoc]
        rw [heq, Nat.add_mod, walRollingAlign hwalAl]
      · exact Or.inl hb
    · by_cases hb : P.walBlock = P.pnTruncBlock
      · right
        unfold DisjointRanges at hdisjPnWal
        rcases hdisjPnWal with h0 | h0 | h0 | h0 | h0
        · exact absurd h0 (by decide)
        · exact absurd h0 (by decide)
        · exact absurd hb.symm h0
        · exact Or.inr (Nat.le_trans h0 (Nat.le_add_right _ _))
        · have heq : P.walOff + 100 + 4 = P.walOff + 104 := by rw [Nat.add_assoc]
          exact Or.inl (heq ▸ Nat.le_trans
            (Nat.add_le_add_left (by decide : 104 ≤ 144) P.walOff) h0)
      · exact Or.inl hb
  -- the frame and page cells
  have hframePi : ∀ j, j < 24 →
      (walPiStoreMem m P blkPi (walPageNo f)).cell? P.frameBlock (P.frameOff + j) =
        m.cell? P.frameBlock (P.frameOff + j) := by
    intro j hj
    apply walStoredU32_cell_other hblkPi
    rcases DisjointRanges.not_mem_right hdisjPiFrame
      ⟨Nat.le_add_right P.frameOff j, Nat.add_lt_add_left hj P.frameOff⟩ with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hframeGet : ∀ j, j < 24 →
      m₂.cell? P.frameBlock (P.frameOff + j) =
        (walPiStoreMem m P blkPi (walPageNo f)).cell? P.frameBlock (P.frameOff + j) := by
    intro j hj
    have hbne : P.frameBlock ≠ (walPiStoreMem m P blkPi (walPageNo f)).next := by
      rw [hnextPi]; exact hframeBne
    rw [wal_cell_blocks_eq (hblocks4 P.frameBlock hbne)]
  have hframePn : ∀ j, j < 24 →
      (walPnStoreMem m₂ P blkPn (walDbSize f)).cell? P.frameBlock (P.frameOff + j) =
        m₂.cell? P.frameBlock (P.frameOff + j) := by
    intro j hj
    apply walStoredU32_cell_other hblkPn2
    rcases DisjointRanges.not_mem_right hdisjPnFrame
      ⟨Nat.le_add_right P.frameOff j, Nat.add_lt_add_left hj P.frameOff⟩ with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hdataPi : ∀ j, j < f.page.length →
      (walPiStoreMem m P blkPi (walPageNo f)).cell? P.dataBlock (P.dataOff + j) =
        m.cell? P.dataBlock (P.dataOff + j) := by
    intro j hj
    apply walStoredU32_cell_other hblkPi
    rcases DisjointRanges.not_mem_right hdisjPiData
      ⟨Nat.le_add_right P.dataOff j, Nat.add_lt_add_left hj P.dataOff⟩ with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hdataGet : ∀ j, j < f.page.length →
      m₂.cell? P.dataBlock (P.dataOff + j) =
        (walPiStoreMem m P blkPi (walPageNo f)).cell? P.dataBlock (P.dataOff + j) := by
    intro j hj
    have hbne : P.dataBlock ≠ (walPiStoreMem m P blkPi (walPageNo f)).next := by
      rw [hnextPi]
      obtain ⟨dblk, hdblk, -⟩ := wal_inBounds hdataInb
      exact Nat.ne_of_lt (hlive P.dataBlock dblk hdblk)
    rw [wal_cell_blocks_eq (hblocks4 P.dataBlock hbne)]
  have hdataPn : ∀ j, j < f.page.length →
      (walPnStoreMem m₂ P blkPn (walDbSize f)).cell? P.dataBlock (P.dataOff + j) =
        m₂.cell? P.dataBlock (P.dataOff + j) := by
    intro j hj
    apply walStoredU32_cell_other hblkPn2
    rcases DisjointRanges.not_mem_right hdisjPnData
      ⟨Nat.le_add_right P.dataOff j, Nat.add_lt_add_left hj P.dataOff⟩ with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hframeFinal : ∀ j, j < 24 →
      (walPnStoreMem m₂ P blkPn (walDbSize f)).cell? P.frameBlock (P.frameOff + j) =
        m.cell? P.frameBlock (P.frameOff + j) :=
    fun j hj => (hframePn j hj).trans ((hframeGet j hj).trans (hframePi j hj))
  have hdataFinal : ∀ j, j < f.page.length →
      (walPnStoreMem m₂ P blkPn (walDbSize f)).cell? P.dataBlock (P.dataOff + j) =
        m.cell? P.dataBlock (P.dataOff + j) :=
    fun j hj => (hdataPn j hj).trans ((hdataGet j hj).trans (hdataPi j hj))
  refine ⟨walPnStoreMem m₂ P blkPn (walDbSize f),
    (2 + (2 + (n4 + (1 + 1)))), ?_, hnext3,
    ⟨fblk, hfblk3, hfsz⟩, ?_, hcells, hfresh4,
    (hpi_m3.trans hpi_m2).trans hpi_m1, hpn_m3,
    (hwal96_m3.trans hwal96_m2).trans hwal96_pi,
    (hwal100_m3.trans hwal100_m2).trans hwal100_pi, hframeFinal, hdataFinal⟩
  · exact sRunN_append hstepPi (sRunN_append hstepTr (sRunN_append hrun4
      (sRunN_append hstepPn hret)))
  · intro b blk hb
    obtain ⟨blk1, hb1⟩ := hpres1 b blk hb
    obtain ⟨blk2, hb2⟩ := hpres2 b blk1 hb1
    obtain ⟨blk3, hb3⟩ := hpres3 b blk2 hb2
    exact ⟨blk3, hb3⟩


/-! ## The late rows -/

/-- The environment after the page-number binding. -/
abbrev walDecEqnEnv (env : Env) (P : WalDecoderPointers) (f : Frame) : Env :=
  Env.update (walDecEnv env P) "pgno" (.int ((beWordAt f.hdr 0 : Nat) : Int))

/-- The environment at the checksum pair. -/
abbrev walDecLateEnv (env : Env) (P : WalDecoderPointers) (f : Frame)
    (order : ByteOrder) : Env :=
  Env.update (walDecEqnEnv env P f) "nativeCksum"
    (.int (if order = .little then 1 else 0))

/-- The common prefix of the three late rows: declarations, guards, the
page-number helper call, the selector and the checksum pair, with the facts
the stored-pair stages need. -/
theorem walDec_latePrefix {P : WalDecoderPointers} {order : ByteOrder}
    {previous : Checksum} {f : Frame} {m : Mem}
    (h : WalDecoderAdmitted P order previous f m)
    (hguard : guardsHold f = true) :
    ∃ (env : Env) (m₁ m₂ : Mem) (n : Nat),
      SRunN ⟨Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P),
          m, walDecoderProg, .int, walDecDeclChain, .stop⟩ n
        (.step ⟨env, m₂, walDecoderProg, .int, walDecBodyPostCksum2, .stop⟩) ∧
      env "aFrame" = some (.ptr P.frameBlock P.frameOff) ∧
      env "aCksum" = some (.ptr P.walBlock (P.walOff + 96)) ∧
      env "aData" = some (.ptr P.dataBlock P.dataOff) ∧
      env "piPage" = some (.ptr P.piPageBlock P.piPageOff) ∧
      env "pnTruncate" = some (.ptr P.pnTruncBlock P.pnTruncOff) ∧
      env "pgno" = some (.int ((beWordAt f.hdr 0 : Nat) : Int)) ∧
      m₁.next = m.next + 1 ∧
      (∀ b : Block, b ≠ m.next → m₁.blocks b = m.blocks b) ∧
      (∃ blk : Alloc, m₁.blocks m.next = some blk ∧ blk.size = 4) ∧
      (∀ (b : Block) (blk : Alloc), m₁.blocks b = some blk → b < m₁.next) ∧
      m₂.next = m₁.next ∧
      (∀ b : Block, m₂.blocks b = none ↔ m₁.blocks b = none) ∧
      OutsideOutputFrame m₁ m₂ P.walBlock (P.walOff + 96) ∧
      OldMeta m₁ m₂ ∧
      m₂.load .u32 P.walBlock (P.walOff + 96) =
        .ok (.int ((candidate order previous f).a : Int)) ∧
      m₂.load .u32 P.walBlock (P.walOff + 100) =
        .ok (.int ((candidate order previous f).b : Int)) ∧
      m₂.load .u32 P.piPageBlock P.piPageOff =
        m.load .u32 P.piPageBlock P.piPageOff ∧
      m₂.load .u32 P.pnTruncBlock P.pnTruncOff =
        m.load .u32 P.pnTruncBlock P.pnTruncOff ∧
      (∀ (b : Block) (blk : Alloc), m₂.blocks b = some blk → b < m₂.next) ∧
      m₂.blocks m₂.next = none ∧
      m₂.inBounds P.frameBlock P.frameOff 24 = true ∧
      (∀ j, j < 24 → m₂.cell? P.frameBlock (P.frameOff + j) =
        some (.byte (f.hdr.getD j 0))) ∧
      (∀ j, j < f.page.length → m₂.cell? P.dataBlock (P.dataOff + j) =
        some (.byte (f.page.getD j 0))) ∧
      (∀ j, j < 24 → m₂.cell? P.frameBlock (P.frameOff + j) =
        m.cell? P.frameBlock (P.frameOff + j)) ∧
      (∀ j, j < f.page.length → m₂.cell? P.dataBlock (P.dataOff + j) =
        m.cell? P.dataBlock (P.dataOff + j)) ∧
      (∀ (b : Block) (blk : Alloc), m.blocks b = some blk →
        ∃ blk', m₂.blocks b = some blk') ∧
      WalDecCellsPres P m m₂ true ∧
      Fresh4 m m₂ := by
  have hadm : WalDecoderAdmitted P order previous f m := h
  obtain ⟨hwalLen, hmagic, hhdrLen, hpageEq, hpageHelper, hfresh, hlive, hwalNe0,
    hpiNe0, hpnNe0, hdataNe0, hframeNe0, hwalInb, hwalAl, hszLoad, hbigEnd,
    hsaltCells, hprevA, hprevB, hprevAlt, hprevBlt, hwalWr, hframeInb, hframeAl,
    hframeCells, hdataInb, hdataAl, hdataCells, hpiInb, hpiWr, hpiAl, hpnInb,
    hpnWr, hpnAl, hdisjPiPn, hdisjPiWal, hdisjPnWal, hdisjPiFrame, hdisjPnFrame,
    hdisjPiData, hdisjPnData, hdisjWalFrame, hdisjWalData⟩ := hadm
  obtain ⟨hsalt, hpageNo, hpageSize⟩ := guardsHold_parts hguard
  obtain ⟨hpWal, hpiPage0, hpnTrunc0, haData, haFrame, -⟩ := bindParams_walDecoder P
  have hinit : initState walDecoderEmittedFunc walDecoderProg (WalDecoderArgs P) m =
      ⟨Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P),
        m, walDecoderProg, .int, walDecDeclChain, .stop⟩ := by
    simp [Sealean.C.Source.initState, walDecoderEmittedFunc, walDecodeCanonBody_eq_chain]
  have hdecl := walDec_declRun (P := P)
    (env := Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P))
    (m := m) (p := walDecoderProg) (K := .stop) hpWal
  have hsaltRun := walDec_saltRun_continue (env := walDecEnv
      (Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P)) P)
    (p := walDecoderProg) (K := .stop) h (walDecEnv_pWal hpWal)
    (walDecEnv_aFrame haFrame) hsalt
  obtain ⟨m₁, n₁, hrun1, hnext1, hnew1, hblocks1⟩ :=
    walDec_pgnoRun (env := walDecEnv
      (Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P)) P)
      (K := .stop) h (walDecEnv_aFrame haFrame)
  have hu1 : walDecEqnEnv (Sealean.C.Source.bindParams walDecoderEmittedFunc.params
      (WalDecoderArgs P)) P f "pgno" =
      some (.int ((beWordAt f.hdr 0 : Nat) : Int)) := by
    simp [walDecEqnEnv, Env.update]
  have htest1 := walDec_pgnoTest_nonzero (m := m₁) (p := walDecoderProg)
    (env := walDecEqnEnv (Sealean.C.Source.bindParams walDecoderEmittedFunc.params
      (WalDecoderArgs P)) P f) (K := .stop) hu1 hpageNo
  obtain ⟨wblk, hwblk, -⟩ := wal_inBounds hwalInb
  have hwalNe : P.walBlock ≠ m.next := Nat.ne_of_lt (hlive P.walBlock wblk hwblk)
  have hszLoad1 : m₁.load .u32 P.walBlock (P.walOff + 56) =
      .ok (.int ((decodeWalHeader f.wal).pageSize : Int)) := by
    rw [wal_load_blocks_eq (c := .u32) (o := P.walOff + 56)
      (hblocks1 P.walBlock hwalNe)]
    exact hszLoad
  have hpWal1 : walDecEqnEnv (Sealean.C.Source.bindParams walDecoderEmittedFunc.params
      (WalDecoderArgs P)) P f "pWal" = some (.ptr P.walBlock P.walOff) := by
    simp [walDecEqnEnv, Env.update, walDecEnv_pWal hpWal]
  have htest2 := walDec_pageSizeTest_nonzero (m := m₁) (p := walDecoderProg)
    (env := walDecEqnEnv (Sealean.C.Source.bindParams walDecoderEmittedFunc.params
      (WalDecoderArgs P)) P f) (K := .stop) hpWal1 hszLoad1 hpageSize
  have hnew1' := hnew1
  obtain ⟨blk1, hblk1, hsz1⟩ := hnew1
  have hAdm1 : WalDecoderAdmitted P order previous f m₁ :=
    WalDecoderAdmitted.alloc h hnext1 hblocks1 hblk1 hsz1
  have hnative := walDec_nativeRun (env := walDecEqnEnv
      (Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P)) P f)
    (m := m₁) (p := walDecoderProg) (K := .stop) hAdm1 hpWal1
  have hpWal2 : walDecLateEnv (Sealean.C.Source.bindParams walDecoderEmittedFunc.params
      (WalDecoderArgs P)) P f order "pWal" =
      some (.ptr P.walBlock P.walOff) := by
    simp [walDecLateEnv, walDecEqnEnv, Env.update, walDecEnv_pWal hpWal]
  have haFrame2 : walDecLateEnv (Sealean.C.Source.bindParams walDecoderEmittedFunc.params
      (WalDecoderArgs P)) P f order "aFrame" =
      some (.ptr P.frameBlock P.frameOff) := by
    simp [walDecLateEnv, walDecEqnEnv, Env.update, walDecEnv_aFrame haFrame]
  have haCksum2 : walDecLateEnv (Sealean.C.Source.bindParams walDecoderEmittedFunc.params
      (WalDecoderArgs P)) P f order "aCksum" =
      some (.ptr P.walBlock (P.walOff + 96)) := by
    simp [walDecLateEnv, walDecEqnEnv, Env.update, walDecEnv_aCksum]
  have haData2 : walDecLateEnv (Sealean.C.Source.bindParams walDecoderEmittedFunc.params
      (WalDecoderArgs P)) P f order "aData" =
      some (.ptr P.dataBlock P.dataOff) := by
    simp [walDecLateEnv, walDecEqnEnv, Env.update, walDecEnv_aData haData]
  have hpiPageEnv : walDecLateEnv (Sealean.C.Source.bindParams walDecoderEmittedFunc.params
      (WalDecoderArgs P)) P f order "piPage" =
      some (.ptr P.piPageBlock P.piPageOff) := by
    simp [walDecLateEnv, walDecEqnEnv, walDecEnv, Env.update, hpiPage0]
  have hpnTruncEnv : walDecLateEnv (Sealean.C.Source.bindParams walDecoderEmittedFunc.params
      (WalDecoderArgs P)) P f order "pnTruncate" =
      some (.ptr P.pnTruncBlock P.pnTruncOff) := by
    simp [walDecLateEnv, walDecEqnEnv, walDecEnv, Env.update, hpnTrunc0]
  have hpgnoEnv : walDecLateEnv (Sealean.C.Source.bindParams walDecoderEmittedFunc.params
      (WalDecoderArgs P)) P f order "pgno" =
      some (.int ((beWordAt f.hdr 0 : Nat) : Int)) := by
    simp [walDecLateEnv, walDecEqnEnv, Env.update]
  have hnative2 : walDecLateEnv (Sealean.C.Source.bindParams walDecoderEmittedFunc.params
      (WalDecoderArgs P)) P f order "nativeCksum" =
      some (.int (if order = .little then 1 else 0)) := by
    simp [walDecLateEnv, Env.update]
  obtain ⟨m₂, n₂, hrun2, hcandA, hcandB, hout, hnext2, hpres2⟩ :=
    walDec_cksumPair (m := m₁) (env := walDecLateEnv
      (Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P)) P f order)
      (rest := walDecBodyPostCksum2) (K := .stop) hAdm1 hpageSize hnative2
      hpWal2 haFrame2 haCksum2 haData2
  have hmeta1 : OldMeta m₁ m₂ := SRunN_oldMeta hrun2 (OldMeta.refl m₁)
  have hlive1 : ∀ (b : Block) (blk : Alloc), m₁.blocks b = some blk → b < m₁.next := by
    intro b blk hb
    rw [hnext1]
    by_cases hbm : b = m.next
    · subst hbm; exact Nat.lt_succ_self _
    · have hb0 : m.blocks b = some blk := by rw [← hblocks1 b hbm]; exact hb
      exact Nat.lt_succ_of_lt (hlive b blk hb0)
  have hm1next : m₁.blocks m₁.next = none := by
    rw [hnext1]
    rw [hblocks1 (m.next + 1) (Nat.succ_ne_self _)]
    cases hb : m.blocks (m.next + 1) with
    | none => rfl
    | some blk => exact absurd (hlive _ blk hb) (Nat.not_lt.mpr (Nat.le_succ _))
  have hfresh2 : m₂.blocks m₂.next = none := by
    rw [hnext2]
    exact (hpres2 m₁.next).mpr hm1next
  have hlive2 : ∀ (b : Block) (blk : Alloc), m₂.blocks b = some blk → b < m₂.next := by
    intro b blk hb
    have hbne : m₁.blocks b ≠ none := by
      intro h0
      rw [(hpres2 b).mpr h0] at hb
      cases hb
    obtain ⟨blk0, hb0⟩ := Option.ne_none_iff_exists'.mp hbne
    rw [hnext2]
    exact hlive1 b blk0 hb0
  have hframeBne : P.frameBlock ≠ m.next := by
    obtain ⟨frblk, hfrblk, -⟩ := wal_inBounds hframeInb
    exact Nat.ne_of_lt (hlive P.frameBlock frblk hfrblk)
  have hframeInb1 : m₁.inBounds P.frameBlock P.frameOff 24 = true := by
    unfold Mem.inBounds
    rw [hblocks1 P.frameBlock hframeBne]
    unfold Mem.inBounds at hframeInb
    exact hframeInb
  have hframeCells1 : ∀ j, j < 24 → m₁.cell? P.frameBlock (P.frameOff + j) =
      some (.byte (f.hdr.getD j 0)) := by
    intro j hj
    rw [wal_cell_blocks_eq (hblocks1 P.frameBlock hframeBne)]
    exact hframeCells j hj
  obtain ⟨frblk1, hfrblk1, hfrsz1⟩ := wal_inBounds hframeInb1
  obtain ⟨frblk2, hfrblk2, hfrsz2, -⟩ :=
    hmeta1.2 P.frameBlock frblk1 hfrblk1 (hlive1 P.frameBlock frblk1 hfrblk1)
  have hframeInb2 : m₂.inBounds P.frameBlock P.frameOff 24 = true :=
    inBounds_of_le hfrblk2 (by rw [hfrsz2]; exact hfrsz1)
  have hframeCells2 : ∀ j, j < 24 →
      m₂.cell? P.frameBlock (P.frameOff + j) = some (.byte (f.hdr.getD j 0)) :=
    walFrame_cell_preserved hout hdisjWalFrame hframeCells1
  have hdataBne : P.dataBlock ≠ m.next := by
    obtain ⟨dblk, hdblk, -⟩ := wal_inBounds hdataInb
    exact Nat.ne_of_lt (hlive P.dataBlock dblk hdblk)
  have hdataCells1 : ∀ j, j < f.page.length →
      m₁.cell? P.dataBlock (P.dataOff + j) = some (.byte (f.page.getD j 0)) := by
    intro j hj
    rw [wal_cell_blocks_eq (hblocks1 P.dataBlock hdataBne)]
    exact hdataCells j hj
  have hpageCells2 : ∀ j, j < f.page.length →
      m₂.cell? P.dataBlock (P.dataOff + j) = some (.byte (f.page.getD j 0)) :=
    walPage_cell_preserved hout hdisjWalData hdataCells1
  have hframeCellsM2 : ∀ j, j < 24 → m₂.cell? P.frameBlock (P.frameOff + j) =
      m.cell? P.frameBlock (P.frameOff + j) :=
    fun j hj => (hframeCells2 j hj).trans (hframeCells j hj).symm
  have hpageCellsM2 : ∀ j, j < f.page.length →
      m₂.cell? P.dataBlock (P.dataOff + j) = m.cell? P.dataBlock (P.dataOff + j) :=
    fun j hj => (hpageCells2 j hj).trans (hdataCells j hj).symm
  obtain ⟨blkPi, hblkPi, hszPi⟩ := wal_inBounds hpiInb
  have hpiBne : P.piPageBlock ≠ m.next := Nat.ne_of_lt (hlive P.piPageBlock blkPi hblkPi)
  have houtPi : m₂.load .u32 P.piPageBlock P.piPageOff =
      m.load .u32 P.piPageBlock P.piPageOff := by
    rw [walLoad4_outside hout hmeta1 hlive1 hdisjPiWal
        (by rw [hblocks1 P.piPageBlock hpiBne]; exact hblkPi) hszPi,
      wal_load_blocks_eq (c := .u32) (o := P.piPageOff) (hblocks1 P.piPageBlock hpiBne)]
  obtain ⟨blkPn, hblkPn, hszPn⟩ := wal_inBounds hpnInb
  have hpnBne : P.pnTruncBlock ≠ m.next := Nat.ne_of_lt (hlive P.pnTruncBlock blkPn hblkPn)
  have houtPn : m₂.load .u32 P.pnTruncBlock P.pnTruncOff =
      m.load .u32 P.pnTruncBlock P.pnTruncOff := by
    rw [walLoad4_outside hout hmeta1 hlive1 hdisjPnWal
        (by rw [hblocks1 P.pnTruncBlock hpnBne]; exact hblkPn) hszPn,
      wal_load_blocks_eq (c := .u32) (o := P.pnTruncOff) (hblocks1 P.pnTruncBlock hpnBne)]
  have hpresPre : ∀ (b : Block) (blk : Alloc), m.blocks b = some blk →
      ∃ blk', m₂.blocks b = some blk' := by
    intro b blk hb
    have hbne : b ≠ m.next := Nat.ne_of_lt (hlive b blk hb)
    have hb1 : m₁.blocks b = some blk := by rw [hblocks1 b hbne]; exact hb
    have hb2 : m₂.blocks b ≠ none := by
      intro h0; rw [(hpres2 b).mp h0] at hb1; cases hb1
    obtain ⟨blk2, hb2'⟩ := Option.ne_none_iff_exists'.mp hb2
    exact ⟨blk2, hb2'⟩
  have hcells1 : WalDecCellsPres P m m₁ true :=
    WalDecCellsPres.fresh hblocks1 (fun b blk hb => Nat.ne_of_lt (hlive b blk hb))
  have hcells2 : WalDecCellsPres P m₁ m₂ true := WalDecCellsPres.of_outside hout
  have hpres1 : ∀ (b : Block) (blk : Alloc), m.blocks b = some blk →
      ∃ blk', m₁.blocks b = some blk' := by
    intro b blk hb
    have hbne : b ≠ m.next := Nat.ne_of_lt (hlive b blk hb)
    exact ⟨blk, by rw [hblocks1 b hbne]; exact hb⟩
  have hcells : WalDecCellsPres P m m₂ true :=
    WalDecCellsPres.trans hpres1 hcells1 hcells2
  have hfresh4_1 : Fresh4 m m₁ := Fresh4.alloc (Fresh4.refl m) hblocks1 hblk1 hsz1
  have hfresh4 : Fresh4 m m₂ :=
    Fresh4.pres hfresh4_1 hpres2 (fun b blk hb => by
      obtain ⟨blk', hb', hsz', -⟩ := hmeta1.2 b blk hb (hlive1 b blk hb)
      exact ⟨blk', hb', hsz'⟩)
  refine ⟨walDecLateEnv (Sealean.C.Source.bindParams walDecoderEmittedFunc.params
      (WalDecoderArgs P)) P f order, m₁, m₂,
    (13 + (2 + (n₁ + (3 + (3 + (2 + n₂)))))), ?_, haFrame2, haCksum2, haData2,
    hpiPageEnv, hpnTruncEnv, hpgnoEnv, hnext1, hblocks1, hnew1', hlive1, hnext2,
    hpres2, hout, hmeta1, hcandA, hcandB,
    houtPi, houtPn, hlive2, hfresh2, hframeInb2, hframeCells2, hpageCells2,
    hframeCellsM2, hpageCellsM2, hpresPre, hcells, hfresh4⟩
  exact sRunN_append hdecl (sRunN_append hsaltRun (sRunN_append hrun1
    (sRunN_append htest1 (sRunN_append htest2 (sRunN_append hnative hrun2)))))

/-- The checksum-word-A mismatch row. -/
theorem walDecodeFrame_mismatchA (P : WalDecoderPointers) (order : ByteOrder)
    (previous : Checksum) (f : Frame) (m : Mem)
    (h : WalDecoderAdmitted P order previous f m)
    (hguard : guardsHold f = true)
    (hne : (candidate order previous f).a ≠
      (decodeFrameHeader f.hdr).checksum.a) :
    ∃ m' : Mem,
      SHaltsTo (initState walDecoderEmittedFunc walDecoderProg (WalDecoderArgs P) m)
        (.ret (.int 0) m') ∧
      m'.load .u32 P.piPageBlock P.piPageOff =
        m.load .u32 P.piPageBlock P.piPageOff ∧
      m'.load .u32 P.pnTruncBlock P.pnTruncOff =
        m.load .u32 P.pnTruncBlock P.pnTruncOff ∧
      m'.load .u32 P.walBlock (P.walOff + 96) =
        .ok (.int ((candidate order previous f).a : Int)) ∧
      m'.load .u32 P.walBlock (P.walOff + 100) =
        .ok (.int ((candidate order previous f).b : Int)) ∧
      m'.next = m.next + 2 ∧
      WalDecoderFrame P m m' true ∧
      (∀ j, j < 24 → m'.cell? P.frameBlock (P.frameOff + j) =
        m.cell? P.frameBlock (P.frameOff + j)) ∧
      (∀ j, j < f.page.length → m'.cell? P.dataBlock (P.dataOff + j) =
        m.cell? P.dataBlock (P.dataOff + j)) := by
  have hadm : WalDecoderAdmitted P order previous f m := h
  obtain ⟨hwalLen, hmagic, hhdrLen, hpageEq, hpageHelper, hfresh, hlive, hwalNe0,
    hpiNe0, hpnNe0, hdataNe0, hframeNe0, hwalInb, hwalAl, hszLoad, hbigEnd,
    hsaltCells, hprevA, hprevB, hprevAlt, hprevBlt, hwalWr, hframeInb, hframeAl,
    hframeCells, hdataInb, hdataAl, hdataCells, hpiInb, hpiWr, hpiAl, hpnInb,
    hpnWr, hpnAl, hdisjPiPn, hdisjPiWal, hdisjPnWal, hdisjPiFrame, hdisjPnFrame,
    hdisjPiData, hdisjPnData, hdisjWalFrame, hdisjWalData⟩ := hadm
  have hinit : initState walDecoderEmittedFunc walDecoderProg (WalDecoderArgs P) m =
      ⟨Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P),
        m, walDecoderProg, .int, walDecDeclChain, .stop⟩ := by
    simp [Sealean.C.Source.initState, walDecoderEmittedFunc, walDecodeCanonBody_eq_chain]
  obtain ⟨env, m₁, m₂, n, hrunPre, haFrame, haCksum, haData, hpiPageEnv,
    hpnTruncEnv, hpgnoEnv, hnext1, hblocks1, hnew1, hlive1, hnext2, hpres2,
    hout, hmeta1, hcandA, hcandB, houtPi, houtPn, hlive2, hfresh2, hframeInb2,
    hframeCells2, hpageCells2, hframeCellsM2, hpageCellsM2, hpresPre, hcellsPre,
    hfresh4Pre⟩ := walDec_latePrefix h hguard
  obtain ⟨m', nm, hrunM, hnextM, hnewM, hblocksM, hloadA, hloadB, hcellsPresM,
    hpresM, hfresh4M⟩ :=
    walDec_mismatchRunA (m := m₂) (m0 := m) hframeInb2 hframeCells2 hfresh2 hlive2
      hprevAlt hprevBlt hfresh4Pre haFrame haCksum hcandA hcandB hne
  obtain ⟨blkPi, hblkPi, -⟩ := wal_inBounds hpiInb
  have hpiLt : P.piPageBlock < m.next := hlive P.piPageBlock blkPi hblkPi
  have hpiNe2 : P.piPageBlock ≠ m₂.next := by
    rw [hnext2, hnext1]
    exact Nat.ne_of_lt (Nat.lt_succ_of_lt hpiLt)
  have houtPi' : m'.load .u32 P.piPageBlock P.piPageOff =
      m.load .u32 P.piPageBlock P.piPageOff :=
    (wal_load_blocks_eq (c := .u32) (o := P.piPageOff)
      (hblocksM P.piPageBlock hpiNe2)).trans houtPi
  obtain ⟨blkPn, hblkPn, -⟩ := wal_inBounds hpnInb
  have hpnLt : P.pnTruncBlock < m.next := hlive P.pnTruncBlock blkPn hblkPn
  have hpnNe2 : P.pnTruncBlock ≠ m₂.next := by
    rw [hnext2, hnext1]
    exact Nat.ne_of_lt (Nat.lt_succ_of_lt hpnLt)
  have houtPn' : m'.load .u32 P.pnTruncBlock P.pnTruncOff =
      m.load .u32 P.pnTruncBlock P.pnTruncOff :=
    (wal_load_blocks_eq (c := .u32) (o := P.pnTruncOff)
      (hblocksM P.pnTruncBlock hpnNe2)).trans houtPn
  have hnextTot : m'.next = m.next + 2 := by
    rw [hnextM, hnext2, hnext1]
  obtain ⟨frblk, hfrblk, -⟩ := wal_inBounds hframeInb
  have hframeLt : P.frameBlock < m.next := hlive P.frameBlock frblk hfrblk
  have hframeNe2 : P.frameBlock ≠ m₂.next := by
    rw [hnext2, hnext1]
    exact Nat.ne_of_lt (Nat.lt_succ_of_lt hframeLt)
  have hframeFinal : ∀ j, j < 24 → m'.cell? P.frameBlock (P.frameOff + j) =
      m.cell? P.frameBlock (P.frameOff + j) := by
    intro j hj
    rw [wal_cell_blocks_eq (hblocksM P.frameBlock hframeNe2)]
    exact hframeCellsM2 j hj
  obtain ⟨dblk, hdblk, -⟩ := wal_inBounds hdataInb
  have hdataLt : P.dataBlock < m.next := hlive P.dataBlock dblk hdblk
  have hdataNe2 : P.dataBlock ≠ m₂.next := by
    rw [hnext2, hnext1]
    exact Nat.ne_of_lt (Nat.lt_succ_of_lt hdataLt)
  have hpageFinal : ∀ j, j < f.page.length → m'.cell? P.dataBlock (P.dataOff + j) =
      m.cell? P.dataBlock (P.dataOff + j) := by
    intro j hj
    rw [wal_cell_blocks_eq (hblocksM P.dataBlock hdataNe2)]
    exact hpageCellsM2 j hj
  have hrunAll : SRunN (initState walDecoderEmittedFunc walDecoderProg
      (WalDecoderArgs P) m) (n + nm) (.ret (.int 0) m') := by
    rw [hinit]
    exact sRunN_append hrunPre hrunM
  have hmeta := SRunN_oldMeta hrunAll (OldMeta.refl m)
  refine ⟨m', SHaltsTo.ret hrunAll, houtPi', houtPn', hloadA, hloadB, hnextTot,
    ?_, hframeFinal, hpageFinal⟩
  refine ⟨WalDecCellsPres.trans hpresPre hcellsPre hcellsPresM, ?_, hfresh4M, ?_, ?_⟩
  · intro b blk hb
    exact hmeta.2 b blk hb (hlive b blk hb)
  · rw [hnextTot]; exact Nat.le_add_right _ _
  · rw [hnextTot]; exact Nat.add_le_add_left (by decide : 2 ≤ 4) m.next

/-- The checksum-word-B mismatch row. -/
theorem walDecodeFrame_mismatchB (P : WalDecoderPointers) (order : ByteOrder)
    (previous : Checksum) (f : Frame) (m : Mem)
    (h : WalDecoderAdmitted P order previous f m)
    (hguard : guardsHold f = true)
    (ha : (candidate order previous f).a =
      (decodeFrameHeader f.hdr).checksum.a)
    (hne : (candidate order previous f).b ≠
      (decodeFrameHeader f.hdr).checksum.b) :
    ∃ m' : Mem,
      SHaltsTo (initState walDecoderEmittedFunc walDecoderProg (WalDecoderArgs P) m)
        (.ret (.int 0) m') ∧
      m'.load .u32 P.piPageBlock P.piPageOff =
        m.load .u32 P.piPageBlock P.piPageOff ∧
      m'.load .u32 P.pnTruncBlock P.pnTruncOff =
        m.load .u32 P.pnTruncBlock P.pnTruncOff ∧
      m'.load .u32 P.walBlock (P.walOff + 96) =
        .ok (.int ((candidate order previous f).a : Int)) ∧
      m'.load .u32 P.walBlock (P.walOff + 100) =
        .ok (.int ((candidate order previous f).b : Int)) ∧
      m'.next = m.next + 3 ∧
      WalDecoderFrame P m m' true ∧
      (∀ j, j < 24 → m'.cell? P.frameBlock (P.frameOff + j) =
        m.cell? P.frameBlock (P.frameOff + j)) ∧
      (∀ j, j < f.page.length → m'.cell? P.dataBlock (P.dataOff + j) =
        m.cell? P.dataBlock (P.dataOff + j)) := by
  have hadm : WalDecoderAdmitted P order previous f m := h
  obtain ⟨hwalLen, hmagic, hhdrLen, hpageEq, hpageHelper, hfresh, hlive, hwalNe0,
    hpiNe0, hpnNe0, hdataNe0, hframeNe0, hwalInb, hwalAl, hszLoad, hbigEnd,
    hsaltCells, hprevA, hprevB, hprevAlt, hprevBlt, hwalWr, hframeInb, hframeAl,
    hframeCells, hdataInb, hdataAl, hdataCells, hpiInb, hpiWr, hpiAl, hpnInb,
    hpnWr, hpnAl, hdisjPiPn, hdisjPiWal, hdisjPnWal, hdisjPiFrame, hdisjPnFrame,
    hdisjPiData, hdisjPnData, hdisjWalFrame, hdisjWalData⟩ := hadm
  have hinit : initState walDecoderEmittedFunc walDecoderProg (WalDecoderArgs P) m =
      ⟨Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P),
        m, walDecoderProg, .int, walDecDeclChain, .stop⟩ := by
    simp [Sealean.C.Source.initState, walDecoderEmittedFunc, walDecodeCanonBody_eq_chain]
  obtain ⟨env, m₁, m₂, n, hrunPre, haFrame, haCksum, haData, hpiPageEnv,
    hpnTruncEnv, hpgnoEnv, hnext1, hblocks1, hnew1, hlive1, hnext2, hpres2,
    hout, hmeta1, hcandA, hcandB, houtPi, houtPn, hlive2, hfresh2, hframeInb2,
    hframeCells2, hpageCells2, hframeCellsM2, hpageCellsM2, hpresPre, hcellsPre,
    hfresh4Pre⟩ := walDec_latePrefix h hguard
  obtain ⟨m', nm, hrunM, hnextM, hnewM0, hnewM1, hblocksM, hloadA, hloadB,
    hcellsPresM, hpresM, hfresh4M⟩ :=
    walDec_mismatchRunB (m := m₂) (m0 := m) hframeInb2 hframeCells2 hfresh2 hlive2
      hprevAlt hprevBlt hfresh4Pre haFrame haCksum hcandA hcandB ha hne
  obtain ⟨blkPi, hblkPi, -⟩ := wal_inBounds hpiInb
  have hpiLt : P.piPageBlock < m.next := hlive P.piPageBlock blkPi hblkPi
  have hpiLt2 : P.piPageBlock < m₂.next := by
    rw [hnext2, hnext1]; exact Nat.lt_succ_of_lt hpiLt
  have hpiNe1 : P.piPageBlock ≠ m₂.next := Nat.ne_of_lt hpiLt2
  have hpiNe1' : P.piPageBlock ≠ m₂.next + 1 :=
    Nat.ne_of_lt (Nat.lt_trans hpiLt2 (Nat.lt_succ_self _))
  have houtPi' : m'.load .u32 P.piPageBlock P.piPageOff =
      m.load .u32 P.piPageBlock P.piPageOff :=
    (wal_load_blocks_eq (c := .u32) (o := P.piPageOff)
      (hblocksM P.piPageBlock hpiNe1 hpiNe1')).trans houtPi
  obtain ⟨blkPn, hblkPn, -⟩ := wal_inBounds hpnInb
  have hpnLt : P.pnTruncBlock < m.next := hlive P.pnTruncBlock blkPn hblkPn
  have hpnLt2 : P.pnTruncBlock < m₂.next := by
    rw [hnext2, hnext1]; exact Nat.lt_succ_of_lt hpnLt
  have hpnNe1 : P.pnTruncBlock ≠ m₂.next := Nat.ne_of_lt hpnLt2
  have hpnNe1' : P.pnTruncBlock ≠ m₂.next + 1 :=
    Nat.ne_of_lt (Nat.lt_trans hpnLt2 (Nat.lt_succ_self _))
  have houtPn' : m'.load .u32 P.pnTruncBlock P.pnTruncOff =
      m.load .u32 P.pnTruncBlock P.pnTruncOff :=
    (wal_load_blocks_eq (c := .u32) (o := P.pnTruncOff)
      (hblocksM P.pnTruncBlock hpnNe1 hpnNe1')).trans houtPn
  have hnextTot : m'.next = m.next + 3 := by
    rw [hnextM, hnext2, hnext1]
  obtain ⟨frblk, hfrblk, -⟩ := wal_inBounds hframeInb
  have hframeLt : P.frameBlock < m.next := hlive P.frameBlock frblk hfrblk
  have hframeLt2 : P.frameBlock < m₂.next := by
    rw [hnext2, hnext1]; exact Nat.lt_succ_of_lt hframeLt
  have hframeNe1 : P.frameBlock ≠ m₂.next := Nat.ne_of_lt hframeLt2
  have hframeNe1' : P.frameBlock ≠ m₂.next + 1 :=
    Nat.ne_of_lt (Nat.lt_trans hframeLt2 (Nat.lt_succ_self _))
  have hframeFinal : ∀ j, j < 24 → m'.cell? P.frameBlock (P.frameOff + j) =
      m.cell? P.frameBlock (P.frameOff + j) := by
    intro j hj
    rw [wal_cell_blocks_eq (hblocksM P.frameBlock hframeNe1 hframeNe1')]
    exact hframeCellsM2 j hj
  obtain ⟨dblk, hdblk, -⟩ := wal_inBounds hdataInb
  have hdataLt : P.dataBlock < m.next := hlive P.dataBlock dblk hdblk
  have hdataLt2 : P.dataBlock < m₂.next := by
    rw [hnext2, hnext1]; exact Nat.lt_succ_of_lt hdataLt
  have hdataNe1 : P.dataBlock ≠ m₂.next := Nat.ne_of_lt hdataLt2
  have hdataNe1' : P.dataBlock ≠ m₂.next + 1 :=
    Nat.ne_of_lt (Nat.lt_trans hdataLt2 (Nat.lt_succ_self _))
  have hpageFinal : ∀ j, j < f.page.length → m'.cell? P.dataBlock (P.dataOff + j) =
      m.cell? P.dataBlock (P.dataOff + j) := by
    intro j hj
    rw [wal_cell_blocks_eq (hblocksM P.dataBlock hdataNe1 hdataNe1')]
    exact hpageCellsM2 j hj
  have hrunAll : SRunN (initState walDecoderEmittedFunc walDecoderProg
      (WalDecoderArgs P) m) (n + nm) (.ret (.int 0) m') := by
    rw [hinit]
    exact sRunN_append hrunPre hrunM
  have hmeta := SRunN_oldMeta hrunAll (OldMeta.refl m)
  refine ⟨m', SHaltsTo.ret hrunAll, houtPi', houtPn', hloadA, hloadB, hnextTot,
    ?_, hframeFinal, hpageFinal⟩
  refine ⟨WalDecCellsPres.trans hpresPre hcellsPre hcellsPresM, ?_, hfresh4M, ?_, ?_⟩
  · intro b blk hb
    exact hmeta.2 b blk hb (hlive b blk hb)
  · rw [hnextTot]; exact Nat.le_add_right _ _
  · rw [hnextTot]; exact Nat.add_le_add_left (by decide : 3 ≤ 4) m.next

/-- The accept row. -/
theorem walDecodeFrame_accept (P : WalDecoderPointers) (order : ByteOrder)
    (previous : Checksum) (f : Frame) (m : Mem)
    (h : WalDecoderAdmitted P order previous f m)
    (hguard : guardsHold f = true)
    (heq : candidate order previous f = (decodeFrameHeader f.hdr).checksum) :
    ∃ m' : Mem,
      SHaltsTo (initState walDecoderEmittedFunc walDecoderProg (WalDecoderArgs P) m)
        (.ret (.int 1) m') ∧
      m'.load .u32 P.piPageBlock P.piPageOff =
        .ok (.int ((decodeFrameHeader f.hdr).pageNo : Int)) ∧
      m'.load .u32 P.pnTruncBlock P.pnTruncOff =
        .ok (.int ((decodeFrameHeader f.hdr).dbSize : Int)) ∧
      m'.load .u32 P.walBlock (P.walOff + 96) =
        .ok (.int ((candidate order previous f).a : Int)) ∧
      m'.load .u32 P.walBlock (P.walOff + 100) =
        .ok (.int ((candidate order previous f).b : Int)) ∧
      m'.next = m.next + 4 ∧
      WalDecoderFrame P m m' true ∧
      (∀ j, j < 24 → m'.cell? P.frameBlock (P.frameOff + j) =
        m.cell? P.frameBlock (P.frameOff + j)) ∧
      (∀ j, j < f.page.length → m'.cell? P.dataBlock (P.dataOff + j) =
        m.cell? P.dataBlock (P.dataOff + j)) := by
  have hadm : WalDecoderAdmitted P order previous f m := h
  obtain ⟨hwalLen, hmagic, hhdrLen, hpageEq, hpageHelper, hfresh, hlive, hwalNe0,
    hpiNe0, hpnNe0, hdataNe0, hframeNe0, hwalInb, hwalAl, hszLoad, hbigEnd,
    hsaltCells, hprevA, hprevB, hprevAlt, hprevBlt, hwalWr, hframeInb, hframeAl,
    hframeCells, hdataInb, hdataAl, hdataCells, hpiInb, hpiWr, hpiAl, hpnInb,
    hpnWr, hpnAl, hdisjPiPn, hdisjPiWal, hdisjPnWal, hdisjPiFrame, hdisjPnFrame,
    hdisjPiData, hdisjPnData, hdisjWalFrame, hdisjWalData⟩ := hadm
  have hinit : initState walDecoderEmittedFunc walDecoderProg (WalDecoderArgs P) m =
      ⟨Sealean.C.Source.bindParams walDecoderEmittedFunc.params (WalDecoderArgs P),
        m, walDecoderProg, .int, walDecDeclChain, .stop⟩ := by
    simp [Sealean.C.Source.initState, walDecoderEmittedFunc, walDecodeCanonBody_eq_chain]
  obtain ⟨env, m₁, m₂, n, hrunPre, haFrame, haCksum, haData, hpiPageEnv,
    hpnTruncEnv, hpgnoEnv, hnext1, hblocks1, hnew1, hlive1, hnext2, hpres2,
    hout, hmeta1, hcandA, hcandB, houtPi, houtPn, hlive2, hfresh2, hframeInb2,
    hframeCells2, hpageCells2, hframeCellsM2, hpageCellsM2, hpresPre, hcellsPre,
    hfresh4Pre⟩ := walDec_latePrefix h hguard
  have heqA : (candidate order previous f).a =
      (decodeFrameHeader f.hdr).checksum.a := congrArg Checksum.a heq
  have heqB : (candidate order previous f).b =
      (decodeFrameHeader f.hdr).checksum.b := congrArg Checksum.b heq
  obtain ⟨m₃, nm, hrunOk, hnextOk, hnewM0, hnewM1, hblocksOk, hloadA3, hloadB3,
    hcellsPresOk, hpresOk, hfresh4Ok⟩ :=
    walDec_mismatchRunOk (m := m₂) (m0 := m) hframeInb2 hframeCells2 hfresh2 hlive2
      hprevAlt hprevBlt hfresh4Pre haFrame haCksum hcandA hcandB heqA heqB
  -- the frame and page facts at the post-comparison heap
  obtain ⟨frblk, hfrblk, -⟩ := wal_inBounds hframeInb
  have hframeLt : P.frameBlock < m.next := hlive P.frameBlock frblk hfrblk
  have hframeLt2 : P.frameBlock < m₂.next := by
    rw [hnext2, hnext1]; exact Nat.lt_succ_of_lt hframeLt
  have hfr1 : P.frameBlock ≠ m₂.next := Nat.ne_of_lt hframeLt2
  have hfr2 : P.frameBlock ≠ m₂.next + 1 :=
    Nat.ne_of_lt (Nat.lt_trans hframeLt2 (Nat.lt_succ_self _))
  have hframeInb3 : m₃.inBounds P.frameBlock P.frameOff 24 = true := by
    unfold Mem.inBounds
    rw [hblocksOk P.frameBlock hfr1 hfr2]
    unfold Mem.inBounds at hframeInb2
    exact hframeInb2
  have hframeCells3 : ∀ j, j < 24 →
      m₃.cell? P.frameBlock (P.frameOff + j) = some (.byte (f.hdr.getD j 0)) := by
    intro j hj
    rw [wal_cell_blocks_eq (hblocksOk P.frameBlock hfr1 hfr2)]
    exact hframeCells2 j hj
  obtain ⟨dblk, hdblk, -⟩ := wal_inBounds hdataInb
  have hdataLt : P.dataBlock < m.next := hlive P.dataBlock dblk hdblk
  have hdataLt2 : P.dataBlock < m₂.next := by
    rw [hnext2, hnext1]; exact Nat.lt_succ_of_lt hdataLt
  have hdb1 : P.dataBlock ≠ m₂.next := Nat.ne_of_lt hdataLt2
  have hdb2 : P.dataBlock ≠ m₂.next + 1 :=
    Nat.ne_of_lt (Nat.lt_trans hdataLt2 (Nat.lt_succ_self _))
  have hfresh3 : m₃.blocks m₃.next = none := by
    rw [hnextOk]
    rw [hblocksOk (m₂.next + 2)
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (Nat.add_le_add_left (by decide : 1 ≤ 2) _)))
      (Nat.ne_of_gt (Nat.lt_succ_self _))]
    cases hb : m₂.blocks (m₂.next + 2) with
    | none => rfl
    | some blk => exact absurd (hlive2 _ blk hb) (Nat.not_lt.mpr (Nat.le_add_right _ _))
  have hlive3 : ∀ (b : Block) (blk : Alloc), m₃.blocks b = some blk → b < m₃.next := by
    intro b blk hb
    rw [hnextOk]
    by_cases hb0 : b = m₂.next
    · subst hb0
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (Nat.add_le_add_left (by decide : 1 ≤ 2) _)
    · by_cases hb1 : b = m₂.next + 1
      · subst hb1; exact Nat.lt_succ_self _
      · have hb2 : m₂.blocks b = some blk := by
          rw [← hblocksOk b hb0 hb1]; exact hb
        exact Nat.lt_of_lt_of_le (hlive2 b blk hb2) (Nat.le_add_right m₂.next 2)
  -- transport the admission's output and context facts
  have hmeta3 : OldMeta m m₃ := by
    have hrun3 : SRunN (initState walDecoderEmittedFunc walDecoderProg
        (WalDecoderArgs P) m) (n + nm)
        (.step ⟨Env.update (Env.update env "tmp2" (.int ((beWordAt f.hdr 16 : Nat) : Int)))
          "tmp" (.int ((beWordAt f.hdr 20 : Nat) : Int)),
          m₃, walDecoderProg, .int, walDecBodyPostMismatch, .stop⟩) := by
      rw [hinit]
      exact sRunN_append hrunPre hrunOk
    exact SRunN_oldMeta hrun3 (OldMeta.refl m)
  obtain ⟨blkPi, hblkPi, hszPi⟩ := wal_inBounds hpiInb
  have hpiLt : P.piPageBlock < m.next := hlive P.piPageBlock blkPi hblkPi
  obtain ⟨blkPi3, hblkPi3, hszPi3, hwrPi3⟩ :=
    hmeta3.2 P.piPageBlock blkPi hblkPi hpiLt
  have hpiInb3 : m₃.inBounds P.piPageBlock P.piPageOff 4 = true :=
    inBounds_of_le hblkPi3 (by rw [hszPi3]; exact hszPi)
  obtain ⟨blkPiW, hblkPiW, hcanPiW⟩ := wal_writable hpiWr
  have hPiWEq : blkPiW = blkPi := Option.some.inj (hblkPiW.symm.trans hblkPi)
  rw [hPiWEq] at hcanPiW
  have hpiWr3 : m₃.writable P.piPageBlock P.piPageOff 4 = true :=
    writable_of_canWrite hblkPi3 (by
      rw [show blkPi3.canWrite P.piPageOff 4 = blkPi.canWrite P.piPageOff 4 by
        unfold Alloc.canWrite; rw [hwrPi3]]
      exact hcanPiW)
  obtain ⟨blkPn, hblkPn, hszPn⟩ := wal_inBounds hpnInb
  have hpnLt : P.pnTruncBlock < m.next := hlive P.pnTruncBlock blkPn hblkPn
  obtain ⟨blkPn3, hblkPn3, hszPn3, hwrPn3⟩ :=
    hmeta3.2 P.pnTruncBlock blkPn hblkPn hpnLt
  have hpnInb3 : m₃.inBounds P.pnTruncBlock P.pnTruncOff 4 = true :=
    inBounds_of_le hblkPn3 (by rw [hszPn3]; exact hszPn)
  obtain ⟨blkPnW, hblkPnW, hcanPnW⟩ := wal_writable hpnWr
  have hPnWEq : blkPnW = blkPn := Option.some.inj (hblkPnW.symm.trans hblkPn)
  rw [hPnWEq] at hcanPnW
  have hpnWr3 : m₃.writable P.pnTruncBlock P.pnTruncOff 4 = true :=
    writable_of_canWrite hblkPn3 (by
      rw [show blkPn3.canWrite P.pnTruncOff 4 = blkPn.canWrite P.pnTruncOff 4 by
        unfold Alloc.canWrite; rw [hwrPn3]]
      exact hcanPnW)
  obtain ⟨blkw, hblkw, hszw⟩ := wal_inBounds hwalInb
  have hwalLt : P.walBlock < m.next := hlive P.walBlock blkw hblkw
  obtain ⟨blkw3, hblkw3, hszw3, -⟩ := hmeta3.2 P.walBlock blkw hblkw hwalLt
  have hwalInb3 : m₃.inBounds P.walBlock P.walOff 144 = true :=
    inBounds_of_le hblkw3 (by rw [hszw3]; exact hszw)
  obtain ⟨datblk, hdatblk, hdatsz⟩ := wal_inBounds hdataInb
  obtain ⟨datblk3, hdatblk3, hdatsz3, -⟩ := hmeta3.2 P.dataBlock datblk hdatblk hdataLt
  have hdataInb3 : m₃.inBounds P.dataBlock P.dataOff f.page.length = true :=
    inBounds_of_le hdatblk3 (by rw [hdatsz3]; exact hdatsz)
  -- the environment facts at the accept heap
  have haFrame3 : (Env.update (Env.update env "tmp2"
      (.int ((beWordAt f.hdr 16 : Nat) : Int))) "tmp"
      (.int ((beWordAt f.hdr 20 : Nat) : Int))) "aFrame" =
      some (.ptr P.frameBlock P.frameOff) := by
    simp [Env.update, haFrame]
  have hpiPage3 : (Env.update (Env.update env "tmp2"
      (.int ((beWordAt f.hdr 16 : Nat) : Int))) "tmp"
      (.int ((beWordAt f.hdr 20 : Nat) : Int))) "piPage" =
      some (.ptr P.piPageBlock P.piPageOff) := by
    simp [Env.update, hpiPageEnv]
  have hpnTrunc3 : (Env.update (Env.update env "tmp2"
      (.int ((beWordAt f.hdr 16 : Nat) : Int))) "tmp"
      (.int ((beWordAt f.hdr 20 : Nat) : Int))) "pnTruncate" =
      some (.ptr P.pnTruncBlock P.pnTruncOff) := by
    simp [Env.update, hpnTruncEnv]
  have hpgno3 : (Env.update (Env.update env "tmp2"
      (.int ((beWordAt f.hdr 16 : Nat) : Int))) "tmp"
      (.int ((beWordAt f.hdr 20 : Nat) : Int))) "pgno" =
      some (.int ((decodeFrameHeader f.hdr).pageNo : Int)) := by
    simp [Env.update, hpgnoEnv, decodeFrameHeader]
  obtain ⟨m₄, n4, hrun4, hnext4, hnew4, hpres4, hcellsPres4, hfresh4_4,
    houtPi4, houtPn4, hwal96, hwal100, hframe4, hpage4⟩ :=
    walDec_acceptRun (m := m₃) (m0 := m) hframeInb3 hframeCells3 hdataInb3 hfresh3
      hlive3 hfresh4Ok hwalInb3 hwalAl hpiInb3 hpiWr3 hpiAl hpnInb3 hpnWr3 hpnAl
      hdisjPiPn hdisjPiFrame hdisjPnFrame hdisjPiData hdisjPnData hdisjPiWal
      hdisjPnWal haFrame3 hpiPage3 hpnTrunc3 hpgno3
  have hnextTot : m₄.next = m.next + 4 := by
    rw [hnext4, hnextOk, hnext2, hnext1]
  have hframeFinal : ∀ j, j < 24 → m₄.cell? P.frameBlock (P.frameOff + j) =
      m.cell? P.frameBlock (P.frameOff + j) := by
    intro j hj
    exact (hframe4 j hj).trans ((wal_cell_blocks_eq
      (hblocksOk P.frameBlock hfr1 hfr2)).trans (hframeCellsM2 j hj))
  have hpageFinal : ∀ j, j < f.page.length → m₄.cell? P.dataBlock (P.dataOff + j) =
      m.cell? P.dataBlock (P.dataOff + j) := by
    intro j hj
    exact (hpage4 j hj).trans ((wal_cell_blocks_eq
      (hblocksOk P.dataBlock hdb1 hdb2)).trans (hpageCellsM2 j hj))
  have hloadA4 : m₄.load .u32 P.walBlock (P.walOff + 96) =
      .ok (.int ((candidate order previous f).a : Int)) := hwal96.trans hloadA3
  have hloadB4 : m₄.load .u32 P.walBlock (P.walOff + 100) =
      .ok (.int ((candidate order previous f).b : Int)) := hwal100.trans hloadB3
  have hrunAll : SRunN (initState walDecoderEmittedFunc walDecoderProg
      (WalDecoderArgs P) m) ((n + nm) + n4) (.ret (.int 1) m₄) := by
    rw [hinit]
    exact sRunN_append (sRunN_append hrunPre hrunOk) hrun4
  have hmeta := SRunN_oldMeta hrunAll (OldMeta.refl m)
  have hcellsPre3 : WalDecCellsPres P m m₃ true :=
    WalDecCellsPres.trans hpresPre hcellsPre hcellsPresOk
  have hpresPre3 : ∀ (b : Block) (blk : Alloc), m.blocks b = some blk →
      ∃ blk', m₃.blocks b = some blk' := by
    intro b blk hb
    obtain ⟨b2, hb2⟩ := hpresPre b blk hb
    obtain ⟨b3, hb3⟩ := hpresOk b b2 hb2
    exact ⟨b3, hb3⟩
  refine ⟨m₄, SHaltsTo.ret hrunAll, houtPi4, houtPn4, hloadA4, hloadB4, hnextTot,
    ?_, hframeFinal, hpageFinal⟩
  refine ⟨WalDecCellsPres.trans hpresPre3 hcellsPre3 hcellsPres4, ?_, hfresh4_4,
    ?_, ?_⟩
  · intro b blk hb
    exact hmeta.2 b blk hb (hlive b blk hb)
  · rw [hnextTot]; exact Nat.le_add_right _ _
  · rw [hnextTot]; exact Nat.add_le_add_left (by decide : 4 ≤ 4) m.next

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-! ## Witness heaps for the exit rows -/

/-- The `Wal` context of a witness heap: 144 bytes carrying the page-size
bytes, the selector byte, the zero previous pair and the frame's salt. -/
def walWitnessWalAllocFor (f : Frame) (selector : UInt8) (psBytes : Bytes) : Alloc where
  size := 144
  data := fun j =>
    if j = 85 then .byte selector
    else if 56 ≤ j ∧ j < 60 then .byte (psBytes.getD (j - 56) 0)
    else if 96 ≤ j ∧ j < 104 then .byte 0
    else if 104 ≤ j ∧ j < 112 then .byte ((walSaltBytes f).getD (j - 104) 0)
    else .undef
  writable := fun _ => true

/-- The frame buffer of a witness heap: the frame header followed directly by
the page. -/
def walWitnessFrameAllocFor (f : Frame) : Alloc where
  size := f.hdr.length + f.page.length
  data := fun j => .byte ((f.hdr ++ f.page).getD j 0)
  writable := fun _ => true

/-- A witness heap for `f`: the `Wal` context in block 1, the header and page
in block 2, the `0xaa` output block in block 3, and the next identity at 4. -/
def walWitnessMemFor (f : Frame) (selector : UInt8) (psBytes : Bytes) : Mem where
  blocks := fun b =>
    if b = 1 then some (walWitnessWalAllocFor f selector psBytes)
    else if b = 2 then some (walWitnessFrameAllocFor f)
    else if b = 3 then some walWitnessOutAlloc
    else none
  next := 4

/-- The committed witness heap is the parameterized one at the accepted
little-endian frame. -/
theorem walWitnessMemFor_witness :
    walWitnessMemFor witnessFrame 0 walWitnessPageSizeBytes = walWitnessMem := rfl

/-- The live blocks of a witness heap are exactly 1, 2 and 3. -/
theorem walWitnessMemFor_blocks_cases {f : Frame} {selector : UInt8}
    {psBytes : Bytes} {b : Block} {blk : Alloc}
    (h : (walWitnessMemFor f selector psBytes).blocks b = some blk) :
    b = 1 ∨ b = 2 ∨ b = 3 := by
  by_cases h1 : b = 1
  · exact Or.inl h1
  by_cases h2 : b = 2
  · exact Or.inr (Or.inl h2)
  by_cases h3 : b = 3
  · exact Or.inr (Or.inr h3)
  · simp [walWitnessMemFor, h1, h2, h3] at h

/-- The `0xaa` output block's word at offset zero. -/
theorem walWitnessOut_load0 (f : Frame) (selector : UInt8) (psBytes : Bytes) :
    (walWitnessMemFor f selector psBytes).load .u32 3 0 =
      .ok (.int (0xAAAAAAAA : Int)) := rfl

/-- The `0xaa` output block's word at offset four. -/
theorem walWitnessOut_load4 (f : Frame) (selector : UInt8) (psBytes : Bytes) :
    (walWitnessMemFor f selector psBytes).load .u32 3 4 =
      .ok (.int (0xAAAAAAAA : Int)) := rfl

/-- Admission on a witness heap whose byte-level facts are supplied. -/
theorem walDecoderAdmitted_witnessFor (f : Frame) (selector : UInt8)
    (psBytes : Bytes) (order : ByteOrder)
    (hmagic : orderOfMagic (decodeWalHeader f.wal).magic = some order)
    (hselector : selector = (if order = .little then 0 else 1))
    (hpsWord : leWord [psBytes.getD 0 0, psBytes.getD 1 0,
      psBytes.getD 2 0, psBytes.getD 3 0] = (decodeWalHeader f.wal).pageSize)
    (hwalLen : 24 ≤ f.wal.length)
    (hhdrLen : f.hdr.length = 24)
    (hpageEq : f.page.length = (decodeWalHeader f.wal).pageSize ∨
      (decodeWalHeader f.wal).pageSize = 0)
    (hpageHelper : (decodeWalHeader f.wal).pageSize = 0 ∨
      HelperLength (decodeWalHeader f.wal).pageSize) :
    WalDecoderAdmitted walWitnessPointers order ⟨0, 0⟩ f
      (walWitnessMemFor f selector psBytes) := by
  have hnext : (walWitnessMemFor f selector psBytes).blocks 4 = none := by
    simp [walWitnessMemFor]
  have hlt : ∀ (b : Block) (blk : Alloc),
      (walWitnessMemFor f selector psBytes).blocks b = some blk → b < 4 := by
    intro b blk hb
    rcases walWitnessMemFor_blocks_cases hb with h1 | h2 | h3
    · subst h1; decide
    · subst h2; decide
    · subst h3; decide
  have hsalt : ∀ j, j < 8 →
      (walWitnessMemFor f selector psBytes).cell? 1 (0 + 104 + j) =
        some (.byte ((walSaltBytes f).getD j 0)) := by
    intro j hj
    have hsize : 104 + j < 144 := by
      have h := Nat.add_lt_add_left hj 104
      exact Nat.lt_trans (by simpa using h) (by decide : 112 < 144)
    have hne : 104 + j ≠ 85 := by
      intro h
      exact absurd (h ▸ Nat.le_add_right 104 j) (by decide : ¬ 104 ≤ 85)
    have hnot1 : ¬ (56 ≤ 104 + j ∧ 104 + j < 60) := by
      intro h
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_right 104 j) h.2)
        (by decide : ¬ 104 < 60)
    have hnot2 : ¬ (96 ≤ 104 + j ∧ 104 + j < 104) :=
      fun h => Nat.not_lt.mpr (Nat.le_add_right 104 j) h.2
    have hin : 104 ≤ 104 + j ∧ 104 + j < 112 :=
      ⟨Nat.le_add_right 104 j, by simpa using Nat.add_lt_add_left hj 104⟩
    have hsub : 104 + j - 104 = j := Nat.add_sub_cancel_left 104 j
    simp [Mem.cell?, walWitnessMemFor, walWitnessWalAllocFor, hsize, hne,
      hnot1, hnot2, hin, hsub]
  have hsz : (walWitnessMemFor f selector psBytes).load .u32 1 (0 + 56) =
      .ok (.int ((decodeWalHeader f.wal).pageSize : Int)) := by
    have hblk : (walWitnessMemFor f selector psBytes).blocks 1 =
        some (walWitnessWalAllocFor f selector psBytes) := by simp [walWitnessMemFor]
    have hle := load_u32_eq_leWord (m := walWitnessMemFor f selector psBytes)
      (b := 1) (blk := walWitnessWalAllocFor f selector psBytes) (o := 0 + 56)
      (d := fun i => psBytes.getD i 0) hblk
      (by show (0 + 56) + 4 ≤ 144; decide) (by decide)
      (by
        intro i hi
        have hne : (0 + 56) + i ≠ 85 := by
          intro h
          have hlt : (0 + 56) + i < 60 := by simpa using Nat.add_lt_add_left hi 56
          exact absurd (h ▸ hlt) (by decide : ¬ (85 : Nat) < 60)
        have hin : 56 ≤ (0 + 56) + i ∧ (0 + 56) + i < 60 :=
          ⟨Nat.le_add_right 56 i, by simpa using Nat.add_lt_add_left hi 56⟩
        have hsub : (0 + 56) + i - 56 = i := Nat.add_sub_cancel_left 56 i
        simp [walWitnessWalAllocFor, hne, hin, hsub])
    rw [hle, hpsWord]
  have hbig : (walWitnessMemFor f selector psBytes).load .u8 1 (0 + 85) =
      .ok (.int (if order = .little then 0 else 1)) := by
    have hblk : (walWitnessMemFor f selector psBytes).blocks 1 =
        some (walWitnessWalAllocFor f selector psBytes) := by simp [walWitnessMemFor]
    have hload := load_u8_byte (m := walWitnessMemFor f selector psBytes) (b := 1)
      (o := 0 + 85) (blk := walWitnessWalAllocFor f selector psBytes) (v := selector)
      hblk (by show (0 + 85) < 144; decide) (by simp [walWitnessWalAllocFor])
    rw [hload, hselector]
    cases order <;> rfl
  have hframeInb : (walWitnessMemFor f selector psBytes).inBounds 2 0 24 = true := by
    have hle : 24 ≤ f.hdr.length + f.page.length := by
      rw [hhdrLen]
      exact Nat.le_add_right 24 f.page.length
    simp [Mem.inBounds, walWitnessMemFor, walWitnessFrameAllocFor, hle]
  have hframeCells : ∀ j, j < 24 →
      (walWitnessMemFor f selector psBytes).cell? 2 (0 + j) =
        some (.byte (f.hdr.getD j 0)) := by
    intro j hj
    have hjlen : j < f.hdr.length := by rw [hhdrLen]; exact hj
    have hsize : j < f.hdr.length + f.page.length :=
      Nat.lt_of_lt_of_le hjlen (Nat.le_add_right f.hdr.length f.page.length)
    have hcell : (walWitnessMemFor f selector psBytes).cell? 2 (0 + j) =
        some (.byte ((f.hdr ++ f.page).getD (0 + j) 0)) := by
      simp [Mem.cell?, walWitnessMemFor, walWitnessFrameAllocFor, hsize]
    rw [hcell]
    have hget := walGetD_append_left f.hdr f.page (0 : UInt8) j hjlen
    simpa using congrArg (fun v => some (MemVal.byte v)) hget
  have hdataInb : (walWitnessMemFor f selector psBytes).inBounds 2 24 f.page.length = true := by
    have hle : 24 + f.page.length ≤ f.hdr.length + f.page.length := by
      rw [hhdrLen]
      exact Nat.le_refl _
    simp [Mem.inBounds, walWitnessMemFor, walWitnessFrameAllocFor, hle]
  have hdataCells : ∀ j, j < f.page.length →
      (walWitnessMemFor f selector psBytes).cell? 2 (24 + j) =
        some (.byte (f.page.getD j 0)) := by
    intro j hj
    have hsize : 24 + j < f.hdr.length + f.page.length := by
      rw [hhdrLen]
      exact Nat.add_lt_add_left hj 24
    have hcell : (walWitnessMemFor f selector psBytes).cell? 2 (24 + j) =
        some (.byte ((f.hdr ++ f.page).getD (24 + j) 0)) := by
      simp [Mem.cell?, walWitnessMemFor, walWitnessFrameAllocFor, hsize]
    rw [hcell]
    have hget := walGetD_append_right f.hdr f.page (0 : UInt8) j hj
    rw [hhdrLen] at hget
    simpa using congrArg (fun v => some (MemVal.byte v)) hget
  refine ⟨hwalLen, hmagic, hhdrLen, hpageEq, hpageHelper, hnext, hlt,
    by decide, by decide, by decide, by decide, by decide, rfl,
    rfl, hsz, hbig, hsalt, rfl, rfl, by decide, by decide,
    rfl, hframeInb, rfl, hframeCells, hdataInb, rfl, hdataCells,
    rfl, rfl, by decide, rfl, rfl, by decide,
    by unfold DisjointRanges; exact Or.inr (Or.inr (Or.inr (Or.inl (by decide)))),
    by unfold DisjointRanges; exact Or.inr (Or.inr (Or.inl (by decide))),
    by unfold DisjointRanges; exact Or.inr (Or.inr (Or.inl (by decide))),
    by unfold DisjointRanges; exact Or.inr (Or.inr (Or.inl (by decide))),
    by unfold DisjointRanges; exact Or.inr (Or.inr (Or.inl (by decide))),
    by unfold DisjointRanges; exact Or.inr (Or.inr (Or.inl (by decide))),
    by unfold DisjointRanges; exact Or.inr (Or.inr (Or.inl (by decide))),
    by unfold DisjointRanges; exact Or.inr (Or.inr (Or.inl (by decide))),
    by unfold DisjointRanges; exact Or.inr (Or.inr (Or.inl (by decide)))⟩

/-! ## The exit-row witnesses' concrete facts -/

theorem witnessFrame_pageNo : (decodeFrameHeader witnessFrame.hdr).pageNo = 1 := by decide

theorem witnessFrame_dbSize : (decodeFrameHeader witnessFrame.hdr).dbSize = 0 := by decide

theorem witnessFrame_stored :
    (decodeFrameHeader witnessFrame.hdr).checksum = witnessChecksum := by decide

theorem witnessFrame_candidate :
    candidate .little ⟨0, 0⟩ witnessFrame = witnessChecksum := by decide

theorem witnessFrame_guards : guardsHold witnessFrame = true := by decide

theorem witnessFrameBig_pageNo : (decodeFrameHeader witnessFrameBig.hdr).pageNo = 1 := by
  decide

theorem witnessFrameBig_dbSize : (decodeFrameHeader witnessFrameBig.hdr).dbSize = 0 := by
  decide

theorem witnessFrameBig_stored :
    (decodeFrameHeader witnessFrameBig.hdr).checksum = witnessChecksumBig := by decide

theorem witnessFrameBig_candidate :
    candidate .big ⟨0, 0⟩ witnessFrameBig = witnessChecksumBig := by decide

theorem witnessFrameBig_guards : guardsHold witnessFrameBig = true := by decide

theorem witnessBadSalt_salt_ne :
    walSaltBytes witnessFrameBadSalt ≠ frameSaltBytes witnessFrameBadSalt := by decide

theorem witnessPageZero_salt :
    walSaltBytes witnessFramePageZero = frameSaltBytes witnessFramePageZero := by decide

theorem witnessPageZero_pageNo :
    (decodeFrameHeader witnessFramePageZero.hdr).pageNo = 0 := by decide

theorem witnessNoPageSize_salt :
    walSaltBytes witnessFrameNoPageSize = frameSaltBytes witnessFrameNoPageSize := by decide

theorem witnessNoPageSize_pageNo :
    (decodeFrameHeader witnessFrameNoPageSize.hdr).pageNo ≠ 0 := by decide

theorem witnessNoPageSize_size :
    (decodeWalHeader witnessFrameNoPageSize.wal).pageSize = 0 := by decide

theorem witnessBadA_guards : guardsHold witnessFrameBadA = true := by decide

theorem witnessBadA_bytes :
    witnessFrameBadA.hdr.take 8 ++ witnessFrameBadA.page =
      witnessFrame.hdr.take 8 ++ witnessFrame.page := by decide

theorem witnessBadA_candidate :
    candidate .little ⟨0, 0⟩ witnessFrameBadA = witnessChecksum := by
  unfold candidate
  rw [witnessBadA_bytes]
  exact witnessFrame_candidate

theorem witnessBadA_ne :
    (candidate .little ⟨0, 0⟩ witnessFrameBadA).a ≠
      (decodeFrameHeader witnessFrameBadA.hdr).checksum.a := by
  rw [witnessBadA_candidate]
  decide

theorem witnessBadB_guards : guardsHold witnessFrameBadB = true := by decide

theorem witnessBadB_bytes :
    witnessFrameBadB.hdr.take 8 ++ witnessFrameBadB.page =
      witnessFrame.hdr.take 8 ++ witnessFrame.page := by decide

theorem witnessBadB_candidate :
    candidate .little ⟨0, 0⟩ witnessFrameBadB = witnessChecksum := by
  unfold candidate
  rw [witnessBadB_bytes]
  exact witnessFrame_candidate

theorem witnessBadB_a :
    (candidate .little ⟨0, 0⟩ witnessFrameBadB).a =
      (decodeFrameHeader witnessFrameBadB.hdr).checksum.a := by
  rw [witnessBadB_candidate]
  decide

theorem witnessBadB_ne :
    (candidate .little ⟨0, 0⟩ witnessFrameBadB).b ≠
      (decodeFrameHeader witnessFrameBadB.hdr).checksum.b := by
  rw [witnessBadB_candidate]
  decide

/-- The late-rejection witness pair differs from the initial pair. -/
theorem witnessChecksum_ne_zero : witnessChecksum ≠ (⟨0, 0⟩ : Checksum) := by decide

/-- The big-endian late-rejection witness pair differs from the initial pair. -/
theorem witnessChecksumBig_ne_zero : witnessChecksumBig ≠ (⟨0, 0⟩ : Checksum) := by decide

/-! ## The seven witness admissions -/

theorem walDecoderAdmitted_witnessFrame :
    WalDecoderAdmitted walWitnessPointers .little ⟨0, 0⟩ witnessFrame
      (walWitnessMemFor witnessFrame 0 walWitnessPageSizeBytes) :=
  walDecoderAdmitted_witnessFor witnessFrame 0 walWitnessPageSizeBytes .little
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem walDecoderAdmitted_witnessFrameBig :
    WalDecoderAdmitted walWitnessPointers .big ⟨0, 0⟩ witnessFrameBig
      (walWitnessMemFor witnessFrameBig 1 walWitnessPageSizeBytes) :=
  walDecoderAdmitted_witnessFor witnessFrameBig 1 walWitnessPageSizeBytes .big
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem walDecoderAdmitted_witnessBadSalt :
    WalDecoderAdmitted walWitnessPointers .little ⟨0, 0⟩ witnessFrameBadSalt
      (walWitnessMemFor witnessFrameBadSalt 0 walWitnessPageSizeBytes) :=
  walDecoderAdmitted_witnessFor witnessFrameBadSalt 0 walWitnessPageSizeBytes .little
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem walDecoderAdmitted_witnessPageZero :
    WalDecoderAdmitted walWitnessPointers .little ⟨0, 0⟩ witnessFramePageZero
      (walWitnessMemFor witnessFramePageZero 0 walWitnessPageSizeBytes) :=
  walDecoderAdmitted_witnessFor witnessFramePageZero 0 walWitnessPageSizeBytes .little
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem walDecoderAdmitted_witnessNoPageSize :
    WalDecoderAdmitted walWitnessPointers .little ⟨0, 0⟩ witnessFrameNoPageSize
      (walWitnessMemFor witnessFrameNoPageSize 0 [0, 0, 0, 0]) :=
  walDecoderAdmitted_witnessFor witnessFrameNoPageSize 0 [0, 0, 0, 0] .little
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem walDecoderAdmitted_witnessBadA :
    WalDecoderAdmitted walWitnessPointers .little ⟨0, 0⟩ witnessFrameBadA
      (walWitnessMemFor witnessFrameBadA 0 walWitnessPageSizeBytes) :=
  walDecoderAdmitted_witnessFor witnessFrameBadA 0 walWitnessPageSizeBytes .little
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem walDecoderAdmitted_witnessBadB :
    WalDecoderAdmitted walWitnessPointers .little ⟨0, 0⟩ witnessFrameBadB
      (walWitnessMemFor witnessFrameBadB 0 walWitnessPageSizeBytes) :=
  walDecoderAdmitted_witnessFor witnessFrameBadB 0 walWitnessPageSizeBytes .little
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## The seven exit-row witnesses -/

/-- The accepted little-endian witness: the decoder returns one, writes the
page number and the database size, leaves the candidate pair in the rolling
cell and grows the heap by four helper blocks. -/
theorem walDecodeFrame_witness_accept :
    ∃ m' : Mem,
      AllMaximalSourceRunsReturn walDecoderProg "walDecodeFrame"
        (WalDecoderArgs walWitnessPointers)
        (walWitnessMemFor witnessFrame 0 walWitnessPageSizeBytes) ⟨.int 1, m'⟩ ∧
      m'.load .u32 3 0 = .ok (.int 1) ∧
      m'.load .u32 3 4 = .ok (.int 0) ∧
      m'.load .u32 1 96 = .ok (.int (witnessChecksum.a : Int)) ∧
      m'.load .u32 1 100 = .ok (.int (witnessChecksum.b : Int)) ∧
      m'.next = 8 := by
  have heq : candidate .little ⟨0, 0⟩ witnessFrame =
      (decodeFrameHeader witnessFrame.hdr).checksum := by
    rw [witnessFrame_candidate, witnessFrame_stored]
  obtain ⟨m', hhalts, houtPi, houtPn, hw96, hw100, hnext, -, -, -⟩ :=
    walDecodeFrame_accept walWitnessPointers .little ⟨0, 0⟩ witnessFrame
      (walWitnessMemFor witnessFrame 0 walWitnessPageSizeBytes)
      walDecoderAdmitted_witnessFrame witnessFrame_guards heq
  refine ⟨m', walAllMaximal_of_halts walDecoderProg_lookup hhalts,
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa [walWitnessPointers, witnessFrame_pageNo] using houtPi
  · simpa [walWitnessPointers, witnessFrame_dbSize] using houtPn
  · simpa [walWitnessPointers, witnessFrame_candidate] using hw96
  · simpa [walWitnessPointers, witnessFrame_candidate] using hw100
  · rw [hnext]; decide

/-- The accepted big-endian witness with a zero database size. -/
theorem walDecodeFrame_witness_acceptBig :
    ∃ m' : Mem,
      AllMaximalSourceRunsReturn walDecoderProg "walDecodeFrame"
        (WalDecoderArgs walWitnessPointers)
        (walWitnessMemFor witnessFrameBig 1 walWitnessPageSizeBytes) ⟨.int 1, m'⟩ ∧
      m'.load .u32 3 0 = .ok (.int 1) ∧
      m'.load .u32 3 4 = .ok (.int 0) ∧
      m'.load .u32 1 96 = .ok (.int (witnessChecksumBig.a : Int)) ∧
      m'.load .u32 1 100 = .ok (.int (witnessChecksumBig.b : Int)) ∧
      m'.next = 8 := by
  have heq : candidate .big ⟨0, 0⟩ witnessFrameBig =
      (decodeFrameHeader witnessFrameBig.hdr).checksum := by
    rw [witnessFrameBig_candidate, witnessFrameBig_stored]
  obtain ⟨m', hhalts, houtPi, houtPn, hw96, hw100, hnext, -, -, -⟩ :=
    walDecodeFrame_accept walWitnessPointers .big ⟨0, 0⟩ witnessFrameBig
      (walWitnessMemFor witnessFrameBig 1 walWitnessPageSizeBytes)
      walDecoderAdmitted_witnessFrameBig witnessFrameBig_guards heq
  refine ⟨m', walAllMaximal_of_halts walDecoderProg_lookup hhalts,
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa [walWitnessPointers, witnessFrameBig_pageNo] using houtPi
  · simpa [walWitnessPointers, witnessFrameBig_dbSize] using houtPn
  · simpa [walWitnessPointers, witnessFrameBig_candidate] using hw96
  · simpa [walWitnessPointers, witnessFrameBig_candidate] using hw100
  · rw [hnext]; decide

/-- The salt-guard rejection: nothing is written, the rolling pair is the
initial one, and no block is allocated. -/
theorem walDecodeFrame_witness_earlySalt :
    ∃ m' : Mem,
      AllMaximalSourceRunsReturn walDecoderProg "walDecodeFrame"
        (WalDecoderArgs walWitnessPointers)
        (walWitnessMemFor witnessFrameBadSalt 0 walWitnessPageSizeBytes) ⟨.int 0, m'⟩ ∧
      m'.load .u32 3 0 = .ok (.int (0xAAAAAAAA : Int)) ∧
      m'.load .u32 3 4 = .ok (.int (0xAAAAAAAA : Int)) ∧
      m'.load .u32 1 96 = .ok (.int 0) ∧
      m'.load .u32 1 100 = .ok (.int 0) ∧
      m'.next = 4 := by
  obtain ⟨m', hhalts, houtPi, houtPn, hw96, hw100, hnext, -, -, -⟩ :=
    walDecodeFrame_early_salt walWitnessPointers .little ⟨0, 0⟩ witnessFrameBadSalt
      (walWitnessMemFor witnessFrameBadSalt 0 walWitnessPageSizeBytes)
      walDecoderAdmitted_witnessBadSalt witnessBadSalt_salt_ne
  refine ⟨m', walAllMaximal_of_halts walDecoderProg_lookup hhalts,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact houtPi.trans (walWitnessOut_load0 _ _ _)
  · exact houtPn.trans (walWitnessOut_load4 _ _ _)
  · simpa [walWitnessPointers] using hw96
  · simpa [walWitnessPointers] using hw100
  · rw [hnext]; decide

/-- The zero-page-number rejection: the offset-zero helper ran, the outputs and
the rolling pair are the caller's, and exactly one block was allocated. -/
theorem walDecodeFrame_witness_pageZero :
    ∃ m' : Mem,
      AllMaximalSourceRunsReturn walDecoderProg "walDecodeFrame"
        (WalDecoderArgs walWitnessPointers)
        (walWitnessMemFor witnessFramePageZero 0 walWitnessPageSizeBytes) ⟨.int 0, m'⟩ ∧
      m'.load .u32 3 0 = .ok (.int (0xAAAAAAAA : Int)) ∧
      m'.load .u32 3 4 = .ok (.int (0xAAAAAAAA : Int)) ∧
      m'.load .u32 1 96 = .ok (.int 0) ∧
      m'.load .u32 1 100 = .ok (.int 0) ∧
      m'.next = 5 := by
  obtain ⟨m', hhalts, houtPi, houtPn, hw96, hw100, hnext, -, -, -⟩ :=
    walDecodeFrame_early_pageZero walWitnessPointers .little ⟨0, 0⟩ witnessFramePageZero
      (walWitnessMemFor witnessFramePageZero 0 walWitnessPageSizeBytes)
      walDecoderAdmitted_witnessPageZero witnessPageZero_salt witnessPageZero_pageNo
  refine ⟨m', walAllMaximal_of_halts walDecoderProg_lookup hhalts,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact houtPi.trans (walWitnessOut_load0 _ _ _)
  · exact houtPn.trans (walWitnessOut_load4 _ _ _)
  · simpa [walWitnessPointers] using hw96
  · simpa [walWitnessPointers] using hw100
  · rw [hnext]; decide

/-- The zero-page-size rejection: the offset-zero helper ran and the guard
fired before the checksum, so the rolling pair is the initial one. -/
theorem walDecodeFrame_witness_pageSizeZero :
    ∃ m' : Mem,
      AllMaximalSourceRunsReturn walDecoderProg "walDecodeFrame"
        (WalDecoderArgs walWitnessPointers)
        (walWitnessMemFor witnessFrameNoPageSize 0 [0, 0, 0, 0]) ⟨.int 0, m'⟩ ∧
      m'.load .u32 3 0 = .ok (.int (0xAAAAAAAA : Int)) ∧
      m'.load .u32 3 4 = .ok (.int (0xAAAAAAAA : Int)) ∧
      m'.load .u32 1 96 = .ok (.int 0) ∧
      m'.load .u32 1 100 = .ok (.int 0) ∧
      m'.next = 5 := by
  obtain ⟨m', hhalts, houtPi, houtPn, hw96, hw100, hnext, -, -, -⟩ :=
    walDecodeFrame_early_pageSizeZero walWitnessPointers .little ⟨0, 0⟩
      witnessFrameNoPageSize (walWitnessMemFor witnessFrameNoPageSize 0 [0, 0, 0, 0])
      walDecoderAdmitted_witnessNoPageSize witnessNoPageSize_salt
      witnessNoPageSize_pageNo witnessNoPageSize_size
  refine ⟨m', walAllMaximal_of_halts walDecoderProg_lookup hhalts,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact houtPi.trans (walWitnessOut_load0 _ _ _)
  · exact houtPn.trans (walWitnessOut_load4 _ _ _)
  · simpa [walWitnessPointers] using hw96
  · simpa [walWitnessPointers] using hw100
  · rw [hnext]; decide

/-- The checksum-word-A rejection: both output words are untouched, the
in-place checksum left `witnessChecksum` in the rolling cell, and the
offset-16 helper was the only further allocation. -/
theorem walDecodeFrame_witness_mismatchA :
    ∃ m' : Mem,
      AllMaximalSourceRunsReturn walDecoderProg "walDecodeFrame"
        (WalDecoderArgs walWitnessPointers)
        (walWitnessMemFor witnessFrameBadA 0 walWitnessPageSizeBytes) ⟨.int 0, m'⟩ ∧
      m'.load .u32 3 0 = .ok (.int (0xAAAAAAAA : Int)) ∧
      m'.load .u32 3 4 = .ok (.int (0xAAAAAAAA : Int)) ∧
      m'.load .u32 1 96 = .ok (.int (witnessChecksum.a : Int)) ∧
      m'.load .u32 1 100 = .ok (.int (witnessChecksum.b : Int)) ∧
      m'.next = 6 := by
  obtain ⟨m', hhalts, houtPi, houtPn, hloadA, hloadB, hnext, -, -, -⟩ :=
    walDecodeFrame_mismatchA walWitnessPointers .little ⟨0, 0⟩ witnessFrameBadA
      (walWitnessMemFor witnessFrameBadA 0 walWitnessPageSizeBytes)
      walDecoderAdmitted_witnessBadA witnessBadA_guards witnessBadA_ne
  refine ⟨m', walAllMaximal_of_halts walDecoderProg_lookup hhalts,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact houtPi.trans (walWitnessOut_load0 _ _ _)
  · exact houtPn.trans (walWitnessOut_load4 _ _ _)
  · simpa [walWitnessPointers, witnessBadA_candidate] using hloadA
  · simpa [walWitnessPointers, witnessBadA_candidate] using hloadB
  · rw [hnext]; decide

/-- The checksum-word-B rejection: both helper calls ran, so the heap grows by
two blocks, and the rolling cell holds `witnessChecksum`, not the initial
pair. -/
theorem walDecodeFrame_witness_mismatchB :
    ∃ m' : Mem,
      AllMaximalSourceRunsReturn walDecoderProg "walDecodeFrame"
        (WalDecoderArgs walWitnessPointers)
        (walWitnessMemFor witnessFrameBadB 0 walWitnessPageSizeBytes) ⟨.int 0, m'⟩ ∧
      m'.load .u32 3 0 = .ok (.int (0xAAAAAAAA : Int)) ∧
      m'.load .u32 3 4 = .ok (.int (0xAAAAAAAA : Int)) ∧
      m'.load .u32 1 96 = .ok (.int (witnessChecksum.a : Int)) ∧
      m'.load .u32 1 100 = .ok (.int (witnessChecksum.b : Int)) ∧
      m'.next = 7 := by
  obtain ⟨m', hhalts, houtPi, houtPn, hloadA, hloadB, hnext, -, -, -⟩ :=
    walDecodeFrame_mismatchB walWitnessPointers .little ⟨0, 0⟩ witnessFrameBadB
      (walWitnessMemFor witnessFrameBadB 0 walWitnessPageSizeBytes)
      walDecoderAdmitted_witnessBadB witnessBadB_guards witnessBadB_a witnessBadB_ne
  refine ⟨m', walAllMaximal_of_halts walDecoderProg_lookup hhalts,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact houtPi.trans (walWitnessOut_load0 _ _ _)
  · exact houtPn.trans (walWitnessOut_load4 _ _ _)
  · simpa [walWitnessPointers, witnessBadB_candidate] using hloadA
  · simpa [walWitnessPointers, witnessBadB_candidate] using hloadB
  · rw [hnext]; decide

/-! ## Acceptance algebra for the main theorem -/

/-- Equality of a checksum pair implies its boolean equality. -/
theorem checksum_beq_eq_true {x y : Checksum} (h : x = y) : (x == y) = true := by
  cases h
  cases x with
  | mk a b =>
      show (Checksum.mk a b == Checksum.mk a b) = true
      rw [show (Checksum.mk a b == Checksum.mk a b) =
          ((a == a) && (b == b)) from rfl]
      simp

/-- Boolean equality of a checksum pair implies equality. -/
theorem checksum_eq_of_beq {x y : Checksum} (h : (x == y) = true) : x = y := by
  cases x with
  | mk a b =>
      cases y with
      | mk a' b' =>
          have hred : (Checksum.mk a b == Checksum.mk a' b') =
              ((a == a') && (b == b')) := rfl
          rw [hred, Bool.and_eq_true] at h
          rw [beq_iff_eq.mp h.1, beq_iff_eq.mp h.2]

/-- Acceptance is the selected order's predicate. -/
theorem accepts_eq_acceptedBy_of_magic {previous : Checksum} {f : Frame}
    {order : ByteOrder}
    (hmagic : orderOfMagic (decodeWalHeader f.wal).magic = some order) :
    accepts previous f = acceptedBy order previous f := by
  unfold accepts
  rw [hmagic]

/-- A salt disagreement rejects. -/
theorem guardsHold_eq_false_of_salt {f : Frame}
    (h : walSaltBytes f ≠ frameSaltBytes f) : guardsHold f = false := by
  unfold guardsHold formatGuards
  have h1 : (walSaltBytes f == frameSaltBytes f) = false := beq_eq_false_iff_ne.mpr h
  rw [h1]
  rfl

/-- A zero page number rejects. -/
theorem guardsHold_eq_false_of_pageNo {f : Frame}
    (h : (decodeFrameHeader f.hdr).pageNo = 0) : guardsHold f = false := by
  unfold guardsHold formatGuards
  have h1 : ((decodeFrameHeader f.hdr).pageNo != 0) = false := by
    rw [h]
    rfl
  rw [h1]
  rfl

/-- A zero page size rejects. -/
theorem guardsHold_eq_false_of_pageSize {f : Frame}
    (h : (decodeWalHeader f.wal).pageSize = 0) : guardsHold f = false := by
  unfold guardsHold contextPageSizeGuard
  rw [h]
  rfl

/-- The three passing guards accept. -/
theorem guardsHold_eq_true_of_parts {f : Frame}
    (hsalt : walSaltBytes f = frameSaltBytes f)
    (hpg : (decodeFrameHeader f.hdr).pageNo ≠ 0)
    (hsz : (decodeWalHeader f.wal).pageSize ≠ 0) : guardsHold f = true := by
  unfold guardsHold formatGuards contextPageSizeGuard
  rw [beq_iff_eq.mpr hsalt, bne_iff_ne.mpr hpg, bne_iff_ne.mpr hsz]
  rfl

/-- The guards and a matching candidate accept. -/
theorem acceptedBy_eq_true {order : ByteOrder} {previous : Checksum} {f : Frame}
    (hguard : guardsHold f = true)
    (heq : candidate order previous f = (decodeFrameHeader f.hdr).checksum) :
    acceptedBy order previous f = true := by
  unfold acceptedBy
  rw [hguard, checksum_beq_eq_true heq]
  rfl

/-- A failing guard rejects. -/
theorem acceptedBy_eq_false_of_guard {order : ByteOrder} {previous : Checksum}
    {f : Frame} (hguard : guardsHold f = false) :
    acceptedBy order previous f = false := by
  unfold acceptedBy
  rw [hguard]
  rfl

/-- A candidate mismatch rejects. -/
theorem acceptedBy_eq_false_of_ne {order : ByteOrder} {previous : Checksum}
    {f : Frame} (hguard : guardsHold f = true)
    (hne : candidate order previous f ≠ (decodeFrameHeader f.hdr).checksum) :
    acceptedBy order previous f = false := by
  unfold acceptedBy
  rw [hguard]
  cases hb : (candidate order previous f == (decodeFrameHeader f.hdr).checksum) with
  | false => rfl
  | true => exact (absurd (checksum_eq_of_beq hb) hne).elim

/-! ## The decoder source theorem -/

/-- **P2.** Every admitted decoder call has one final heap reached by every
maximal run without fault or divergence; the exit table, the rolling pair, the
two scalar outputs and the caller frame are exactly the handoff's. -/
theorem walDecodeFrame_correct
    (P : WalDecoderPointers) (order : ByteOrder) (previous : Checksum)
    (f : Frame) (m : Mem)
    (h : WalDecoderAdmitted P order previous f m) :
    \u2203 (m' : Mem) (r : Int),
      AllMaximalSourceRunsReturn walDecoderProg "walDecodeFrame"
        (WalDecoderArgs P) m \u27e8.int r, m'\u27e9 \u2227
      r = (if accepts previous f then (1 : Int) else 0) \u2227
      (r = 1 \u2194 accepts previous f = true) \u2227
      (r = 0 \u2194 accepts previous f = false) \u2227
      (accepts previous f = true \u2192
        m'.load .u32 P.piPageBlock P.piPageOff =
          .ok (.int ((decodeFrameHeader f.hdr).pageNo : Int)) \u2227
        m'.load .u32 P.pnTruncBlock P.pnTruncOff =
          .ok (.int ((decodeFrameHeader f.hdr).dbSize : Int))) \u2227
      (accepts previous f = false \u2192
        m'.load .u32 P.piPageBlock P.piPageOff =
          m.load .u32 P.piPageBlock P.piPageOff \u2227
        m'.load .u32 P.pnTruncBlock P.pnTruncOff =
          m.load .u32 P.pnTruncBlock P.pnTruncOff) \u2227
      (guardsHold f = true \u2192
        m'.load .u32 P.walBlock (P.walOff + 96) =
          .ok (.int ((candidate order previous f).a : Int)) \u2227
        m'.load .u32 P.walBlock (P.walOff + 100) =
          .ok (.int ((candidate order previous f).b : Int))) \u2227
      (guardsHold f = false \u2192
        m'.load .u32 P.walBlock (P.walOff + 96) =
          .ok (.int (previous.a : Int)) \u2227
        m'.load .u32 P.walBlock (P.walOff + 100) =
          .ok (.int (previous.b : Int))) \u2227
      WalDecoderFrame P m m' (guardsHold f) \u2227
      (\u2200 j, j < 24 \u2192 m'.cell? P.frameBlock (P.frameOff + j) =
        m.cell? P.frameBlock (P.frameOff + j)) \u2227
      (\u2200 j, j < f.page.length \u2192 m'.cell? P.dataBlock (P.dataOff + j) =
        m.cell? P.dataBlock (P.dataOff + j)) := by
  have hmagic : orderOfMagic (decodeWalHeader f.wal).magic = some order := h.2.1
  have hacc : accepts previous f = acceptedBy order previous f :=
    accepts_eq_acceptedBy_of_magic hmagic
  by_cases hsalt : walSaltBytes f = frameSaltBytes f
  \u00b7 by_cases hpg : (decodeFrameHeader f.hdr).pageNo = 0
    \u00b7 obtain \u27e8m', hhalts, houtPi, houtPn, hw96, hw100, hnext, hframe, hfr, hdat\u27e9 :=
        walDecodeFrame_early_pageZero P order previous f m h hsalt hpg
      have hg : guardsHold f = false := guardsHold_eq_false_of_pageNo hpg
      have ha : accepts previous f = false := by
        rw [hacc]
        exact acceptedBy_eq_false_of_guard hg
      refine \u27e8m', 0, walAllMaximal_of_halts walDecoderProg_lookup hhalts,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfr, hdat\u27e9
      \u00b7 rw [ha]; rfl
      \u00b7 rw [ha]; simp
      \u00b7 rw [ha]; simp
      \u00b7 rw [ha]; simp
      \u00b7 rw [ha]; intro _; exact \u27e8houtPi, houtPn\u27e9
      \u00b7 rw [hg]; simp
      \u00b7 rw [hg]; intro _; exact \u27e8hw96, hw100\u27e9
      \u00b7 rw [hg]; exact hframe
    \u00b7 by_cases hsz : (decodeWalHeader f.wal).pageSize = 0
      \u00b7 obtain \u27e8m', hhalts, houtPi, houtPn, hw96, hw100, hnext, hframe, hfr, hdat\u27e9 :=
          walDecodeFrame_early_pageSizeZero P order previous f m h hsalt hpg hsz
        have hg : guardsHold f = false := guardsHold_eq_false_of_pageSize hsz
        have ha : accepts previous f = false := by
          rw [hacc]
          exact acceptedBy_eq_false_of_guard hg
        refine \u27e8m', 0, walAllMaximal_of_halts walDecoderProg_lookup hhalts,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfr, hdat\u27e9
        \u00b7 rw [ha]; rfl
        \u00b7 rw [ha]; simp
        \u00b7 rw [ha]; simp
        \u00b7 rw [ha]; simp
        \u00b7 rw [ha]; intro _; exact \u27e8houtPi, houtPn\u27e9
        \u00b7 rw [hg]; simp
        \u00b7 rw [hg]; intro _; exact \u27e8hw96, hw100\u27e9
        \u00b7 rw [hg]; exact hframe
      \u00b7 have hguard : guardsHold f = true :=
          guardsHold_eq_true_of_parts hsalt hpg hsz
        by_cases hca : (candidate order previous f).a =
            (decodeFrameHeader f.hdr).checksum.a
        \u00b7 by_cases hcb : (candidate order previous f).b =
              (decodeFrameHeader f.hdr).checksum.b
          \u00b7 have heq : candidate order previous f =
                (decodeFrameHeader f.hdr).checksum := Checksum.ext hca hcb
            obtain \u27e8m', hhalts, houtPi, houtPn, hw96, hw100, hnext, hframe, hfr, hdat\u27e9 :=
              walDecodeFrame_accept P order previous f m h hguard heq
            have ha : accepts previous f = true := by
              rw [hacc]
              exact acceptedBy_eq_true hguard heq
            refine \u27e8m', 1, walAllMaximal_of_halts walDecoderProg_lookup hhalts,
              ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfr, hdat\u27e9
            \u00b7 rw [ha]; rfl
            \u00b7 rw [ha]; simp
            \u00b7 rw [ha]; simp
            \u00b7 rw [ha]; intro _; exact \u27e8houtPi, houtPn\u27e9
            \u00b7 rw [ha]; simp
            \u00b7 rw [hguard]; intro _; exact \u27e8hw96, hw100\u27e9
            \u00b7 rw [hguard]; simp
            \u00b7 rw [hguard]; exact hframe
          \u00b7 obtain \u27e8m', hhalts, houtPi, houtPn, hw96, hw100, hnext, hframe, hfr, hdat\u27e9 :=
              walDecodeFrame_mismatchB P order previous f m h hguard hca hcb
            have hne : candidate order previous f \u2260
                (decodeFrameHeader f.hdr).checksum := by
              intro heq
              exact hcb (congrArg Checksum.b heq)
            have ha : accepts previous f = false := by
              rw [hacc]
              exact acceptedBy_eq_false_of_ne hguard hne
            refine \u27e8m', 0, walAllMaximal_of_halts walDecoderProg_lookup hhalts,
              ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfr, hdat\u27e9
            \u00b7 rw [ha]; rfl
            \u00b7 rw [ha]; simp
            \u00b7 rw [ha]; simp
            \u00b7 rw [ha]; simp
            \u00b7 rw [ha]; intro _; exact \u27e8houtPi, houtPn\u27e9
            \u00b7 rw [hguard]; intro _; exact \u27e8hw96, hw100\u27e9
            \u00b7 rw [hguard]; simp
            \u00b7 rw [hguard]; exact hframe
        \u00b7 obtain \u27e8m', hhalts, houtPi, houtPn, hw96, hw100, hnext, hframe, hfr, hdat\u27e9 :=
            walDecodeFrame_mismatchA P order previous f m h hguard hca
          have hne : candidate order previous f \u2260
              (decodeFrameHeader f.hdr).checksum := by
            intro heq
            exact hca (congrArg Checksum.a heq)
          have ha : accepts previous f = false := by
            rw [hacc]
            exact acceptedBy_eq_false_of_ne hguard hne
          refine \u27e8m', 0, walAllMaximal_of_halts walDecoderProg_lookup hhalts,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfr, hdat\u27e9
          \u00b7 rw [ha]; rfl
          \u00b7 rw [ha]; simp
          \u00b7 rw [ha]; simp
          \u00b7 rw [ha]; simp
          \u00b7 rw [ha]; intro _; exact \u27e8houtPi, houtPn\u27e9
          \u00b7 rw [hguard]; intro _; exact \u27e8hw96, hw100\u27e9
          \u00b7 rw [hguard]; simp
          \u00b7 rw [hguard]; exact hframe
  \u00b7 obtain \u27e8m', hhalts, houtPi, houtPn, hw96, hw100, hnext, hframe, hfr, hdat\u27e9 :=
      walDecodeFrame_early_salt P order previous f m h hsalt
    have hg : guardsHold f = false := guardsHold_eq_false_of_salt hsalt
    have ha : accepts previous f = false := by
      rw [hacc]
      exact acceptedBy_eq_false_of_guard hg
    refine \u27e8m', 0, walAllMaximal_of_halts walDecoderProg_lookup hhalts,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hfr, hdat\u27e9
    \u00b7 rw [ha]; rfl
    \u00b7 rw [ha]; simp
    \u00b7 rw [ha]; simp
    \u00b7 rw [ha]; simp
    \u00b7 rw [ha]; intro _; exact \u27e8houtPi, houtPn\u27e9
    \u00b7 rw [hg]; simp
    \u00b7 rw [hg]; intro _; exact \u27e8hw96, hw100\u27e9
    \u00b7 rw [hg]; exact hframe

end Sealean.Sqlite.Wal
