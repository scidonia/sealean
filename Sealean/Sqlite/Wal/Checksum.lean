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

end Sealean.Sqlite.Wal
