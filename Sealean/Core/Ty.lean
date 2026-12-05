/-
The C types of the admitted subset, with the layout facts the memory model and
the contract language consume.
-/

import Sealean.Core.Basic

namespace Sealean

/-- Admitted C types. `struct` carries the size and alignment the front end
computed; field access is not part of this module yet. `array` is a value type
of known element count. -/
inductive Ty where
  | void
  | bool
  | u8 | u16 | u32 | u64
  | i8 | i16 | i32 | i64
  | ptr (t : Ty)
  | array (t : Ty) (n : Nat)
  | struct (name : String) (size : Nat) (align : Nat)
deriving Repr, DecidableEq, BEq, Inhabited

namespace Ty

/-- Size in bytes. -/
def sizeOf : Ty → Nat
  | .void => 0
  | .bool => 1
  | .u8 | .i8 => 1
  | .u16 | .i16 => 2
  | .u32 | .i32 => 4
  | .u64 | .i64 => 8
  | .ptr _ => 8
  | .array t n => sizeOf t * n
  | .struct _ size _ => size

/-- Alignment in bytes. -/
def alignOf : Ty → Nat
  | .void => 1
  | .bool => 1
  | .u8 | .i8 => 1
  | .u16 | .i16 => 2
  | .u32 | .i32 => 4
  | .u64 | .i64 => 8
  | .ptr _ => 8
  | .array t _ => alignOf t
  | .struct _ _ align => align

/-- Bit width used by arithmetic. `bool` occupies one byte but takes part in
arithmetic only after promotion, so its 8 bits are its storage width. -/
def bitWidth : Ty → Nat
  | .bool => 8
  | .u8 | .i8 => 8
  | .u16 | .i16 => 16
  | .u32 | .i32 => 32
  | .u64 | .i64 => 64
  | .ptr _ => 64
  | .array t n => bitWidth t * n
  | .struct _ size _ => size * 8
  | .void => 0

/-- Signed integer type. -/
def isSigned : Ty → Bool
  | .i8 | .i16 | .i32 | .i64 => true
  | _ => false

/-- Integer type, signed or unsigned. -/
def isInteger : Ty → Bool
  | .bool | .u8 | .u16 | .u32 | .u64 | .i8 | .i16 | .i32 | .i64 => true
  | _ => false

/-- Pointer type. -/
def isPointer : Ty → Bool
  | .ptr _ => true
  | _ => false

/-- Scalar type: an integer or a pointer. -/
def isScalar (t : Ty) : Bool := t.isInteger || t.isPointer

/-- A type that occupies bytes and has a memory chunk. -/
def hasMemoryChunk : Ty → Bool
  | .bool | .u8 | .u16 | .u32 | .u64 | .i8 | .i16 | .i32 | .i64 | .ptr _ => true
  | _ => false

@[simp] theorem sizeOf_u8 : sizeOf .u8 = 1 := rfl
@[simp] theorem sizeOf_u64 : sizeOf .u64 = 8 := rfl
@[simp] theorem sizeOf_ptr (t : Ty) : sizeOf (.ptr t) = 8 := rfl
@[simp] theorem alignOf_ptr (t : Ty) : alignOf (.ptr t) = 8 := rfl
@[simp] theorem bitWidth_u32 : bitWidth .u32 = 32 := rfl

end Ty

end Sealean
