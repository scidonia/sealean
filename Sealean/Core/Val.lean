/-
C values, the arithmetic and comparison operations the semantics uses, integer
conversions, and the local-variable environment.

Values are canonical: `Val.int x` always satisfies `0 ≤ x < 2^width`, where the
width comes from the expression's C type. Signedness lives in the type, not in
the value, exactly as the two's-complement representation does on the machine.
This is the `Values.v` layer of CompCert with the float constructors removed.
-/

import Sealean.Core.Basic
import Sealean.Core.Ty

namespace Sealean

/-- A C value: an undefined value, a canonical fixed-width integer, or a pointer
with block identity and byte offset. The undefined value is produced only by a
type-punned load; every operation that needs a concrete value rejects it. -/
inductive Val where
  | undef
  | int (v : Int)
  | ptr (b : Block) (o : Offset)
deriving Repr, DecidableEq, BEq, Inhabited

namespace Val

/-- The null pointer. -/
def null : Val := .ptr 0 0

/-- Whether the value is the null pointer. -/
def isNull : Val → Bool
  | .ptr 0 0 => true
  | _ => false

/-- A pointer value (null or not). -/
def isPtr : Val → Bool
  | .ptr _ _ => true
  | _ => false

/-- Smallest and largest values of a `w`-bit signed integer. -/
def signedMin (w : Nat) : Int := -((2 : Int) ^ (w - 1))
def signedMax (w : Nat) : Int := (2 : Int) ^ (w - 1) - 1

/-- Reduce to the canonical unsigned representation of a `w`-bit word. -/
def normalize (w : Nat) (x : Int) : Int := x % ((2 : Int) ^ w)

/-- Interpret a `w`-bit canonical word as a signed integer. -/
def signedValue (w : Nat) (x : Int) : Int :=
  let r := normalize w x
  if r < (2 : Int) ^ (w - 1) then r else r - (2 : Int) ^ w

end Val

/-- The mathematical integer a value denotes under a C type: signed types
interpret the canonical word as signed, unsigned types leave it canonical. -/
def Ty.interpret (t : Ty) (x : Int) : Int :=
  if t.isSigned then Val.signedValue t.bitWidth x else Val.normalize t.bitWidth x

namespace Val

/-- A mathematical integer is representable in the type's signed range. -/
def fitsSigned (w : Nat) (x : Int) : Bool :=
  decide (signedMin w ≤ x ∧ x ≤ signedMax w)

/-- Build a value from a mathematical result. Signed types reject overflow;
unsigned types wrap modulo `2^width`. -/
def ofSigned (t : Ty) (x : Int) : Except Fault Val :=
  if t.isSigned then
    if fitsSigned t.bitWidth x then .ok (.int (normalize t.bitWidth x))
    else .error .signedOverflow
  else
    .ok (.int (normalize t.bitWidth x))

/-- Truthiness as C defines it for a condition: an integer is false at zero, a
pointer at null. An undefined value has no truth value. -/
def truthy : Val → Except Fault Bool
  | .undef => .error .undefinedValue
  | .int x => .ok (x ≠ 0)
  | .ptr b _ => .ok (b ≠ 0)

/-- Unary operators. -/
inductive UnOp where
  | neg | bitNot | logicalNot
deriving Repr, DecidableEq, Inhabited

/-- Binary arithmetic and bitwise operators. -/
inductive ArithOp where
  | add | sub | mul | div | mod | shl | shr | band | bor | bxor
deriving Repr, DecidableEq, Inhabited

/-- Comparison operators. -/
inductive CmpOp where
  | eq | ne | lt | le | gt | ge
deriving Repr, DecidableEq, Inhabited

/-- Arithmetic at a C type. Operands are interpreted under the result type
(the usual arithmetic conversions are the front end's obligation), then the
result is normalized. Signed overflow, division by zero and an out-of-range
shift are faults; unsigned arithmetic wraps. -/
def arith (t : Ty) (op : ArithOp) (a b : Val) : Except Fault Val :=
  match a, b with
  | .int x, .int y =>
      let w := t.bitWidth
      let sx := t.interpret x
      let sy := t.interpret y
      match op with
      | .add => ofSigned t (sx + sy)
      | .sub => ofSigned t (sx - sy)
      | .mul => ofSigned t (sx * sy)
      | .div =>
          if sy = 0 then .error .divisionByZero
          else if t.isSigned ∧ sx = signedMin w ∧ sy = -1 then .error .signedOverflow
          else .ok (.int (normalize w (sx.tdiv sy)))
      | .mod =>
          if sy = 0 then .error .divisionByZero
          else if t.isSigned ∧ sx = signedMin w ∧ sy = -1 then .ok (.int 0)
          else .ok (.int (normalize w (sx.tmod sy)))
      | .shl =>
          if y.toNat ≥ w then .error .invalidShift
          else ofSigned t (sx * ((2 : Int) ^ y.toNat))
      | .shr =>
          if y.toNat ≥ w then .error .invalidShift
          else if t.isSigned then .ok (.int (normalize w (sx.fdiv ((2 : Int) ^ y.toNat))))
          else .ok (.int (normalize w (sx / ((2 : Int) ^ y.toNat))))
      | .band => .ok (.int (Int.ofNat (Nat.land x.toNat y.toNat)))
      | .bor => .ok (.int (Int.ofNat (Nat.lor x.toNat y.toNat)))
      | .bxor => .ok (.int (Int.ofNat (Nat.xor x.toNat y.toNat)))
  | _, _ => .error .undefinedValue

/-- Unary operations at a C type. -/
def unary (t : Ty) (op : UnOp) (a : Val) : Except Fault Val :=
  match a with
  | .undef => .error .undefinedValue
  | .int x =>
      match op with
      | .neg => arith t .sub (.int 0) (.int x)
      | .bitNot => .ok (.int (((2 : Int) ^ t.bitWidth - 1) - x))
      | .logicalNot =>
          match truthy a with
          | .ok b => .ok (.int (if b then 0 else 1))
          | .error f => .error f
  | .ptr _ _ =>
      match op with
      | .logicalNot =>
          match truthy a with
          | .ok b => .ok (.int (if b then 0 else 1))
          | .error f => .error f
      | _ => .error .undefinedValue

/-- Comparison at a C type. Integer ordering is on the type's interpretation;
pointer comparison is defined for equality only, since ordering of distinct
objects is unspecified in C. -/
def compare (t : Ty) (op : CmpOp) (a b : Val) : Except Fault Val :=
  match a, b with
  | .int x, .int y =>
      let sx := t.interpret x
      let sy := t.interpret y
      let r : Bool :=
        match op with
        | .eq => decide (x = y)
        | .ne => decide (x ≠ y)
        | .lt => decide (sx < sy)
        | .le => decide (sx ≤ sy)
        | .gt => decide (sx > sy)
        | .ge => decide (sx ≥ sy)
      .ok (.int (if r then 1 else 0))
  | .ptr b1 o1, .ptr b2 o2 =>
      match op with
      | .eq => .ok (.int (if b1 = b2 ∧ o1 = o2 then 1 else 0))
      | .ne => .ok (.int (if b1 = b2 ∧ o1 = o2 then 0 else 1))
      | _ => .error .undefinedValue
  | _, _ => .error .undefinedValue

/-- Integer and pointer conversions the model defines. Widening, narrowing and
sign changes between integer types are defined; integer/pointer punning is not
(it is implementation-defined in C and excluded here). -/
def cast (src to : Ty) (v : Val) : Except Fault Val :=
  match v with
  | .undef => .error .undefinedValue
  | .int x =>
      if to = .bool then
        .ok (.int (if x = 0 then 0 else 1))
      else if to.isInteger then
        .ok (.int (normalize to.bitWidth (src.interpret x)))
      else
        .error .invalidCast
  | .ptr b o =>
      if to = .bool then
        .ok (.int (if b = 0 then 0 else 1))
      else if to.isPointer then
        .ok (.ptr b o)
      else
        .error .invalidCast

end Val

/-- A local-variable environment. Locals are registers: they have values but no
address, which is the Clight `temp_env` discipline. Objects whose address is
taken live in memory. -/
abbrev Env := VarName → Option Val

namespace Env

def update (env : Env) (x : VarName) (v : Val) : Env :=
  fun y => if y = x then some v else env y

end Env

end Sealean
