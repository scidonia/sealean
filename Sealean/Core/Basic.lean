/-
Machine-independent identities, offsets, and the fault vocabulary shared by the
semantic model and the contract language.
-/

namespace Sealean

/-- Abstract allocation identity. Block `0` is the null block and is never
allocated: a pointer is null exactly when its block is `0`. -/
abbrev Block := Nat

/-- Byte offset within an allocation. -/
abbrev Offset := Nat

/-- Local-variable name. -/
abbrev VarName := String

/-- Ways a C execution can go wrong. These are the observable faults a contract
must exclude; a successful run produces none of them. -/
inductive Fault where
  /-- An operation needed a concrete value but the operand was `Val.undef`
  (for example a type-punned load whose bytes do not encode the requested type). -/
  | undefinedValue
  /-- A pointer's block is not live (never allocated, or freed). -/
  | invalidPointer
  /-- An access or pointer computation left the block's extent. -/
  | outOfBounds
  /-- An access was not aligned for its chunk. -/
  | misaligned
  /-- A load reached a byte that was never initialized. -/
  | uninitializedRead
  /-- A store reached a byte the block does not permit writing. -/
  | readOnly
  /-- Integer division or remainder by zero. -/
  | divisionByZero
  /-- Signed arithmetic overflow (undefined behaviour in C). -/
  | signedOverflow
  /-- A shift count outside `[0, width)`. -/
  | invalidShift
  /-- A conversion the model does not define (integer/pointer punning). -/
  | invalidCast
  /-- A local read before any binding. -/
  | unboundVariable
  /-- Control reached the end of a non-`void` body without returning. -/
  | fellOffEnd
  /-- `break` reached outside a loop. -/
  | breakOutsideLoop
  /-- `continue` reached outside a loop. -/
  | continueOutsideLoop
  /-- The address of a scalar local was taken. Locals are registers in this
  model; objects whose address is taken must live in memory. -/
  | addressOfLocal
  /-- A type has no memory chunk (arrays, structs, `void`). -/
  | badChunk
deriving Repr, DecidableEq, Inhabited

end Sealean
