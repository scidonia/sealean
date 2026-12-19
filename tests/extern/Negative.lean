/-
The negative fixture for call resolution and named diagnostics: missing
contract, wrong arity, wrong argument type, wrong result type, and a shadowed
signature all fail with a `ResolveError` naming the symbol, and inference and
checking report the same named message.
-/
import Sealean.C.Source.ExternStep
import Sealean.C.Source.ExternSig
import Fixture

open Sealean.C.Source

/-- Missing contracts and mismatched signatures, arities, argument types and
result types are refused as named resolution errors. -/
theorem negative_resolution_failures : resolveTypedCall defaultExternRegistry "close" = .error (.unregistered "close") ∧ checkCallTypes defaultExternRegistry "malloc" [.u64, .u64] none = .error (.argCountMismatch "malloc" 1 2) ∧ checkCallTypes defaultExternRegistry "memcpy" [.u64, .ptr .u8, .u64] none = .error (.argTypeMismatch "memcpy" 0 .objPtr .u64) ∧ checkCallTypes defaultExternRegistry "malloc" [.u64] (some .u64) = .error (.resultMismatch "malloc" (.ptr .void) .u64) ∧ resolveTypedCall badMallocRegistry "malloc" = .error (.signatureMismatch "malloc") := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Inference and the diagnostic checker report the resolution failure by
symbol name. -/
theorem negative_diagnostics_name_symbol : inferStmtWithExtern shippedRegistry defaultExternRegistry .void [] [] (.externCall "close" [.num 3] none) = .error ((ResolveError.unregistered "close").message) ∧ inferStmtWithExtern shippedRegistry badMallocRegistry .void [] [] (.externCall "malloc" [.num 4] none) = .error ((ResolveError.signatureMismatch "malloc").message) ∧ checkStmtWithExtern shippedRegistry defaultExternRegistry { funcs := [] } .void [] (.externCall "close" [.num 3 .int] none) = .error ((ResolveError.unregistered "close").message) := by
  refine ⟨rfl, rfl, rfl⟩
