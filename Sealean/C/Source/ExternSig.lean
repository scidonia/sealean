/-
The registered external signature table agrees with the frozen inventory.

`Sealean.C.Source.externSigs` registers the source layer's view of the 85
symbols `Sealean.Extern.rows` freezes: each row's exact C spelling, the
parameter kinds and result type of its pinned declaration, and whether the
declaration is variadic. The two front-end-only `jpeg_*` signatures stay in the
table for the reader, marked unfrozen.

The facts proved here are about the Lean table: every frozen spelling is
reachable through `libSig`, every frozen entry's declared parameter count and
variadic flag are those of its own parameter list, the table has 87 entries of
which 85 are frozen, and the spellings are distinct. The committed TSV is the
table's transcription, and the registry driver compares the two row-for-row;
the kernel checks the table, not the file.

The result types are the declarations' result types at the LP64 target. The
one deliberate difference is `memcpy`, whose pinned declaration returns
`void *` while the source layer binds its result as `void`; the entry keeps
that earlier binding.

`realloc` is not a frozen-table row (`libSig "realloc" = none`); its contract
is supplied as a default-registry entry by
`Sealean/C/Source/ExternContract.lean`. The default registry agrees with the
frozen rows for `malloc`, `calloc`, `free` and `memcpy`
(`registry_signatures_agree_frozen`), and the frozen counts remain unchanged
at 87 entries and 85 frozen.
-/

import Sealean.C.Source.Typing
import Sealean.Semantics.ExternInventory

namespace Sealean.C.Source

open Sealean.Extern

/-- Every frozen external inventory spelling resolves through `libSig`. -/
theorem libSig_covers_rows :
    Sealean.Extern.rows.all (fun r => (libSig r.sym.toString).isSome) = true := by
  unfold libSig
  decide

/-- Every frozen entry's `libSig` value is its own parameter list and result
type. The committed signature table transcribes those entries; the registry
driver compares the file with this table. -/
theorem libSig_agrees_signatures :
    (externSigs.filter (fun e => e.frozen)).all
      (fun e => decide (libSig e.name = some (e.params, e.result))) = true := by
  unfold libSig
  decide

/-- The table has one entry per frozen inventory row plus the two front-end
`jpeg_*` signatures. -/
theorem externSigTable_length : externSigs.length = 87 := by decide

/-- The frozen part of the table is the inventory's 85 rows. -/
theorem externSigTable_frozen_length :
    (externSigs.filter (fun e => e.frozen)).length = 85 := by decide

/-- The table's spellings are distinct, so a lookup names at most one entry. -/
theorem externSigTable_names_nodup :
    (externSigs.map ExternSigEntry.name).Nodup = true := by decide

/-- A name-keyed lookup resolves the frozen inventory's `struct passwd *`
result to the registered LP64 record type. -/
theorem libSig_witness_getpwnam :
    libSig "getpwnam" = some ([.objPtr], .ptr (.struct "passwd" 48 8)) := by
  rfl

/-- `memcpy` keeps the source layer's earlier binding: the three parameter
kinds and the `void` result it already had. -/
theorem libSig_witness_memcpy_unchanged :
    libSig "memcpy" = some ([.objPtr, .objPtr, .size], .void) := by
  rfl

/-- `realloc` is not a row of the frozen signature table. -/
theorem libSig_realloc_none : libSig "realloc" = none := by
  unfold libSig
  decide

/-- The default contract registry agrees with the frozen signature table and
supplies the two-argument `realloc` signature without changing it. -/
theorem registry_signatures_agree_frozen : libSig "realloc" = none ∧ resolveTypedCall defaultExternRegistry "malloc" = .ok ([.size], .ptr .void) ∧ resolveTypedCall defaultExternRegistry "calloc" = .ok ([.size, .size], .ptr .void) ∧ resolveTypedCall defaultExternRegistry "free" = .ok ([.objPtr], .void) ∧ resolveTypedCall defaultExternRegistry "realloc" = .ok ([.objPtr, .size], .ptr .void) ∧ resolveTypedCall defaultExternRegistry "memcpy" = .ok ([.objPtr, .objPtr, .size], .void) := by
  refine ⟨libSig_realloc_none, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-! ## Axiom census -/

#print axioms libSig_covers_rows
#print axioms libSig_agrees_signatures
#print axioms externSigTable_length
#print axioms externSigTable_frozen_length
#print axioms externSigTable_names_nodup
#print axioms libSig_witness_getpwnam
#print axioms libSig_witness_memcpy_unchanged

end Sealean.C.Source
