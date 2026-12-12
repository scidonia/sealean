/-
Axiom census for the object model's theorems.

Each declaration gets one `#print axioms` report, so the runner can require
exactly one report per name, every named axiom within the repository's allowed
set, and no `sorryAx`.
-/
import Sealean.C.Source.Abi
import Sealean.C.Source.Typeof

#print axioms Sealean.C.Obj.packStruct_sound
#print axioms Sealean.C.Obj.packStruct_nonoverlap
#print axioms Sealean.C.Obj.packUnion_sound
#print axioms Sealean.C.Obj.storeScalar_eff
#print axioms Sealean.C.Obj.storeScalar_load
#print axioms Sealean.C.Obj.storeScalar_load_canonical
#print axioms Sealean.C.Obj.byteView_storeScalar
#print axioms Sealean.C.Obj.storeScalar_frame
#print axioms Sealean.C.Obj.storeBit_loadBit
#print axioms Sealean.C.Obj.storeBit_frame
#print axioms Sealean.C.Obj.enum_store_load
#print axioms Sealean.C.Obj.enum_store_load_canonical
#print axioms Sealean.C.Obj.funcPtr_store_load
#print axioms Sealean.C.Obj.initRecord_zero
#print axioms Sealean.C.Obj.initRecord_designated
#print axioms Sealean.C.Obj.initRecord_designated_canonical
#print axioms Sealean.C.Obj.compoundLit_fresh
#print axioms Sealean.C.Obj.vaArg_advance
#print axioms Sealean.C.Obj.vaArg_exhausted
#print axioms Sealean.C.Source.abiLayoutPins
#print axioms Sealean.C.Source.ofSTy_size
#print axioms Sealean.C.Source.ofSTy_align
#print axioms Sealean.C.Source.abiRecord_coverage
#print axioms Sealean.C.Source.resolveType_named
#print axioms Sealean.C.Source.resolveType_typeof
#print axioms Sealean.C.Source.resolveType_sound
#print axioms Sealean.C.Source.checkTypeofLocal_sound
#print axioms Sealean.C.Source.checkTypeofLocal_typeof
#print axioms Sealean.C.Source.checkTypeofImport_sound
#print axioms Sealean.C.Source.checkTypeofLocal_objTy
