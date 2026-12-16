/-
The kernel axiom census for the theorems the admission contracts rest on.

The registry and signature rows rest on the source layer's signature table:
`libSig_covers_rows`, `libSig_agrees_signatures`, `externSigTable_length`,
`externSigTable_frozen_length`, `externSigTable_names_nodup` and the two
witnesses `libSig_witness_getpwnam` and `libSig_witness_memcpy_unchanged`. The
extern step rests on `memOfWorld_worldOf`, `contractCall_post`,
`contractCall_faithful`, `externCallExecC_unregistered`,
`externCallExecC_registered`, the computable dispatch's faithfulness
`externCallExecO_faithful`, its unregistered fallback
`externCallExecO_unregistered`, the malloc witness `contractCall_witness_malloc`
and the six `adaptArgs_*` laws. The closure rests on `closureUnits_length`,
`closureUnits_nodup`, `closureUnits_eq_pinned`, `targetUnits_subset` and
`closureUnits_subset`.

`tests/newuidmap/refinement/admission/run.sh` requires exactly one report per
name below, each naming only `propext`, `Classical.choice`, `Quot.sound` or no
axiom at all, and no `sorryAx` anywhere. This file defines nothing; it is run
with `lake env lean`, not `--run`.
-/
import Sealean.C.Source.ExternSig
import Sealean.C.Source.ExternStep
import Sealean.C.Source.Admission.Link

#print axioms Sealean.C.Source.libSig_covers_rows
#print axioms Sealean.C.Source.libSig_agrees_signatures
#print axioms Sealean.C.Source.externSigTable_length
#print axioms Sealean.C.Source.externSigTable_frozen_length
#print axioms Sealean.C.Source.externSigTable_names_nodup
#print axioms Sealean.C.Source.libSig_witness_getpwnam
#print axioms Sealean.C.Source.libSig_witness_memcpy_unchanged
#print axioms Sealean.C.Source.memOfWorld_worldOf
#print axioms Sealean.C.Source.contractCall_post
#print axioms Sealean.C.Source.contractCall_faithful
#print axioms Sealean.C.Source.externCallExecC_unregistered
#print axioms Sealean.C.Source.externCallExecC_registered
#print axioms Sealean.C.Source.externCallExecO_faithful
#print axioms Sealean.C.Source.externCallExecO_unregistered
#print axioms Sealean.C.Source.contractCall_witness_malloc
#print axioms Sealean.C.Source.adaptArgs_open_short
#print axioms Sealean.C.Source.adaptArgs_open_full
#print axioms Sealean.C.Source.adaptArgs_getpwuid_r
#print axioms Sealean.C.Source.adaptArgs_getpwnam_r
#print axioms Sealean.C.Source.adaptArgs_memcpy
#print axioms Sealean.C.Source.adaptArgs_sscanf
#print axioms Sealean.C.Source.Admission.closureUnits_length
#print axioms Sealean.C.Source.Admission.closureUnits_nodup
#print axioms Sealean.C.Source.Admission.closureUnits_eq_pinned
#print axioms Sealean.C.Source.Admission.targetUnits_subset
#print axioms Sealean.C.Source.Admission.closureUnits_subset
