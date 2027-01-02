import OpenCTT.Core.Realisation
import OpenCTT.Core.Support
import ParquetProof.PackageProbe
import ParquetSpec.Decode

#check @OpenCTT.Model
#check @OpenCTT.PER
#check @OpenCTT.ProgramSupported
#check @OpenCTT.Same
#check @OpenCTT.SameComp
#check @OpenCTT.Supports
#check @OpenCTT.SupportsSubset
#check @OpenCTT.taggedPER
#check @ParquetSpec.decodeInt32s
#check @ParquetSpec.readU32LE

#print axioms OpenCTT.same_iff_realises
#print axioms OpenCTT.same_symm
#print axioms OpenCTT.same_trans
#print axioms OpenCTT.sameComp_iff
#print axioms OpenCTT.sameComp_eq_iff_supportCoverage
#print axioms OpenCTT.supportsSubset_trans
#print axioms ParquetSpec.decodeInt32s_length
