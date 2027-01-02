import ParquetSpec.Core
import ParquetSpec.Decode
import Sealean.C.Source.Syntax

#check @ParquetSpec.Bytes
#check @ParquetSpec.PhysicalType
#check @ParquetSpec.Relation
#check @ParquetSpec.Value
#check @ParquetSpec.decodeInt32s
#check @ParquetSpec.decodePlain
#check @ParquetSpec.readU32LE
#check @Sealean.C.Source.STy
#check @Sealean.C.Source.SExpr
#check @Sealean.C.Source.SStmt

#print axioms ParquetSpec.decodeInt32s_length
#print axioms ParquetSpec.decodePlain_length
#print axioms ParquetSpec.project_preserves_height
#print axioms ParquetSpec.rowConforms_length
#print axioms Sealean.C.Source.program_cellFree_body
