import Iris.ProgramLogic.Language
import Iris.ProgramLogic.WeakestPre
import Iris.ProgramLogic.TotalWeakestPre
import Iris.ProgramLogic.Adequacy
import Iris.ProgramLogic.TotalAdequacy
import Iris.ProgramLogic.Atomic
import ParquetProof.PackageProbe
import ParquetSpec.Decode

#check @Iris.ProgramLogic.Language
#check @Iris.ProgramLogic.wptp
#check @Iris.twp.unfold
#check @Iris.twp.induction
#check @Iris.twp.value_fupd'
#check @Iris.ProgramLogic.wp_not_stuck
#check @Iris.ProgramLogic.wp_strong_adequacy_gen
#check @Iris.ProgramLogic.twp_total
#check @ParquetSpec.decodeInt32s
#check @ParquetSpec.readU32LE

#print axioms Iris.twp.unfold
#print axioms Iris.twp.induction
#print axioms Iris.twp.value_fupd'
#print axioms Iris.ProgramLogic.wp_not_stuck
#print axioms Iris.ProgramLogic.wp_strong_adequacy_gen
#print axioms Iris.ProgramLogic.twp_total
#print axioms ParquetSpec.decodeInt32s_length
