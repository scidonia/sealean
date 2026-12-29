import Sealean.C.Source.Candidate
import Sealean.C.Source.Program

namespace Compare

open Sealean Sealean.C.Source

/-- The parameter types and return type of the named function in `p`, when it
is defined. -/
def lookupSig? (p : Program) (f : String) : Option (List STy × STy) :=
  (p.lookup f).map fun g => (g.params.map (·.2), g.ret)

/-- Nonempty admission witness for a program: it defines at least one function,
it is well typed under the shipped layout registry, and its named entry has
the pinned signature. -/
structure AdmissionWitness (p : Program) (entry : String)
    (sig : List STy × STy) : Prop where
  nonempty : p.funcs ≠ []
  typed : ProgramTyping p
  entrySig : lookupSig? p entry = some sig

candidateProgram w0Prog
  (entry := "w0")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .u32))
  (src := include_str "../../c/w0/w0.c")

candidateProgram w1Prog
  (entry := "transfer_one")
  (sig := ([.ptr .u32, .ptr .u32, .u32], .void))
  (src := include_str "../../c/w1/w1.c")

candidateProgram w2ShiftProg
  (entry := "fifo_transfer")
  (sig := ([.ptr .u32, .ptr .u32, .u32, .ptr .u32, .ptr .u32, .u32,
           .ptr .u32, .u32], .u32))
  (src := include_str "../../c/w2/w2_shift.c")

candidateProgram w2RingProg
  (entry := "fifo_transfer")
  (sig := ([.ptr .u32, .ptr .u32, .u32, .ptr .u32, .ptr .u32, .u32,
           .ptr .u32, .u32], .u32))
  (src := include_str "../../c/w2/w2_ring.c")

theorem w0_admission :
    AdmissionWitness w0Prog "w0" ([.ptr .u32, .ptr .u32, .u32], .u32) :=
  ⟨by decide, w0Prog_typed, by decide⟩

theorem w1_admission :
    AdmissionWitness w1Prog "transfer_one" ([.ptr .u32, .ptr .u32, .u32], .void) :=
  ⟨by decide, w1Prog_typed, by decide⟩

theorem w1_two_admission :
    AdmissionWitness w1Prog "transfer_two" ([.ptr .u32, .ptr .u32, .u32], .void) :=
  ⟨by decide, w1Prog_typed, by decide⟩

theorem w2Shift_admission :
    AdmissionWitness w2ShiftProg "fifo_transfer"
      ([.ptr .u32, .ptr .u32, .u32, .ptr .u32, .ptr .u32, .u32, .ptr .u32, .u32], .u32) :=
  ⟨by decide, w2ShiftProg_typed, by decide⟩

theorem w2Ring_admission :
    AdmissionWitness w2RingProg "fifo_transfer"
      ([.ptr .u32, .ptr .u32, .u32, .ptr .u32, .ptr .u32, .u32, .ptr .u32, .u32], .u32) :=
  ⟨by decide, w2RingProg_typed, by decide⟩

end Compare
