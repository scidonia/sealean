/-
Targeted shipped sourceProgram check: binds the shipped verdict theorem and
reports axioms for the shipped program theorem census without building the
frontend/Examples tree.
-/
import Sealean.C.Source.Program

open Sealean.C.Source

example : checkProgram shippedProgram = true := shippedProgram_typed_check

#print axioms shippedProgram_wellFormed
#print axioms shippedProgram_entry
#print axioms shippedProgram_functions
#print axioms shippedProgram_calls
#print axioms shippedProgram_census
#print axioms shippedProgram_typed_check
#print axioms shippedProgram_typed
#print axioms illTyped_not_check
