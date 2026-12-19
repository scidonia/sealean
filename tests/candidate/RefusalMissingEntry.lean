/-
Negative command fixture: importing a unit that defines `other` under the
entry name `entry` must fail elaboration naming the missing entry.
-/
import Sealean.C.Source.Candidate

open Sealean.C.Source

candidateProgram RefuseMissing
  (entry := "entry")
  (sig := ([.u64], .u64))
  (src := include_str "fixtures/missing_entry.c.i")
