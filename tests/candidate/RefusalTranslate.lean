/-
Negative command fixture: importing a unit that parses but names an unknown
typedef must fail elaboration naming the translation error detail.
-/
import Sealean.C.Source.Candidate

open Sealean.C.Source

candidateProgram RefuseTranslate
  (entry := "entry")
  (sig := ([.u64], .u64))
  (src := include_str "fixtures/translate_refusal.c.i")
