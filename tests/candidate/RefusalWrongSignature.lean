/-
Negative command fixture: importing `entry` with one parameter against an
expected one-parameter signature must fail elaboration naming both the actual
and the expected signature spellings.
-/
import Sealean.C.Source.Candidate

open Sealean.C.Source

candidateProgram RefuseWrongSig
  (entry := "entry")
  (sig := ([.u64], .u64))
  (src := include_str "fixtures/wrong_signature.c.i")
