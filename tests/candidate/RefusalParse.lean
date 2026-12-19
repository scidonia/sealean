/-
Negative command fixture: importing a source whose first directive is refused
by the lexer must fail elaboration naming the parse error detail.
-/
import Sealean.C.Source.Candidate

open Sealean.C.Source

candidateProgram RefuseParse
  (entry := "entry")
  (sig := ([.u64], .u64))
  (src := include_str "fixtures/parse_refusal.c.i")
