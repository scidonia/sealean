/-
Root library of Sealean: a Lean model of a C subset's semantics and the
contract language stated over it. There is no compiler, no lowering and no
target correspondence in this library; the deliverable is the semantic surface
against which C contracts are written and proved.
-/

import Sealean.Core.Basic
import Sealean.Core.Ty
import Sealean.Core.Val
import Sealean.Core.Mem
import Sealean.Core.Expr
import Sealean.Core.Stmt
import Sealean.Semantics.Eval
import Sealean.Semantics.Step
import Sealean.Semantics.Run
import Sealean.Semantics.Call
import Sealean.Semantics.Extern
import Sealean.Semantics.Alloc
import Sealean.Contracts.Footprint
import Sealean.Contracts.Assertion
import Sealean.Contracts.Contract
import Sealean.Contracts.Extern
import Sealean.Examples.StoreByte
import Sealean.Examples.Skip
import Sealean.Examples.Whitespace
import Sealean.Examples.Number
import Sealean.Examples.Literal
import Sealean.Examples.Emit
import Sealean.Examples.String
import Sealean.Examples.Grammar
import Sealean.Examples.FullGrammar
import Sealean.Json.Contract
import Sealean.Json.Stage1
import Sealean.Json.Abi
import Sealean.Json.CReference
import Sealean.Json.CBoundary
import Sealean.C.SourceSemantics
import Sealean.C.GrammarTable
import Sealean.C.Literal
import Sealean.C.Lex
import Sealean.C.String
import Sealean.C.Digit
import Sealean.Json.Walk
import Sealean.Json.Correct
import Sealean.Json.Main
import Sealean.Json.Artifact
import Sealean.Examples.ParserSlice
import Sealean.Examples.ParserScalars
import Sealean.Examples.ParserFull

namespace Sealean

end Sealean
