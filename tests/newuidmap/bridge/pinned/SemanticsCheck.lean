/-
Regression checks for the two executor semantics gaps exposed by the pinned
continuous witness:

* scalar compound literals: `(T *){calloc(...)}` and `malloc_T` evaluate to the
  stored pointer value (lvalue conversion), an integer compound literal
  evaluates to its value, and an aggregate compound literal keeps address
  semantics with a fresh initialized block;
* a direct declared library call whose declaration has no project definition
  routes through its library signature and frozen extern row, while an unknown
  declared direct callee still faults `invalidPointer`.

Each `#guard` row is checked by elaboration; the harness runs this file under
`--witness`; the compiler guards also cover empty and nested blocks, whose
dispatcher levels are bounded by the doubled syntax weight.
-/
import Sealean.Newuidmap.Bridge.Pinned

namespace SemanticsCheck

open Sealean Sealean.C.Obj Sealean.C.Source Sealean.C.Source.Admission Sealean.Extern
open Sealean.Newuidmap.Bridge

def testHooks : Hooks where
  call := fun _ callee _ _ =>
    match callee with
    | .direct name _ =>
        if name = "calloc" || name = "mallocarray" then
          EvalM.pure (.ptr 9 0)
        else EvalM.fail .undefinedValue
    | .indirect _ => EvalM.fail .undefinedValue
  block := fun _ _ => EvalM.fail .undefinedValue

def evalVal? (ctx : ExecCtx) (e : TExpr) (st : WState) :
    Except Fault (WState × Val) :=
  match evalExpr ctx testHooks 100 e st with
  | .ok (st', .normal, some v) => .ok (st', v)
  | .ok _ => .error .undefinedValue
  | .error f => .error f

def ptrCompoundExpr (name : String) (kind : IdentKind) : TExpr :=
  .compound (.ptr .i8)
    [.expr (.call (.ident name kind (.func (.ptr .i8) [.u64, .u64] false))
      [.intConst 1 .u64, .intConst 24 .u64] .direct (.ptr .i8))]

def ptrCompoundOk (e : TExpr) : Bool :=
  match evalVal? witnessCtx e witnessState with
  | .ok (st', .ptr b o) =>
      b = 9 && o = 0 && st'.obj.mem.next = witnessState.obj.mem.next + 1
  | _ => false

def intCompoundExpr : TExpr :=
  .compound .i32 [.expr (.intConst 7 .i32)]

def intCompoundOk : Bool :=
  match evalVal? witnessCtx intCompoundExpr witnessState with
  | .ok (_, .int n) => n = 7
  | _ => false

def aggCompoundExpr : TExpr :=
  .compound (.record "map_range" 24 8)
    [.expr (.intConst 1000 .u64), .expr (.intConst 100000 .u64),
     .expr (.intConst 1 .u64)]

def aggCompoundOk : Bool :=
  match evalVal? witnessCtx aggCompoundExpr witnessState with
  | .ok (st', .ptr b o) =>
      b = witnessState.obj.mem.next && o = 0 &&
        (st'.obj.mem.blocks b).isSome &&
        (match loadScalar st'.obj { block := b, off := 0 } .u64,
            loadScalar st'.obj { block := b, off := 8 } .u64,
            loadScalar st'.obj { block := b, off := 16 } .u64 with
         | .ok (.int 1000), .ok (.int 100000), .ok (.int 1) => true
         | _, _, _ => false)
  | _ => false

def probeFunc (fnName callee : String) : TFunc where
  name := fnName
  ret := .i32
  params := [("p", .ptr .i8)]
  variadic := false
  static := false
  body :=
    .block
      [.expr (.call
        (.ident callee .func (.func .void [.ptr .i8, .ptr .i8] false))
        [.ident "p" .local (.ptr .i8), .ident "p" .local (.ptr .i8)]
        .direct .void),
       .return (some (.intConst 0 .i32))]

def declCallUnit : TypedUnit where
  unit := "declcall"
  funcs := [probeFunc "probeBuiltin" "__builtin_c23_va_start",
            probeFunc "probeUnknown" "no_such_symbol"]
  globals := []
  decls := []
  typedefs := []
  records := []
  enums := []
  strings := []
  exprCounts := []
  stmtCounts := []

def declCallCtx : ExecCtx := ExecCtx.ofUnits [declCallUnit]

def builtinCallOk : Bool :=
  match runUnit declCallCtx witnessOracle "declcall" "probeBuiltin"
      100 witnessState [.ptr witnessDbBlock 0] with
  | .ok (_, .int 0) => true
  | _ => false

def unknownCallOk : Bool :=
  match runUnit declCallCtx witnessOracle "declcall" "probeUnknown"
      100 witnessState [.ptr witnessDbBlock 0] with
  | .error .invalidPointer => true
  | _ => false

def emptyBlockListOk : Bool :=
  match compileList CompState.empty [.block []] with
  | .ok ([.enterScope, .exitScope], _) => true
  | _ => false

def nestedBlockStmtOk : Bool :=
  match compileStmt CompState.empty (.block [.block []]) with
  | .ok ([.enterScope, .enterScope, .exitScope, .exitScope], _) => true
  | _ => false

def blockBodyOk : Bool :=
  match compileBody [.block [.null]] with
  | .ok _ => true
  | _ => false

end SemanticsCheck

#guard SemanticsCheck.ptrCompoundOk (SemanticsCheck.ptrCompoundExpr "calloc" .libFunc)
#guard SemanticsCheck.ptrCompoundOk (SemanticsCheck.ptrCompoundExpr "mallocarray" .func)
#guard SemanticsCheck.intCompoundOk
#guard SemanticsCheck.aggCompoundOk
#guard SemanticsCheck.builtinCallOk
#guard SemanticsCheck.unknownCallOk
#guard SemanticsCheck.emptyBlockListOk
#guard SemanticsCheck.nestedBlockStmtOk
#guard SemanticsCheck.blockBodyOk
