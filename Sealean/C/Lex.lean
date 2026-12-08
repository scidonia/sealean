import Lean
import Sealean.C.String
import Sealean.C.Literal
import Sealean.C.Digit
import Sealean.Examples.ParserFull
import Sealean.Examples.ParserScalars
import Sealean.C.SourceSemantics

namespace Sealean.C.Lex

open Lean Elab Command
open Sealean Sealean.Contracts Sealean.Proofs Sealean.Examples
open Sealean.C.String Sealean.C.Literal Sealean.C.SourceSemantics
open Sealean.Examples

/-- One kernel binding: a C callee name and the Lean constant its call resolves
to. -/
syntax cKernelBind := "(" str "," ident ")"

/--
Emit `def <current namespace>.<declName> : Sealean.Func` as the lowering of the
C function named by the string literal, resolving a static call to a name in
the given kernel list to the named constant. No model and no equality check:
the caller states the contract.
-/
syntax (name := cSourceFuncWith) "c_source_func_with " "(" term ")" ppSpace
    "(" term ")" ppSpace str ppSpace ident ppSpace "kernels" "[" sepBy(cKernelBind, ",") "]" :
    command

elab_rules : command
  | `(cSourceFuncWith| c_source_func_with ($src) ($hdr) $fn $declName kernels [$[$binds],*]) => do
      let getStr (stx : Syntax) : CommandElabM String := liftTermElabM do
        let e ← Term.elabTerm stx none
        let e ← instantiateMVars e
        match e with
        | .lit (.strVal s) => pure s
        | _ => throwError "c_source_func_with: argument is not a string literal"
      let srcStr ← getStr src
      let hdrStr ← getStr hdr
      let mut extra : List (String × Lean.Expr) := []
      for b in binds do
        match b with
        | `(cKernelBind| ($kn:str, $kid:ident)) => do
            let e ← liftTermElabM do
              let e ← Term.elabTerm kid none
              instantiateMVars e
            if e.isConst then
              extra := extra ++ [(kn.getString, mkConst e.constName!)]
            else
              throwError "c_source_func_with: kernel binding is not a constant"
        | _ => throwError "c_source_func_with: malformed kernel binding"
      let expr ← match Sealean.C.Frontend.sourceFuncExprWithKernels srcStr hdrStr fn.getString extra with
        | .ok e => pure e
        | .error e => throwError "c_source_func_with: {e}"
      let ns ← getCurrNamespace
      liftCoreM <| addDecl (.defnDecl
        { name := ns.str declName.getId.toString, levelParams := [], type := mkConst ``Sealean.Func,
          value := expr, hints := .abbrev, safety := .safe })

c_source_func_with (include_str "../../c/json_parser.c") (include_str "../../c/json_parser.h")
  "rfc_number" sourceRfcNumber kernels
  [("scan_string", Sealean.Examples.stringKernel),
   ("literal", Sealean.Examples.literalKernel),
   ("rfc_number", Sealean.Examples.rfcNumberKernel),
   ("scan_number", Sealean.Examples.numberKernel)]

c_source_func_with (include_str "../../c/json_parser.c") (include_str "../../c/json_parser.h")
  "scan_token" sourceScanToken kernels
  [("scan_string", Sealean.Examples.stringKernel),
   ("literal", Sealean.Examples.literalKernel),
   ("rfc_number", Sealean.Examples.rfcNumberKernel),
   ("scan_number", Sealean.Examples.numberKernel)]

noncomputable section

/-! ## The reified bodies

`srcRfcBody` and `srcTokenBody` are the front end's exact lowering of the
shipped `rfc_number` and `scan_token` bodies, written as the fold of their
top-level statement lists so the transport proofs can name the statements that
differ. The negated guards, the trailing `.skip` of the nested branches, and
the boundary chains written without the model's trailing `true`/`false` are the
only places the two bodies disagree.
-/

/-- A right-nested `&&` chain through a list of tails. -/
private def andRightChain : Expr → List Expr → Expr
  | a, [] => a
  | a, b :: l => .andThen a (andRightChain b l)

/-- The `rfc_number` boundary chain: the eleven `!=` tests right-nested,
without the model's trailing `true`. -/
private def rfcBoundaryChain : Expr :=
  andRightChain
    (.cmp .ne (byteAt (.var "e" .u64)) (.const (.int 34) .u8))
    [ .cmp .ne (byteAt (.var "e" .u64)) (.const (.int 44) .u8),
      .cmp .ne (byteAt (.var "e" .u64)) (.const (.int 58) .u8),
      .cmp .ne (byteAt (.var "e" .u64)) (.const (.int 91) .u8),
      .cmp .ne (byteAt (.var "e" .u64)) (.const (.int 93) .u8),
      .cmp .ne (byteAt (.var "e" .u64)) (.const (.int 123) .u8),
      .cmp .ne (byteAt (.var "e" .u64)) (.const (.int 125) .u8),
      .cmp .ne (byteAt (.var "e" .u64)) (.const (.int 32) .u8),
      .cmp .ne (byteAt (.var "e" .u64)) (.const (.int 9) .u8),
      .cmp .ne (byteAt (.var "e" .u64)) (.const (.int 10) .u8),
      .cmp .ne (byteAt (.var "e" .u64)) (.const (.int 13) .u8) ]

/-- The C fraction branch of `rfc_number`: the negated inner guard and the
nested block's trailing `.skip`. -/
private def rfcFracThen : Stmt :=
  .seq (.ite (.unop .logicalNot
        (.andThen (rfcInBounds (.arith .add (.var "e" .u64) (.const (.int 1) .u64) .u64))
          (numberDigit (.arith .add (.var "e" .u64) (.const (.int 1) .u64) .u64))) .bool)
      rfcRetZero .skip)
    (.seq (rfcScanAt (.arith .add (.var "e" .u64) (.const (.int 1) .u64) .u64))
      (.seq (.ite (.cmp .eq (.var "d" .u64) (.const (.int 0) .u64)) rfcRetZero .skip)
        (.seq (.assign (.local "e") (.var "d" .u64)) .skip)))

/-- The C exponent branch of `rfc_number`: the negated digit guard and the
nested block's trailing `.skip`. -/
private def rfcExpThen : Stmt :=
  .seq (.assign (.local "e") (.arith .add (.var "e" .u64) (.const (.int 1) .u64) .u64))
    (.seq (.ite (.andThen (rfcInBounds (.var "e" .u64))
              (.orElse (rfcByteIs (.var "e" .u64) 43) (rfcByteIs (.var "e" .u64) 45)))
            (.assign (.local "e") (.arith .add (.var "e" .u64)
              (.const (.int 1) .u64) .u64)) .skip)
      (.seq (.ite (.unop .logicalNot (rfcDigitAt (.var "e" .u64)) .bool) rfcRetZero .skip)
        (.seq (rfcScanAt (.var "e" .u64))
          (.seq (.ite (.cmp .eq (.var "d" .u64) (.const (.int 0) .u64)) rfcRetZero .skip)
            (.seq (.assign (.local "e") (.var "d" .u64)) .skip)))))

/-- The reified `rfc_number` body's statement list. -/
private def srcRfcList : List Stmt :=
  [ .assign (.local "s") (.var "i" .u64),
    .assign (.local "d") (.const (.int 0) .u64),
    .assign (.local "e") (.const (.int 0) .u64),
    .ite (.andThen (rfcInBounds (.var "s" .u64)) (rfcByteIs (.var "s" .u64) 45))
      (.assign (.local "s") (.arith .add (.var "s" .u64) (.const (.int 1) .u64) .u64)) .skip,
    .ite (.unop .logicalNot (.andThen (rfcInBounds (.var "s" .u64))
            (numberDigit (.var "s" .u64))) .bool) rfcRetZero .skip,
    rfcScanAt (.var "s" .u64),
    .ite (.cmp .eq (.var "d" .u64) (.const (.int 0) .u64)) rfcRetZero .skip,
    .ite (.andThen (rfcByteIs (.var "s" .u64) 48) (.cmp .gt (.var "d" .u64)
            (.arith .add (.var "s" .u64) (.const (.int 1) .u64) .u64))) rfcRetZero .skip,
    .assign (.local "e") (.var "d" .u64),
    .ite (.andThen (rfcInBounds (.var "e" .u64)) (rfcByteIs (.var "e" .u64) 46))
      rfcFracThen .skip,
    .ite (.andThen (rfcInBounds (.var "e" .u64))
            (.orElse (rfcByteIs (.var "e" .u64) 101) (rfcByteIs (.var "e" .u64) 69)))
      rfcExpThen .skip,
    .ite (.andThen (rfcInBounds (.var "e" .u64)) rfcBoundaryChain) rfcRetZero .skip ]

/-- The `rfc_number` body as the front end lowers it. -/
noncomputable def srcRfcBody : Stmt :=
  List.foldr Stmt.seq (.ret (some (.var "e" .u64))) srcRfcList

/-- The proved model's `rfc_number` statement list. -/
private def modelRfcList : List Stmt :=
  [ .assign (.local "s") (.var "i" .u64),
    .assign (.local "d") (.const (.int 0) .u64),
    .assign (.local "e") (.const (.int 0) .u64),
    .ite (.andThen (rfcInBounds (.var "s" .u64)) (rfcByteIs (.var "s" .u64) 45))
      (.assign (.local "s") (.arith .add (.var "s" .u64) (.const (.int 1) .u64) .u64)) .skip,
    .ite (rfcDigitAt (.var "s" .u64)) .skip rfcRetZero,
    rfcScanAt (.var "s" .u64),
    .ite (.cmp .eq (.var "d" .u64) (.const (.int 0) .u64)) rfcRetZero .skip,
    .ite (.andThen (rfcByteIs (.var "s" .u64) 48) (.cmp .gt (.var "d" .u64)
            (.arith .add (.var "s" .u64) (.const (.int 1) .u64) .u64))) rfcRetZero .skip,
    .assign (.local "e") (.var "d" .u64),
    rfcFracBranch, rfcExpBranch, rfcBoundaryGuard ]

private theorem modelRfcBody_eq :
    Sealean.Examples.rfcNumberFunc.body =
      List.foldr Stmt.seq (.ret (some (.var "e" .u64))) modelRfcList := rfl

/-! ### `scan_token` -/

private def tokByte : Expr := u8AtIndex (.var "p" (.ptr .u8)) (.var "i" .u64)
private def tokInB : Expr := .cmp .lt (.var "i" .u64) (.var "n" .u64)
private def tokIsByte (b : Nat) : Expr := .cmp .eq tokByte (.const (.int (b : Int)) .u8)
private def tokOne : Expr := .const (.int 1) .u64
private def tokZero : Expr := .const (.int 0) .u64
private def tokSixteen : Expr := .const (.int 16) .u64
private def tokR : Expr := .var "r" .u64
private def tokBracket : Expr :=
  .arith .mul (.arith .add (.var "i" .u64) tokOne .u64) tokSixteen .u64
private def tokBracketTag (_b extra : Nat) : Expr :=
  .arith .add tokBracket (.const (.int (extra : Int)) .u64) .u64
private def tokScaled (extra : Nat) : Expr :=
  .arith .add (.arith .mul tokR tokSixteen .u64) (.const (.int (extra : Int)) .u64) .u64

private def tokBoundaryLeft : Expr :=
  Sealean.C.String.orLeftChain (.cmp .eq (.var "r" .u64) (.var "n" .u64))
    [ .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 34) .u8),
      .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 44) .u8),
      .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 58) .u8),
      .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 91) .u8),
      .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 93) .u8),
      .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 123) .u8),
      .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 125) .u8),
      .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 32) .u8),
      .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 9) .u8),
      .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 10) .u8),
      .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 13) .u8) ]

private def tokBoundaryRight : Expr :=
  Sealean.C.String.orRightChain (.cmp .eq (.var "r" .u64) (.var "n" .u64))
    [ .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 34) .u8),
      .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 44) .u8),
      .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 58) .u8),
      .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 91) .u8),
      .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 93) .u8),
      .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 123) .u8),
      .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 125) .u8),
      .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 32) .u8),
      .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 9) .u8),
      .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 10) .u8),
      .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 13) .u8),
      .const (.int 0) .bool ]

/-- The literal arm's new `r` value: `r * 16 + 6 + (p[i] != 110) * (1 + (p[i] == 102))`. -/
private def tokLiteralUpdate : Expr :=
  .arith .add (tokScaled 6)
    (.arith .mul (.cmp .ne tokByte (.const (.int 110) .u8))
      (.arith .add tokOne (tokIsByte 102) .u64) .u64) .u64

private def tokArmsLeft : List (Expr × Stmt) :=
  [ (.andThen tokInB (tokIsByte 91), .assign (.local "r") tokBracket),
    (.andThen tokInB (tokIsByte 93), .assign (.local "r") (tokBracketTag 93 1)),
    (.andThen tokInB (tokIsByte 123), .assign (.local "r") (tokBracketTag 123 2)),
    (.andThen tokInB (tokIsByte 125), .assign (.local "r") (tokBracketTag 125 3)),
    (.andThen tokInB (tokIsByte 44), .assign (.local "r") (tokBracketTag 44 4)),
    (.andThen tokInB (tokIsByte 58), .assign (.local "r") (tokBracketTag 58 5)),
    (.andThen tokInB (tokIsByte 34),
      .seq (.extern stringKernel [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64]
              (some "r"))
        (.ite (.cmp .ne tokR tokZero) (.assign (.local "r") (tokScaled 10)) .skip)),
    (.andThen tokInB (.orElse (.orElse (tokIsByte 110) (tokIsByte 116)) (tokIsByte 102)),
      .seq (.extern literalKernel [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64]
              (some "r"))
        (.ite (.andThen (.cmp .ne tokR tokZero) tokBoundaryLeft)
          (.assign (.local "r") tokLiteralUpdate) (.assign (.local "r") tokZero))),
    (.andThen tokInB (.orElse (tokIsByte 45)
        (.andThen (.cmp .le (.const (.int 48) .u8) tokByte)
          (.cmp .le tokByte (.const (.int 57) .u8)))),
      .seq (.extern rfcNumberKernel [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64]
              (some "r"))
        (.ite (.cmp .ne tokR tokZero) (.assign (.local "r") (tokScaled 9)) .skip)) ]

private def tokArmsRight : List (Expr × Stmt) :=
  [ (.andThen tokInB (tokIsByte 91), .assign (.local "r") tokBracket),
    (.andThen tokInB (tokIsByte 93), .assign (.local "r") (tokBracketTag 93 1)),
    (.andThen tokInB (tokIsByte 123), .assign (.local "r") (tokBracketTag 123 2)),
    (.andThen tokInB (tokIsByte 125), .assign (.local "r") (tokBracketTag 125 3)),
    (.andThen tokInB (tokIsByte 44), .assign (.local "r") (tokBracketTag 44 4)),
    (.andThen tokInB (tokIsByte 58), .assign (.local "r") (tokBracketTag 58 5)),
    (.andThen tokInB (tokIsByte 34),
      .seq (.extern stringKernel [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64]
              (some "r"))
        (.ite (.cmp .ne tokR tokZero) (.assign (.local "r") (tokScaled 10)) .skip)),
    (.andThen tokInB (.orElse (.orElse (tokIsByte 110) (tokIsByte 116)) (tokIsByte 102)),
      .seq (.extern literalKernel [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64]
              (some "r"))
        (.ite (.andThen (.cmp .ne tokR tokZero) tokBoundaryRight)
          (.assign (.local "r") tokLiteralUpdate) (.assign (.local "r") tokZero))),
    (.andThen tokInB (.orElse (tokIsByte 45)
        (.andThen (.cmp .le (.const (.int 48) .u8) tokByte)
          (.cmp .le tokByte (.const (.int 57) .u8)))),
      .seq (.extern rfcNumberKernel [.var "p" (.ptr .u8), .var "i" .u64, .var "n" .u64]
              (some "r"))
        (.ite (.cmp .ne tokR tokZero) (.assign (.local "r") (tokScaled 9)) .skip)) ]

/-- The `if`/`else if` chain of `scan_token`. -/
private def iteChain (l : List (Expr × Stmt)) : Stmt :=
  List.foldr (fun cb acc => .ite cb.1 cb.2 acc) .skip l

noncomputable def srcTokenBody : Stmt :=
  List.foldr Stmt.seq (.ret (some (.var "r" .u64)))
    [ .assign (.local "r") tokZero, iteChain tokArmsLeft ]

private def modelScanBody : Stmt :=
  List.foldr Stmt.seq (.ret (some (.var "r" .u64)))
    [ .assign (.local "r") tokZero, iteChain tokArmsRight ]

private theorem modelScanBody_eq :
    Sealean.Examples.scanTokenFunc.body = modelScanBody := rfl

end

/-! ## Halting transport through the lowering -/

private theorem truthy_unary_logicalNot (v : Val) :
    ((match Val.unary .bool .logicalNot v with
      | Except.error f => Except.error f
      | Except.ok v' => Val.truthy v') : Except Fault Bool) =
      (match Val.truthy v with
       | Except.ok b => Except.ok (!b)
       | Except.error f => Except.error f) := by
  cases v with
  | undef => rfl
  | int x =>
      simp only [Val.unary]
      cases ht : Val.truthy (Val.int x) with
      | error f => simp only [ht]
      | ok b => cases b <;> simp only [ht, Val.truthy] <;> rfl
  | ptr b o =>
      simp only [Val.unary]
      cases ht : Val.truthy (Val.ptr b o) with
      | error f => simp only [ht]
      | ok b => cases b <;> simp only [ht, Val.truthy] <;> rfl

theorem evalCond_logicalNot_eq (env : Env) (m : Mem) (C : Expr) :
    evalCond env m (.unop .logicalNot C .bool) =
      match evalCond env m C with
      | .ok b => .ok (!b)
      | .error f => .error f := by
  unfold evalCond
  cases h : evalExpr env m C with
  | error f => simp only [evalExpr, h]
  | ok v =>
      simp only [evalExpr, h]
      exact truthy_unary_logicalNot v

theorem haltsTo_ite_logicalNot_swap (env : Env) (m : Mem) (C : Expr)
    (A B : Stmt) (k : Cont) (o : Outcome) :
    HaltsTo ⟨env, m, .ite (.unop .logicalNot C .bool) A B, k⟩ o ↔
      HaltsTo ⟨env, m, .ite C B A, k⟩ o := by
  have hnot := evalCond_logicalNot_eq env m C
  cases h : evalCond env m C with
  | ok b =>
      cases b with
      | true =>
          have h1 : evalCond env m (.unop .logicalNot C .bool) = .ok false := by
            rw [hnot, h]; rfl
          exact (haltsTo_step (Step.iteFalse (t := A) (e := B) h1)).trans
            (haltsTo_step (Step.iteTrue (t := B) (e := A) h)).symm
      | false =>
          have h1 : evalCond env m (.unop .logicalNot C .bool) = .ok true := by
            rw [hnot, h]; rfl
          exact (haltsTo_step (Step.iteTrue (t := A) (e := B) h1)).trans
            (haltsTo_step (Step.iteFalse (t := B) (e := A) h)).symm
  | error f =>
      have h1 : evalCond env m (.unop .logicalNot C .bool) = .error f := by
        rw [hnot, h]
      exact (haltsTo_fault_iff (Step.iteFault (t := A) (e := B) h1)).trans
        (haltsTo_fault_iff (Step.iteFault (t := B) (e := A) h)).symm

theorem haltsTo_ite_congr_stmt {env : Env} {m : Mem} {c c' : Expr}
    {t t' e e' : Stmt} {k : Cont} {o : Outcome}
    (hc : evalCond env m c = evalCond env m c')
    (ht : HaltsTo ⟨env, m, t, k⟩ o ↔ HaltsTo ⟨env, m, t', k⟩ o)
    (he : HaltsTo ⟨env, m, e, k⟩ o ↔ HaltsTo ⟨env, m, e', k⟩ o) :
    HaltsTo ⟨env, m, .ite c t e, k⟩ o ↔
      HaltsTo ⟨env, m, .ite c' t' e', k⟩ o := by
  cases h : evalCond env m c with
  | ok b =>
      cases b with
      | true =>
          have h' : evalCond env m c' = .ok true := by rw [← hc]; exact h
          exact (haltsTo_step (Step.iteTrue (t := t) (e := e) h)).trans
            (ht.trans (haltsTo_step (Step.iteTrue (t := t') (e := e') h')).symm)
      | false =>
          have h' : evalCond env m c' = .ok false := by rw [← hc]; exact h
          exact (haltsTo_step (Step.iteFalse (t := t) (e := e) h)).trans
            (he.trans (haltsTo_step (Step.iteFalse (t := t') (e := e') h')).symm)
  | error f =>
      have h' : evalCond env m c' = .error f := by rw [← hc]; exact h
      exact (haltsTo_fault_iff (Step.iteFault (t := t) (e := e) h)).trans
        (haltsTo_fault_iff (Step.iteFault (t := t') (e := e') h')).symm

private theorem haltsTo_skip_finish (env : Env) (m : Mem) (k : Cont) (o : Outcome) :
    HaltsTo ⟨env, m, .skip, k⟩ o ↔ HaltFrom (finish env m k) o := by
  have hres := Resume_finish env m k
  cases hf : finish env m k with
  | step s =>
      rw [hf] at hres
      exact (haltsTo_step (Step.skip hres)).trans haltFrom_step_iff.symm
  | ret v m' =>
      rw [hf] at hres
      have hrun : HaltsTo ⟨env, m, .skip, k⟩ (.ret v m') := HaltsTo.ret (Step.skip hres)
      constructor
      · intro h
        rw [HaltsTo_deterministic h hrun]
        exact HaltFrom.ret
      · intro h
        cases h
        exact hrun
  | fault f =>
      rw [hf] at hres
      have hrun : HaltsTo ⟨env, m, .skip, k⟩ (.fault f) := HaltsTo.fault (Step.skip hres)
      constructor
      · intro h
        rw [HaltsTo_deterministic h hrun]
        exact HaltFrom.fault
      · intro h
        cases h
        exact hrun

theorem haltsTo_seq_skip (env : Env) (m : Mem) (s : Stmt) (k : Cont) (o : Outcome) :
    HaltsTo ⟨env, m, .seq s .skip, k⟩ o ↔ HaltsTo ⟨env, m, s, k⟩ o := by
  rw [haltsTo_seq_iff]
  refine haltsTo_pair_iff (k₁ := .seq .skip k) (k₂ := k) ?_ ?_ ?_ ?_ env m s o
  · intro e m o
    show HaltFrom (finish e m (.seq .skip k)) o ↔ HaltFrom (finish e m k) o
    rw [show finish e m (.seq .skip k) = .step ⟨e, m, .skip, k⟩ from rfl]
    exact haltFrom_step_iff.trans (haltsTo_skip_finish e m k o)
  · intro e m v
    rfl
  · intro e m o
    rfl
  · intro e m o
    rfl

theorem resume_finish (env : Env) (m : Mem) (k : Cont) :
    Resume env m k (finish env m k) :=
  Resume_finish env m k

theorem EvalEq_andThen_true_cmp (op : Val.CmpOp) (a b : Expr) :
    EvalEq (.andThen (.cmp op a b) (.const (.int 1) .bool)) (.cmp op a b) := by
  intro env m
  simp only [evalExpr]
  cases ha : evalExpr env m a with
  | error f => simp only [ha]
  | ok va =>
      cases hb : evalExpr env m b with
      | error f => simp only [ha, hb]
      | ok vb =>
          cases va <;> cases vb <;> cases op <;>
            simp [ha, hb, Val.compare, Val.truthy, decide_eq_true_eq] <;>
            (try (split <;> simp_all [Val.truthy] <;> (try (intro h1 h2; simp_all))))

theorem EvalEq_orElse_false_cmp (op : Val.CmpOp) (a b : Expr) :
    EvalEq (.orElse (.cmp op a b) (.const (.int 0) .bool)) (.cmp op a b) := by
  intro env m
  simp only [evalExpr]
  cases ha : evalExpr env m a with
  | error f => simp only [ha]
  | ok va =>
      cases hb : evalExpr env m b with
      | error f => simp only [ha, hb]
      | ok vb =>
          cases va <;> cases vb <;> cases op <;>
            simp [ha, hb, Val.compare, Val.truthy, decide_eq_true_eq] <;>
            (try (split <;> simp_all [Val.truthy] <;> (try (intro h1 h2; simp_all))))

theorem EvalEq_andRightChain_true_cmp (a : Expr) (l : List Expr)
    (op : Val.CmpOp) (x y : Expr) :
    EvalEq (andRightChain a (l ++ [.cmp op x y, .const (.int 1) .bool]))
      (andRightChain a (l ++ [.cmp op x y])) := by
  induction l generalizing a with
  | nil =>
      simpa [andRightChain] using
        EvalEq_andThen (EvalEq.refl a) (EvalEq_andThen_true_cmp op x y)
  | cons b l ih =>
      simpa [andRightChain] using EvalEq_andThen (EvalEq.refl a) (ih b)

theorem EvalEq_orRightChain_false_cmp (a : Expr) (l : List Expr)
    (op : Val.CmpOp) (x y : Expr) :
    EvalEq (orRightChain a (l ++ [.cmp op x y, .const (.int 0) .bool]))
      (orRightChain a (l ++ [.cmp op x y])) := by
  induction l generalizing a with
  | nil =>
      simpa [orRightChain] using
        EvalEq_orElse (EvalEq.refl a) (EvalEq_orElse_false_cmp op x y)
  | cons b l ih =>
      simpa [orRightChain] using EvalEq_orElse (EvalEq.refl a) (ih b)

/-! ## Statement simulations across the lowering

The relation records exactly the ways the reified bodies differ from the
proved models: a negated guard with the branches swapped, and a trailing
`.skip` from the lowering of a nested block. -/

private inductive StSim : Stmt → Stmt → Prop
  | refl (s : Stmt) : StSim s s
  | trans {a b c : Stmt} : StSim a b → StSim b c → StSim a c
  | seq {a a' b b' : Stmt} : StSim a a' → StSim b b' → StSim (.seq a b) (.seq a' b')
  | ite {c c' : Expr} {t t' e e' : Stmt} :
      EvalEq c c' → StSim t t' → StSim e e' → StSim (.ite c t e) (.ite c' t' e')
  | iteNot (C : Expr) (A B : Stmt) :
      StSim (.ite (.unop .logicalNot C .bool) A B) (.ite C B A)
  | seqSkip (s : Stmt) : StSim (.seq s .skip) s

private inductive L2 : List Stmt → List Stmt → Prop
  | nil : L2 [] []
  | cons {a a' : Stmt} {l l' : List Stmt} : StSim a a' → L2 l l' → L2 (a :: l) (a' :: l')

private inductive L2P : List (Expr × Stmt) → List (Expr × Stmt) → Prop
  | nil : L2P [] []
  | cons {p q : Expr × Stmt} {l l' : List (Expr × Stmt)} :
      EvalEq p.1 q.1 → StSim p.2 q.2 → L2P l l' → L2P (p :: l) (q :: l')

private theorem StSim.haltsTo {a b : Stmt} (h : StSim a b) :
    ∀ (env : Env) (m : Mem) (k : Cont) (o : Outcome),
      HaltsTo ⟨env, m, a, k⟩ o ↔ HaltsTo ⟨env, m, b, k⟩ o := by
  induction h with
  | refl s => intro env m k o; exact Iff.rfl
  | trans h1 h2 ih1 ih2 => intro env m k o; exact (ih1 env m k o).trans (ih2 env m k o)
  | seq h1 h2 ih1 ih2 =>
      rename_i a a' b b'
      intro env m k o
      rw [haltsTo_seq_iff, haltsTo_seq_iff]
      have hfin : ∀ (e : Env) (e' : Mem) (o : Outcome),
          HaltFrom (finish e e' (.seq b k)) o ↔ HaltFrom (finish e e' (.seq b' k)) o := by
        intro e e' o
        rw [show finish e e' (.seq b k) = .step ⟨e, e', b, k⟩ from rfl,
            show finish e e' (.seq b' k) = .step ⟨e, e', b', k⟩ from rfl]
        exact haltFrom_step_iff.trans ((ih2 e e' k o).trans haltFrom_step_iff.symm)
      exact (haltsTo_pair_iff (k₁ := .seq b k) (k₂ := .seq b' k)
        hfin (fun _ _ _ => rfl) (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) env m a o).trans
        (ih1 env m (.seq b' k) o)
  | ite hc ht he ih1 ih2 =>
      rename_i c c' t t' e e'
      intro env m k o
      exact (haltsTo_ite_congr (evalCond_eq_of_evalExpr_eq hc env m)).trans
        (haltsTo_ite_congr_stmt (hc := rfl) (ih1 env m k o) (ih2 env m k o))
  | iteNot C A B => intro env m k o; exact haltsTo_ite_logicalNot_swap env m C A B k o
  | seqSkip s => intro env m k o; exact haltsTo_seq_skip env m s k o

private theorem StSim_foldr {l1 l2 : List Stmt} {r1 r2 : Stmt}
    (hr : StSim r1 r2) (hl : L2 l1 l2) :
    StSim (l1.foldr Stmt.seq r1) (l2.foldr Stmt.seq r2) := by
  induction hl with
  | nil => exact hr
  | cons h _ ih => exact StSim.seq h ih

private theorem StSim_iteChain {l1 l2 : List (Expr × Stmt)} (h : L2P l1 l2) :
    StSim (iteChain l1) (iteChain l2) := by
  induction h with
  | nil => exact StSim.refl _
  | cons hc hb _ ih => exact StSim.ite hc hb ih

/-! ## The body transports -/

private theorem rfc_chain_evalEq :
    EvalEq rfcBoundaryChain (scalarBoundaryAt (.var "e" .u64)) := by
  have h := EvalEq_andRightChain_true_cmp
    (.cmp .ne (byteAt (.var "e" .u64)) (.const (.int 34) .u8))
    [ .cmp .ne (byteAt (.var "e" .u64)) (.const (.int 44) .u8),
      .cmp .ne (byteAt (.var "e" .u64)) (.const (.int 58) .u8),
      .cmp .ne (byteAt (.var "e" .u64)) (.const (.int 91) .u8),
      .cmp .ne (byteAt (.var "e" .u64)) (.const (.int 93) .u8),
      .cmp .ne (byteAt (.var "e" .u64)) (.const (.int 123) .u8),
      .cmp .ne (byteAt (.var "e" .u64)) (.const (.int 125) .u8),
      .cmp .ne (byteAt (.var "e" .u64)) (.const (.int 32) .u8),
      .cmp .ne (byteAt (.var "e" .u64)) (.const (.int 9) .u8),
      .cmp .ne (byteAt (.var "e" .u64)) (.const (.int 10) .u8) ]
    .ne (byteAt (.var "e" .u64)) (.const (.int 13) .u8)
  exact h.symm

private theorem rfc_forall2 : L2 srcRfcList modelRfcList := by
  unfold srcRfcList modelRfcList
  refine L2.cons (StSim.refl _) ?_
  refine L2.cons (StSim.refl _) ?_
  refine L2.cons (StSim.refl _) ?_
  refine L2.cons (StSim.refl _) ?_
  refine L2.cons (StSim.iteNot (.andThen (rfcInBounds (.var "s" .u64))
    (numberDigit (.var "s" .u64))) rfcRetZero .skip) ?_
  refine L2.cons (StSim.refl _) ?_
  refine L2.cons (StSim.refl _) ?_
  refine L2.cons (StSim.refl _) ?_
  refine L2.cons (StSim.refl _) ?_
  refine L2.cons (StSim.ite (EvalEq.refl _)
    (StSim.seq
      (StSim.iteNot (.andThen (rfcInBounds (.arith .add (.var "e" .u64) (.const (.int 1) .u64) .u64))
        (numberDigit (.arith .add (.var "e" .u64) (.const (.int 1) .u64) .u64)))
        rfcRetZero .skip)
      (StSim.seq (StSim.refl _)
        (StSim.seq (StSim.refl _)
          (StSim.seqSkip (.assign (.local "e") (.var "d" .u64))))))
    (StSim.refl _)) ?_
  refine L2.cons (StSim.ite (EvalEq.refl _)
    (StSim.seq (StSim.refl _)
      (StSim.seq (StSim.refl _)
        (StSim.seq
          (StSim.iteNot (rfcDigitAt (.var "e" .u64)) rfcRetZero .skip)
          (StSim.seq (StSim.refl _)
            (StSim.seq (StSim.refl _)
              (StSim.seqSkip (.assign (.local "e") (.var "d" .u64))))))))
    (StSim.refl _)) ?_
  refine L2.cons (StSim.ite (EvalEq_andThen (EvalEq.refl _) rfc_chain_evalEq)
    (StSim.refl _) (StSim.refl _)) ?_
  exact L2.nil

private theorem rfc_stsim : StSim srcRfcBody Sealean.Examples.rfcNumberFunc.body := by
  rw [modelRfcBody_eq]
  change StSim (List.foldr Stmt.seq (.ret (some (.var "e" .u64))) srcRfcList)
    (List.foldr Stmt.seq (.ret (some (.var "e" .u64))) modelRfcList)
  exact StSim_foldr (StSim.refl _) rfc_forall2

private theorem tok_boundary_evalEq : EvalEq tokBoundaryLeft tokBoundaryRight := by
  have h1 : EvalEq tokBoundaryLeft
      (orRightChain (.cmp .eq (.var "r" .u64) (.var "n" .u64))
        [ .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 34) .u8),
          .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 44) .u8),
          .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 58) .u8),
          .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 91) .u8),
          .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 93) .u8),
          .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 123) .u8),
          .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 125) .u8),
          .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 32) .u8),
          .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 9) .u8),
          .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 10) .u8),
          .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 13) .u8) ]) :=
    fun env m => eval_orLeftChain_eq_orRightChain env m
      [ .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 34) .u8),
        .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 44) .u8),
        .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 58) .u8),
        .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 91) .u8),
        .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 93) .u8),
        .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 123) .u8),
        .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 125) .u8),
        .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 32) .u8),
        .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 9) .u8),
        .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 10) .u8),
        .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 13) .u8) ]
      (.cmp .eq (.var "r" .u64) (.var "n" .u64))
  have h2 : EvalEq
      (orRightChain (.cmp .eq (.var "r" .u64) (.var "n" .u64))
        [ .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 34) .u8),
          .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 44) .u8),
          .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 58) .u8),
          .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 91) .u8),
          .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 93) .u8),
          .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 123) .u8),
          .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 125) .u8),
          .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 32) .u8),
          .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 9) .u8),
          .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 10) .u8),
          .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 13) .u8) ])
      tokBoundaryRight :=
    (EvalEq_orRightChain_false_cmp (.cmp .eq (.var "r" .u64) (.var "n" .u64))
      [ .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 34) .u8),
        .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 44) .u8),
        .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 58) .u8),
        .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 91) .u8),
        .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 93) .u8),
        .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 123) .u8),
        .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 125) .u8),
        .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 32) .u8),
        .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 9) .u8),
        .cmp .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 10) .u8) ]
      .eq (u8AtIndex (.var "p" (.ptr .u8)) (.var "r" .u64)) (.const (.int 13) .u8)).symm
  exact h1.trans h2

private theorem tok_chain_stsim : StSim (iteChain tokArmsLeft) (iteChain tokArmsRight) := by
  apply StSim_iteChain
  unfold tokArmsLeft tokArmsRight
  refine L2P.cons (EvalEq.refl _) (StSim.refl _) ?_
  refine L2P.cons (EvalEq.refl _) (StSim.refl _) ?_
  refine L2P.cons (EvalEq.refl _) (StSim.refl _) ?_
  refine L2P.cons (EvalEq.refl _) (StSim.refl _) ?_
  refine L2P.cons (EvalEq.refl _) (StSim.refl _) ?_
  refine L2P.cons (EvalEq.refl _) (StSim.refl _) ?_
  refine L2P.cons (EvalEq.refl _) (StSim.refl _) ?_
  refine L2P.cons (EvalEq.refl _)
    (StSim.seq (StSim.refl _)
      (StSim.ite (EvalEq_andThen (EvalEq.refl _) tok_boundary_evalEq)
        (StSim.refl _) (StSim.refl _))) ?_
  refine L2P.cons (EvalEq.refl _) (StSim.refl _) ?_
  exact L2P.nil

private theorem token_stsim : StSim srcTokenBody Sealean.Examples.scanTokenFunc.body := by
  rw [modelScanBody_eq]
  change StSim
    (List.foldr Stmt.seq (.ret (some (.var "r" .u64)))
      [.assign (.local "r") tokZero, iteChain tokArmsLeft])
    (List.foldr Stmt.seq (.ret (some (.var "r" .u64)))
      [.assign (.local "r") tokZero, iteChain tokArmsRight])
  exact StSim_foldr (StSim.refl _)
    (L2.cons (StSim.refl _) (L2.cons tok_chain_stsim L2.nil))

/-! ## The reified functions against their models -/

theorem sourceRfcNumber_params :
    sourceRfcNumber.params = Sealean.Examples.rfcNumberFunc.params := rfl

theorem sourceRfcNumber_body_shape :
    sourceRfcNumber.body = srcRfcBody := rfl

theorem sourceRfcNumber_body_eq (env : Env) (m : Mem) (k : Cont) (o : Outcome) :
    HaltsTo ⟨env, m, sourceRfcNumber.body, k⟩ o ↔
      HaltsTo ⟨env, m, Sealean.Examples.rfcNumberFunc.body, k⟩ o := by
  rw [sourceRfcNumber_body_shape]
  exact StSim.haltsTo rfc_stsim env m k o

theorem sourceRfcNumber_halts {bs : Json.Bytes} {b o i n : Nat} {m : Mem}
    (hlen : bs.length = n) (hi : i < n) (hn30 : n < 2 ^ 30)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hhead : bs.get? i = some 0x2D ∨
      ∃ d : UInt8, bs.get? i = some d ∧ 48 ≤ d.toNat ∧ d.toNat ≤ 57) :
    HaltsTo (initState sourceRfcNumber [.ptr b o, .int (i : Int), .int (n : Int)] m)
      (.ret (.int (rfcEnd bs i : Int)) m) := by
  obtain ⟨v, m', hhalt, hpost⟩ :=
    rfcNumber_totalCorrect bs [.ptr b o, .int (i : Int), .int (n : Int)] m
      ⟨b, o, i, n, rfl, hlen, hi, hn30, hbytes, hhead⟩
  obtain ⟨b', o', i', n', hargs, hlen', hmp, hv⟩ := hpost
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨e1, e2, e3⟩ := hargs
  injection e2 with hi'
  have hi'' : i = i' := by exact_mod_cast hi'
  rw [← hi''] at hv
  have hsrc : HaltsTo
      (initState sourceRfcNumber [.ptr b o, .int (i : Int), .int (n : Int)] m)
      (.ret v m') := by
    have hbody := sourceRfcNumber_body_eq
      (bindArgs sourceRfcNumber.params [.ptr b o, .int (i : Int), .int (n : Int)]) m
      .stop (.ret v m')
    exact hbody.mpr hhalt
  rw [hmp, hv] at hsrc
  exact hsrc

theorem sourceRfcNumber_totalCorrect (bs : Json.Bytes) :
    SatisfiesTotal sourceRfcNumber (Sealean.Examples.rfcNumberContract bs) := by
  intro args m hpre
  obtain ⟨b, o, i, n, hargs, hlen, hi, hn30, hbytes, hhead⟩ := hpre
  subst hargs
  refine ⟨.int (rfcEnd bs i : Int), m, ?_, ?_⟩
  · exact sourceRfcNumber_halts hlen hi hn30 hbytes hhead
  · exact ⟨b, o, i, n, rfl, hlen, rfl, rfl⟩

theorem sourceScanToken_params :
    sourceScanToken.params = Sealean.Examples.scanTokenFunc.params := rfl

theorem sourceScanToken_body_shape :
    sourceScanToken.body = srcTokenBody := rfl

theorem sourceScanToken_body_eq (env : Env) (m : Mem) (k : Cont) (o : Outcome) :
    HaltsTo ⟨env, m, sourceScanToken.body, k⟩ o ↔
      HaltsTo ⟨env, m, Sealean.Examples.scanTokenFunc.body, k⟩ o := by
  rw [sourceScanToken_body_shape]
  exact StSim.haltsTo token_stsim env m k o

theorem sourceScanToken_halts {bs : Json.Bytes} {b o i n : Nat} {m : Mem}
    (hi : i ≤ n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Assertion.bytes b o bs).holds m) :
    HaltsTo (initState sourceScanToken [.ptr b o, .int (i : Int), .int (n : Int)] m)
      (.ret (.int (scanTokenWord bs i : Int)) m) := by
  obtain ⟨v, m', hhalt, hpost⟩ :=
    scanToken_totalCorrect [.ptr b o, .int (i : Int), .int (n : Int)] m
      ⟨b, o, i, n, bs, rfl, hi, hlen, h8, hbytes⟩
  obtain ⟨b', o', i', n', bs', hargs, hlen', hbytes', hmp, hv⟩ := hpost
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨e1, e2, e3⟩ := hargs
  injection e1 with hb ho
  injection e2 with hi'
  injection e3 with hn'
  have hi'' : i = i' := by exact_mod_cast hi'
  have hn'' : n = n' := by exact_mod_cast hn'
  rw [← hb, ← ho] at hbytes'
  have hlen'' : bs'.length = n := by rw [← hlen', ← hn'']
  have hbs' : bs' = bs := (bytes_unique hlen.symm hlen'' hbytes hbytes').symm
  rw [hbs', ← hi''] at hv
  have hsrc : HaltsTo
      (initState sourceScanToken [.ptr b o, .int (i : Int), .int (n : Int)] m)
      (.ret v m') := by
    have hbody := sourceScanToken_body_eq
      (bindArgs sourceScanToken.params [.ptr b o, .int (i : Int), .int (n : Int)]) m
      .stop (.ret v m')
    exact hbody.mpr hhalt
  rw [hmp, hv] at hsrc
  exact hsrc

theorem sourceScanToken_totalCorrect :
    SatisfiesTotal sourceScanToken Sealean.Examples.scanTokenContract := by
  intro args m hpre
  obtain ⟨b, o, i, n, bs, hargs, hi, hlen, h8, hbytes⟩ := hpre
  subst hargs
  refine ⟨.int (scanTokenWord bs i : Int), m, ?_, ?_⟩
  · exact sourceScanToken_halts hi hlen h8 hbytes
  · exact ⟨b, o, i, n, bs, rfl, hlen, hbytes, rfl, rfl⟩

/-! ## Kernel-execution helpers -/

private theorem args3_inj {b o i n b' o' i' n' : Nat}
    (h : ([Val.ptr b o, Val.int (i : Int), Val.int (n : Int)] : List Val) =
         [Val.ptr b' o', Val.int (i' : Int), Val.int (n' : Int)]) :
    b = b' ∧ o = o' ∧ i = i' ∧ n = n' := by
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨e1, e2, e3⟩ := h
  injection e1 with hb ho
  injection e2 with hi
  injection e3 with hn
  exact ⟨hb, ho, by exact_mod_cast hi, by exact_mod_cast hn⟩

private theorem scanPost_unique {bs : List UInt8} {args : List Val} {m : Mem}
    {v1 : Val} {m1 : Mem} {v2 : Val} {m2 : Mem}
    (h1 : scanPost bs args m v1 m1) (h2 : scanPost bs args m v2 m2) :
    v1 = v2 ∧ m1 = m2 := by
  obtain ⟨b1, o1, s1, n1, hargs1, hlen1, h1⟩ := h1
  obtain ⟨b2, o2, s2, n2, hargs2, hlen2, h2⟩ := h2
  rw [hargs1] at hargs2
  obtain ⟨hb, ho, hs, hn⟩ := args3_inj hargs2
  rw [← hs] at h2
  rcases h1 with ⟨k1, hk1, hv1, hm1⟩ | ⟨hn1, hv1, hm1⟩
  · rcases h2 with ⟨k2, hk2, hv2, hm2⟩ | ⟨hn2, hv2, hm2⟩
    · rw [hk1] at hk2
      injection hk2 with hk
      subst hk
      exact ⟨by rw [hv1, hv2], by rw [hm1, hm2]⟩
    · rw [hk1] at hn2
      cases hn2
  · rcases h2 with ⟨k2, hk2, hv2, hm2⟩ | ⟨hn2, hv2, hm2⟩
    · rw [hn1] at hk2
      cases hk2
    · exact ⟨by rw [hv1, hv2], by rw [hm1, hm2]⟩

private theorem literalPost_unique {args : List Val} {m : Mem}
    {v1 : Val} {m1 : Mem} {v2 : Val} {m2 : Mem}
    (h1 : literalPost args m v1 m1) (h2 : literalPost args m v2 m2) :
    v1 = v2 ∧ m1 = m2 := by
  obtain ⟨b1, o1, i1, n1, hargs1, _, _, hv1, hm1⟩ := h1
  obtain ⟨b2, o2, i2, n2, hargs2, _, _, hv2, hm2⟩ := h2
  rw [hargs1] at hargs2
  obtain ⟨hb, ho, hi, hn⟩ := args3_inj hargs2
  rw [← hb, ← ho, ← hi, ← hn] at hv2
  exact ⟨hv1.trans hv2.symm, hm1.trans hm2.symm⟩

/-! ## Kernel executions against the checked source bodies -/

theorem ofContract_exec_eq {f : Func} {c : Contract} (h : SatisfiesTotal f c)
    {args : List Val} {m : Mem} {v : Val} {m' : Mem}
    (hpre : c.pre args m)
    (huniq : ∀ v' m', c.post args m v' m' → v' = v ∧ m' = m)
    (hsource : HaltsTo (initState f args m) (.ret v m')) :
    (Kernel.ofContract f c h).kernel.exec args m = .ok v m' := by
  classical
  have hk : (Kernel.ofContract f c h).kernel.exec args m =
      (if hp : c.pre args m then
        .ok (Classical.choose (h args m hp))
            (Classical.choose (Classical.choose_spec (h args m hp)))
       else .fault .undefinedValue) := rfl
  rw [hk, dif_pos hpre]
  have hchosen := Classical.choose_spec (Classical.choose_spec (h args m hpre))
  obtain ⟨hv, _⟩ := huniq _ _ hchosen.2
  have hdet : (Outcome.ret (Classical.choose (h args m hpre))
      (Classical.choose (Classical.choose_spec (h args m hpre)))) =
      (Outcome.ret v m') := HaltsTo_deterministic hchosen.1 hsource
  injection hdet with _ hmem
  have hok : ∀ (a : Val) (b : Mem) (a' : Val) (b' : Mem), a = a' → b = b' →
      KernelOutcome.ok a b = KernelOutcome.ok a' b' := by
    intro a b a' b' ha hb
    rw [ha, hb]
  exact hok _ _ _ _ hv hmem

theorem stringKernel_exec_source {args : List Val} {m : Mem} {v : Val} {m' : Mem}
    (hexec : stringKernel.kernel.exec args m = .ok v m') :
    ∃ bs : List UInt8, scanPre bs args m ∧ scanPost bs args m v m' ∧
      HaltsTo (initState sourceScanString args m) (.ret v m') := by
  classical
  by_cases hp : scanGenericPre args m
  · have hpreT : stringKernel.kernel.pre args m = true := decide_eq_true hp
    obtain ⟨v0, m0, hexec0, hpost0⟩ := stringKernel.sound args m hpreT
    have hok : KernelOutcome.ok v0 m0 = KernelOutcome.ok v m' := by
      rw [← hexec0, hexec]
    injection hok with hv hm
    have hpost : scanGenericPost args m v m' := by
      simpa [stringKernel, Kernel.ofContract, scanGenericContract, hv, hm] using hpost0
    obtain ⟨bs0, hpre0⟩ := hp
    have hpre0keep := hpre0
    obtain ⟨b0, o0, s0, n0, hargs0, hlen0, _, _, _, _, hbytes0, _⟩ := hpre0
    obtain ⟨bsP, bP, oP, sP, nP, hargsP, hpostP, hbytesP⟩ := hpost
    have hpostPkeep := hpostP
    obtain ⟨bP', oP', sP', nP', hargsP', hlenP', _⟩ := hpostP
    rw [hargs0] at hargsP hargsP'
    obtain ⟨hb, ho, _, hn⟩ := args3_inj hargsP
    obtain ⟨_, _, _, hn'⟩ := args3_inj hargsP'
    rw [← hb, ← ho] at hbytesP
    have hlenP' : bsP.length = n0 := by rw [hlenP', ← hn']
    have hbs : bs0 = bsP := bytes_unique hlen0 hlenP' hbytes0 hbytesP
    have hpreP : scanPre bsP args m := by rw [← hbs]; exact hpre0keep
    obtain ⟨v', m'', hhalt, hpost'⟩ := sourceScanString_totalCorrect bsP args m hpreP
    obtain ⟨hv', hm'⟩ := scanPost_unique hpost' hpostPkeep
    refine ⟨bsP, hpreP, hpostPkeep, ?_⟩
    rw [hv', hm'] at hhalt
    exact hhalt
  · have hfault : stringKernel.kernel.exec args m = .fault .undefinedValue := by
      simp [stringKernel, Kernel.ofContract, scanGenericContract, hp]
    rw [hfault] at hexec
    cases hexec

theorem literalKernel_exec_source {args : List Val} {m : Mem} {v : Val} {m' : Mem}
    (hexec : literalKernel.kernel.exec args m = .ok v m') :
    literalPre args m ∧ literalPost args m v m' ∧
      HaltsTo (initState sourceLiteral args m) (.ret v m') := by
  classical
  by_cases hp : literalPre args m
  · have hpreT : literalKernel.kernel.pre args m = true := decide_eq_true hp
    obtain ⟨v0, m0, hexec0, hpost0⟩ := literalKernel.sound args m hpreT
    have hok : KernelOutcome.ok v0 m0 = KernelOutcome.ok v m' := by
      rw [← hexec0, hexec]
    injection hok with hv hm
    have hpost : literalPost args m v m' := by
      simpa [literalKernel, Kernel.ofContract, literalContract, hv, hm] using hpost0
    obtain ⟨v', m'', hhalt, hpost'⟩ := sourceLiteral_totalCorrect args m hp
    obtain ⟨hv', hm'⟩ := literalPost_unique hpost' hpost
    refine ⟨hp, hpost, ?_⟩
    rw [hv', hm'] at hhalt
    exact hhalt
  · have hfault : literalKernel.kernel.exec args m = .fault .undefinedValue := by
      simp [literalKernel, Kernel.ofContract, literalContract, hp]
    rw [hfault] at hexec
    cases hexec

theorem numberKernel_exec_source {b o n i : Nat} {m : Mem}
    (hin : i < n) (hn : n < 2 ^ 64)
    (hbuf : ∀ k, k < n → ∃ c : UInt8, m.cell? b (o + k) = some (.byte c))
    (hdig : isDigitNat (byteOf m b o i)) :
    numberKernel.kernel.exec [.ptr b o, .int (n : Int), .int (i : Int)] m =
        .ok (.int (scanStop (byteOf m b o) n i : Int)) m ∧
      HaltsTo (initState sourceScanNumber [.ptr b o, .int (n : Int), .int (i : Int)] m)
        (.ret (.int (scanStop (byteOf m b o) n i : Int)) m) := by
  exact Sealean.C.Digit.numberKernel_exec b o n i m hin hn hbuf hdig

theorem rfcNumberKernel_exec_source {bs : Json.Bytes} {b o i n : Nat} {m : Mem}
    (hlen : bs.length = n) (hi : i < n) (hn30 : n < 2 ^ 30)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hhead : bs.get? i = some 0x2D ∨
      ∃ d : UInt8, bs.get? i = some d ∧ 48 ≤ d.toNat ∧ d.toNat ≤ 57) :
    rfcNumberKernel.kernel.exec [.ptr b o, .int (i : Int), .int (n : Int)] m =
        .ok (.int (rfcEnd bs i : Int)) m ∧
      HaltsTo (initState sourceRfcNumber [.ptr b o, .int (i : Int), .int (n : Int)] m)
        (.ret (.int (rfcEnd bs i : Int)) m) := by
  classical
  have hp : rfcNumberGenericPre [.ptr b o, .int (i : Int), .int (n : Int)] m :=
    ⟨bs, b, o, i, n, rfl, hlen, hi, hn30, hbytes, hhead⟩
  have hpreT : rfcNumberKernel.kernel.pre
      [.ptr b o, .int (i : Int), .int (n : Int)] m = true := decide_eq_true hp
  obtain ⟨v0, m0, hexec0, hpost0⟩ :=
    rfcNumberKernel.sound [.ptr b o, .int (i : Int), .int (n : Int)] m hpreT
  have hpost : rfcNumberGenericPost [.ptr b o, .int (i : Int), .int (n : Int)] m v0 m0 := by
    simpa [rfcNumberKernel, Kernel.ofContract, rfcNumberGenericContract] using hpost0
  obtain ⟨bsP, bP, oP, iP, nP, hargsP, hpostP, hbytesP⟩ := hpost
  obtain ⟨bP', oP', iP', nP', hargsP', hlenP', hmp, hvP⟩ := hpostP
  obtain ⟨hb, ho, hii, hn⟩ := args3_inj hargsP
  obtain ⟨_, _, hii', hn'⟩ := args3_inj hargsP'
  rw [← hb, ← ho] at hbytesP
  have hlenP'' : bsP.length = n := by rw [hlenP', ← hn']
  have hbsP : bsP = bs := (bytes_unique hlen hlenP'' hbytes hbytesP).symm
  have hiP : iP' = i := hii'.symm
  rw [hbsP, hiP] at hvP
  rw [hmp, hvP] at hexec0
  exact ⟨hexec0, sourceRfcNumber_halts hlen hi hn30 hbytes hhead⟩

theorem scanTokenKernel_exec_source {bs : Json.Bytes} {b o i n : Nat} {m : Mem}
    (hi : i ≤ n) (hlen : n = bs.length) (h8 : n < 2 ^ 30)
    (hbytes : (Assertion.bytes b o bs).holds m) :
    scanTokenKernel.kernel.exec [.ptr b o, .int (i : Int), .int (n : Int)] m =
        .ok (.int (scanTokenWord bs i : Int)) m ∧
      HaltsTo (initState sourceScanToken [.ptr b o, .int (i : Int), .int (n : Int)] m)
        (.ret (.int (scanTokenWord bs i : Int)) m) := by
  classical
  have hp : scanTokenPre [.ptr b o, .int (i : Int), .int (n : Int)] m :=
    ⟨b, o, i, n, bs, rfl, hi, hlen, h8, hbytes⟩
  have hpreT : scanTokenKernel.kernel.pre
      [.ptr b o, .int (i : Int), .int (n : Int)] m = true := decide_eq_true hp
  obtain ⟨v0, m0, hexec0, hpost0⟩ :=
    scanTokenKernel.sound [.ptr b o, .int (i : Int), .int (n : Int)] m hpreT
  have hpost : scanTokenPost [.ptr b o, .int (i : Int), .int (n : Int)] m v0 m0 := by
    simpa [scanTokenKernel, Kernel.ofContract, scanTokenContract] using hpost0
  obtain ⟨bP, oP, iP, nP, bsP, hargsP, hlenP, hbytesP, hmp, hvP⟩ := hpost
  obtain ⟨hb, ho, hiP, hn⟩ := args3_inj hargsP
  rw [← hb, ← ho] at hbytesP
  have hlenP' : bsP.length = n := by rw [← hlenP, ← hn]
  have hbsPB : bsP = bs := (bytes_unique hlen.symm hlenP' hbytes hbytesP).symm
  have hiEq : iP = i := hiP.symm
  rw [hbsPB, hiEq] at hvP
  rw [hmp, hvP] at hexec0
  exact ⟨hexec0, sourceScanToken_halts hi hlen h8 hbytes⟩

theorem sourceJsonLex_scanToken_agree {db tb : Block} {do' to' : Offset}
    {i n cap k r : Nat} {m : Mem} {bs : Json.Bytes} {K : Cont}
    (hbytes : (Assertion.bytes db do' bs).holds m)
    (hi : i ≤ n) (hlen : n = bs.length) (h8 : n < 2 ^ 30) :
    Steps ⟨jsonLexAux_lexEnv db tb do' to' i n cap k r, m,
        jsonLexAux_scanCall, .seq jsonLexAux_afterScan K⟩
      ⟨jsonLexAux_lexEnv db tb do' to' i n cap k (scanTokenWord bs i), m,
        jsonLexAux_afterScan, K⟩ ∧
    jsonLexAux_scanCall =
      .extern scanTokenKernel [.var "data" (.ptr .u8), .var "i" .u64,
        .var "n" .u64] (some "r") ∧
    HaltsTo (initState sourceScanToken
      [.ptr db do', .int (i : Int), .int (n : Int)] m)
      (.ret (.int (scanTokenWord bs i : Int)) m) := by
  refine ⟨?_, ?_, ?_⟩
  · exact jsonLexAux_scanCall_steps K hbytes hi hlen h8
  · rfl
  · exact (scanTokenKernel_exec_source (b := db) (o := do') hi hlen h8 hbytes).2

/-! ## Concrete witnesses on the probe heap -/

private theorem numberTestMem_bytes (bytes : List UInt8) :
    (Assertion.bytes 1 0 bytes).holds (numberTestMem bytes) := by
  intro i hi
  simpa [Nat.zero_add] using numberTestMem_cell bytes hi

private theorem rfcRetZeroWitness (bytes : Json.Bytes) (n : Nat)
    (hlen : bytes.length = n) (hpos : 0 < n) (hn : n < 2 ^ 30)
    (hhead : bytes.get? 0 = some 0x2D ∨
      ∃ d : UInt8, bytes.get? 0 = some d ∧ 48 ≤ d.toNat ∧ d.toNat ≤ 57)
    (hzero : rfcEnd bytes 0 = 0) :
    HaltsTo (initState sourceRfcNumber [.ptr 1 0, .int 0, .int (n : Int)]
        (numberTestMem bytes))
      (.ret (.int 0) (numberTestMem bytes)) := by
  have h := sourceRfcNumber_halts (bs := bytes) (b := 1) (o := 0) (i := 0) (n := n)
    hlen hpos hn (numberTestMem_bytes bytes) hhead
  rwa [hzero] at h

private theorem tokWitness (bytes : Json.Bytes) (n i w : Nat)
    (hi : i ≤ n) (hlen : n = bytes.length) (h8 : n < 2 ^ 30)
    (hword : scanTokenWord bytes i = w) :
    HaltsTo (initState sourceScanToken [.ptr 1 0, .int (i : Int), .int (n : Int)]
        (numberTestMem bytes))
      (.ret (.int w) (numberTestMem bytes)) := by
  have h := sourceScanToken_halts (bs := bytes) (b := 1) (o := 0) (i := i) (n := n)
    hi hlen h8 (numberTestMem_bytes bytes)
  rwa [hword] at h

theorem rfcNumber_malformed_witness :
    HaltsTo (initState sourceRfcNumber [.ptr 1 0, .int 0, .int 1] (numberTestMem [45]))
      (.ret (.int 0) (numberTestMem [45])) ∧
    HaltsTo (initState sourceRfcNumber [.ptr 1 0, .int 0, .int 2] (numberTestMem [48, 49]))
      (.ret (.int 0) (numberTestMem [48, 49])) ∧
    HaltsTo (initState sourceRfcNumber [.ptr 1 0, .int 0, .int 2] (numberTestMem [49, 46]))
      (.ret (.int 0) (numberTestMem [49, 46])) ∧
    HaltsTo (initState sourceRfcNumber [.ptr 1 0, .int 0, .int 2] (numberTestMem [49, 101]))
      (.ret (.int 0) (numberTestMem [49, 101])) ∧
    HaltsTo (initState sourceRfcNumber [.ptr 1 0, .int 0, .int 3] (numberTestMem [49, 101, 43]))
      (.ret (.int 0) (numberTestMem [49, 101, 43])) ∧
    HaltsTo (initState sourceRfcNumber [.ptr 1 0, .int 0, .int 2] (numberTestMem [49, 120]))
      (.ret (.int 0) (numberTestMem [49, 120])) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfcRetZeroWitness [45] 1 (by decide) (by decide) (by decide)
      (Or.inl (by decide)) (by decide)
  · exact rfcRetZeroWitness [48, 49] 2 (by decide) (by decide) (by decide)
      (Or.inr ⟨48, by decide, by decide, by decide⟩) (by decide)
  · exact rfcRetZeroWitness [49, 46] 2 (by decide) (by decide) (by decide)
      (Or.inr ⟨49, by decide, by decide, by decide⟩) (by decide)
  · exact rfcRetZeroWitness [49, 101] 2 (by decide) (by decide) (by decide)
      (Or.inr ⟨49, by decide, by decide, by decide⟩) (by decide)
  · exact rfcRetZeroWitness [49, 101, 43] 3 (by decide) (by decide) (by decide)
      (Or.inr ⟨49, by decide, by decide, by decide⟩) (by decide)
  · exact rfcRetZeroWitness [49, 120] 2 (by decide) (by decide) (by decide)
      (Or.inr ⟨49, by decide, by decide, by decide⟩) (by decide)

theorem scanToken_invalid_string_witness :
    HaltsTo (initState sourceScanToken [.ptr 1 0, .int 0, .int 2] (numberTestMem [34, 97]))
      (.ret (.int 0) (numberTestMem [34, 97])) ∧
    HaltsTo (initState sourceScanToken [.ptr 1 0, .int 0, .int 3] (numberTestMem [34, 92, 113]))
      (.ret (.int 0) (numberTestMem [34, 92, 113])) := by
  exact ⟨tokWitness [34, 97] 2 0 0 (by decide) (by decide) (by decide) (by decide),
    tokWitness [34, 92, 113] 3 0 0 (by decide) (by decide) (by decide) (by decide)⟩

theorem scanToken_end_of_input_witness :
    HaltsTo (initState sourceScanToken [.ptr 1 0, .int 1, .int 1] (numberTestMem [49]))
      (.ret (.int 0) (numberTestMem [49])) ∧
    HaltsTo (initState sourceScanToken [.ptr 1 0, .int 0, .int 4]
        (numberTestMem [116, 114, 117, 101]))
      (.ret (.int 71) (numberTestMem [116, 114, 117, 101])) ∧
    HaltsTo (initState sourceScanToken [.ptr 1 0, .int 0, .int 1] (numberTestMem [49]))
      (.ret (.int 25) (numberTestMem [49])) := by
  exact ⟨tokWitness [49] 1 1 0 (by decide) (by decide) (by decide) (by decide),
    tokWitness [116, 114, 117, 101] 4 0 71 (by decide) (by decide) (by decide) (by decide),
    tokWitness [49] 1 0 25 (by decide) (by decide) (by decide) (by decide)⟩

theorem scanToken_tag_witness :
    HaltsTo (initState sourceScanToken [.ptr 1 0, .int 0, .int 1] (numberTestMem [91]))
      (.ret (.int 16) (numberTestMem [91])) ∧
    scanTokenWord [91] 0 = 16 ∧
    HaltsTo (initState sourceScanToken [.ptr 1 0, .int 0, .int 1] (numberTestMem [93]))
      (.ret (.int 17) (numberTestMem [93])) ∧
    scanTokenWord [93] 0 = 17 ∧
    HaltsTo (initState sourceScanToken [.ptr 1 0, .int 0, .int 1] (numberTestMem [123]))
      (.ret (.int 18) (numberTestMem [123])) ∧
    scanTokenWord [123] 0 = 18 ∧
    HaltsTo (initState sourceScanToken [.ptr 1 0, .int 0, .int 1] (numberTestMem [125]))
      (.ret (.int 19) (numberTestMem [125])) ∧
    scanTokenWord [125] 0 = 19 ∧
    HaltsTo (initState sourceScanToken [.ptr 1 0, .int 0, .int 1] (numberTestMem [44]))
      (.ret (.int 20) (numberTestMem [44])) ∧
    scanTokenWord [44] 0 = 20 ∧
    HaltsTo (initState sourceScanToken [.ptr 1 0, .int 0, .int 1] (numberTestMem [58]))
      (.ret (.int 21) (numberTestMem [58])) ∧
    scanTokenWord [58] 0 = 21 ∧
    HaltsTo (initState sourceScanToken [.ptr 1 0, .int 0, .int 4]
        (numberTestMem [110, 117, 108, 108]))
      (.ret (.int 70) (numberTestMem [110, 117, 108, 108])) ∧
    scanTokenWord [110, 117, 108, 108] 0 = 70 ∧
    HaltsTo (initState sourceScanToken [.ptr 1 0, .int 0, .int 4]
        (numberTestMem [116, 114, 117, 101]))
      (.ret (.int 71) (numberTestMem [116, 114, 117, 101])) ∧
    scanTokenWord [116, 114, 117, 101] 0 = 71 ∧
    HaltsTo (initState sourceScanToken [.ptr 1 0, .int 0, .int 5]
        (numberTestMem [102, 97, 108, 115, 101]))
      (.ret (.int 88) (numberTestMem [102, 97, 108, 115, 101])) ∧
    scanTokenWord [102, 97, 108, 115, 101] 0 = 88 ∧
    HaltsTo (initState sourceScanToken [.ptr 1 0, .int 0, .int 1] (numberTestMem [49]))
      (.ret (.int 25) (numberTestMem [49])) ∧
    scanTokenWord [49] 0 = 25 ∧
    HaltsTo (initState sourceScanToken [.ptr 1 0, .int 0, .int 3]
        (numberTestMem [34, 97, 34]))
      (.ret (.int 58) (numberTestMem [34, 97, 34])) ∧
    scanTokenWord [34, 97, 34] 0 = 58 := by
  exact ⟨tokWitness [91] 1 0 16 (by decide) (by decide) (by decide) (by decide),
    by decide,
    tokWitness [93] 1 0 17 (by decide) (by decide) (by decide) (by decide),
    by decide,
    tokWitness [123] 1 0 18 (by decide) (by decide) (by decide) (by decide),
    by decide,
    tokWitness [125] 1 0 19 (by decide) (by decide) (by decide) (by decide),
    by decide,
    tokWitness [44] 1 0 20 (by decide) (by decide) (by decide) (by decide),
    by decide,
    tokWitness [58] 1 0 21 (by decide) (by decide) (by decide) (by decide),
    by decide,
    tokWitness [110, 117, 108, 108] 4 0 70 (by decide) (by decide) (by decide) (by decide),
    by decide,
    tokWitness [116, 114, 117, 101] 4 0 71 (by decide) (by decide) (by decide) (by decide),
    by decide,
    tokWitness [102, 97, 108, 115, 101] 5 0 88 (by decide) (by decide) (by decide) (by decide),
    by decide,
    tokWitness [49] 1 0 25 (by decide) (by decide) (by decide) (by decide),
    by decide,
    tokWitness [34, 97, 34] 3 0 58 (by decide) (by decide) (by decide) (by decide),
    by decide⟩

/-! ## Census witnesses for the reified spines -/

mutual
private def exprNotCount : Expr → Nat
  | .const _ _ => 0
  | .var _ _ => 0
  | .deref p _ => exprNotCount p
  | .addrOf lv => lvalNotCount lv
  | .unop op e _ => (if op = .logicalNot then 1 else 0) + exprNotCount e
  | .arith _ a b _ => exprNotCount a + exprNotCount b
  | .cmp _ a b => exprNotCount a + exprNotCount b
  | .andThen a b => exprNotCount a + exprNotCount b
  | .orElse a b => exprNotCount a + exprNotCount b
  | .cast e _ => exprNotCount e
  | .sizeof _ => 0
  | .alignof _ => 0
private def lvalNotCount : LValue → Nat
  | .local _ => 0
  | .deref p _ => exprNotCount p
  | .index a i _ => exprNotCount a + exprNotCount i
  | .field b _ _ => lvalNotCount b
end

private def stmtNotCount : Stmt → Nat
  | .skip => 0
  | .seq a b => stmtNotCount a + stmtNotCount b
  | .assign lv e => lvalNotCount lv + exprNotCount e
  | .ite c t e => exprNotCount c + stmtNotCount t + stmtNotCount e
  | .while c b => exprNotCount c + stmtNotCount b
  | .block s => stmtNotCount s
  | .ret e => (match e with | some x => exprNotCount x | none => 0)
  | .break => 0
  | .continue => 0
  | .call _ args _ => (args.map exprNotCount).sum
  | .extern _ args _ => (args.map exprNotCount).sum

private def trailingSkipCount : Stmt → Nat
  | .seq a .skip => 1 + trailingSkipCount a
  | .seq a b => trailingSkipCount a + trailingSkipCount b
  | .ite _ t e => trailingSkipCount t + trailingSkipCount e
  | .while _ b => trailingSkipCount b
  | .block s => trailingSkipCount s
  | _ => 0

mutual
private def exprOrCount : Expr → Nat
  | .const _ _ => 0
  | .var _ _ => 0
  | .deref p _ => exprOrCount p
  | .addrOf lv => lvalOrCount lv
  | .unop _ e _ => exprOrCount e
  | .arith _ a b _ => exprOrCount a + exprOrCount b
  | .cmp _ a b => exprOrCount a + exprOrCount b
  | .andThen a b => exprOrCount a + exprOrCount b
  | .orElse a b => 1 + exprOrCount a + exprOrCount b
  | .cast e _ => exprOrCount e
  | .sizeof _ => 0
  | .alignof _ => 0
private def lvalOrCount : LValue → Nat
  | .local _ => 0
  | .deref p _ => exprOrCount p
  | .index a i _ => exprOrCount a + exprOrCount i
  | .field b _ _ => lvalOrCount b
end

/-- The reified `rfc_number` body has exactly the three negated guards (the
digit tests) and the two nested-block trailing `.skip` statements. -/
theorem sourceRfcNumber_body_census :
    stmtNotCount srcRfcBody = 3 ∧ trailingSkipCount srcRfcBody = 2 := by
  decide

/-- The reified `scan_token` boundary is the eleven-comparison `||` chain
without the model's twelfth `.orElse` ending `false`; the eleven tags are the
tag space covered by `scanToken_tag_witness`. -/
theorem sourceScanToken_boundary_census :
    exprOrCount tokBoundaryLeft = 11 ∧ exprOrCount tokBoundaryRight = 12 ∧
      List.length tokArmsLeft = 9 := by
  decide

/-! ## Axiom reports -/

#print axioms sourceRfcNumber_params
#print axioms sourceRfcNumber_body_shape
#print axioms sourceRfcNumber_body_eq
#print axioms sourceRfcNumber_halts
#print axioms sourceRfcNumber_totalCorrect
#print axioms sourceScanToken_params
#print axioms sourceScanToken_body_shape
#print axioms sourceScanToken_body_eq
#print axioms sourceScanToken_halts
#print axioms sourceScanToken_totalCorrect
#print axioms evalCond_logicalNot_eq
#print axioms haltsTo_ite_logicalNot_swap
#print axioms haltsTo_ite_congr_stmt
#print axioms haltsTo_seq_skip
#print axioms resume_finish
#print axioms EvalEq_andThen_true_cmp
#print axioms EvalEq_orElse_false_cmp
#print axioms EvalEq_andRightChain_true_cmp
#print axioms EvalEq_orRightChain_false_cmp
#print axioms ofContract_exec_eq
#print axioms stringKernel_exec_source
#print axioms literalKernel_exec_source
#print axioms numberKernel_exec_source
#print axioms rfcNumberKernel_exec_source
#print axioms scanTokenKernel_exec_source
#print axioms sourceJsonLex_scanToken_agree
#print axioms rfcNumber_malformed_witness
#print axioms scanToken_invalid_string_witness
#print axioms scanToken_end_of_input_witness
#print axioms scanToken_tag_witness
#print axioms sourceRfcNumber_body_census
#print axioms sourceScanToken_boundary_census

end Sealean.C.Lex
