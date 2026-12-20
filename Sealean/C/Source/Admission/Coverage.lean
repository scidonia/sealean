/-
The coverage ladder over the construct kinds the admitted link closure uses.

One row per distinct `kind` of `c/newuidmap/admission/constructs.tsv`, in the
table's kind order. `units` and `occurrences` are the sums of that table's
`units` and `count` columns over the kind's rows; the gate re-derives them from
the committed table rather than trusting this module.

`executor` names the `TExpr`/`TStmt`/unit constructors the admission checker
emits for the kind and `source` the `SExpr`/`SStmt`/type constructors that
encode it, or the empty list when the layer has no node for it. Each row's
`reason` names the file and line where the kind is resolved, dropped or refused;
`closes` names the item that closes a `residual` row and is `-` elsewhere.

The well-formedness facts below are kernel checks over this data: the ladder
covers every kind exactly once, no executable row is left without an executor or
a reason, and no residual is left unowned.
-/
import Sealean.C.Source.Admission.IR

namespace Sealean.C.Source.Admission

/-- What an executor rule and a source rule the construct has, and how it is
dispositioned. Strings are the constructor spellings; the gate checks the
committed rendering against the table, and the per-constructor typed
cross-check is a recorded residual (the gate's ladder-sums check reads the
C-level census). -/
inductive CoverageDisposition where
  | executed | witnessed | frontendGap | offProfile | residual
  deriving DecidableEq, Repr, BEq

structure LadderRow where
  kind : String
  units : Nat
  occurrences : Nat
  executor : List String
  source : List String
  disposition : CoverageDisposition
  reason : String
  closes : String
  deriving Repr, BEq

/-- The committed ladder over the construct kinds the closure uses. -/
def ladder : List LadderRow :=
  [ { kind := "atomic-expr", units := 1, occurrences := 1
      executor := ["call"], source := []
      disposition := .residual
      reason := "SExpr has no atomic node (Syntax.lean:276-343); nss_init's __atomic_test_and_set reaches the executor as the shim call (lib/nss.c:61)"
      closes := "extern-contract item; nss atomic shim" },
    { kind := "attribute", units := 102, occurrences := 181
      executor := [], source := []
      disposition := .executed
      reason := "ClangImport drops every *Attr child (ClangImport.lean:1522-1525); Translate refuses non-empty Attrs (Translate.lean:507); no runtime form"
      closes := "-" },
    { kind := "bitfield", units := 6, occurrences := 6
      executor := ["member", "memberPtr"], source := []
      disposition := .frontendGap
      reason := "TExpr.member/memberPtr carry bitOffset/bitWidth (IR.lean:75-81); SExpr.fieldLoad has no bitfield geometry (Syntax.lean:303)"
      closes := "-" },
    { kind := "break", units := 18, occurrences := 18
      executor := ["break"], source := []
      disposition := .frontendGap
      reason := "SStmt has no break (Syntax.lean:396-416); Translate refuses CabsSbreak (Translate.lean:1464)"
      closes := "-" },
    { kind := "compound-assign", units := 5, occurrences := 5
      executor := ["assign"], source := ["assign", "arith"]
      disposition := .executed
      reason := "SStmt.assign over SExpr.arith is the source form (Syntax.lean:285,409; SLValue.toExpr :378); TExpr.assign keeps the compound TAssignOp (IR.lean:100)"
      closes := "-" },
    { kind := "compound-literal", units := 43, occurrences := 51
      executor := ["compound"], source := []
      disposition := .frontendGap
      reason := "SExpr has no compound literal (Syntax.lean:276-343); Translate refuses CabsEcompound (Translate.lean:951)"
      closes := "-" },
    { kind := "continue", units := 18, occurrences := 18
      executor := ["continue"], source := []
      disposition := .frontendGap
      reason := "SStmt has no continue (Syntax.lean:396-416); Translate refuses CabsScontinue (Translate.lean:1464)"
      closes := "-" },
    { kind := "cstyle-cast", units := 14, occurrences := 613
      executor := ["cast"], source := ["cast"]
      disposition := .executed
      reason := "CabsEcast lowers to SExpr.cast (Translate.lean:858; Syntax.lean:296); the checker types TExpr.cast (IR.lean:92)"
      closes := "-" },
    { kind := "enum", units := 24, occurrences := 24
      executor := [], source := []
      disposition := .frontendGap
      reason := "STy has no enum type (Syntax.lean:73-85); Translate refuses TSpec_enum (Translate.lean:391); the typed unit records TEnum (IR.lean:174)"
      closes := "-" },
    { kind := "enum-constant", units := 72, occurrences := 72
      executor := ["ident"], source := []
      disposition := .frontendGap
      reason := "Translate refuses TSpec_enum (Translate.lean:391); no source enum-constant node (Syntax.lean:276-343); TExpr.ident with IdentKind.enumConst (IR.lean:63)"
      closes := "-" },
    { kind := "function-pointer", units := 160, occurrences := 160
      executor := ["ident", "call"], source := []
      disposition := .frontendGap
      reason := "SExpr has no function-pointer value and a call names a callee (Syntax.lean:276-343,413); TExpr.ident/call (IR.lean:63,71)"
      closes := "-" },
    { kind := "generic-selection", units := 28, occurrences := 47
      executor := ["generic"], source := []
      disposition := .frontendGap
      reason := "Translate refuses CabsEgeneric (Translate.lean:951); TExpr.generic keeps the selected arm (IR.lean:69)"
      closes := "-" },
    { kind := "goto", units := 41, occurrences := 41
      executor := ["goto"], source := []
      disposition := .frontendGap
      reason := "SStmt has no goto (Syntax.lean:396-416); Translate refuses CabsSgoto (Translate.lean:1464)"
      closes := "-" },
    { kind := "implicit-cast", units := 129, occurrences := 5697
      executor := ["cast"], source := ["cast"]
      disposition := .executed
      reason := "ClangImport drops ImplicitCastExpr (ClangImport.lean:79,1788); the checker records the conversion as TExpr.cast (IR.lean:92)"
      closes := "-" },
    { kind := "init-list", units := 10, occurrences := 152
      executor := ["TInit.list"], source := ["declArray"]
      disposition := .executed
      reason := "a braced initializer is SStmt.declArray's entry list (Syntax.lean:405; translateStringArg :691); TInit.list (IR.lean:129-131)"
      closes := "-" },
    { kind := "inline-def", units := 220, occurrences := 220
      executor := ["TFunc"], source := ["SFunc"]
      disposition := .executed
      reason := "an inline definition is SFunc (Syntax.lean:498); the executor's TFunc carries the body (IR.lean:136)"
      closes := "-" },
    { kind := "label", units := 19, occurrences := 19
      executor := ["label"], source := []
      disposition := .frontendGap
      reason := "SStmt has no label (Syntax.lean:396-416); Translate refuses CabsSlabel (Translate.lean:1464)"
      closes := "-" },
    { kind := "member-arrow", units := 62, occurrences := 436
      executor := ["memberPtr"], source := ["fieldLoad", "addrOfField", "decay"]
      disposition := .executed
      reason := "CabsEmemberofptr lowers to SExpr.fieldLoad (Translate.lean:907; Syntax.lean:303); &base->f and array decay are addrOfField/decay (:307,:311); TExpr.memberPtr (IR.lean:78)"
      closes := "-" },
    { kind := "member-dot", units := 11, occurrences := 35
      executor := ["member"], source := ["fieldLoad"]
      disposition := .frontendGap
      reason := "general member access is outside the source subset (Syntax.lean:42-48); SExpr.fieldLoad is the pointer form only (Translate.lean:907); TExpr.member (IR.lean:75)"
      closes := "-" },
    { kind := "restrict", units := 296, occurrences := 296
      executor := [], source := []
      disposition := .executed
      reason := "Q_restrict is a type qualifier (ClangImport.lean:590) dropped at type names (Translate.lean:407,700); no IR node carries it"
      closes := "-" },
    { kind := "static-assert", units := 1, occurrences := 1
      executor := [], source := []
      disposition := .executed
      reason := "a static assertion is decided at translation time and emits no statement (Syntax.lean:37-38); checkStaticAssert (Translate.lean:1131-1148)"
      closes := "-" },
    { kind := "stmt-expr", units := 55, occurrences := 59
      executor := ["stmtExpr"], source := []
      disposition := .frontendGap
      reason := "Translate refuses CabsEgcc_statement (Translate.lean:951); TExpr.stmtExpr keeps body and value (IR.lean:105)"
      closes := "-" },
    { kind := "string-literal", units := 69, occurrences := 280
      executor := ["strLit"], source := ["declArray"]
      disposition := .executed
      reason := "SExpr has no string node (Syntax.lean:276-343); a call argument string is hoisted to a declArray (Translate.lean:691-698,984-992); TExpr.strLit (IR.lean:67)"
      closes := "-" },
    { kind := "struct-def", units := 87, occurrences := 87
      executor := ["TRecord"], source := ["struct"]
      disposition := .frontendGap
      reason := "STy.struct records size and alignment (Syntax.lean:84); Translate admits a bare struct tag only (Translate.lean:376-391); TRecord (IR.lean:166)"
      closes := "-" },
    { kind := "switch", units := 4, occurrences := 4
      executor := ["switch", "case", "default"], source := []
      disposition := .frontendGap
      reason := "SStmt has no switch (Syntax.lean:396-416); Translate refuses CabsSswitch (Translate.lean:1464); TStmt.switch/case/default (IR.lean:115,120-121)"
      closes := "-" },
    { kind := "typeof-decl", units := 25, occurrences := 25
      executor := [], source := []
      disposition := .executed
      reason := "the checker resolves typeof to its operand's CTy (Check.lean:1362-1379) and the declaration keeps that type; no IR node names typeof"
      closes := "-" },
    { kind := "varargs-fn", units := 69, occurrences := 69
      executor := ["TFunc", "call"], source := ["externCall"]
      disposition := .frontendGap
      reason := "Translate refuses a variadic function (Translate.lean:574); SStmt.externCall fixes arity from libSig (Syntax.lean:415); TFunc.variadic and TExpr.call (IR.lean:140,71)"
      closes := "-" } ]

/-- The 27 construct kinds of the admission census (`ladder_length` is over
this list, so a miscount fails the kernel check, not the review). -/
def constructKinds : List String :=
  ["atomic-expr", "attribute", "bitfield", "break", "compound-assign",
   "compound-literal", "continue", "cstyle-cast", "enum", "enum-constant",
   "function-pointer", "generic-selection", "goto", "implicit-cast",
   "init-list", "inline-def", "label", "member-arrow", "member-dot",
   "restrict", "static-assert", "stmt-expr", "string-literal", "struct-def",
   "switch", "typeof-decl", "varargs-fn"]

theorem ladder_length : ladder.length = constructKinds.length := by decide

theorem ladder_nodup : (ladder.map (·.kind)).Nodup := by decide

theorem ladder_covers : ∀ k ∈ constructKinds, k ∈ ladder.map (·.kind) := by decide

theorem ladder_no_orphan : ∀ r ∈ ladder, r.kind ∈ constructKinds := by decide

set_option maxRecDepth 10000 in
theorem ladder_reasoned :
    ladder.all (fun r =>
      (!r.executor.isEmpty || !r.reason.isEmpty) &&
      (match r.disposition with
       | .executed | .witnessed => true
       | _ => !r.reason.isEmpty)) = true := by decide

theorem ladder_no_unowned_residual :
    ladder.all (fun r => r.disposition ≠ .residual || r.closes ≠ "-") = true := by decide

end Sealean.C.Source.Admission

#print axioms Sealean.C.Source.Admission.ladder_length
#print axioms Sealean.C.Source.Admission.ladder_nodup
#print axioms Sealean.C.Source.Admission.ladder_covers
#print axioms Sealean.C.Source.Admission.ladder_no_orphan
#print axioms Sealean.C.Source.Admission.ladder_reasoned
#print axioms Sealean.C.Source.Admission.ladder_no_unowned_residual
