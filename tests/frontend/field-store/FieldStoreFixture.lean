/-
The concrete `sync_sem_t` definitions, pinned typed programs and fixture
theorem statements for the field-store and field-address checks.
-/
import Sealean.C.Source.Typing

open Sealean.C.Source

/-- The accessed fields of the supplied `sync_sem_t` layout: `limbs` is a
`u64[4]` at offset 0 and `len` is a `u32` at offset 32. -/
def syncSemFields : List Field :=
  [("limbs", 0, .array .u64 4), ("len", 32, .u32)]

/-- The supplied registry containing only `sync_sem_t`. -/
def onlySyncSem : LayoutRegistry :=
  fun s => if s = "sync_sem_t" then some (40, 8, syncSemFields) else none

/-- The supplied registry layered over the shipped `structInfo` table. -/
def syncSemRegistry : LayoutRegistry :=
  LayoutRegistry.extend structInfo onlySyncSem

/-- The pointer type of a `struct sync_sem_t` object. -/
def semTy : STy := .ptr (.struct "sync_sem_t" 40 8)

/-- The environment binding the `sem` parameter at `semTy`. -/
def semEnv : EnvT := [("sem", semTy)]

/-- The typed field address `&sem->len`, at offset 32 with pointer-to-`u32`
type. -/
def lenAddr : SExpr := .addrOfField (.var "sem" semTy) "len" 32 (.ptr .u32)

/-- The typed field lvalue `sem->len`, the index-0 load over `lenAddr`. -/
def lenLValue : SLValue := .index lenAddr (.num 0 .int) .u32

/-- The typed program of `slice.c.i`: `syncSet` stores through `sem->len`
(plain, `+=`, and `++`) and `syncAddr` returns `&sem->len`. -/
def fieldStoreProg : Program where
  funcs :=
    [ { name := "syncSet", ret := .void,
        params := [("sem", semTy), ("n", .u32)],
        body := .seq
          (.seq
            (.assign lenLValue (.var "n" .u32))
            (.seq
              (.assign lenLValue
                (.arith .add lenLValue.toExpr (.var "n" .u32) .u32))
              (.assign lenLValue
                (.arith .add lenLValue.toExpr (.num 1 .int) .u32))))
          (.ret none) },
      { name := "syncAddr", ret := .ptr .u32,
        params := [("sem", semTy)],
        body := .ret (some lenAddr) } ]

/-- The mutation control of `slice.c.i`: the first `sem->len = n;` becomes
`sem->len = 0;`. -/
def mutatedFieldStoreProg : Program where
  funcs :=
    [ { name := "syncSet", ret := .void,
        params := [("sem", semTy), ("n", .u32)],
        body := .seq
          (.seq
            (.assign lenLValue (.num 0 .int))
            (.seq
              (.assign lenLValue
                (.arith .add lenLValue.toExpr (.var "n" .u32) .u32))
              (.assign lenLValue
                (.arith .add lenLValue.toExpr (.num 1 .int) .u32))))
          (.ret none) },
      { name := "syncAddr", ret := .ptr .u32,
        params := [("sem", semTy)],
        body := .ret (some lenAddr) } ]

/-- The typed program of `field-store.c.i`: `setUid` stores `v` into
`pw->pw_uid` under the shipped `passwd` layout. -/
def shippedFieldStoreProg : Program :=
  let pwTy : STy := .ptr (.struct "passwd" 48 8)
  { funcs :=
    [ { name := "setUid", ret := .void,
        params := [("pw", pwTy), ("v", .u32)],
        body := .seq
          (.assign
            (.index (.addrOfField (.var "pw" pwTy) "pw_uid" 16 (.ptr .u32))
              (.num 0 .int) .u32)
            (.var "v" .u32))
          (.ret none) } ] }

/-- The typed program of `field-address.c.i`: `uidAddr` returns
`&pw->pw_uid` under the shipped `passwd` layout. -/
def shippedFieldAddrProg : Program :=
  let pwTy : STy := .ptr (.struct "passwd" 48 8)
  { funcs :=
    [ { name := "uidAddr", ret := .ptr .u32,
        params := [("pw", pwTy)],
        body := .ret (some
          (.addrOfField (.var "pw" pwTy) "pw_uid" 16 (.ptr .u32))) } ] }

theorem fieldStore_inferLValue :
    inferLValueWith syncSemRegistry semEnv (.field (.var "sem") "len") = .ok lenLValue := by
  rfl

theorem fieldAddr_inferExpr :
    inferExprWith syncSemRegistry semEnv (.addrOfField (.var "sem") "len") = .ok lenAddr := by
  rfl

theorem unknownField_refusal_named :
    inferLValueWith syncSemRegistry semEnv (.field (.var "sem") "missing") =
        .error "field missing is outside the layout registry for struct sync_sem_t" ∧
      inferExprWith syncSemRegistry semEnv (.addrOfField (.var "sem") "missing") =
        .error "field missing is outside the layout registry for struct sync_sem_t" := by
  exact ⟨rfl, rfl⟩

theorem syncSlice_prog_checks :
    checkProgramWith syncSemRegistry fieldStoreProg = true := by
  decide

theorem syncSlice_prog_typed :
    ProgramTypingWith syncSemRegistry fieldStoreProg :=
  checkProgramWith_sound syncSemRegistry fieldStoreProg syncSlice_prog_checks

theorem shipped_progs_check :
    checkProgram shippedFieldStoreProg = true ∧ checkProgram shippedFieldAddrProg = true := by
  decide

theorem shipped_progs_typed :
    ProgramTyping shippedFieldStoreProg ∧ ProgramTyping shippedFieldAddrProg :=
  ⟨checkProgram_sound shippedFieldStoreProg shipped_progs_check.1,
    checkProgram_sound shippedFieldAddrProg shipped_progs_check.2⟩

theorem mutation_changes_term :
    checkProgramWith syncSemRegistry mutatedFieldStoreProg = true ∧
      mutatedFieldStoreProg ≠ fieldStoreProg := by
  decide

/-- The field-address inference law on the pinned `sync_sem_t` instance. -/
example : inferExprWith syncSemRegistry semEnv (.addrOfField (.var "sem") "len") = .ok lenAddr :=
  inferExprWith_addrOfField_lowers (L := syncSemRegistry) (Γ := semEnv)
    (base := .var "sem") (fname := "len") (base' := .var "sem" semTy)
    (sname := "sync_sem_t") (size := 40) (align := 8) (off := 32)
    (fields := syncSemFields) (ft := .u32)
    rfl rfl (by decide) (by decide) (by decide)

/-- The field-lvalue inference law on the pinned `sync_sem_t` instance. -/
example : inferLValueWith syncSemRegistry semEnv (.field (.var "sem") "len") = .ok lenLValue :=
  inferLValueWith_field_lowers (L := syncSemRegistry) (Γ := semEnv)
    (base := .var "sem") (fname := "len") (base' := .var "sem" semTy)
    (sname := "sync_sem_t") (size := 40) (align := 8) (off := 32)
    (fields := syncSemFields) (ft := .u32)
    rfl rfl (by decide) (by decide) (by decide)

/-- The pinned field address passes the expression checker, directly and
through the expression inference law. -/
example : checkExprWith syncSemRegistry semEnv lenAddr = true := by
  decide

example : checkExprWith syncSemRegistry semEnv lenAddr = true :=
  inferExprWith_checks syncSemRegistry semEnv (.addrOfField (.var "sem") "len") lenAddr rfl

/-- The pinned field lvalue passes the lvalue checker, directly and through the
lvalue inference law. -/
example : checkLValueWith syncSemRegistry semEnv lenLValue = true := by
  decide

example : checkLValueWith syncSemRegistry semEnv lenLValue = true :=
  inferLValueWith_checks syncSemRegistry semEnv (.field (.var "sem") "len") lenLValue rfl

/-- The pinned field address is typed by inference and independently by the
expression checker. -/
example : ExprTypingWith syncSemRegistry semEnv lenAddr lenAddr.ty :=
  inferExprWith_sound syncSemRegistry semEnv (.addrOfField (.var "sem") "len") lenAddr rfl

example : ExprTypingWith syncSemRegistry semEnv lenAddr lenAddr.ty :=
  checkExprWith_sound syncSemRegistry semEnv lenAddr (by decide)

/-- The pinned field lvalue is typed by inference and independently by the
lvalue checker. -/
example : LValueTypingWith syncSemRegistry semEnv lenLValue lenLValue.ty :=
  inferLValueWith_sound syncSemRegistry semEnv (.field (.var "sem") "len") lenLValue rfl

example : LValueTypingWith syncSemRegistry semEnv lenLValue lenLValue.ty :=
  checkLValueWith_sound syncSemRegistry semEnv lenLValue (by decide)
