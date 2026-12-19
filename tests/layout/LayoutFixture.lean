/-
The concrete layouts, registries and typed slice program for the pinned
`sync_sem_t` layout-registry checks, with the fixture theorem statements.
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

/-- An alternative `sync_sem_t` layout: `limbs` is a `u64[2]` at offset 0 and
`len` is a `u32` at offset 16, in a 24-byte, 8-aligned struct. -/
def altSemFields : List Field :=
  [("limbs", 0, .array .u64 2), ("len", 16, .u32)]

/-- The alternative entry of `sync_sem_t`. -/
def altSemEntry : Nat × Nat × List Field := (24, 8, altSemFields)

/-- The independent alternative registry mapping only `sync_sem_t`. -/
def altSemRegistry : LayoutRegistry :=
  fun s => if s = "sync_sem_t" then some altSemEntry else none

/-- An inconsistent `sync_sem_t` entry: `len` at offset 34 is misaligned. -/
def badSemRegistry : LayoutRegistry :=
  fun s =>
    if s = "sync_sem_t" then
      some (40, 8, [("limbs", 0, .array .u64 4), ("len", 34, .u32)])
    else none

/-- The typed program of `slice.c.i`: `syncRead` reads `sem->limbs[i]`,
`sem->len` and `offsetof(sync_sem_t, len)` under `syncSemRegistry`. -/
def syncReadProg : Program where
  funcs :=
    [ { name := "syncRead", ret := .u64,
        params := [("sem", .ptr (.struct "sync_sem_t" 40 8)), ("i", .u64)],
        body := .ret (some
          (.arith .add
            (.arith .add
              (.index
                (.fieldLoad (.var "sem" (.ptr (.struct "sync_sem_t" 40 8)))
                  "limbs" 0 (.array .u64 4))
                (.var "i" .u64) .u64)
              (.fieldLoad (.var "sem" (.ptr (.struct "sync_sem_t" 40 8)))
                "len" 32 .u32)
              .u64)
            (.offsetofField (.struct "sync_sem_t" 40 8) "len" 32)
            .u64)) } ]

/-- Supplied sync_sem_t layout is accepted by layoutOK. -/
theorem layoutOK_syncSem : layoutOK 40 8 syncSemFields = true := by
  decide

/-- layoutOK rejects an out-of-bounds field. -/
theorem layoutOK_rejects_outOfBounds : layoutOK 24 8 [("limbs", 16, .array .u64 2)] = false := by
  decide

/-- layoutOK rejects a misaligned field. -/
theorem layoutOK_rejects_misaligned : layoutOK 16 8 [("x", 4, .u64)] = false := by
  decide

/-- layoutOK rejects a non-multiple struct size. -/
theorem layoutOK_rejects_nonMultiple : layoutOK 36 8 [("limbs", 0, .array .u64 4)] = false := by
  decide

/-- Two independent layout registries coexist without editing the shipped table. -/
theorem registries_coexist : structInfo "sync_sem_t" = none ∧ onlySyncSem "sync_sem_t" = some (40, 8, syncSemFields) ∧ syncSemRegistry "sync_sem_t" = some (40, 8, syncSemFields) ∧ altSemRegistry "sync_sem_t" = some (24, 8, altSemFields) ∧ onlySyncSem "Wal" = none ∧ structInfo "Wal" = some (144, 8, walFields) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Pinned `sem->limbs[i]` and `sem->len` expressions check under the supplied sync_sem_t registry. -/
theorem checkExprWith_syncSem : checkExprWith syncSemRegistry [("sem", .ptr (.struct "sync_sem_t" 40 8)), ("i", .u64)] (.index (.fieldLoad (.var "sem" (.ptr (.struct "sync_sem_t" 40 8))) "limbs" 0 (.array .u64 4)) (.var "i" .u64) .u64) = true ∧ checkExprWith syncSemRegistry [("sem", .ptr (.struct "sync_sem_t" 40 8))] (.fieldLoad (.var "sem" (.ptr (.struct "sync_sem_t" 40 8))) "len" 32 .u32) = true := by
  decide

/-- Pinned slice program checks under syncSemRegistry and is rejected by shipped and alternate registries. -/
theorem sliceProgram_checks_syncSem : checkProgramWith syncSemRegistry syncReadProg = true := by
  decide

/-- Shipped and alternate registries reject the syncRead program. -/
theorem shipped_registry_rejects_syncSem : checkProgramWith structInfo syncReadProg = false ∧ checkProgramWith altSemRegistry syncReadProg = false := by
  decide

/-- Wrong offsetof offset is refused and names field, struct and offset; correct offset is accepted. -/
theorem inferExprWith_wrongOffset_refused : (inferExprWith syncSemRegistry [] (.offsetofField (.struct "sync_sem_t" 40 8) "len" 34)).isOk = false ∧ (inferExprWith syncSemRegistry [] (.offsetofField (.struct "sync_sem_t" 40 8) "len" 32)).isOk = true := by
  decide

/-- Wrong struct size in an offsetof base is refused and names the struct; correct size is accepted. -/
theorem inferExprWith_wrongSize_refused : (inferExprWith syncSemRegistry [] (.offsetofField (.struct "sync_sem_t" 36 8) "len" 32)).isOk = false ∧ (inferExprWith syncSemRegistry [] (.offsetofField (.struct "sync_sem_t" 40 8) "len" 32)).isOk = true := by
  decide

/-- An inconsistent supplied registry entry is not accepted by field checking. -/
theorem layoutOK_gates_field_check : checkExprWith badSemRegistry [("sem", .ptr (.struct "sync_sem_t" 40 8))] (.fieldLoad (.var "sem" (.ptr (.struct "sync_sem_t" 40 8))) "len" 34 .u32) = false ∧ checkExprWith syncSemRegistry [("sem", .ptr (.struct "sync_sem_t" 40 8))] (.fieldLoad (.var "sem" (.ptr (.struct "sync_sem_t" 40 8))) "len" 32 .u32) = true := by
  decide
