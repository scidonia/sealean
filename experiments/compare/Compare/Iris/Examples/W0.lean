import Compare.Iris.StateInterp
import Compare.Iris.TWP
import Compare.Iris.Adequacy
import Compare.Shared.Statements
import Compare.Shared.LowLevel
import Compare.Shared.Workloads
import Compare.Shared.SourceBinding
import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun
import Sealean.C.Source.Program
import Iris.ProgramLogic.TotalWeakestPre

namespace Compare.Iris

open Sealean Sealean.C.Source Sealean.Contracts
open Compare
open _root_.Iris _root_.Iris.BI _root_.Iris.Std _root_.Iris.Std.PartialMap
  _root_.Auth _root_.FromMathlib

noncomputable def w0Entry : SFunc :=
  { name := "w0", ret := STy.u32,
    params := [("word", STy.ptr STy.u32), ("sentinel", STy.ptr STy.u32),
      ("n", STy.u32)],
    body := w0ExpectedBody }

theorem w0_lookup : w0Prog.lookup "w0" = some w0Entry := by
  sorry

def w0WitnessMem : Mem :=
  { blocks := fun b =>
      if b = 1 then
        some
          { size := 8,
            data := fun o =>
              if o < 4 then
                (Chunk.encode .u32 (.int 5)).getD o MemVal.undef
              else if o < 8 then MemVal.byte 7
              else MemVal.undef,
            writable := fun o => decide (o < 4) }
      else none,
    next := 2 }

def w0WitnessArgs : List Val := [.ptr 1 0, .ptr 1 4, .int 1]

theorem w0Witness_wordAt : wordAt w0WitnessMem w0PlacementWitness.word = some 5 := by
  sorry

theorem w0Witness_pre : (w0Contract w0PlacementWitness).pre w0WitnessArgs w0WitnessMem := by
  sorry

theorem wordAt_load_iff {m : Mem} {D : W0Placement} {x : Nat} :
    wordAt m D.word = some x ↔
      ∃ x0 : Int, 0 ≤ x0 ∧ x0 < (2 : Int) ^ 32 ∧ x0.toNat = x ∧
        m.load .u32 D.word.block D.word.off = .ok (.int x0) := by
  sorry

theorem w0_load_ok {D : W0Placement} {wb wo sb so : Nat} {n x : Nat} {m : Mem}
    (hwb : wb = D.word.block) (hwo : wo = D.word.off)
    (hwell : D.WellFormed) (hvalid : D.toPlacement.Valid m)
    (hword : wordAt m D.word = some x) :
    evalExpr (bindParams w0Entry.params [.ptr wb wo, .ptr sb so, .int n]) m
      (SExpr.index (SExpr.var "word" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32) = .ok (.int (x : Int)) := by
  sorry

theorem w0_add_ok {env : Env} {m : Mem} {x n : Int}
    (hx : env "x" = some (.int x)) (hn : env "n" = some (.int n))
    (hxr : 0 ≤ x ∧ x < (2 : Int) ^ 32)
    (hnr : 0 ≤ n ∧ n < (2 : Int) ^ 32) :
    evalExpr env m
      (SExpr.arith SArithOp.add (SExpr.var "x" STy.u32)
        (SExpr.var "n" STy.u32) STy.u32) =
      .ok (word32Val ((x : Int) + n)) := by
  sorry

theorem w0_store_ok {D : W0Placement} {wb wo : Nat} {m : Mem} {y : Int}
    (hwb : wb = D.word.block) (hwo : wo = D.word.off)
    (hwell : D.WellFormed) (hvalid : D.toPlacement.Valid m) :
    ∃ m' : Mem, m.store .u32 wb wo (.int y) = .ok m' ∧
      WithinFootprint m m' D.word.footprint ∧
      wordAt m' D.word = some (word32 y) ∧
      (∀ l ∈ D.sentinel.footprint,
        m'.cell? l.block l.off = m.cell? l.block l.off) := by
  sorry

theorem w0_storeLValue_ok {D : W0Placement} {env : Env} {m : Mem}
    {wb wo : Nat} {y : Int} (henv : env "word" = some (.ptr wb wo))
    (hwb : wb = D.word.block) (hwo : wo = D.word.off)
    (hwell : D.WellFormed) (hvalid : D.toPlacement.Valid m) :
    ∃ m' : Mem,
      storeLValue env m
        (.index (SExpr.var "word" (STy.ptr STy.u32))
          (SExpr.num 0 STy.int) STy.u32)
        STy.u32 (.int y) = .ok m' ∧
      WithinFootprint m m' D.word.footprint ∧
      wordAt m' D.word = some (word32 y) ∧
      (∀ l ∈ D.sentinel.footprint,
        m'.cell? l.block l.off = m.cell? l.block l.off) := by
  sorry

theorem w0_step_sequence :
    ∃ s1 s2 s3 s4 s5 s6 : SState, ∃ m' : Mem,
      SStep (initState w0Entry w0Prog w0WitnessArgs w0WitnessMem) (.step s1) ∧
      SStep s1 (.step s2) ∧ SStep s2 (.step s3) ∧ SStep s3 (.step s4) ∧
      SStep s4 (.step s5) ∧ SStep s5 (.step s6) ∧
      SStep s6 (.ret (.int 6) m') ∧
      wordAt m' w0PlacementWitness.word = some 6 ∧
      m'.cell? 1 4 = some (.byte 7) := by
  sorry

theorem w0_return_ok {env : Env} {m : Mem} {y : Int}
    (hy : env "y" = some (.int y)) :
    SStep ⟨env, m, w0Prog, STy.u32,
      .ret (some (SExpr.var "y" STy.u32)), .stop⟩
      (.ret (.int (Val.normalize 32 y)) m) := by
  sorry

theorem w0_TWPFor (D : W0Placement) (args : List Val) (m : Mem)
    (hpre : (w0Contract D).pre args m) :
    TWPFor Compare.Iris.HeapGF (Expr.initExpr w0Entry w0Prog args) m
      (fun r => (w0Contract D).post args m r.v r.mem ∧
        Compare.WithinFootprint m r.mem D.word.footprint) := by
  sorry

theorem w0_verified (D : W0Placement) :
    Compare.Verified w0Prog "w0" (w0Contract D) := by
  sorry

theorem w0_witness_run :
    ∃ r : SourceResult,
      Compare.Run w0Prog "w0" w0WitnessArgs w0WitnessMem r ∧
      (w0Contract w0PlacementWitness).post w0WitnessArgs w0WitnessMem r.v r.mem ∧
      Compare.WithinFootprint w0WitnessMem r.mem w0PlacementWitness.word.footprint := by
  sorry

def w0WrongStoreBody : SStmt :=
  SStmt.seq
    (SStmt.decl "x" STy.u32
      (SExpr.index (SExpr.var "word" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32))
    (SStmt.seq
      (SStmt.decl "y" STy.u32
        (SExpr.arith SArithOp.add (SExpr.var "x" STy.u32)
          (SExpr.var "n" STy.u32) STy.u32))
      (SStmt.seq
        (SStmt.assign
          (SLValue.index (SExpr.var "word" (STy.ptr STy.u32))
            (SExpr.num 0 STy.int) STy.u32)
          (SExpr.var "x" STy.u32))
        (SStmt.ret (some (SExpr.var "y" STy.u32)))))

def w0WrongStoreEntry : SFunc :=
  { name := "w0", ret := STy.u32,
    params := [("word", STy.ptr STy.u32), ("sentinel", STy.ptr STy.u32),
      ("n", STy.u32)],
    body := w0WrongStoreBody }

def w0WrongStoreProg : Program := { funcs := [w0WrongStoreEntry] }

theorem w0_wrong_store_halts :
    SHaltsTo (initState w0WrongStoreEntry w0WrongStoreProg
      w0WitnessArgs w0WitnessMem) (.ret (.int 6) w0WitnessMem) := by
  sorry

theorem w0_wrong_store_post_fails :
    ¬ (w0Contract w0PlacementWitness).post w0WitnessArgs w0WitnessMem
      (.int 6) w0WitnessMem := by
  sorry

theorem w0_wrong_store_not_verified :
    ¬ Compare.Verified w0WrongStoreProg "w0" (w0Contract w0PlacementWitness) := by
  sorry

def w0FaultBody : SStmt :=
  SStmt.seq
    (SStmt.decl "x" STy.u32
      (SExpr.index (SExpr.var "word" (STy.ptr STy.u32))
        (SExpr.num 0 STy.int) STy.u32))
    (SStmt.seq
      (SStmt.decl "y" STy.u32
        (SExpr.arith SArithOp.add (SExpr.var "x" STy.u32)
          (SExpr.var "n" STy.u32) STy.u32))
      (SStmt.seq
        (SStmt.assign
          (SLValue.index (SExpr.var "sentinel" (STy.ptr STy.u32))
            (SExpr.num 0 STy.int) STy.u32)
          (SExpr.var "y" STy.u32))
        (SStmt.ret (some (SExpr.var "y" STy.u32)))))

def w0FaultEntry : SFunc :=
  { name := "w0", ret := STy.u32,
    params := [("word", STy.ptr STy.u32), ("sentinel", STy.ptr STy.u32),
      ("n", STy.u32)],
    body := w0FaultBody }

def w0FaultProg : Program := { funcs := [w0FaultEntry] }

theorem w0_fault_step :
    ∃ s : SState, SStep s (.fault .readOnly) ∧
      SHaltsTo (initState w0FaultEntry w0FaultProg w0WitnessArgs w0WitnessMem)
        (.fault .readOnly) := by
  sorry

theorem w0_fault_not_verified :
    ¬ Compare.Verified w0FaultProg "w0" (w0Contract w0PlacementWitness) := by
  sorry

theorem w0_sentinel_preserved (D : W0Placement) (args : List Val) (m : Mem)
    (r : SourceResult) (hpre : (w0Contract D).pre args m)
    (hrun : Compare.Run w0Prog "w0" args m r) :
    m.cell? D.sentinel.block D.sentinel.off =
      r.mem.cell? D.sentinel.block D.sentinel.off := by
  sorry

theorem w0_sentinel_preserved_from_verified (D : W0Placement) (args : List Val)
    (m : Mem) (hpre : (w0Contract D).pre args m) :
    ∃ r : SourceResult,
      Compare.Run w0Prog "w0" args m r ∧
      m.cell? D.sentinel.block D.sentinel.off =
        r.mem.cell? D.sentinel.block D.sentinel.off := by
  sorry

theorem w0_witness_sentinel_preserved :
    ∃ r : SourceResult,
      Compare.Run w0Prog "w0" w0WitnessArgs w0WitnessMem r ∧
      w0WitnessMem.cell? 1 4 = r.mem.cell? 1 4 := by
  sorry

end Compare.Iris
