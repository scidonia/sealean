/-
The bridge interface: what it means for a source program to realize a
transcription at an observable, and a real source run that inhabits it.

A bridge names the program, its entry, the encoding of an admitted input and
the initial heap, the observable, and the transcription the run must agree with.
Its obligation is stated at the repository's public source-contract shape: the
entry returns (one derivation of `CReturns`), every maximal source run returns
the same result (one derivation of `AllMaximalSourceRunsReturn`), and every
library call the program names is a row of the frozen extern inventory
(`ExternContractsHold`), so a fault and a divergence are observable differences
rather than alternative runs, and a program naming an unregistered symbol is not
a bridge.

The witness is the source layer's own two-statement program: a declaration, an
assignment and a return, whose halt at `.ret (.int 1) Mem.empty` realizes the
interface at `Obs := Val`.
-/
import Sealean.C.Source.Compose
import Sealean.C.Source.Theorem
import Sealean.Semantics.ExternInventory

set_option maxRecDepth 1000000

/-! ## The library-call census -/

namespace Sealean.C.Source

namespace SStmt

/-- Every library call the statement names, in source order. A `call` names a
program function (`callSites`), not a library call, and no expression contains a
call, so a declaration's initializer and a returned expression contribute
nothing. -/
def externCalls : SStmt → List String
  | .externCall name _ _ => [name]
  | .seq a b => a.externCalls ++ b.externCalls
  | .block body => body.externCalls
  | .ite _ t e => t.externCalls ++ e.externCalls
  | .loop _ body => body.externCalls
  | _ => []

end SStmt

/-- Every library call the function's body names. -/
def SFunc.externCalls (f : SFunc) : List String := f.body.externCalls

namespace Program

/-- Every library call the program names, across its function bodies. -/
def externCalls (p : Program) : List String := p.funcs.flatMap SFunc.externCalls

end Program

end Sealean.C.Source

namespace Sealean.Newuidmap.Bridge

open Sealean.C.Source

/-! ## The outcome projection -/

/-- A run's returned value and final heap, when the outcome is a return. A step
and a fault project to nothing: they are not "the run returned this pair". -/
def returned : SOutcome → Option (Val × Mem)
  | .ret v m => some (v, m)
  | _ => none

/-- The projection is `some` exactly at a return: a fault and a continuing step
are not a returned pair. -/
theorem returned_eq_some {o : SOutcome} {v : Val} {m : Mem} :
    returned o = some (v, m) ↔ o = .ret v m := by
  cases o with
  | step s => simp [returned]
  | fault f => simp [returned]
  | ret v' m' =>
      constructor
      · intro h
        have hinj : (v', m') = (v, m) := Option.some.inj h
        rw [Prod.mk.injEq] at hinj
        obtain ⟨rfl, rfl⟩ := hinj
        rfl
      · intro h
        cases h
        rfl

/-- Every library call the program names is a row of the table. This is the
syntactic half of "stated with the extern contracts": it constrains which symbols
the program may call. What a row's contract *means* for a call is the semantics'
extern interpretation, not this predicate. -/
def ExternContractsHold (p : Program) (rows : List Sealean.Extern.SymbolSpec) : Prop :=
  ∀ name ∈ p.externCalls, ∃ r ∈ rows, r.sym.toString = name

/-! ## The interface -/

/-- A source program realizing a transcription at an observable. `encode` maps
an admitted input to the argument values, `mem0` is the initial heap, `obs`
reads the observable out of the entry's unique halting return, and `transcribe`
is the reference the run must agree with. The `bridge` field is the run
obligation: the entry returns, every maximal run returns the same result (so no
run faults and none diverges), and the observable of that return is the
transcription. -/
structure ExecBridge (Arg : Type) (Obs : Type) where
  prog : Program
  entry : String
  encode : Arg → List Val
  mem0 : Mem
  externRows : List Sealean.Extern.SymbolSpec
  externRows_eq : externRows = Sealean.Extern.rows
  obs : SOutcome → Option Obs
  transcribe : Arg → Obs
  bridge : ∀ a : Arg, ∃ r : SourceResult,
    CReturns prog entry (encode a) mem0 r ∧
      AllMaximalSourceRunsReturn prog entry (encode a) mem0 r ∧
      ExternContractsHold prog externRows ∧
      obs (.ret r.v r.mem) = some (transcribe a)

/-- A bridge's observable is single-valued on an input: two derivations of the
entry's contract for one input agree on the returned result, so `obs ∘ .ret` is
a function of the input. -/
theorem ExecBridge.obs_unique {Arg Obs : Type} (b : ExecBridge Arg Obs)
    {a : Arg} {r r' : SourceResult} {x x' : Obs}
    (hr : AllMaximalSourceRunsReturn b.prog b.entry (b.encode a) b.mem0 r)
    (hr' : AllMaximalSourceRunsReturn b.prog b.entry (b.encode a) b.mem0 r')
    (hx : b.obs (.ret r.v r.mem) = some x)
    (hx' : b.obs (.ret r'.v r'.mem) = some x') : x = x' := by
  obtain ⟨f, hf, hr₁, _, _, _⟩ := hr
  obtain ⟨f', hf', hr₂, _, _, _⟩ := hr'
  have hff : f = f' := by
    rw [hf] at hf'
    exact Option.some.inj hf'
  subst hff
  have heq : (.ret r.v r.mem : SOutcome) = .ret r'.v r'.mem :=
    SHaltsTo_deterministic hr₁ hr₂
  injection heq with hv hm
  rw [← hv, ← hm] at hx'
  rw [hx] at hx'
  exact Option.some.inj hx'

/-! ## The inhabiting run -/

/-- The two-statement program's entry halts at `.ret (.int 1) Mem.empty`. -/
theorem twoStmt_halts :
    SHaltsTo (initState twoStmtFunc twoStmtProg [] Mem.empty)
      (.ret (.int 1) Mem.empty) := by
  exact source_step_inhabited.1

/-- Every maximal run of `twoStmt` on the empty argument list returns
`.int 1` on the empty heap. -/
theorem twoStmt_returns :
    AllMaximalSourceRunsReturn twoStmtProg "twoStmt" [] Mem.empty
      ⟨.int 1, Mem.empty⟩ := by
  refine ⟨twoStmtFunc, by decide, source_step_inhabited.1, ?_, ?_, ?_⟩
  · intro v' m' h
    have heq := SHaltsTo_deterministic h source_step_inhabited.1
    injection heq with hv hm
    exact ⟨hv, hm⟩
  · intro fl h
    have heq := SHaltsTo_deterministic h source_step_inhabited.1
    cases heq
  · intro hd
    exact SDiverges_not_halts hd source_step_inhabited.1

/-- The interface realized by the source layer's two-statement program: the
observable is the returned value, and the transcription is `.int 1`. -/
def twoStmtBridge : ExecBridge Unit Val where
  prog := twoStmtProg
  entry := "twoStmt"
  encode := fun _ => []
  mem0 := Mem.empty
  externRows := Sealean.Extern.rows
  externRows_eq := rfl
  obs := fun o => (returned o).map Prod.fst
  transcribe := fun _ => .int 1
  bridge := by
    intro a
    refine ⟨⟨.int 1, Mem.empty⟩,
      ⟨twoStmtFunc, by decide, source_step_inhabited.1⟩,
      twoStmt_returns, ?_, by simp [returned]⟩
    have hnil : twoStmtProg.externCalls = [] := rfl
    intro name hname
    rw [hnil] at hname
    simp at hname

/-! ## The discriminating pair -/

/-- A program whose only statement is a `memcpy` call. Nothing runs it; it is the
census's positive control. -/
def memcpyCallProg : Program :=
  { funcs := [{ name := "memcpyCaller", ret := .u64, params := [],
                body := .externCall "memcpy" [] none }] }

/-- A program of the same shape naming a symbol no row spells. -/
def unregisteredCallProg : Program :=
  { funcs := [{ name := "unregisteredCaller", ret := .u64, params := [],
                body := .externCall "no_such_symbol" [] none }] }

/-- The frozen inventory has a `memcpy` row. -/
theorem memcpy_row_mem :
    ∃ r ∈ Sealean.Extern.rows, r.sym.toString = "memcpy" := by
  have h : ("memcpy" : String) ∈
      Sealean.Extern.rows.map (fun r => r.sym.toString) := by decide
  obtain ⟨r, hr, he⟩ := List.mem_map.mp h
  exact ⟨r, hr, he⟩

/-- The census accepts a program naming a registered library call. -/
theorem externContractsHold_memcpy :
    ExternContractsHold memcpyCallProg Sealean.Extern.rows := by
  simp [ExternContractsHold, memcpyCallProg, Program.externCalls,
    SFunc.externCalls, SStmt.externCalls]
  exact memcpy_row_mem

/-- The census refuses the same shape with a name the table does not carry. -/
theorem not_externContractsHold_unregistered :
    ¬ ExternContractsHold unregisteredCallProg Sealean.Extern.rows := by
  intro h
  have hmem : ("no_such_symbol" : String) ∈
      Sealean.Extern.rows.map (fun r => r.sym.toString) := by
    obtain ⟨r, hr, he⟩ := h "no_such_symbol" (by
      simp [unregisteredCallProg, Program.externCalls, SFunc.externCalls,
        SStmt.externCalls])
    exact List.mem_map.mpr ⟨r, hr, he⟩
  have hnot : ("no_such_symbol" : String) ∉
      Sealean.Extern.rows.map (fun r => r.sym.toString) := by decide
  exact hnot hmem

end Sealean.Newuidmap.Bridge
