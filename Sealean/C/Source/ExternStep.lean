/-
The contract-aware extern step and the projection between the contract world
and the execution heap.

The source layer's extern call evaluates a library signature's arguments and
then runs the library's abstract transition (`externExec`). This module puts the
frozen inventory's contracts on that dispatch path instead: a name the
inventory carries is dispatched to its row's precondition and postcondition,
and the pair the contract returns is projected back into the execution heap. A
name the inventory does not carry keeps the uninterpreted transition, which is
the fallback the frame proofs and the existing extern harness read.

`contractCall` selects a post-satisfying pair with a classical choice, so a
registered call is specified by its contract rather than computed: the kernel
checks that the pair it returns satisfies the post, and a runnable executor
supplies the witness through an oracle (the whole-program executor's
`ExternOracle`). Unregistered names do not enter that branch, so their step is
the same term as `externCallExec`'s.

The World-oriented layer in this module remains the frozen-inventory
projection and trust layer over `Sealean.Extern.rows`: its `Realized`
hypotheses concern those external rows and its choice/oracle dispatch is a
separate layer from the source typed-call registry in `ExternContract.lean`.
No trust assumption is duplicated between them. The reconciliation theorems
record where the vocabularies meet: `memcpyPost_footprint` derives the
`memcpy` destination-range footprint from `Contracts.copyBytes_frame`, and
`allocPost_not_CallEffect_Holds` proves that the World `CallEffect.Holds`
fixes `m'.next = m.next` and therefore cannot express allocation.
-/
import Sealean.C.Source.Typing
import Sealean.C.Source.Exec
import Sealean.Semantics.ExternInventory
import Sealean.Contracts.Safety

namespace Sealean.C.Source

open Classical
open Sealean.Contracts

/-- The contract world whose heap is the execution memory and whose process
fields are the default ones. -/
def worldOf (m : Mem) : Sealean.Extern.World := Sealean.Extern.World.heapOnly m

/-- The execution heap inside a contract world. -/
def memOfWorld (w : Sealean.Extern.World) : Mem := w.mem

/-- Run a contract on an initial world and argument list: the precondition
decides whether the call is defined, and a post-satisfying world/value pair is
chosen when one exists. Only a pair satisfying the post condition is ever
returned. -/
noncomputable def contractCall (c : Sealean.Extern.Contract)
    (w : Sealean.Extern.World) (args : List Val) :
    Option (Sealean.Extern.World × Val) :=
  if c.pre w args then
    if h : ∃ p : Sealean.Extern.World × Val, c.post w args p.1 p.2 then
      some (Classical.choose h)
    else none
  else none

/-- A runnable executor's view of the external world: a call's name and
argument values give a world and a result, or no defined call. -/
abbrev ExternOracle :=
  Sealean.Extern.World → String → List Val →
    Option (Sealean.Extern.World × Val)

namespace ExternOracle

/-- A faithful oracle answers every inventory row that meets its precondition
with a pair satisfying the row's post condition. It is the run-time witness a
choice-based specification cannot compute by itself. -/
def Faithful (o : ExternOracle) : Prop :=
  ∀ r ∈ Sealean.Extern.rows, ∀ w args, r.contract.pre w args = true →
    ∃ w' v, o w r.sym.toString args = some (w', v) ∧ r.contract.post w args w' v

end ExternOracle

/-- The inventory row for a spelling, if the frozen table carries one. -/
def rowOf? (name : String) : Option Sealean.Extern.SymbolSpec :=
  Sealean.Extern.rows.find? (fun r => r.sym.toString = name)

/-- Adapt an evaluated C argument list to the shape the row's contract reads.

Most rows take their C arguments unchanged, including `sscanf`, `syscall` and
`__builtin_c23_va_start`, whose pinned calls already match their contracts.
Two families differ, because the contract names the observable the refinement
reads rather than the C prototype: `open`'s two-argument form omits the mode
that the contract carries explicitly, and the `getpwnam_r`/`getpwuid_r` calls
pass the caller's `struct passwd *` result object second while the contract's
buffer and result positions are the third and fifth. The heap effect is
unchanged: the contract still names the caller's buffers. -/
def adaptArgs : String → List Val → List Val
  | "open", [.ptr b o, .int fl] => [.ptr b o, .int fl, .int 0]
  | "getpwnam_r", [k, _, buf, len, res] => [k, buf, len, res]
  | "getpwuid_r", [k, _, buf, len, res] => [k, buf, len, res]
  | _, vs => vs

/-- A library call's contract-aware outcome. The signature table is read first,
so an unknown name faults `unboundVariable` exactly as `externCallExec` does;
the argument list is then evaluated against the signature's parameter kinds. A
name the inventory carries is dispatched to its contract — on the argument list
adapted to the row's shape — and the resulting world is projected onto the
execution heap; a name outside the inventory falls back to the uninterpreted
transition. A failing precondition, or a precondition that holds with no
post-satisfying world, faults `undefinedValue`. -/
noncomputable def externCallExecC (env : Env) (m : Mem) (name : String)
    (args : List SExpr) : Except Fault (Mem × Val) :=
  match libSig name with
  | none => .error .unboundVariable
  | some (ps, _) =>
      match evalLibArgs env m args ps with
      | .error f => .error f
      | .ok vs =>
          match rowOf? name with
          | some r =>
              match contractCall r.contract (worldOf m) (adaptArgs name vs) with
              | some (w', v) => .ok (memOfWorld w', v)
              | none => .error .undefinedValue
          | none => externExec name m vs

/-- The oracle-parameterised extern step: the same signature evaluation and
inventory dispatch as `externCallExecC`, with the contract's post witness
supplied by a runnable oracle instead of a classical choice. A name the
inventory carries is dispatched to the oracle on the adapted argument list; a
name outside the inventory keeps the uninterpreted transition. -/
def externCallExecO (o : ExternOracle) (env : Env) (m : Mem) (name : String)
    (args : List SExpr) : Except Fault (Mem × Val) :=
  match libSig name with
  | none => .error .unboundVariable
  | some (ps, _) =>
      match evalLibArgs env m args ps with
      | .error f => .error f
      | .ok vs =>
          match rowOf? name with
          | some _ =>
              match o (worldOf m) name (adaptArgs name vs) with
              | some (w', v) => .ok (memOfWorld w', v)
              | none => .error .undefinedValue
          | none => externExec name m vs

/-! ## Projection laws -/

/-- The projection onto the execution heap inverts the heap-only world. -/
theorem memOfWorld_worldOf (m : Mem) : memOfWorld (worldOf m) = m := rfl

/-! ## The contract dispatch -/

/-- Whatever `contractCall` returns satisfies the contract's post condition. -/
theorem contractCall_post {c : Sealean.Extern.Contract}
    {w : Sealean.Extern.World} {args : List Val}
    {w' : Sealean.Extern.World} {v : Val}
    (h : contractCall c w args = some (w', v)) : c.post w args w' v := by
  unfold contractCall at h
  by_cases hpre : c.pre w args = true
  · rw [if_pos hpre] at h
    by_cases hpost : ∃ p : Sealean.Extern.World × Val, c.post w args p.1 p.2
    · rw [dif_pos hpost] at h
      injection h with hpair
      simpa [hpair] using Classical.choose_spec hpost
    · rw [dif_neg hpost] at h
      cases h
  · rw [if_neg hpre] at h
    cases h

/-- A row with a distinct spelling is the one the inventory lookup finds. -/
private theorem find?_eq_some_of_mem {α : Type} {p : α → Bool} {l : List α}
    {a : α} (hr : a ∈ l) (hp : p a = true)
    (huniq : ∀ b ∈ l, b ≠ a → p b = false) :
    l.find? p = some a := by
  induction l with
  | nil => cases hr
  | cons x xs ih =>
      by_cases hpx : p x = true
      · rw [List.find?_cons_of_pos hpx]
        by_cases hxa : x = a
        · rw [hxa]
        · have hfalse : p x = false := huniq x (by simp) hxa
          rw [hpx] at hfalse
          exact absurd hfalse (by simp)
      · rw [List.find?_cons_of_neg hpx]
        have hmem : a ∈ xs := by
          rcases List.mem_cons.mp hr with rfl | hmem
          · exact absurd hp hpx
          · exact hmem
        exact ih hmem (fun b hb hba => huniq b (by simp [hb]) hba)

/-- Names mapped through a function with no repeated value name their element
uniquely. -/
private theorem eq_of_map_eq_of_nodup {α : Type} {β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {x y : α}, x ∈ l → y ∈ l →
      f x = f y → x = y
  | [], _, _, _, hx, _, _ => by cases hx
  | z :: zs, h, x, y, hx, hy, hxy => by
      simp only [List.map_cons, List.nodup_cons] at h
      obtain ⟨hz, hzs⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx'
      · rcases List.mem_cons.mp hy with rfl | hy'
        · rfl
        · exact absurd (List.mem_map.mpr ⟨y, hy', hxy.symm⟩) hz
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact absurd (List.mem_map.mpr ⟨x, hx', hxy⟩) hz
        · exact eq_of_map_eq_of_nodup hzs hx' hy' hxy

/-- The inventory lookup finds the row whose spelling names it: the frozen
table's spellings are distinct. -/
private theorem rowOf?_eq_some {r : Sealean.Extern.SymbolSpec}
    (hr : r ∈ Sealean.Extern.rows) :
    rowOf? r.sym.toString = some r := by
  unfold rowOf?
  refine find?_eq_some_of_mem hr (decide_eq_true_iff.mpr rfl) ?_
  intro b hb hne
  rw [decide_eq_false_iff_not]
  intro heq
  exact hne (eq_of_map_eq_of_nodup Sealean.Extern.rows_spellings_nodup hb hr heq)

/-- The inventory lookup finds nothing for a spelling the table does not
carry. -/
private theorem rowOf?_eq_none {name : String}
    (h : ∀ r ∈ Sealean.Extern.rows, r.sym.toString ≠ name) :
    rowOf? name = none := by
  unfold rowOf?
  rw [List.find?_eq_none]
  intro r hr hdec
  exact h r hr (of_decide_eq_true hdec)

/-- The contract dispatch is faithful to the inventory: when every row's
contract has a post-satisfying pair at its precondition, dispatching a row's
spelling through the inventory answers with a post-satisfying pair. -/
theorem contractCall_faithful
    (hreal : ∀ r ∈ Sealean.Extern.rows,
      Sealean.Extern.Contract.Realized r.contract) :
    ExternOracle.Faithful (fun w name vs =>
      match Sealean.Extern.rows.find? (fun r => r.sym.toString = name) with
      | some r => contractCall r.contract w vs
      | none => none) := by
  unfold ExternOracle.Faithful
  intro r hr w args hpre
  obtain ⟨-, hall⟩ := hreal r hr
  obtain ⟨v0, w0, hpost0⟩ := hall w args hpre
  have hex : ∃ p : Sealean.Extern.World × Val, r.contract.post w args p.1 p.2 :=
    ⟨⟨w0, v0⟩, hpost0⟩
  have hfind : Sealean.Extern.rows.find?
      (fun r' => r'.sym.toString = r.sym.toString) = some r := by
    simpa [rowOf?] using rowOf?_eq_some hr
  have hcall : contractCall r.contract w args = some (Classical.choose hex) := by
    simp only [contractCall]
    rw [if_pos hpre, dif_pos hex]
  refine ⟨(Classical.choose hex).1, (Classical.choose hex).2, ?_,
    contractCall_post hcall⟩
  simp only [hfind, hcall]

/-! ## The unregistered fallback -/

/-- A name the inventory does not carry keeps the uninterpreted extern step:
the contract-aware dispatch is the same term as `externCallExec`'s. -/
theorem externCallExecC_unregistered {env : Env} {m : Mem} {name : String}
    {args : List SExpr}
    (h : ∀ r ∈ Sealean.Extern.rows, r.sym.toString ≠ name) :
    externCallExecC env m name args = externCallExec env m name args := by
  unfold externCallExecC externCallExec
  simp only [rowOf?_eq_none h] <;> rfl

/-! ## The registered dispatch -/

/-- A registered name whose signature resolves and whose arguments evaluate is
dispatched to the row's contract: the result is the contract world projected
onto the execution heap, and the value with it satisfies the row's post. -/
theorem externCallExecC_registered {r : Sealean.Extern.SymbolSpec}
    (hr : r ∈ Sealean.Extern.rows) {env : Env} {m : Mem} {args : List SExpr}
    {ps : List LibParam} {ret : STy} {vs : List Val}
    (hsig : libSig r.sym.toString = some (ps, ret))
    (hvs : evalLibArgs env m args ps = .ok vs)
    (hpre : r.contract.pre (worldOf m) (adaptArgs r.sym.toString vs) = true)
    (hreal : Sealean.Extern.Contract.Realized r.contract) :
    ∃ w' v, externCallExecC env m r.sym.toString args = .ok (memOfWorld w', v) ∧
      r.contract.post (worldOf m) (adaptArgs r.sym.toString vs) w' v := by
  obtain ⟨-, hall⟩ := hreal
  obtain ⟨v0, w0, hpost0⟩ := hall (worldOf m) (adaptArgs r.sym.toString vs) hpre
  have hex : ∃ p : Sealean.Extern.World × Val,
      r.contract.post (worldOf m) (adaptArgs r.sym.toString vs) p.1 p.2 :=
    ⟨⟨w0, v0⟩, hpost0⟩
  have hfind : rowOf? r.sym.toString = some r := rowOf?_eq_some hr
  have hcall : contractCall r.contract (worldOf m) (adaptArgs r.sym.toString vs) =
      some (Classical.choose hex) := by
    simp only [contractCall]
    rw [if_pos hpre, dif_pos hex]
  refine ⟨(Classical.choose hex).1, (Classical.choose hex).2, ?_,
    contractCall_post hcall⟩
  unfold externCallExecC
  simp only [hsig, hvs, hfind, hcall]

/-- A faithful oracle makes the runnable step answer a registered name with a
pair satisfying the row's post, exactly as the contract dispatch specifies. -/
theorem externCallExecO_faithful {o : ExternOracle} (ho : o.Faithful)
    {r : Sealean.Extern.SymbolSpec} (hr : r ∈ Sealean.Extern.rows)
    {env : Env} {m : Mem} {args : List SExpr}
    {ps : List LibParam} {ret : STy} {vs : List Val}
    (hsig : libSig r.sym.toString = some (ps, ret))
    (hvs : evalLibArgs env m args ps = .ok vs)
    (hpre : r.contract.pre (worldOf m) (adaptArgs r.sym.toString vs) = true) :
    ∃ w' v, externCallExecO o env m r.sym.toString args = .ok (memOfWorld w', v) ∧
      r.contract.post (worldOf m) (adaptArgs r.sym.toString vs) w' v := by
  unfold ExternOracle.Faithful at ho
  obtain ⟨w', v, hsome, hpost⟩ :=
    ho r hr (worldOf m) (adaptArgs r.sym.toString vs) hpre
  have hfind : rowOf? r.sym.toString = some r := rowOf?_eq_some hr
  refine ⟨w', v, ?_, hpost⟩
  unfold externCallExecO
  simp only [hsig, hvs, hfind, hsome]

/-- The runnable step keeps the uninterpreted transition for a name the
inventory does not carry. -/
theorem externCallExecO_unregistered {o : ExternOracle} {env : Env} {m : Mem}
    {name : String} {args : List SExpr}
    (h : ∀ r ∈ Sealean.Extern.rows, r.sym.toString ≠ name) :
    externCallExecO o env m name args = externCallExec env m name args := by
  unfold externCallExecO externCallExec
  simp only [rowOf?_eq_none h] <;> rfl

/-! ## Argument adaptation -/

/-- The two-argument `open` call gains the mode the contract reads. -/
theorem adaptArgs_open_short :
    adaptArgs "open" [.ptr 3 0, .int 2] = [.ptr 3 0, .int 2, .int 0] := rfl

/-- A three-argument `open` call keeps its mode. -/
theorem adaptArgs_open_full :
    adaptArgs "open" [.ptr 3 0, .int 2, .int 8] = [.ptr 3 0, .int 2, .int 8] := rfl

/-- The `getpwuid_r` call's result object is dropped before the contract. -/
theorem adaptArgs_getpwuid_r :
    adaptArgs "getpwuid_r" [.int 1000, .ptr 3 0, .ptr 1 0, .int 40, .ptr 2 0] =
      [.int 1000, .ptr 1 0, .int 40, .ptr 2 0] := rfl

/-- The `getpwnam_r` call's result object is dropped before the contract. -/
theorem adaptArgs_getpwnam_r :
    adaptArgs "getpwnam_r" [.ptr 4 0, .ptr 3 0, .ptr 1 0, .int 40, .ptr 2 0] =
      [.ptr 4 0, .ptr 1 0, .int 40, .ptr 2 0] := rfl

/-- A spelling outside the three adapted families is unchanged. -/
theorem adaptArgs_memcpy (vs : List Val) : adaptArgs "memcpy" vs = vs := rfl

/-- A row whose pinned call already matches its contract is unchanged. -/
theorem adaptArgs_sscanf :
    adaptArgs "sscanf" [.ptr 1 0, .ptr 2 0, .ptr 3 0] =
      [.ptr 1 0, .ptr 2 0, .ptr 3 0] := rfl

/-! ## The allocation witness -/

/-- `malloc(4)` on the empty heap has a post-satisfying pair, so the contract
dispatch answers it. -/
theorem contractCall_witness_malloc :
    (contractCall Sealean.Extern.mallocContract (worldOf Mem.empty)
      [.int 4]).isSome = true := by
  obtain ⟨hpre, hpost⟩ := Sealean.Extern.malloc_witness
  have hpre' : Sealean.Extern.mallocContract.pre (worldOf Mem.empty) [.int 4] = true :=
    hpre
  have hex : ∃ p : Sealean.Extern.World × Val,
      Sealean.Extern.mallocContract.post (worldOf Mem.empty) [.int 4] p.1 p.2 :=
    ⟨⟨_, _⟩, hpost⟩
  simp only [contractCall]
  rw [if_pos hpre', dif_pos hex]
  rfl

/-! ## Source registry reconciliation -/

/-- A `memcpy` post-call heap changes no byte outside the destination range
`[doff, doff + n)`. -/
theorem memcpyPost_footprint {args : List Val} {m : Mem} {v : Val} {m' : Mem} (h : memcpyPost args m v m') : ∃ (db : Block) (doff : Offset) (sb : Block) (soff : Offset) (n : Int), args = [.ptr db doff, .ptr sb soff, .int n] ∧ agreesOutside m m' (Footprint.range db doff n.toNat) := by
  obtain ⟨db, doff, sb, soff, n, hargs, hn, hcopy, hv⟩ := h
  exact ⟨db, doff, sb, soff, n, hargs, copyBytes_frame hcopy⟩

/-- The World `CallEffect.Holds` fixes the next allocation identity, so no
call effect can hold across an allocation that advances it. -/
theorem allocPost_not_CallEffect_Holds {args : List Val} {m : Mem} {v : Val} {m' : Mem} (h : allocPost args m v m') (e : CallEffect) : ¬ e.Holds m m' := by
  intro hh
  obtain ⟨b, hb, hb0, hblk, hv, hnext, hframe⟩ := allocPost_fresh h
  have hnext' : m'.next = m.next := hh.1
  rw [hb] at hnext
  rw [hnext] at hnext'
  exact Nat.succ_ne_self m.next hnext'

/-! ## Axiom census -/

#print axioms memOfWorld_worldOf
#print axioms contractCall_post
#print axioms contractCall_faithful
#print axioms externCallExecC_unregistered
#print axioms externCallExecC_registered
#print axioms externCallExecO_faithful
#print axioms externCallExecO_unregistered
#print axioms contractCall_witness_malloc
#print axioms adaptArgs_open_short
#print axioms adaptArgs_open_full
#print axioms adaptArgs_getpwuid_r
#print axioms adaptArgs_getpwnam_r
#print axioms adaptArgs_memcpy
#print axioms adaptArgs_sscanf

end Sealean.C.Source
