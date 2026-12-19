/-
The downstream opaque contract fixture: a new primitive registered by extending
`defaultExternRegistry` without editing SeaLean, a shadowing entry with a wrong
signature for the negative fixture, and the theorems establishing its
registration and assumption id, its call under an explicit realization
hypothesis, and registry-aware resolution, checking and inference, plus the
typed `malloc` destination witness.
-/
import Sealean.C.Source.ExternStep
import Sealean.C.Source.ExternSig

open Sealean
open Sealean.C.Source
open Sealean.Contracts

/-- The downstream contract's precondition: one non-negative size and an
allocatable next identity. -/
def acmePre (args : List Val) (m : Mem) : Bool :=
  match args with
  | [.int n] => decide (0 ≤ n) && Mem.nextFresh m
  | _ => false

/-- The downstream contract's postcondition: the call returns the base pointer
of the fresh block at `m.next`, advances the next identity, and leaves every
other block unchanged. -/
def acmePost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ (n : Nat) (b : Block) (blk : Alloc),
    args = [.int n] ∧ 0 ≤ n ∧
    b = m.next ∧ b ≠ 0 ∧ m.blocks b = none ∧ v = .ptr b 0 ∧
    m'.next = b + 1 ∧
    (∀ x : Block, x ≠ b → m'.blocks x = m.blocks x) ∧
    m'.blocks b = some blk

/-- The downstream opaque contract: `uint8_t *acme_buf_acquire(size_t)`, whose
trust label names the caller-visible assumption id `downstream.acme:buf_acquire`. -/
def acmeContract : ExternContract where
  name := "acme_buf_acquire"
  params := [.size]
  result := .ptr .u8
  pre := acmePre
  post := acmePost
  effect :=
    { reads := Footprint.empty, writes := Footprint.empty,
      bufferWrites := [], ownership := .acquire,
      failure := ⟨false, [], false⟩ }
  trust := .assumed "downstream.acme:buf_acquire"

/-- The opaque registry entry for `acme_buf_acquire`: no executable transition
and no verified kernel, only the contract and its assumption id. -/
def acmeEntry : ExternEntry :=
  .opaque acmeContract "downstream.acme:buf_acquire" rfl

/-- A contract shadowing `malloc` with the wrong two-parameter signature. -/
def badMallocContract : ExternContract where
  name := "malloc"
  params := [.size, .size]
  result := .ptr .void
  pre := fun _ _ => true
  post := fun _ _ _ _ => True
  effect := {}
  trust := .assumed "downstream.bad:malloc"

/-- The shadowing `malloc` entry for the negative fixture. -/
def badMallocEntry : ExternEntry :=
  .opaque badMallocContract "downstream.bad:malloc" rfl

/-- A registry carrying the shadowing `malloc` entry ahead of the default
registry. -/
def badMallocRegistry : ExternRegistry :=
  defaultExternRegistry.extend [badMallocEntry]

/-- The downstream registry: the new opaque entry layered over the shipped
default registry. -/
def downstreamRegistry : ExternRegistry :=
  defaultExternRegistry.extend [acmeEntry]

/-- The downstream entry is registered, exposes its assumption id, has no
implementation, and is the only opaque assumption in the extended registry. -/
theorem acme_registered_and_assumed : downstreamRegistry.lookup "acme_buf_acquire" = some acmeEntry ∧ acmeContract.assumptionId? = some "downstream.acme:buf_acquire" ∧ acmeEntry.assumptionId? = some "downstream.acme:buf_acquire" ∧ acmeEntry.exec? = none ∧ acmeEntry.toKernel = none ∧ downstreamRegistry.assumptions = [("acme_buf_acquire", "downstream.acme:buf_acquire")] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  decide

/-- The downstream opaque call is usable only under an explicit realization
hypothesis; no theorem proves `acmeContract.Realized`. -/
theorem acme_call_under_assumption (hreal : acmeContract.Realized) {args : List Val} {m : Mem} (hpre : acmeContract.pre args m = true) : ∃ v m', acmeContract.post args m v m' := by
  exact opaque_call_under_assumption hreal hpre

/-- The downstream registration resolves, type-checks and infers through the
registry-aware frontend without entering `libSig`. -/
theorem acme_registration_usable : resolveTypedCall downstreamRegistry "acme_buf_acquire" = .ok ([.size], .ptr .u8) ∧ checkStmtWithExtern shippedRegistry downstreamRegistry { funcs := [] } .void [] (.externCall "acme_buf_acquire" [.num 4 .int] none) = .ok [] ∧ inferStmtWithExtern shippedRegistry downstreamRegistry .void [] [] (.externCall "acme_buf_acquire" [.num 4] none) = .ok (.externCall "acme_buf_acquire" [.num 4 .int] none, []) := by
  refine ⟨rfl, rfl, rfl⟩

/-- The downstream opaque contract: `void witness_opaque(void)`, with a
trivial precondition and postcondition and assumption id `witness.opaque`. -/
def witnessOpaqueContract : ExternContract where
  name := "witness_opaque"
  params := []
  result := .void
  pre := fun _ _ => true
  post := fun _ _ _ _ => True
  effect := {}
  trust := .assumed "witness.opaque"

/-- The opaque registry entry for `witness_opaque`: no transition and no
verified kernel, only the contract and its assumption id. -/
def witnessOpaqueEntry : ExternEntry :=
  ExternEntry.opaque witnessOpaqueContract "witness.opaque" rfl

/-- A registry carrying only the `witness_opaque` entry. -/
def witnessOpaqueRegistry : ExternRegistry :=
  [witnessOpaqueEntry]

/-- The witness contract is realized by keeping the heap unchanged and
returning the undefined value. -/
theorem witnessOpaqueContract_realized : witnessOpaqueContract.Realized :=
  fun _ m _ => ⟨.undef, m, trivial⟩

/-- The realized `witness_opaque` call steps to its continuation with the
postcondition met. -/
theorem witness_opaque_step : ∃ v m', witnessOpaqueContract.post [] Mem.empty v m' ∧ SStepWith witnessOpaqueRegistry ⟨fun _ => none, Mem.empty, { funcs := [] }, .void, .externCall "witness_opaque" [] none, .seq .skip .stop⟩ (.step ⟨fun _ => none, m', { funcs := [] }, .void, .skip, .stop⟩) := by
  exact externOpaque_step_under_realized
    (R := witnessOpaqueRegistry)
    (c := witnessOpaqueContract)
    (id := "witness.opaque")
    (name := "witness_opaque")
    (h := rfl)
    (hlookup := rfl)
    (hreal := witnessOpaqueContract_realized)
    (env := fun _ => none)
    (m := Mem.empty)
    (p := { funcs := [] })
    (retTy := .void)
    (args := [])
    (ps := [])
    (ret := .void)
    (vs := [])
    (hsig := rfl)
    (hargs := rfl)
    (hpre := rfl)

/-- A `malloc` call's `void *` result binds to a `uint8_t *` destination under
the registry-aware checker. -/
theorem malloc_dest_typed : checkStmtWithExtern shippedRegistry defaultExternRegistry { funcs := [] } .void [("p", .ptr .u8)] (.externCall "malloc" [.num 4 .int] (some ("p", .ptr .u8))) = .ok [("p", .ptr .u8)] := by
  rfl

/-- Program-level witness for the downstream registry: a single-function
program whose only body calls the downstream external checks under the
extended registry, and the soundness theorem yields its program typing. -/
def acmeProgram : Program where
  funcs := [
    { name := "acmeAcquire", ret := .void, params := [],
      body := .externCall "acme_buf_acquire" [.num 4 .int] none } ]

theorem acme_program_checks : checkProgramWithExtern shippedRegistry downstreamRegistry acmeProgram = .ok () :=
  rfl

theorem acme_program_typed : ProgramTypingWithExtern shippedRegistry downstreamRegistry acmeProgram :=
  checkProgramWithExtern_sound shippedRegistry downstreamRegistry acmeProgram acme_program_checks
