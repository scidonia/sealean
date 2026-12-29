# Handoff review: CTT and Iris/ReLoC comparison

The handoff recorded in `docs/planning/sealean-ctt-iris-reloc-handoff.md`
proposed the downstream comparison package, the two Lean proof arms, the
upstream Rocq reference, the workload ladder, the freeze point, the controlled
cost protocol and the delivery gates. This page states which suggestions the
roadmap adopts, which were qualified, and why.

## Adopted

- Build both proof interfaces over the same SeaLean source programs in an
  isolated downstream package, keeping the root package dependency-free.
- Keep the three arms distinct: CTT, Iris plus ReLoC in Lean, and an independent
  upstream Rocq Iris plus ReLoC reference on HeapLang. Do not mix their costs.
- Freeze common `Verified`, `Run` and replacement statements before either arm
  proves anything, and require both arms to ascribe to the same frozen target.
- Enforce independent build closures: arm A does not import Iris, arm B does not
  import arm A, and `Compare/Results` is the first layer that imports both.
- Start with W0 (owned word plus sentinel), then W1 (one-step versus batched
  transfer), then W2 (bounded FIFO; Shift first, then Ring after a frozen Shift
  baseline). Keep the shared transfer client's AST identical across layouts.
- Keep locality, access footprint, unchanged memory and a third framed resource
  as explicit obligations; final-state agreement alone is not an oracle.
- Require the Iris language instance, total weakest precondition and adequacy
  to establish the frozen `Run` and `Verified` statements, including fault,
  stuck-state and divergence cases.
- Require the sequential ReLoC fragment to carry a checked right-side execution
  witness or reachability invariant; a freely writable ghost token is not
  enough.
- Record the theory contract, departures from upstream ReLoC, and the upstream
  Rocq replay separately.
- Use the G0-G5 gates, the freeze hash and the paired controlled comparison
  protocol, including failures and separate setup and marginal costs.

## Corrected or qualified

1. **Equal cost is not a success condition.** The handoff's assignment says a
   successful outcome includes finding the two approaches cost the same. The
   roadmap instead requires measuring both costs and reporting differences; a
   difference is a valid feasibility result, not a failed run.
2. **Do not add a second source semantics.** The earlier roadmap proposed a new
   shared state and evaluation relation. The handoff correctly reuses
   `Sealean.C.Source.Syntax`, `Exec`, `SourceRun`, `Sealean.External.Compose`
   and `Sealean.Contracts`. The revised roadmap has no duplicate state/eval
   layer; shared `Run` and `Verified` are definitions over the existing source
   semantics.
3. **`Verified` should have one canonical form.** The handoff's shape contains
   both `c.Satisfies [] p entry` and `SingleThreadTheorem p entry c.pre`;
   `SequentialContract.toSingleThreadTheorem` already derives the latter from
   the former when `c.faults = []`. The shared module should freeze one
   canonical definition (or prove the conjunction equivalent once) so a later
   change cannot silently make the two arms prove different targets.
4. **`Run` has a redundant conjunct.** `AllMaximalSourceRunsReturn` already
   includes the returning run that `CReturns` states. Keeping both is harmless
   if documented, but the frozen target should state why it carries the extra
   existential.
5. **Shared fixtures need one owner.** Both arms prove the same C programs, so
   the exact C bytes, signatures, layouts and emitted shapes belong to the
   shared statements/binding item. Each arm owns only its proof, linking and
   arm-local check files; this prevents concurrent edits to the same fixtures
   from producing two different comparison subjects.
6. **The pin resolves, but the import surface is still a G0 probe.** The
   handoff's iris-lean revision `9a4ae0df7ea421267d6cbed9496a3845dd14e1e1`
   resolves as `refs/tags/v4.35.0` in the upstream repository. That does not
   establish that every named ProgramLogic declaration has the expected type
   or axiom dependencies at that revision; S1 and IR2 must probe and record
   them before proof work.
7. **The downstream package is outside the root build.** The root gate remains
   `lake build SealeanAll` plus `tests/checks/axioms.sh`. Compare-package
   checks, replay and import audits are separate evidence commands and must be
   run explicitly; a root build alone does not cover them.
8. **The optional CTT-over-Iris control is deferred.** It is not a blocking
   roadmap item. If pursued after G5 it is recorded separately and marked
   optional, so it cannot be mistaken for one of the two primary arms.
9. **Source binding includes parser-target cost.** Several referenced source
   composition modules draw in the parser target. The import audit records that
   closure and its build cost; it is not hidden as a small shared module.
10. **Final and arm-local checks are split.** `Compare/Checks.lean` belongs to
    the results item and imports both arms' final theorems; each arm keeps its
    own local check file, so neither arm has to edit a shared check while the
    other is in flight.

## Roadmap mapping

The revised roadmap on this branch implements the adopted points through:

- `S1`-`S3`: downstream package, frozen statements/source bindings, shared
  differential harness and coverage.
- `CT1`-`CT5`: CTT PER and procedure semantics, rules and W0, loop rule and W1,
  Shift client, Ring replacement and mutations.
- `IR1`-`IR7`: Iris/ReLoC theory contract, language instance and adequacy, heap
  resources and W0, loop rule and W1, sequential ReLoC fragment, Shift client,
  Ring replacement and mutations.
- `R1`: upstream Rocq Iris plus ReLoC replay.
- `X1`, `EV1`, `A1`: correspondence and falsification, freeze/replay and
  controlled comparison, and the complete accounting and feasibility dossier.
