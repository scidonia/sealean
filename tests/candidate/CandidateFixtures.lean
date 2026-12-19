/-
The candidate-importer declarations staged for the behavior rows: two named
candidates importing the same internal function name, two candidates differing
only at the formerly pinned store line, and one candidate imported under a
supplied `sync_sem_t` layout registry.
-/
import Sealean.C.Source.Candidate

open Sealean.C.Source

candidateProgram CandidateA
  (entry := "entry")
  (sig := ([.u64], .u64))
  (src := include_str "fixtures/candidate_a.c.i")

candidateProgram CandidateB
  (entry := "entry")
  (sig := ([.u64], .u64))
  (src := include_str "fixtures/candidate_b.c.i")

candidateProgram PinnedOriginal
  (entry := "pinned")
  (sig := ([.ptr .u64, .u64, .u64], .u64))
  (src := include_str "fixtures/pinned_line_original.c.i")

candidateProgram PinnedEdited
  (entry := "pinned")
  (sig := ([.ptr .u64, .u64, .u64], .u64))
  (src := include_str "fixtures/pinned_line_edited.c.i")

/-- The supplied `sync_sem_t` layout layered over the shipped registry. -/
def syncSemRegistry : LayoutRegistry :=
  LayoutRegistry.extend shippedRegistry
    (fun s =>
      if s = "sync_sem_t" then
        some (40, 8, [("limbs", 0, .array .u64 4), ("len", 32, .u32)])
      else none)

candidateProgram SyncRead
  (entry := "readLen")
  (sig := ([.ptr (.struct "sync_sem_t" 40 8), .u64], .u64))
  (layout := syncSemRegistry)
  (src := include_str "fixtures/layout_candidate.c.i")
