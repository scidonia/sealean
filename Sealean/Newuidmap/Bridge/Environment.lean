/-
The environment bridge: the observable shared by the transcription, the
environment layer and the admission executor, and the theorems that relate
them.

The observable is the loaded delegation rows, the owner resolution at one
field, and the covering decision for one request (`EnvObs`). The
transcription's side (`cEnvObs`) computes it from the C parse, load and owner
resolution; the environment layer's side (`theoryEnvObs`) is the theory's
`rowsOf`/`resolveName`/`FileBackend.scan` observable. `envRows_eq` and
`envObs_eq` relate the two for every input in the non-numeric regime, with the
rows and owner components unconditional and only the covering decision
conditional. `executor_env_bridge` transfers a successful executor run to a
source run whose observable is the transcription's at an environment input
(`cEnvObsOf input`). The environment-observable interface says the executor
heap reads that observable under the supplied projection (`readEnv`); S1's
`ExecutorRefines` supplies the returned value, and the named heap agreement
transfers that reading to the source heap.
`envObs_numeric_two_sided` and `envObs_no_uniform_correspondence` restate the
numeric-login-name disposition at this observable. The remaining three
theorems pin the measured gaps the tree cannot yet discharge: no emitted source
program carries the environment entry points, the source extern transition
faults the environment library calls, and the environment units are in the
admitted closure whose typed bodies arrive only at gate time.
-/

import Sealean.Newuidmap.RefinementEnv
import Sealean.Newuidmap.Env
import Sealean.Newuidmap.File
import Sealean.C.Source.Admission.Refinement
import Sealean.C.Source.Admission.Link
import Sealean.C.Source.Program
import Sealean.C.Source.Theorem

set_option maxRecDepth 1000000

namespace Sealean.Newuidmap.Bridge

open Sealean.C.Source Sealean.C.Source.Admission

/-- The environment observable: the loaded delegations, the owner resolution
at one field, and the covering decision for one request. -/
structure EnvObs where
  rows : List Delegation
  owner : Option Principal
  covers : Bool
  deriving DecidableEq, Repr

/-- The transcription's loaded rows. -/
def cEnvRows (db : List PwEntry) (ls : List (List Char)) : List Delegation :=
  (cLoadRows ls).filterMap (fun r =>
    (cResolveName db r.ownerField).map (fun p => (⟨p, r.start, r.count⟩ : Delegation)))

/-- The transcription's owner resolution at one field. -/
def cEnvOwner (db : List PwEntry) (field : String) : Option Principal :=
  cResolveName db field

/-- The transcription's observable. -/
def cEnvObs (db : List PwEntry) (ls : List (List Char)) (field owner : String)
    (start count : Nat) : EnvObs where
  rows := cEnvRows db ls
  owner := cEnvOwner db field
  covers := cHaveRange db ls owner start count

/-- The environment layer's observable. -/
def theoryEnvObs (db : List PwEntry) (ls : List (List Char)) (u : Nat)
    (field owner : String) (start count : Nat) : EnvObs where
  rows := rowsOf db ls
  owner := resolveName db field
  covers := (FileBackend.scan (snapOf db u) (rowsOf db ls)).hasRange owner start count

/-- The environment input: the database, the line list, the queried field and
caller name, and the request interval. -/
structure EnvInput where
  db : List PwEntry
  ls : List (List Char)
  field : String
  owner : String
  start : Nat
  count : Nat

/-- The transcription's observable at an environment input. -/
def cEnvObsOf (i : EnvInput) : EnvObs :=
  cEnvObs i.db i.ls i.field i.owner i.start i.count

/-- The executor-side environment bridge at the environment-observable
interface: a successful run whose executor heap reads the transcription's
observable `cEnvObsOf input`, and every source result the refinement predicate
would match agrees with that executor heap on the projection. -/
def EnvExecutorBridge (readEnv : Mem → Option EnvObs) (ctx : ExecCtx)
    (o : Sealean.C.Source.ExternOracle) (entry : String) (fuel : Nat)
    (st : WState) (p : Program) (args : List Val) (input : EnvInput) : Prop :=
  ∃ st' v, runProgram ctx o entry fuel st args = .ok (st', v) ∧
    readEnv st'.obj.mem = some (cEnvObsOf input) ∧
      ∀ r : SourceResult, CReturns p entry args st.obj.mem r →
        AllMaximalSourceRunsReturn p entry args st.obj.mem r →
          r.v = v → readEnv r.mem = readEnv st'.obj.mem

/-- The source outcome's environment observable, read out of the returned
heap by the explicit projection. -/
def obsEnv (readEnv : Mem → Option EnvObs) : SOutcome → Option EnvObs
  | .ret _ m => readEnv m
  | _ => none

/-- The source relation realizes the environment observable: the entry returns,
every maximal run returns the same result, and that result's heap reads the
observable. -/
def SourceEnvRealizes (p : Program) (entry : String) (args : List Val) (mem0 : Mem)
    (readEnv : Mem → Option EnvObs) (a : EnvObs) : Prop :=
  ∃ r : SourceResult, CReturns p entry args mem0 r ∧
    AllMaximalSourceRunsReturn p entry args mem0 r ∧
      obsEnv readEnv (.ret r.v r.mem) = some a

/-- Resolving each raw row with the transcription's resolver and then mapping
it to a delegation is the same list as resolving it with the theory's resolver
and matching on the result. -/
private theorem filterMap_resolved (db : List PwEntry) (l : List RawRow) :
    l.filterMap (fun r =>
        (cResolveName db r.ownerField).map (fun p => (⟨p, r.start, r.count⟩ : Delegation)))
      = l.filterMap (fun r =>
          match resolveName db r.ownerField with
          | some p => some ⟨p, r.start, r.count⟩
          | none => none) := by
  induction l with
  | nil => rfl
  | cons r rs ih =>
      rw [List.filterMap_cons, List.filterMap_cons]
      rw [cResolveName_eq db r.ownerField]
      cases hres : resolveName db r.ownerField with
      | none => simp only [Option.map_none]; exact ih
      | some p =>
          simp only [Option.map_some]
          exact congrArg (List.cons (⟨p, r.start, r.count⟩ : Delegation)) ih

theorem envRows_eq (db : List PwEntry) (ls : List (List Char)) : cEnvRows db ls = rowsOf db ls := by
  unfold cEnvRows rowsOf
  rw [cLoadRows_eq]
  exact filterMap_resolved db (loadRows ls)

theorem envObs_eq {db : List PwEntry} {ls : List (List Char)} {u : Nat} (hdb : PwNamesUnique db) (hn : NonNumericNames db) (ho : NonNumericOwners db ls) {owner : String} (howner : owner ∈ (snapOf db u).names) (field : String) (start count : Nat) : cEnvObs db ls field owner start count = theoryEnvObs db ls u field owner start count := by
  unfold cEnvObs theoryEnvObs cEnvOwner
  rw [envRows_eq db ls]
  rw [cResolveName_eq db field]
  rw [cHaveRange_eq hdb hn ho howner start count]

theorem executor_env_bridge {ctx : ExecCtx} {o : Sealean.C.Source.ExternOracle} {entry : String} {fuel : Nat} {st : WState} {p : Program} {args : List Val} (readEnv : Mem → Option EnvObs) (input : EnvInput) : EnvExecutorBridge readEnv ctx o entry fuel st p args input → ExecutorRefines ctx o entry fuel st p args → SourceEnvRealizes p entry args st.obj.mem readEnv (cEnvObsOf input) := by
  rintro ⟨st', v, hrun, hread, hagree⟩ hrefines
  obtain ⟨r, hCR, hAll, hv⟩ := hrefines st' v hrun
  refine ⟨r, hCR, hAll, ?_⟩
  simp only [obsEnv]
  rw [← hread]
  exact hagree r hCR hAll hv

theorem envObs_numeric_two_sided : ((cEnvObs numericDb [numericLineOwner] "1000" "1000" 100 2).covers = true ∧ (theoryEnvObs numericDb [numericLineOwner] 7 "1000" "1000" 100 2).covers = false) ∧ ((cEnvObs numericDb [numericLineUid] "1000" "1000" 100 2).covers = false ∧ (theoryEnvObs numericDb [numericLineUid] 7 "1000" "1000" 100 2).covers = true) := by
  simp only [cEnvObs, theoryEnvObs]
  exact ⟨⟨numericName_two_sided.1.2.2.1, numericName_two_sided.1.2.2.2⟩,
    ⟨numericName_two_sided.2.2.2.1, numericName_two_sided.2.2.2.2⟩⟩

theorem envObs_no_uniform_correspondence : ¬ (∀ (db : List PwEntry) (ls : List (List Char)) (u : Nat) (field owner : String) (start count : Nat), PwNamesUnique db → owner ∈ (snapOf db u).names → (cEnvObs db ls field owner start count).covers = (theoryEnvObs db ls u field owner start count).covers) := by
  intro h
  apply numericName_no_uniform_correspondence
  intro db ls u owner start count hdb howner
  simpa only [cEnvObs, theoryEnvObs] using h db ls u owner owner start count hdb howner

theorem shippedProgram_no_env : programLookup shippedProgram "subordinate_parse" = none ∧ programLookup shippedProgram "find_range" = none ∧ programLookup shippedProgram "have_range" = none ∧ programLookup shippedProgram "commonio_next" = none ∧ programLookup shippedProgram "getpw_uid_or_nam" = none := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

theorem extern_layer_env : (∀ (m : Mem) (vs : List Val), externExec "getpwnam" m vs = .error .undefinedValue) ∧ (∀ (m : Mem) (vs : List Val), externExec "getpwuid" m vs = .error .undefinedValue) := by
  constructor
  · intro m vs
    simp [externExec, show ("getpwnam" : String) ≠ "memcpy" by decide]
  · intro m vs
    simp [externExec, show ("getpwuid" : String) ≠ "memcpy" by decide]

theorem closure_env_units : ["subordinateio", "xgetpwnam", "xgetpwuid", "commonio"].all (fun u => closureUnits.contains u) = true := by
  decide

/-- An admitted stable delegation snapshot: the passwd database at load and query
time, the loaded delegation lines, the caller's uid and name, the load/query
stability of the passwd snapshot, uniqueness of passwd names, and the caller's
membership in the query snapshot. -/
structure StableDelegationSnapshot where
  loadDb : List PwEntry
  queryDb : List PwEntry
  lines : List (List Char)
  uid : Nat
  owner : String
  stable : queryDb = loadDb
  unique : PwNamesUnique loadDb
  ownerMem : owner ∈ (snapOf queryDb uid).names

/-- The loaded delegation rows the snapshot's file backend scans. -/
def StableDelegationSnapshot.rows (s : StableDelegationSnapshot) : List Delegation :=
  rowsOf s.loadDb s.lines

/-- The caller's identity snapshot at query time. -/
def StableDelegationSnapshot.snap (s : StableDelegationSnapshot) : IdentitySnapshot :=
  snapOf s.queryDb s.uid

/-- The file backend built from the stable snapshot's lookup and rows. -/
def StableDelegationSnapshot.backend (s : StableDelegationSnapshot) : FileBackend :=
  FileBackend.scan s.snap s.rows

/-- A stable snapshot is coherent with its loaded rows. -/
theorem stableSnapshot_coherent (s : StableDelegationSnapshot) :
    SnapshotCoherent s.rows s.snap := by
  simpa [StableDelegationSnapshot.rows, StableDelegationSnapshot.snap, s.stable]
    using snapshotCoherent_rowsOf (db := s.loadDb) (ls := s.lines) (u := s.uid) s.unique

/-- The stable snapshot's lookup answers only stored, snapshot-owned rows. -/
theorem stableSnapshot_lookupSound (s : StableDelegationSnapshot) :
    LookupSound (findRange s.snap s.rows) s.rows s.snap := by
  exact findRange_lookupSound (stableSnapshot_coherent s)

/-- The stable snapshot's lookup answers every snapshot-owned containing row. -/
theorem stableSnapshot_lookupCovers (s : StableDelegationSnapshot) :
    LookupCovers (findRange s.snap s.rows) s.rows s.snap := by
  exact findRange_lookupCovers s.rows s.snap

/-- The selected `have_range` loop is sound at the stable snapshot. -/
theorem stableSnapshot_scan_sound (s : StableDelegationSnapshot) :
    ∀ start stop, scan (findRange s.snap s.rows) s.owner start stop = true →
      ∀ u, start ≤ u → u ≤ stop →
        ∃ d ∈ s.rows, OwnerResolves s.snap d ∧ InRange d.start d.count u := by
  exact scan_sound (findRange_lookupSound (stableSnapshot_coherent s)) s.ownerMem

/-- The selected `have_range` loop is complete at the stable snapshot under
lookup completeness. -/
theorem stableSnapshot_scan_complete (s : StableDelegationSnapshot) :
    ∀ start stop, start ≤ stop →
      (∀ u, start ≤ u → u ≤ stop →
        ∃ d ∈ s.rows, OwnerResolves s.snap d ∧ InRange d.start d.count u) →
      scan (findRange s.snap s.rows) s.owner start stop = true := by
  exact scan_complete (findRange_lookupCovers s.rows s.snap) s.ownerMem

/-- A positive `have_range` answer at the stable snapshot covers the policy
interval. -/
theorem stableSnapshot_haveRange_sound (s : StableDelegationSnapshot)
    {start count : Nat} (h : s.backend.hasRange s.owner start count = true) :
    Covers s.rows s.snap ⟨0, start, count⟩ := by
  have h' : (FileBackend.scan s.snap s.rows).hasRange s.owner start count = true := by
    simpa [StableDelegationSnapshot.backend] using h
  exact scanBackend_covers (stableSnapshot_coherent s) s.ownerMem h'

/-- A nonempty policy interval covered by the stable snapshot's rows is answered
positively by the snapshot's file backend. -/
theorem stableSnapshot_haveRange_complete (s : StableDelegationSnapshot)
    {start count : Nat} (hpos : 0 < count)
    (hcov : Covers s.rows s.snap ⟨0, start, count⟩) :
    s.backend.hasRange s.owner start count = true := by
  have h' : (FileBackend.scan s.snap s.rows).hasRange s.owner start count = true :=
    scanBackend_complete (rows := s.rows) (snap := s.snap) s.ownerMem hpos hcov
  simpa [StableDelegationSnapshot.backend] using h'

/-- The C `have_range` transcription covers through the stable snapshot's file
backend in the admitted non-numeric regime. -/
theorem stableSnapshot_cHaveRange_covers (s : StableDelegationSnapshot)
    (hn : NonNumericNames s.loadDb) (ho : NonNumericOwners s.loadDb s.lines)
    {start count : Nat}
    (h : cHaveRange s.loadDb s.lines s.owner start count = true) :
    Covers s.rows s.snap ⟨0, start, count⟩ := by
  have howner : s.owner ∈ (snapOf s.loadDb s.uid).names := by
    simpa [StableDelegationSnapshot.snap, s.stable] using s.ownerMem
  have heq := cHaveRange_eq (db := s.loadDb) (ls := s.lines) (u := s.uid)
    s.unique hn ho howner start count
  have hscan : (FileBackend.scan (snapOf s.loadDb s.uid) (rowsOf s.loadDb s.lines)).hasRange
      s.owner start count = true := by
    rw [← heq]
    exact h
  have hbackend : s.backend.hasRange s.owner start count = true := by
    simpa [StableDelegationSnapshot.backend, StableDelegationSnapshot.snap,
      StableDelegationSnapshot.rows, s.stable] using hscan
  exact stableSnapshot_haveRange_sound s hbackend

#print axioms envRows_eq
#print axioms envObs_eq
#print axioms executor_env_bridge
#print axioms envObs_numeric_two_sided
#print axioms envObs_no_uniform_correspondence
#print axioms shippedProgram_no_env
#print axioms extern_layer_env
#print axioms closure_env_units

end Sealean.Newuidmap.Bridge
