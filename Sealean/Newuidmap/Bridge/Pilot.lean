/-
The pilot flow bridge: the C-side per-unit executions of `newuidmap`'s flow
composed into the model's flow outcome.

`cPilotFlow` (`Sealean/Newuidmap/RefinementPilot.lean`) is the transcription of
`main`'s mapping flow; `pilot_compose` (`Sealean/Newuidmap/Pilot.lean`) is its
model boundary. This module composes the per-unit C bridges into that flow: the
authorization decision (`Bridge/Authorization.lean`), the serializer's request
bytes (`Bridge/Serialization.lean`), the write request and its `write_full`
boundary (`Bridge/Write.lean`), the conversion pilot's parse result
(`Bridge/Conversion.lean`), and the executor refinement
(`Sealean.C.Source.Admission.Refinement`). It states the flow observable for the
delivery, the parse refusal, the authorization refusal, the row-array allocation
refusal, the buffer allocation failure and the write failure, and pins the
flow-level obstructions that keep a single raw execution of the flow from
existing.

The composition is conditioned: the parse unit's C execution is S0's measured
gap, the serializer's transfer is S3's conditional composition, and the write
body is S4's G1-G3. The raw flow cannot run: the emitted program has none of its
units, two of the flow's externs have no frozen row while all three fault in the
source transition, and S2 measured the executor's frame-sizing fault on
`have_sub_uids` before its backend call. The flow-level facts record those
obstructions instead of assuming them away.
-/
import Sealean.Newuidmap.RefinementPilot
import Sealean.Newuidmap.Bridge.Authorization
import Sealean.Newuidmap.Bridge.Serialization
import Sealean.Newuidmap.Bridge.Write
import Sealean.Newuidmap.Bridge.Conversion
import Sealean.C.Source.Admission.Refinement
import Sealean.C.Source.Program

set_option maxRecDepth 1000000

namespace Sealean.Newuidmap.Bridge

open Sealean Sealean.Newuidmap Sealean.C.Source Sealean.C.Source.Admission

/-! ## The flow's entry shape -/

/-- The flow's shifted argument pair parses to the model's rows: `get_map_ranges`
is the parser's transcription at the entry shape `main` checks. -/
theorem flow_getMapRanges {ranges argc : Int} {is : List RowInputs} {rs : List ParsedRow}
    (hlo : 0 ≤ ranges) (hlen : is.length = ranges.toNat) (hargc : ranges * 3 = argc)
    (hparse : parseRows is = some rs) :
    cGetMapRanges ranges argc is true = some (RowsToC rs) := by
  rw [getMapRanges_refines ranges argc is hlo hlen hargc, hparse]
  rfl

/-- The C flow's verification decision, read through S2's interface: a positive
all-pass decision is the model's accepted row list. -/
theorem flow_verify_of_decision {v : Verifier} {ans : BackendAnswers}
    {rs : List ParsedRow} (hans : BackendAgrees v ans)
    (hdec : cVerifyRangesWith ans v.snap.uid (RowsToC rs) = true) :
    cVerifyRanges v (RowsToC rs) = true ∧ verifyRows v rs = some rs := by
  have hc : cVerifyRanges v (RowsToC rs) = true := by
    rw [← cVerifyRangesWith_eq v ans hans (RowsToC rs)]
    exact hdec
  refine ⟨hc, ?_⟩
  have hsome : (verifyRows v rs).isSome = true := by
    rw [← verifyRanges_refines]
    exact hc
  cases h : verifyRows v rs with
  | none => rw [h] at hsome; simp at hsome
  | some out =>
      have hout : out = rs := (verifyRows_some_iff.mp h).1
      rw [hout]

/-! ## The flow outcomes -/

/-- The delivering flow: the C authorization decision, the executor's serializer
run at the request-bytes observable (S3's transfer), and the full `write_full`
loop reach the model's request and the `write_full` boundary. -/
theorem flow_delivered
    {v : Verifier} {ans : BackendAnswers} {is : List RowInputs} {rs : List ParsedRow}
    (hparse : parseRows is = some rs) (hans : BackendAgrees v ans)
    (hdec : cVerifyRangesWith ans v.snap.uid (RowsToC rs) = true)
    {ranges argc : Int} (hlo : 0 ≤ ranges) (hlen : is.length = ranges.toNat)
    (hargc : ranges * 3 = argc) {m : Mem} (hm : Mem.nextFresh m = true)
    (steps : List WriteStep)
    (hfull : cWriteFull (requestBytes rs).length steps = (0, (requestBytes rs).length))
    {ctx : ExecCtx} {o : ExternOracle} {entry : String} {fuel : Nat} {st : WState}
    {p : Program} {args : List Val} {st' : WState} {sval : Val} {buf : Block}
    (href : ExecutorRefines ctx o entry fuel st p args)
    (hrun : runProgram ctx o entry fuel st args = .ok (st', sval))
    (hval : sval = .int ((requestBytes rs).length : Int))
    (hpayload : execBytesAt st' buf 0 (requestBytes rs).length = requestBytes rs)
    (hagree : ∀ r : SourceResult, CReturns p entry args st.obj.mem r →
      bytesAt r.mem buf 0 (requestBytes rs).length =
        execBytesAt st' buf 0 (requestBytes rs).length)
    {fd : Nat} (env : Env) (dest : Option VarName) (k : Cont) :
    cPilotFlow v ranges argc is true m steps =
        .delivered (RowsToC rs) (requestBytes rs) ∧
      SourceRequestBytes p entry args st.obj.mem buf 0 (RowsToC rs) ∧
      verifyInputs v is = some rs ∧
      ∃ buf' m',
        newuidmapWrite v is m = .request rs buf' m' ∧
        BytesAt m' buf' 0 (requestBytes rs) ∧
        Mem.InitializedRange m' buf' 0 (requestBytes rs).length ∧
        decode (requestBytes rs) = some (RowsToC rs) ∧
        (∀ c ∈ RowsToC rs, Authorized v.rows v.snap (MapRange.ofC c)) ∧
        (writeFullKernel buf' 0 (requestBytes rs).length 0).pre
            [.int (fd : Int), .ptr buf' 0, .int ((requestBytes rs).length : Int)] m' = true ∧
        (writeFullKernel buf' 0 (requestBytes rs).length 0).post
            [.int (fd : Int), .ptr buf' 0, .int ((requestBytes rs).length : Int)]
            m' (.int 0) m' ∧
        Step ⟨env, m',
            .extern (writeFullVerified buf' 0 (requestBytes rs).length 0 (Or.inl rfl))
              [.const (.int (fd : Int)) .i32, .const (.ptr buf' 0) (.ptr .void),
                .const (.int ((requestBytes rs).length : Int)) .u64] dest, k⟩
          (finish (bindDest env dest (.int 0)) m' k) := by
  obtain ⟨hc, -⟩ := flow_verify_of_decision hans hdec
  obtain ⟨hflow, hv, buf, m', hreq, hbytes, hinit, hdec', hauth, hpre, hpost, hstep⟩ :=
    cPilotFlow_delivered_of_verify (v := v) (is := is) (rs := rs) (ranges := ranges)
      (argc := argc) (m := m) (fd := fd) hparse hc hlo hlen hargc hm steps hfull env dest k
  refine ⟨hflow, ?_, hv, buf, m', hreq, hbytes, hinit, hdec', hauth, hpre, hpost, hstep⟩
  exact sourceRequestBytes_of_executor href hrun hval hpayload hagree

/-- The authorization refusal: the C decision is negative, so the flow issues no
request and the model rejects the row list. -/
theorem flow_auth_reject
    {v : Verifier} {ans : BackendAnswers} {is : List RowInputs} {rs : List ParsedRow}
    (hparse : parseRows is = some rs) (hans : BackendAgrees v ans)
    (hdec : cVerifyRangesWith ans v.snap.uid (RowsToC rs) = false)
    {ranges argc : Int} (hlo : 0 ≤ ranges) (hlen : is.length = ranges.toNat)
    (hargc : ranges * 3 = argc) (m : Mem) (steps : List WriteStep) :
    cPilotFlow v ranges argc is true m steps = .noRequest ∧
      verifyInputs v is = none ∧
      newuidmapWrite v is m = .rejected ∧
      ¬ WriteResult.IsRequest (newuidmapWrite v is m) := by
  have hc : cVerifyRanges v (RowsToC rs) = false := by
    rw [← cVerifyRangesWith_eq v ans hans (RowsToC rs)]
    exact hdec
  have hsome : (verifyRows v rs).isSome = false := by
    rw [← verifyRanges_refines v rs]
    exact hc
  have hnone : verifyRows v rs = none := by
    cases hv : verifyRows v rs with
    | none => rfl
    | some x => rw [hv] at hsome; simp at hsome
  have hvi : verifyInputs v is = none := by simp [verifyInputs, hparse, hnone]
  have hget := flow_getMapRanges hlo hlen hargc hparse
  exact ⟨by simp [cPilotFlow, hget, hc], hvi,
    newuidmapWrite_rejected hvi m, writeRequest_rejected hvi m⟩

/-- The parse refusal: the C parser returns none, so the flow issues no request
and the model rejects. -/
theorem flow_parse_reject
    {v : Verifier} {is : List RowInputs} {ranges argc : Int}
    (hlo : 0 ≤ ranges) (hlen : is.length = ranges.toNat) (hargc : ranges * 3 = argc)
    (hparse : parseRows is = none) (m : Mem) (steps : List WriteStep) :
    cPilotFlow v ranges argc is true m steps = .noRequest ∧
      verifyInputs v is = none ∧
      newuidmapWrite v is m = .rejected ∧
      ¬ WriteResult.IsRequest (newuidmapWrite v is m) := by
  have hvi : verifyInputs v is = none := by simp [verifyInputs, hparse]
  obtain ⟨hflow, hrej, hnot⟩ :=
    cPilotFlow_parseReject (v := v) (m := m) hlo hlen hargc hparse steps
  exact ⟨hflow, hvi, hrej, hnot⟩

/-- The row-array allocation refusal: `get_map_ranges`' `calloc` fails, the flow
exits before verification, and no request is issued. -/
theorem flow_row_alloc_reject
    {v : Verifier} {is : List RowInputs} {ranges argc : Int}
    (m : Mem) (steps : List WriteStep) :
    cGetMapRanges ranges argc is false = none ∧
      cPilotFlow v ranges argc is false m steps = .noRequest := by
  exact ⟨getMapRanges_allocFailure ranges argc is, cPilotFlow_mapAllocReject⟩

/-- The buffer allocation failure: the verified request reaches the model's
`xmalloc`, whose heap cannot allocate, and the model's boundary reports the
allocation failure instead of a request. -/
theorem flow_buffer_alloc_failure
    {v : Verifier} {ans : BackendAnswers} {is : List RowInputs} {rs : List ParsedRow}
    (hparse : parseRows is = some rs) (hans : BackendAgrees v ans)
    (hdec : cVerifyRangesWith ans v.snap.uid (RowsToC rs) = true)
    {ranges argc : Int} (hlo : 0 ≤ ranges) (hlen : is.length = ranges.toNat)
    (hargc : ranges * 3 = argc) {m : Mem} (hm : Mem.nextFresh m = false)
    (steps : List WriteStep) :
    cPilotFlow v ranges argc is true m steps = .allocFailure ∧
      newuidmapWrite v is m = .allocFailure ∧
      XmallocExit [.int ((bufSize (RowsToC rs).length : Int))] m ∧
      ¬ WriteResult.IsRequest (newuidmapWrite v is m) := by
  obtain ⟨hc, hrows⟩ := flow_verify_of_decision hans hdec
  have hacc : verifyInputs v is = some rs := by simp [verifyInputs, hparse, hrows]
  have hb : RowsBounded (RowsToC rs) := rowsBounded_toC_of_parseRows hparse
  obtain ⟨hres, hx, hnot⟩ := writeRequest_allocFailure (v := v) hacc hb hm
  have hget := flow_getMapRanges hlo hlen hargc hparse
  exact ⟨by simp [cPilotFlow, hget, hc, hm], hres, hx, hnot⟩

/-- The write failure: the full request reaches `write_full`, whose loop returns
`-1` after a prefix, and the model's boundary carries the `-1` result and the
accepted prefix. -/
theorem flow_write_failure
    {v : Verifier} {ans : BackendAnswers} {is : List RowInputs} {rs : List ParsedRow}
    (hparse : parseRows is = some rs) (hans : BackendAgrees v ans)
    (hdec : cVerifyRangesWith ans v.snap.uid (RowsToC rs) = true)
    {ranges argc : Int} (hlo : 0 ≤ ranges) (hlen : is.length = ranges.toNat)
    (hargc : ranges * 3 = argc) {m : Mem} (hm : Mem.nextFresh m = true)
    (steps : List WriteStep) {written : Nat}
    (hfail : cWriteFull (requestBytes rs).length steps = (-1, written))
    {fd : Nat} (env : Env) (dest : Option VarName) (k : Cont) :
    cPilotFlow v ranges argc is true m steps =
        .writeFailure (RowsToC rs) (requestBytes rs) (-1) ∧
      verifyInputs v is = some rs ∧
      ∃ buf m',
        newuidmapWrite v is m = .request rs buf m' ∧
        (writeFullKernel buf 0 (requestBytes rs).length (-1)).pre
            [.int (fd : Int), .ptr buf 0, .int ((requestBytes rs).length : Int)] m' = true ∧
        (writeFullKernel buf 0 (requestBytes rs).length (-1)).post
            [.int (fd : Int), .ptr buf 0, .int ((requestBytes rs).length : Int)]
            m' (.int (-1)) m' ∧
        Step ⟨env, m',
            .extern (writeFullVerified buf 0 (requestBytes rs).length (-1) (Or.inr rfl))
              [.const (.int (fd : Int)) .i32, .const (.ptr buf 0) (.ptr .void),
                .const (.int ((requestBytes rs).length : Int)) .u64] dest, k⟩
          (finish (bindDest env dest (.int (-1))) m' k) := by
  obtain ⟨hc, hrows⟩ := flow_verify_of_decision hans hdec
  have hacc : verifyInputs v is = some rs := by simp [verifyInputs, hparse, hrows]
  have hb : RowsBounded (RowsToC rs) := rowsBounded_toC_of_parseRows hparse
  have hget := flow_getMapRanges hlo hlen hargc hparse
  have hloop : cLoopEncode 0 (cBufsize (RowsToC rs).length) (RowsToC rs) =
      some ((requestBytes rs).length, requestBytes rs) := by
    rw [cBufsize_eq_bufSize]
    exact writeMapping_refines hparse
  obtain ⟨buf, m', hreq, -⟩ := newuidmapWrite_requested (v := v) hacc hb hm
  obtain ⟨hpre, hpost⟩ := writeRequest_post (fd := fd) hreq (Or.inr rfl)
  refine ⟨by simp [cPilotFlow, hget, hc, hm, hloop, hfail], hacc, buf, m', hreq, hpre,
    hpost, ?_⟩
  exact writeRequest_step (fd := fd) hreq (Or.inr rfl) env dest k

/-! ## The flow-level obstructions -/

/-- The emitted source program carries none of the flow's units, so no source
run of `main` or of any unit the flow composes exists. -/
theorem shippedProgram_no_flow (args : List Val) (m : Mem)
    (r : Sealean.C.Source.SourceResult) :
    Sealean.C.Source.programLookup Sealean.C.Source.shippedProgram "main" = none ∧
      Sealean.C.Source.programLookup Sealean.C.Source.shippedProgram "get_map_ranges" = none ∧
      Sealean.C.Source.programLookup Sealean.C.Source.shippedProgram "verify_ranges" = none ∧
      Sealean.C.Source.programLookup Sealean.C.Source.shippedProgram "write_mapping" = none ∧
      Sealean.C.Source.programLookup Sealean.C.Source.shippedProgram "write_full" = none ∧
      Sealean.C.Source.programLookup Sealean.C.Source.shippedProgram "have_sub_uids" = none ∧
      Sealean.C.Source.programLookup Sealean.C.Source.shippedProgram "seprintf" = none ∧
      ¬ Sealean.C.Source.CReturns Sealean.C.Source.shippedProgram "main" args m r := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨f, hf, -⟩
  have h : Sealean.C.Source.Program.lookup Sealean.C.Source.shippedProgram "main" = none :=
    by decide
  rw [h] at hf
  cases hf

/-- The flow's externs are unrouted: the verifier's `have_sub_uids` and the
serializer's `seprintf` have no frozen row, and the source transition faults on
all three of the flow's library calls, including the parser's `strtoumax`, which
does have a row. -/
theorem flow_externs_unrouted :
    rowOf? "have_sub_uids" = none ∧ rowOf? "seprintf" = none ∧
      (∀ (m : Mem) (vs : List Val), externExec "strtoumax" m vs = .error .undefinedValue) ∧
      (∀ (m : Mem) (vs : List Val), externExec "have_sub_uids" m vs = .error .undefinedValue) ∧
      (∀ (m : Mem) (vs : List Val), externExec "seprintf" m vs = .error .undefinedValue) := by
  refine ⟨?_, ?_, ?_, externExec_haveSubUids, externExec_seprintf⟩
  · decide
  · decide
  · intro m vs
    exact extern_layer_strtoumax.2 "strtoumax" (by decide) m vs

/-- The frame-layout arithmetic behind S2's `outOfBounds` and its repair: the
old packed `openFrame` size 45 is below the `.decl` placement end 48, and the
cursor-aligned layout reserves 48, covering it (`haveSubUids_frame_fits`). -/
theorem haveSubUids_frame_layout :
    32 + (8 + 1 + 4) < alignTo 41 4 + 4 ∧ alignTo 41 4 + 4 = 48 := by
  decide

/-! ## The witnesses -/

/-- The delivering flow at the empty request: the S3 empty-request unit's
executor run supplies `flow_delivered`'s premises, and its delivery conjunct
holds there. -/
theorem flow_delivered_emptyRequest :
    (∃ st' : WState,
        runProgram emptyRequestCtx emptyRequestOracle "emptyRequest" emptyRequestFuel
            emptyRequestState [] = .ok (st', .int ((requestBytes ([] : List ParsedRow)).length : Int)) ∧
          execBytesAt st' 1 0 (requestBytes ([] : List ParsedRow)).length =
            requestBytes ([] : List ParsedRow) ∧
          (∀ r : SourceResult,
            CReturns emptyRequestProg "emptyRequest" [] Mem.empty r →
              bytesAt r.mem 1 0 (requestBytes ([] : List ParsedRow)).length =
                execBytesAt st' 1 0 (requestBytes ([] : List ParsedRow)).length)) ∧
      ExecutorRefines emptyRequestCtx emptyRequestOracle "emptyRequest" emptyRequestFuel
        emptyRequestState emptyRequestProg [] ∧
      cPilotFlow twoRowVerifier 0 0 [] true Mem.empty [] =
          .delivered (RowsToC ([] : List ParsedRow)) (requestBytes []) ∧
      SourceRequestBytes emptyRequestProg "emptyRequest" [] Mem.empty 1 0
        (RowsToC ([] : List ParsedRow)) := by
  have hrun : ∃ st' : WState,
      runProgram emptyRequestCtx emptyRequestOracle "emptyRequest" emptyRequestFuel
        emptyRequestState [] = .ok (st', .int 0) := by
    have h := emptyRequest_run
    cases hr : runProgram emptyRequestCtx emptyRequestOracle "emptyRequest"
        emptyRequestFuel emptyRequestState [] with
    | error e =>
        rw [hr] at h
        cases h
    | ok p =>
        obtain ⟨st', v⟩ := p
        rw [hr] at h
        cases v with
        | undef => cases h
        | ptr b o => cases h
        | int n =>
            change (n == 0) = true at h
            have hn : n = 0 := by simpa using h
            subst hn
            exact ⟨st', rfl⟩
  obtain ⟨st', hrun'⟩ := hrun
  have hans : BackendAgrees twoRowVerifier
      (fun s c => haveSubUids twoRowVerifier.nss twoRowVerifier.file
        twoRowVerifier.owner s c) :=
    fun _ _ => rfl
  have hdec : cVerifyRangesWith
      (fun s c => haveSubUids twoRowVerifier.nss twoRowVerifier.file
        twoRowVerifier.owner s c)
      twoRowVerifier.snap.uid (RowsToC ([] : List ParsedRow)) = true := rfl
  have hreq0 : requestBytes ([] : List ParsedRow) = [] := rfl
  have hfull : cWriteFull (requestBytes ([] : List ParsedRow)).length [] =
      (0, (requestBytes ([] : List ParsedRow)).length) := by
    rw [hreq0]
    simp [cWriteFull, cWriteFullGo]
  obtain ⟨hflow, hsrc, -⟩ := flow_delivered (v := twoRowVerifier)
      (ans := fun s c => haveSubUids twoRowVerifier.nss twoRowVerifier.file
        twoRowVerifier.owner s c)
      (is := ([] : List RowInputs)) (rs := ([] : List ParsedRow))
      (hparse := rfl) hans hdec (ranges := 0) (argc := 0)
      (hlo := by decide) (hlen := by decide) (hargc := by decide)
      (m := Mem.empty) (hm := by decide) (steps := []) hfull
      (ctx := emptyRequestCtx) (o := emptyRequestOracle) (entry := "emptyRequest")
      (fuel := emptyRequestFuel) (st := emptyRequestState) (p := emptyRequestProg)
      (args := []) (st' := st') (sval := .int 0) (buf := 1)
      (href := emptyRequest_refines) (hrun := hrun') (hval := rfl) (hpayload := rfl)
      (hagree := fun r _ => rfl) (fd := 1) (env := fun _ => none) (dest := none)
      (k := .stop)
  exact ⟨⟨st', hrun', rfl, fun r _ => rfl⟩, emptyRequest_refines, hflow, hsrc⟩

/-- The authorization refusal at the gapped store: the S2 interface premise and
the negative decision hold, so `flow_auth_reject`'s outcome is inhabited. -/
theorem flow_auth_reject_gapped :
    BackendAgrees pilotGapped
        (fun s c => haveSubUids pilotGapped.nss pilotGapped.file pilotGapped.owner s c) ∧
      cVerifyRangesWith
          (fun s c => haveSubUids pilotGapped.nss pilotGapped.file pilotGapped.owner s c)
          pilotGapped.snap.uid (RowsToC [⟨300, 300, 3⟩]) = false ∧
      cPilotFlow pilotGapped 1 3 [gapInputs] true Mem.empty [] = .noRequest ∧
      verifyInputs pilotGapped [gapInputs] = none ∧
      newuidmapWrite pilotGapped [gapInputs] Mem.empty = .rejected ∧
      ¬ WriteResult.IsRequest (newuidmapWrite pilotGapped [gapInputs] Mem.empty) := by
  have hans : BackendAgrees pilotGapped
      (fun s c => haveSubUids pilotGapped.nss pilotGapped.file pilotGapped.owner s c) :=
    fun _ _ => rfl
  have hparse : parseRows [gapInputs] = some [⟨300, 300, 3⟩] := by decide
  have hrow : verifyRange pilotGapped (⟨300, 300, 3⟩ : ParsedRow).toMap = false := by
    refine (verifyRange_eq_false_iff _ _).mpr (Or.inr ⟨?_, ?_⟩)
    · rw [show pilotGapped.nss = none from rfl,
          show pilotGapped.file = FileBackend.scan alice gappedRows from rfl,
          show pilotGapped.owner = "alice" from rfl,
          haveSubUids_file]
      exact pilot_scan_gapped
    · intro h
      rw [show pilotGapped.snap = alice from rfl] at h
      exact absurd h.2 (by decide)
  have htrue : verifyRows pilotGapped [⟨300, 300, 3⟩] = none :=
    verifyRows_none_iff.mpr ⟨⟨300, 300, 3⟩, by simp, hrow⟩
  have hdec : cVerifyRangesWith
      (fun s c => haveSubUids pilotGapped.nss pilotGapped.file pilotGapped.owner s c)
      pilotGapped.snap.uid (RowsToC [⟨300, 300, 3⟩]) = false := by
    rw [cVerifyRangesWith_eq pilotGapped _ hans,
      verifyRanges_refines pilotGapped [⟨300, 300, 3⟩], htrue]
    rfl
  obtain ⟨hflow, hvi, hrej, hnot⟩ :=
    flow_auth_reject (v := pilotGapped)
      (ans := fun s c => haveSubUids pilotGapped.nss pilotGapped.file pilotGapped.owner s c)
      (is := [gapInputs]) (rs := [⟨300, 300, 3⟩]) hparse hans hdec
      (ranges := 1) (argc := 3) (hlo := by decide) (hlen := by decide) (hargc := by decide)
      (m := Mem.empty) (steps := [])
  exact ⟨hans, hdec, hflow, hvi, hrej, hnot⟩

/-- The buffer allocation failure on a heap whose allocator cannot allocate: the
request-formation premises hold and `flow_buffer_alloc_failure`'s outcome is
inhabited. -/
theorem flow_buffer_alloc_failure_occupiedHeap :
    BackendAgrees twoRowVerifier
        (fun s c => haveSubUids twoRowVerifier.nss twoRowVerifier.file
          twoRowVerifier.owner s c) ∧
      cVerifyRangesWith
          (fun s c => haveSubUids twoRowVerifier.nss twoRowVerifier.file
            twoRowVerifier.owner s c)
          twoRowVerifier.snap.uid (RowsToC [parsedRow100, parsedRow102]) = true ∧
      Mem.nextFresh occupiedHeap = false ∧
      cPilotFlow twoRowVerifier 2 6 [row100, row102] true occupiedHeap [] =
        .allocFailure ∧
      newuidmapWrite twoRowVerifier [row100, row102] occupiedHeap = .allocFailure ∧
      XmallocExit [.int ((bufSize 2 : Nat) : Int)] occupiedHeap ∧
      ¬ WriteResult.IsRequest
        (newuidmapWrite twoRowVerifier [row100, row102] occupiedHeap) := by
  have hans : BackendAgrees twoRowVerifier
      (fun s c => haveSubUids twoRowVerifier.nss twoRowVerifier.file
        twoRowVerifier.owner s c) :=
    fun _ _ => rfl
  have hparse : parseRows [row100, row102] = some [parsedRow100, parsedRow102] := by
    decide
  have hv : verifyInputs twoRowVerifier [row100, row102] =
      some [parsedRow100, parsedRow102] := by decide
  have hvr : verifyRows twoRowVerifier [parsedRow100, parsedRow102] =
      some [parsedRow100, parsedRow102] := by
    refine verifyRows_some_iff.mpr ⟨rfl, ?_⟩
    intro r hr
    exact (verifyInputs_some_iff.mp hv).2 r hr
  have hdec : cVerifyRangesWith
      (fun s c => haveSubUids twoRowVerifier.nss twoRowVerifier.file
        twoRowVerifier.owner s c)
      twoRowVerifier.snap.uid (RowsToC [parsedRow100, parsedRow102]) = true := by
    rw [cVerifyRangesWith_eq twoRowVerifier _ hans,
      verifyRanges_refines twoRowVerifier [parsedRow100, parsedRow102], hvr]
    rfl
  have hm : Mem.nextFresh occupiedHeap = false := by decide
  have h := flow_buffer_alloc_failure (v := twoRowVerifier)
      (ans := fun s c => haveSubUids twoRowVerifier.nss twoRowVerifier.file
        twoRowVerifier.owner s c)
      (is := [row100, row102]) (rs := [parsedRow100, parsedRow102])
      hparse hans hdec (ranges := 2) (argc := 6) (hlo := by decide) (hlen := by decide)
      (hargc := by decide) (m := occupiedHeap) hm (steps := [])
  exact ⟨hans, hdec, hm, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

end Sealean.Newuidmap.Bridge
