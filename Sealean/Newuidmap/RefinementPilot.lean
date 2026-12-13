/-
The pilot flow: `newuidmap`'s `main` path from argv and the resolved caller
through the verifier and serializer to the `write_full` boundary.

`cPilotFlow` transcribes the call order of `main`: `get_map_ranges` on the
shifted argument pair, `verify_ranges` over the parsed rows, the `calloc_T`
row-array and `bufSize` buffer allocations, the `%lu %lu %lu` serializer loop,
and the instrumented `write_full`. Its four outcomes are the flow's observable:
no request, an allocation failure, a write failure carrying the serializer's
own bytes and the C result, and a delivery carrying those bytes. The delivery
statements tie the carried bytes to the request the model's `writeMapping`
issues, so the flow reaches `pilot_compose`'s `write_full` step with the
verified rows, the request bytes and the per-row authorization at the store's
own rows. The refusals and the allocation and write failures are stated at the
same flow, including the row-array allocation that has no model counterpart.

The C side is the transcription of `Sealean.Newuidmap.Refinement`; the
correspondence of these transcriptions to the admitted typed IR bodies is a
trusted-transcription boundary checked structurally, not proof evidence.
-/

import Sealean.Newuidmap.Refinement
import Sealean.Newuidmap.Pilot
import Init.Omega

namespace Sealean.Newuidmap

/-! ## The resolved caller -/

/-- The fields of the caller's password entry the flow's verifier context reads:
the name and the uid. -/
structure CallerPasswd where
  name : String
  uid : Nat
deriving DecidableEq, Repr

def callerSnapshot (pw : CallerPasswd) : IdentitySnapshot :=
  { uid := pw.uid, names := [pw.name] }

theorem callerSnapshot_uid (pw : CallerPasswd) :
    (callerSnapshot pw).uid = pw.uid := rfl

theorem callerSnapshot_name (pw : CallerPasswd) :
    pw.name ∈ (callerSnapshot pw).names := by simp [callerSnapshot]

/-! ## `get_my_pwent` -/

/-- `get_my_pwent`'s fallback order: `getlogin` → `xgetpwnam` (accepted only if
the entry's uid is the real uid) → `xgetpwuid(ruid)`. -/
def cGetMyPwent (login : Option String)
    (byName : String → Option CallerPasswd) (byUid : Nat → Option CallerPasswd)
    (ruid : Nat) : Option CallerPasswd :=
  match login with
  | none => byUid ruid
  | some cp =>
      if cp = "" then byUid ruid
      else
        match byName cp with
        | none => byUid ruid
        | some pw => if pw.uid = ruid then some pw else byUid ruid

theorem cGetMyPwent_none_iff {login : Option String}
    {byName : String → Option CallerPasswd} {byUid : Nat → Option CallerPasswd} {ruid : Nat} :
    cGetMyPwent login byName byUid ruid = none ↔
      byUid ruid = none ∧
        ∀ (cp : String) (pw : CallerPasswd),
          login = some cp → cp ≠ "" → byName cp = some pw → pw.uid ≠ ruid := by
  constructor
  · intro h
    cases login with
    | none =>
        simp only [cGetMyPwent] at h
        exact ⟨h, fun cp _ hlogin => by simp at hlogin⟩
    | some c =>
        by_cases hc : c = ""
        · simp only [cGetMyPwent, ite_eq_left hc] at h
          refine ⟨h, ?_⟩
          intro cp pw hlogin hne _
          obtain rfl := Option.some.inj hlogin
          exact absurd hc hne
        · simp only [cGetMyPwent, ite_eq_right hc] at h
          cases hbn : byName c with
          | none =>
              simp only [hbn] at h
              refine ⟨h, ?_⟩
              intro cp pw hlogin _ hq
              obtain rfl := Option.some.inj hlogin
              rw [hbn] at hq
              cases hq
          | some q =>
              by_cases hq : q.uid = ruid
              · simp only [hbn, ite_eq_left hq] at h
                cases h
              · simp only [hbn, ite_eq_right hq] at h
                refine ⟨h, ?_⟩
                intro cp pw hlogin _ hq'
                obtain rfl := Option.some.inj hlogin
                rw [hbn] at hq'
                obtain rfl := Option.some.inj hq'
                exact hq
  · rintro ⟨hby, hall⟩
    cases login with
    | none => simpa [cGetMyPwent] using hby
    | some c =>
        by_cases hc : c = ""
        · simpa [cGetMyPwent, hc] using hby
        · cases hbn : byName c with
          | none => simpa [cGetMyPwent, hc, hbn] using hby
          | some q =>
              have hq : q.uid ≠ ruid := hall c q rfl hc hbn
              simp [cGetMyPwent, hc, hbn, hq, hby]

theorem cGetMyPwent_uid {login : Option String}
    {byName : String → Option CallerPasswd} {byUid : Nat → Option CallerPasswd} {ruid : Nat}
    (hby : ∀ (u : Nat) (p : CallerPasswd), byUid u = some p → p.uid = u)
    {pw : CallerPasswd} (h : cGetMyPwent login byName byUid ruid = some pw) :
    pw.uid = ruid := by
  cases login with
  | none =>
      simp only [cGetMyPwent] at h
      exact hby ruid pw h
  | some c =>
      by_cases hc : c = ""
      · simp only [cGetMyPwent, ite_eq_left hc] at h
        exact hby ruid pw h
      · simp only [cGetMyPwent, ite_eq_right hc] at h
        cases hbn : byName c with
        | none =>
            simp only [hbn] at h
            exact hby ruid pw h
        | some q =>
            simp only [hbn] at h
            by_cases hq : q.uid = ruid
            · simp only [ite_eq_left hq] at h
              obtain rfl := Option.some.inj h
              exact hq
            · simp only [ite_eq_right hq] at h
              exact hby ruid pw h

theorem cGetMyPwent_caller {login : Option String}
    {byName : String → Option CallerPasswd} {byUid : Nat → Option CallerPasswd} {ruid : Nat}
    (hby : ∀ (u : Nat) (p : CallerPasswd), byUid u = some p → p.uid = u)
    {pw : CallerPasswd} (h : cGetMyPwent login byName byUid ruid = some pw) :
    (callerSnapshot pw).uid = ruid ∧ pw.name ∈ (callerSnapshot pw).names :=
  ⟨cGetMyPwent_uid hby h, callerSnapshot_name pw⟩

/-! ## The entry's range count -/

/-- `ranges = ((argc - 2) + 2) / 3` as written at the call site. -/
def cRangeCount (argc : Int) : Int := ((argc - 2) + 2) / 3

theorem cRangeCount_eq (argc : Int) : cRangeCount argc = argc / 3 := by
  unfold cRangeCount
  rw [show (argc - 2) + 2 = argc by omega]

theorem cRangeCount_shape {argc : Int} (h2 : 2 ≤ argc) (hmod : argc % 3 = 2) :
    cRangeCount argc * 3 = argc - 2 ∧ 0 ≤ cRangeCount argc := by
  have hc : cRangeCount argc = argc / 3 := cRangeCount_eq argc
  constructor <;> omega

theorem cRangeCount_reject {argc : Int} (hmod : argc % 3 ≠ 2) :
    cRangeCount argc * 3 ≠ argc - 2 := by
  have hc : cRangeCount argc = argc / 3 := by simp [cRangeCount]
  rw [hc]; omega

theorem cRangeCount_of_shape {argc n : Nat} (h : argc = 2 + 3 * n) :
    cRangeCount (argc : Int) = (n : Int) ∧
      (cRangeCount (argc : Int)).toNat = n ∧
      cRangeCount (argc : Int) * 3 = (argc : Int) - 2 := by
  subst h
  have hcast : ((2 + 3 * n : Nat) : Int) = 2 + 3 * (n : Int) := by omega
  have hdiv : cRangeCount ((2 + 3 * n : Nat) : Int) = (n : Int) := by
    rw [cRangeCount_eq, hcast]
    omega
  refine ⟨hdiv, ?_, ?_⟩
  · rw [hdiv]; simp
  · rw [hdiv]; omega

theorem cGetMapRanges_entry_reject {argc : Int} (argv : List RowInputs) (fresh : Bool)
    (h : argc < 2 ∨ argc % 3 ≠ 2) :
    cGetMapRanges (cRangeCount argc) (argc - 2) argv fresh = none := by
  rcases h with hlt | hmod
  · exact getMapRanges_negative _ _ _ _ (Or.inr (by omega))
  · have hc : cRangeCount argc = argc / 3 := cRangeCount_eq argc
    exact getMapRanges_argc_reject _ _ _ _ (by omega)

theorem cEntry_readShape {argcC : Nat} {argv : List RowInputs}
    (h : argcC = 2 + 3 * argv.length) :
    0 ≤ cRangeCount (argcC : Int) ∧
      argv.length = (cRangeCount (argcC : Int)).toNat ∧
      cRangeCount (argcC : Int) * 3 = (argcC : Int) - 2 := by
  obtain ⟨h1, h2, h3⟩ := cRangeCount_of_shape (n := argv.length) h
  refine ⟨?_, ?_, h3⟩
  · rw [h1]; simp
  · rw [← h2]

/-! ## The flow -/

/-- The flow's observable in model terms. -/
inductive FlowOutcome where
  | noRequest
  | allocFailure
  | writeFailure (rows : List CMapRange) (bytes : List UInt8) (res : Int)
  | delivered (rows : List CMapRange) (bytes : List UInt8)
deriving DecidableEq, Repr

/-- `main`'s mapping flow on the shifted mapping arguments (`argc` is the C
call's `argc - 2` and `argv` is `argv + 2`): `get_map_ranges`, `verify_ranges`,
the row-array and buffer allocations, the serializer loop and `write_full`. -/
def cPilotFlow (v : Verifier) (ranges argc : Int) (argv : List RowInputs)
    (mappingsFresh : Bool) (m : Mem) (steps : List WriteStep) : FlowOutcome :=
  match cGetMapRanges ranges argc argv mappingsFresh with
  | none => .noRequest
  | some rows =>
      if cVerifyRanges v rows then
        if Mem.nextFresh m then
          match cLoopEncode 0 (cBufsize rows.length) rows with
          | none => .noRequest
          | some (nbytes, bs) =>
              if (cWriteFull nbytes steps).1 = 0 then .delivered rows bs
              else .writeFailure rows bs (cWriteFull nbytes steps).1
        else .allocFailure
      else .noRequest

theorem cLoopEncode_rows {pos limit q : Nat} {rows : List CMapRange} {bs : List UInt8}
    (h : cLoopEncode pos limit rows = some (q, bs)) :
    bs = cEncode rows ∧ q = pos + bs.length := by
  induction rows generalizing pos q bs with
  | nil =>
      simp only [cLoopEncode, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [cEncode]
  | cons r rs ih =>
      have hsep : ∀ pos', cSeprintfStep pos limit r = some pos' →
          pos' = pos + (cEncodeRow r).length := by
        intro pos' hs
        unfold cSeprintfStep at hs
        split at hs
        · simp only [Option.some.injEq] at hs
          omega
        · simp at hs
      simp only [cLoopEncode] at h
      cases hs : cSeprintfStep pos limit r with
      | none => simp only [hs] at h; simp at h
      | some pos' =>
          simp only [hs] at h
          cases hr : cLoopEncode pos' limit rs with
          | none => simp only [hr] at h; simp at h
          | some p =>
              obtain ⟨q', bs'⟩ := p
              simp only [hr] at h
              obtain ⟨hbs', hq'⟩ := ih hr
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨hq, hbs⟩ := h
              subst hq
              refine ⟨?_, ?_⟩
              · rw [← hbs, hbs', cEncode]
              · rw [← hbs, hq', hsep pos' hs, List.length_append, hbs']
                omega

/-! ## Delivery -/

theorem cPilotFlow_delivered_of_verify {v : Verifier} {is : List RowInputs}
    {rs : List ParsedRow} (hparse : parseRows is = some rs)
    (hcheck : cVerifyRanges v (RowsToC rs) = true)
    {ranges argc : Int} (hlo : 0 ≤ ranges) (hlen : is.length = ranges.toNat)
    (hargc : ranges * 3 = argc) {m : Mem} (hm : Mem.nextFresh m = true)
    (steps : List WriteStep)
    (hfull : cWriteFull (requestBytes rs).length steps = (0, (requestBytes rs).length))
    {fd : Nat} (env : Env) (dest : Option VarName) (k : Cont) :
    cPilotFlow v ranges argc is true m steps =
        .delivered (RowsToC rs) (requestBytes rs) ∧
      verifyInputs v is = some rs ∧
      ∃ buf m',
        newuidmapWrite v is m = .request rs buf m' ∧
        BytesAt m' buf 0 (requestBytes rs) ∧
        Mem.InitializedRange m' buf 0 (requestBytes rs).length ∧
        decode (requestBytes rs) = some (RowsToC rs) ∧
        (∀ c ∈ RowsToC rs, Authorized v.rows v.snap (MapRange.ofC c)) ∧
        (writeFullKernel buf 0 (requestBytes rs).length 0).pre
            [.int (fd : Int), .ptr buf 0, .int ((requestBytes rs).length : Int)] m' = true ∧
        (writeFullKernel buf 0 (requestBytes rs).length 0).post
            [.int (fd : Int), .ptr buf 0, .int ((requestBytes rs).length : Int)]
            m' (.int 0) m' ∧
        Step ⟨env, m',
            .extern (writeFullVerified buf 0 (requestBytes rs).length 0 (Or.inl rfl))
              [.const (.int (fd : Int)) .i32, .const (.ptr buf 0) (.ptr .void),
                .const (.int ((requestBytes rs).length : Int)) .u64] dest, k⟩
          (finish (bindDest env dest (.int 0)) m' k) := by
  have hv : verifyInputs v is = some rs := by
    have hsome : (verifyRows v rs).isSome = true := by
      rw [← verifyRanges_refines]
      exact hcheck
    cases hvr : verifyRows v rs with
    | none => rw [hvr] at hsome; simp at hsome
    | some out =>
        obtain ⟨hout, -⟩ := verifyRows_some_iff.mp hvr
        simp only [verifyInputs, hparse]
        rw [hvr, hout]
  have hg : cGetMapRanges ranges argc is true = some (RowsToC rs) := by
    rw [getMapRanges_refines ranges argc is hlo hlen hargc, hparse]
    rfl
  have hw : cLoopEncode 0 (cBufsize (RowsToC rs).length) (RowsToC rs) =
      some ((requestBytes rs).length, requestBytes rs) := by
    rw [cBufsize_eq_bufSize]
    exact writeMapping_refines hparse
  have hflow : cPilotFlow v ranges argc is true m steps =
      .delivered (RowsToC rs) (requestBytes rs) := by
    simp [cPilotFlow, hg, hcheck, hm, hw, hfull]
  refine ⟨hflow, hv, ?_⟩
  obtain ⟨buf, m', hreq, hbytes, hinit, hdec, hauth, hpre, hpost⟩ :=
    pilot_accepted_request (v := v) hv hm (fd := fd)
  exact ⟨buf, m', hreq, hbytes, hinit, hdec, hauth, hpre, hpost,
    writeRequest_step (fd := fd) hreq (Or.inl rfl) env dest k⟩

theorem cPilotFlow_delivered {snap : IdentitySnapshot} {rows : List Delegation}
    {owner : String} (hcoh : SnapshotCoherent rows snap) (howner : owner ∈ snap.names)
    {is : List RowInputs} {rs : List ParsedRow} (hparse : parseRows is = some rs)
    (hgrant : ∀ r ∈ rs, (FileBackend.scan snap rows).hasRange owner r.lower r.count = true)
    {ranges argc : Int} (hlo : 0 ≤ ranges) (hlen : is.length = ranges.toNat)
    (hargc : ranges * 3 = argc) {m : Mem} (hm : Mem.nextFresh m = true)
    (steps : List WriteStep)
    (hfull : cWriteFull (requestBytes rs).length steps = (0, (requestBytes rs).length))
    {fd : Nat} (env : Env) (dest : Option VarName) (k : Cont) :
    cPilotFlow (pilotVerifier snap rows owner hcoh howner) ranges argc is true m steps =
        .delivered (RowsToC rs) (requestBytes rs) ∧
      verifyInputs (pilotVerifier snap rows owner hcoh howner) is = some rs ∧
      ∃ buf m',
        newuidmapWrite (pilotVerifier snap rows owner hcoh howner) is m = .request rs buf m' ∧
        BytesAt m' buf 0 (requestBytes rs) ∧
        Mem.InitializedRange m' buf 0 (requestBytes rs).length ∧
        decode (requestBytes rs) = some (RowsToC rs) ∧
        (∀ c ∈ RowsToC rs, Authorized rows snap (MapRange.ofC c)) ∧
        (writeFullKernel buf 0 (requestBytes rs).length 0).pre
            [.int (fd : Int), .ptr buf 0, .int ((requestBytes rs).length : Int)] m' = true ∧
        (writeFullKernel buf 0 (requestBytes rs).length 0).post
            [.int (fd : Int), .ptr buf 0, .int ((requestBytes rs).length : Int)]
            m' (.int 0) m' ∧
        Step ⟨env, m',
            .extern (writeFullVerified buf 0 (requestBytes rs).length 0 (Or.inl rfl))
              [.const (.int (fd : Int)) .i32, .const (.ptr buf 0) (.ptr .void),
                .const (.int ((requestBytes rs).length : Int)) .u64] dest, k⟩
          (finish (bindDest env dest (.int 0)) m' k) := by
  have hacc : verifyInputs (pilotVerifier snap rows owner hcoh howner) is = some rs :=
    pilot_inputs_of_scan (snap := snap) (rows := rows) (owner := owner)
      (hcoh := hcoh) (howner := howner) (is := is) (rs := rs) hparse hgrant
  have hcheck : cVerifyRanges (pilotVerifier snap rows owner hcoh howner) (RowsToC rs) = true := by
    have hv := hacc
    simp only [verifyInputs, hparse] at hv
    rw [verifyRanges_refines, hv]
    rfl
  obtain ⟨hflow, hv, buf, m', hreq, hbytes, hinit, hdec, hauth, hpre, hpost, hstep⟩ :=
    cPilotFlow_delivered_of_verify (v := pilotVerifier snap rows owner hcoh howner)
      hparse hcheck hlo hlen hargc hm steps hfull env dest k
  obtain ⟨hrows, hsnap, -, -⟩ := pilotVerifier_fields snap rows owner hcoh howner
  refine ⟨hflow, hv, buf, m', hreq, hbytes, hinit, hdec, ?_, hpre, hpost, hstep⟩
  intro c hc
  have h := hauth c hc
  rwa [hrows, hsnap] at h

/-! ## Refusals and failures -/

theorem cPilotFlow_parseReject {v : Verifier} {is : List RowInputs} {m : Mem}
    {ranges argc : Int} (hlo : 0 ≤ ranges) (hlen : is.length = ranges.toNat)
    (hargc : ranges * 3 = argc) (hM : parseRows is = none) (steps : List WriteStep) :
    cPilotFlow v ranges argc is true m steps = .noRequest ∧
      newuidmapWrite v is m = .rejected ∧
      ¬ WriteResult.IsRequest (newuidmapWrite v is m) := by
  have hget : cGetMapRanges ranges argc is true = none := by
    rw [getMapRanges_refines ranges argc is hlo hlen hargc, hM]
    rfl
  have hnone : verifyInputs v is = none := by simp [verifyInputs, hM]
  exact ⟨by simp [cPilotFlow, hget], newuidmapWrite_rejected hnone m,
    writeRequest_rejected hnone m⟩

theorem cPilotFlow_verifyReject {v : Verifier} {is : List RowInputs} {rs : List ParsedRow}
    {ranges argc : Int} (hparse : parseRows is = some rs)
    (hcheck : cVerifyRanges v (RowsToC rs) = false)
    (hlo : 0 ≤ ranges) (hlen : is.length = ranges.toNat) (hargc : ranges * 3 = argc)
    (m : Mem) (steps : List WriteStep) :
    cPilotFlow v ranges argc is true m steps = .noRequest ∧
      newuidmapWrite v is m = .rejected ∧
      ¬ WriteResult.IsRequest (newuidmapWrite v is m) := by
  have hget : cGetMapRanges ranges argc is true = some (RowsToC rs) := by
    rw [getMapRanges_refines ranges argc is hlo hlen hargc, hparse]
    rfl
  obtain ⟨hrej, hnot⟩ := verifyRanges_rejected hparse hcheck m
  exact ⟨by simp [cPilotFlow, hget, hcheck], hrej, hnot⟩

theorem cPilotFlow_scanReject {snap : IdentitySnapshot} {rows : List Delegation}
    {owner : String} (hcoh : SnapshotCoherent rows snap) (howner : owner ∈ snap.names)
    {is : List RowInputs} {rs : List ParsedRow} (hparse : parseRows is = some rs)
    (hmiss : ∃ r ∈ rs,
      (FileBackend.scan snap rows).hasRange owner r.lower r.count = false ∧
        ¬ (r.count = 1 ∧ r.lower = snap.uid))
    {ranges argc : Int} (hlo : 0 ≤ ranges) (hlen : is.length = ranges.toNat)
    (hargc : ranges * 3 = argc) (m : Mem) (steps : List WriteStep) :
    cPilotFlow (pilotVerifier snap rows owner hcoh howner) ranges argc is true m steps
        = .noRequest ∧
      newuidmapWrite (pilotVerifier snap rows owner hcoh howner) is m = .rejected ∧
      ¬ WriteResult.IsRequest
        (newuidmapWrite (pilotVerifier snap rows owner hcoh howner) is m) := by
  obtain ⟨r, hr, hfalse, hself⟩ := hmiss
  obtain ⟨-, hsnap', hfile, hnss⟩ := pilotVerifier_fields snap rows owner hcoh howner
  have howner' : (pilotVerifier snap rows owner hcoh howner).owner = owner := rfl
  have hrow : verifyRange (pilotVerifier snap rows owner hcoh howner) r.toMap = false := by
    refine (verifyRange_eq_false_iff _ _).mpr (Or.inr ⟨?_, ?_⟩)
    · rw [hnss, hfile, howner', haveSubUids_file]
      exact hfalse
    · intro h
      rw [hsnap'] at h
      exact hself ⟨h.1, h.2⟩
  have hnone : verifyRows (pilotVerifier snap rows owner hcoh howner) rs = none :=
    verifyRows_none_iff.mpr ⟨r, hr, hrow⟩
  have hcheck : cVerifyRanges (pilotVerifier snap rows owner hcoh howner) (RowsToC rs) = false := by
    rw [verifyRanges_refines, hnone]
    rfl
  have hget : cGetMapRanges ranges argc is true = some (RowsToC rs) := by
    rw [getMapRanges_refines ranges argc is hlo hlen hargc, hparse]
    rfl
  obtain ⟨hrej, hnot⟩ := verifyRanges_rejected hparse hcheck m
  exact ⟨by simp [cPilotFlow, hget, hcheck], hrej, hnot⟩

theorem cPilotFlow_mapAllocReject {v : Verifier} {is : List RowInputs}
    {ranges argc : Int} {m : Mem} {steps : List WriteStep} :
    cPilotFlow v ranges argc is false m steps = .noRequest := by
  simp [cPilotFlow, getMapRanges_allocFailure]

theorem cPilotFlow_allocFailure {snap : IdentitySnapshot} {rows : List Delegation}
    {owner : String} (hcoh : SnapshotCoherent rows snap) (howner : owner ∈ snap.names)
    {is : List RowInputs} {rs : List ParsedRow} (hparse : parseRows is = some rs)
    (hgrant : ∀ r ∈ rs, (FileBackend.scan snap rows).hasRange owner r.lower r.count = true)
    {ranges argc : Int} (hlo : 0 ≤ ranges) (hlen : is.length = ranges.toNat)
    (hargc : ranges * 3 = argc) {m : Mem} (hm : Mem.nextFresh m = false)
    (steps : List WriteStep) :
    cPilotFlow (pilotVerifier snap rows owner hcoh howner) ranges argc is true m steps
        = .allocFailure ∧
      newuidmapWrite (pilotVerifier snap rows owner hcoh howner) is m = .allocFailure ∧
      XmallocExit [.int ((bufSize (RowsToC rs).length : Int))] m ∧
      ¬ WriteResult.IsRequest
        (newuidmapWrite (pilotVerifier snap rows owner hcoh howner) is m) := by
  have hacc : verifyInputs (pilotVerifier snap rows owner hcoh howner) is = some rs :=
    pilot_inputs_of_scan hcoh howner hparse hgrant
  have hb : RowsBounded (RowsToC rs) := rowsBounded_toC_of_parseRows hparse
  have hcheck : cVerifyRanges (pilotVerifier snap rows owner hcoh howner) (RowsToC rs) = true := by
    have hv := hacc
    simp only [verifyInputs, hparse] at hv
    rw [verifyRanges_refines, hv]
    rfl
  have hget : cGetMapRanges ranges argc is true = some (RowsToC rs) := by
    rw [getMapRanges_refines ranges argc is hlo hlen hargc, hparse]
    rfl
  obtain ⟨hres, hx, hnot⟩ :=
    writeRequest_allocFailure (v := pilotVerifier snap rows owner hcoh howner) hacc hb hm
  refine ⟨by simp [cPilotFlow, hget, hcheck, hm], hres, ?_, hnot⟩
  simpa [cBufsize_eq_bufSize] using hx

theorem cPilotFlow_writeFailure {snap : IdentitySnapshot} {rows : List Delegation}
    {owner : String} (hcoh : SnapshotCoherent rows snap) (howner : owner ∈ snap.names)
    {is : List RowInputs} {rs : List ParsedRow} (hparse : parseRows is = some rs)
    (hgrant : ∀ r ∈ rs, (FileBackend.scan snap rows).hasRange owner r.lower r.count = true)
    {ranges argc : Int} (hlo : 0 ≤ ranges) (hlen : is.length = ranges.toNat)
    (hargc : ranges * 3 = argc) {m : Mem} (hm : Mem.nextFresh m = true)
    (steps : List WriteStep) {written : Nat}
    (hfail : cWriteFull (requestBytes rs).length steps = (-1, written))
    {fd : Nat} (env : Env) (dest : Option VarName) (k : Cont) :
    cPilotFlow (pilotVerifier snap rows owner hcoh howner) ranges argc is true m steps
        = .writeFailure (RowsToC rs) (requestBytes rs) (-1) ∧
      ∃ buf m',
        newuidmapWrite (pilotVerifier snap rows owner hcoh howner) is m = .request rs buf m' ∧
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
  have hacc : verifyInputs (pilotVerifier snap rows owner hcoh howner) is = some rs :=
    pilot_inputs_of_scan hcoh howner hparse hgrant
  have hb : RowsBounded (RowsToC rs) := rowsBounded_toC_of_parseRows hparse
  have hcheck : cVerifyRanges (pilotVerifier snap rows owner hcoh howner) (RowsToC rs) = true := by
    have hv := hacc
    simp only [verifyInputs, hparse] at hv
    rw [verifyRanges_refines, hv]
    rfl
  have hget : cGetMapRanges ranges argc is true = some (RowsToC rs) := by
    rw [getMapRanges_refines ranges argc is hlo hlen hargc, hparse]
    rfl
  have hloop : cLoopEncode 0 (cBufsize (RowsToC rs).length) (RowsToC rs) =
      some ((requestBytes rs).length, requestBytes rs) := by
    rw [cBufsize_eq_bufSize]
    exact writeMapping_refines hparse
  obtain ⟨buf, m', hreq, -⟩ := newuidmapWrite_requested hacc hb hm
  obtain ⟨hpre, hpost⟩ := writeRequest_post (fd := fd) hreq (Or.inr rfl)
  refine ⟨?_, buf, m', hreq, hpre, hpost,
    writeRequest_step (fd := fd) hreq (Or.inr rfl) env dest k⟩
  simp [cPilotFlow, hget, hcheck, hm, hloop, hfail]

/-! ## The three witnesses -/

theorem pilotFlow_write_witness :
    cPilotFlow pilotTwoRow 2 6 [row100, row102] true Mem.empty
        [.wrote (requestBytes [parsedRow100, parsedRow102]).length]
      = .delivered (RowsToC [parsedRow100, parsedRow102])
          (requestBytes [parsedRow100, parsedRow102]) ∧
    ∃ buf m',
      newuidmapWrite pilotTwoRow [row100, row102] Mem.empty =
          .request [parsedRow100, parsedRow102] buf m' ∧
      BytesAt m' buf 0 (requestBytes [parsedRow100, parsedRow102]) ∧
      Mem.InitializedRange m' buf 0 (requestBytes [parsedRow100, parsedRow102]).length ∧
      decode (requestBytes [parsedRow100, parsedRow102]) =
        some (RowsToC [parsedRow100, parsedRow102]) ∧
      (∀ c ∈ RowsToC [parsedRow100, parsedRow102],
        Authorized coverRows alice (MapRange.ofC c)) ∧
      (writeFullKernel buf 0 (requestBytes [parsedRow100, parsedRow102]).length 0).pre
          [.int (1 : Int), .ptr buf 0,
            .int ((requestBytes [parsedRow100, parsedRow102]).length : Int)] m' = true ∧
      (writeFullKernel buf 0 (requestBytes [parsedRow100, parsedRow102]).length 0).post
          [.int (1 : Int), .ptr buf 0,
            .int ((requestBytes [parsedRow100, parsedRow102]).length : Int)]
          m' (.int 0) m' ∧
      Step ⟨fun _ => none, m',
          .extern (writeFullVerified buf 0
              (requestBytes [parsedRow100, parsedRow102]).length 0 (Or.inl rfl))
            [.const (.int (1 : Int)) .i32, .const (.ptr buf 0) (.ptr .void),
              .const (.int ((requestBytes [parsedRow100, parsedRow102]).length : Int)) .u64]
            none, .stop⟩
        (finish (bindDest (fun _ => none) none (.int 0)) m' .stop) := by
  have h := cPilotFlow_delivered (snap := alice) (rows := coverRows) (owner := "alice")
    (hcoh := pilot_coverRows_coherent) (howner := by decide)
    (is := [row100, row102]) (rs := [parsedRow100, parsedRow102])
    (hparse := by decide) (hgrant := pilot_coverRows_grant)
    (ranges := 2) (argc := 6) (hlo := by decide) (hlen := by decide) (hargc := by decide)
    (m := Mem.empty) (hm := by decide)
    (steps := [.wrote (requestBytes [parsedRow100, parsedRow102]).length])
    (hfull := cWriteFull_full (requestBytes [parsedRow100, parsedRow102]).length)
    (fd := 1) (env := fun _ => none) (dest := none) (k := .stop)
  exact ⟨by simpa only [pilotTwoRow] using h.1, h.2.2⟩

theorem pilotFlow_selfmap_request :
    cPilotFlow pilotTwoRow 1 3 [selfMapInputs] true Mem.empty
        [.wrote (requestBytes [⟨1000, 1000, 1⟩]).length]
      = .delivered (RowsToC [⟨1000, 1000, 1⟩]) (requestBytes [⟨1000, 1000, 1⟩]) ∧
    ∃ buf m',
      newuidmapWrite pilotTwoRow [selfMapInputs] Mem.empty =
          .request [⟨1000, 1000, 1⟩] buf m' ∧
      BytesAt m' buf 0 (requestBytes [⟨1000, 1000, 1⟩]) ∧
      Mem.InitializedRange m' buf 0 (requestBytes [⟨1000, 1000, 1⟩]).length ∧
      decode (requestBytes [⟨1000, 1000, 1⟩]) =
        some (RowsToC [⟨1000, 1000, 1⟩]) ∧
      Authorized coverRows alice selfMapRange ∧
      ¬ Covers coverRows alice selfMapRange ∧
      (FileBackend.scan alice coverRows).hasRange "alice" 1000 1 = false ∧
      (writeFullKernel buf 0 (requestBytes [⟨1000, 1000, 1⟩]).length 0).pre
          [.int (1 : Int), .ptr buf 0,
            .int ((requestBytes [⟨1000, 1000, 1⟩]).length : Int)] m' = true ∧
      (writeFullKernel buf 0 (requestBytes [⟨1000, 1000, 1⟩]).length 0).post
          [.int (1 : Int), .ptr buf 0,
            .int ((requestBytes [⟨1000, 1000, 1⟩]).length : Int)]
          m' (.int 0) m' := by
  have hparse : parseRows [selfMapInputs] = some [⟨1000, 1000, 1⟩] := by decide
  have hrow : cVerifyRange pilotTwoRow (⟨1000, 1000, 1⟩ : ParsedRow).toC = true := by
    rw [verifyRange_refines]
    refine (verifyRange_true_iff _ _).mpr ⟨by decide, Or.inr ⟨by decide, by decide⟩⟩
  have hcheck : cVerifyRanges pilotTwoRow (RowsToC [⟨1000, 1000, 1⟩]) = true := by
    simp [cVerifyRanges, RowsToC, hrow]
  obtain ⟨hflow, -, buf, m', hreq, hbytes, hinit, hdec, hauth, hpre, hpost, -⟩ :=
    cPilotFlow_delivered_of_verify (v := pilotTwoRow) (is := [selfMapInputs])
      (rs := [⟨1000, 1000, 1⟩]) hparse hcheck
      (ranges := 1) (argc := 3) (hlo := by decide) (hlen := by decide) (hargc := by decide)
      (m := Mem.empty) (hm := by decide)
      (steps := [.wrote (requestBytes [⟨1000, 1000, 1⟩]).length])
      (hfull := cWriteFull_full (requestBytes [⟨1000, 1000, 1⟩]).length)
      (fd := 1) (env := fun _ => none) (dest := none) (k := .stop)
  refine ⟨?_, buf, m', hreq, hbytes, hinit, hdec, ?_, ?_, pilot_scan_selfmap, hpre, hpost⟩
  · simpa only [pilotTwoRow] using hflow
  · have h := hauth (⟨1000, 1000, 1⟩ : ParsedRow).toC (by simp [RowsToC])
    rwa [show pilotTwoRow.rows = coverRows from rfl,
      show pilotTwoRow.snap = alice from rfl] at h
  · intro hcov
    obtain ⟨d, hd, -, hin⟩ := hcov 1000 (by decide)
    simp only [coverRows, List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> exact absurd hin (by decide)

theorem pilotFlow_reject_gapped :
    cPilotFlow pilotGapped 1 3 [gapInputs] true Mem.empty [] = .noRequest ∧
      newuidmapWrite pilotGapped [gapInputs] Mem.empty = .rejected ∧
      ¬ WriteResult.IsRequest (newuidmapWrite pilotGapped [gapInputs] Mem.empty) ∧
      (FileBackend.scan alice gappedRows).hasRange "alice" 300 3 = false ∧
      aliceRow 300 1 ∈ gappedRows ∧
      aliceRow 302 1 ∈ gappedRows := by
  obtain ⟨hflow, hrej, hnot⟩ :=
    cPilotFlow_scanReject (snap := alice) (rows := gappedRows) (owner := "alice")
      (hcoh := pilot_gapped_coherent) (howner := by decide)
      (is := [gapInputs]) (rs := [⟨300, 300, 3⟩]) (hparse := by decide)
      (hmiss := ⟨⟨300, 300, 3⟩, by simp, pilot_scan_gapped, by decide⟩)
      (ranges := 1) (argc := 3) (hlo := by decide) (hlen := by decide) (hargc := by decide)
      (m := Mem.empty) (steps := [])
  refine ⟨?_, hrej, hnot, pilot_scan_gapped, by simp [gappedRows], by simp [gappedRows]⟩
  simpa only [pilotGapped] using hflow

end Sealean.Newuidmap
