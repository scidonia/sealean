/-
The pilot composition: the local-file backend's authority and the write request.

`pilotVerifier` is the verifier context built from the file backend's own
soundness, so a `have_sub_uids` answer is the stored-row scan's answer.
`pilot_compose` carries a request whose every parsed row the scan grants through
`verifyInputs`, through the request buffer and the `write_full` boundary, and the
three closed witnesses instance it at a granted write, the singleton self-map and
a gapped rejection.
-/
import Sealean.Newuidmap.File
import Sealean.Newuidmap.Verify
import Sealean.Newuidmap.Write
import Init.Omega

namespace Sealean.Newuidmap

/-! ## The pilot bundle -/

def pilotVerifier (snap : IdentitySnapshot) (rows : List Delegation) (owner : String)
    (hcoh : SnapshotCoherent rows snap) (howner : owner ∈ snap.names) : Verifier :=
  Verifier.ofFile snap owner (FileBackend.scan snap rows) (scanBackend_sound hcoh) howner

/-! ## The bundle's projections -/

theorem pilotVerifier_fields (snap : IdentitySnapshot) (rows : List Delegation)
    (owner : String) (hcoh : SnapshotCoherent rows snap) (howner : owner ∈ snap.names) :
    (pilotVerifier snap rows owner hcoh howner).rows = rows ∧
      (pilotVerifier snap rows owner hcoh howner).snap = snap ∧
      (pilotVerifier snap rows owner hcoh howner).file = FileBackend.scan snap rows ∧
      (pilotVerifier snap rows owner hcoh howner).nss = none := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## The coherent fixtures -/

theorem pilot_coverRows_coherent : SnapshotCoherent coverRows alice := by
  intro d hd
  simp only [coverRows, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl <;> simp [aliceRow, alice]

theorem pilot_gapped_coherent : SnapshotCoherent gappedRows alice := by
  intro d hd
  simp only [gappedRows, List.mem_cons, List.mem_nil_iff, or_false] at hd
  rcases hd with rfl | rfl <;> simp [aliceRow, alice]

/-! ## Lookup equations -/

private theorem firstRow_head {u : Nat} {p : Delegation → Prop} [DecidablePred p]
    {hp : ∀ d, p d → InRange d.start d.count u} {d : Delegation} {ds : List Delegation}
    (h : p d) : firstRow u p hp (d :: ds) = some ⟨d, hp d h⟩ := by
  simp only [firstRow]
  rw [dite_eq_left h]

private theorem firstRow_none {u : Nat} {p : Delegation → Prop} [DecidablePred p]
    {hp : ∀ d, p d → InRange d.start d.count u} {rows : List Delegation}
    (h : ∀ e ∈ rows, ¬ p e) : firstRow u p hp rows = none := by
  revert h
  induction rows with
  | nil =>
      intro _
      rfl
  | cons d ds ih =>
      intro h
      have hd : ¬ p d := h d (by simp)
      have hds : ∀ e ∈ ds, ¬ p e := fun e he => h e (by simp [he])
      simp only [firstRow]
      rw [dite_eq_right hd, ih hds]

/-- The head row of `firstRow`, with its row recorded as an equation so the
caller can read the frontier off the lookup answer. -/
private theorem firstRow_head_row {u : Nat} {p : Delegation → Prop} [DecidablePred p]
    {hp : ∀ d, p d → InRange d.start d.count u} {d : Delegation} {ds : List Delegation}
    (h : p d) :
    ∃ r : RowAt u, firstRow u p hp (d :: ds) = some r ∧ r.row = d :=
  ⟨⟨d, hp d h⟩, firstRow_head h, rfl⟩

/-- `findRange` answers the row the exact-name pass answers first. -/
private theorem findRange_some_of_firstRow_some {snap : IdentitySnapshot}
    {rows : List Delegation} {owner : String} {u : Nat} {r : RowAt u}
    (h : firstRow u (NameHit owner u) (fun _ d => d.2) rows = some r) :
    findRange snap rows owner u = some r := by
  simp only [findRange]
  rw [h]

/-! ## The scan's answers -/

theorem pilot_scan_selfmap :
    (FileBackend.scan alice coverRows).hasRange "alice" 1000 1 = false := by
  have h1 : firstRow 1000 (NameHit "alice" 1000) (fun _ d => d.2) coverRows = none := by
    apply firstRow_none
    intro e he
    simp only [coverRows, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> (intro h; exact absurd h.2 (by decide))
  have h2 : firstRow 1000 (UidHit alice 1000) (fun _ d => d.2) coverRows = none := by
    apply firstRow_none
    intro e he
    simp only [coverRows, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> (intro h; exact absurd h.2 (by decide))
  have hL : findRange alice coverRows "alice" 1000 = none := by
    simp only [findRange]
    rw [h1]
    simp [h2]
  show haveRange (findRange alice coverRows) "alice" 1000 1 = false
  rw [haveRange_pos (findRange alice coverRows) "alice" 1000 1 (by decide)]
  exact scan_none (findRange alice coverRows) "alice" 1000 1000 (by decide) hL

theorem pilot_scan_gapped :
    (FileBackend.scan alice gappedRows).hasRange "alice" 300 3 = false := by
  obtain ⟨r, hrfirst, hrow⟩ := firstRow_head_row (u := 300) (p := NameHit "alice" 300)
    (hp := fun _ d => d.2) (d := aliceRow 300 1) (ds := [aliceRow 302 1]) (h := by decide)
  have h300 : findRange alice gappedRows "alice" 300 = some r :=
    findRange_some_of_firstRow_some (snap := alice) (rows := gappedRows) (owner := "alice")
      (u := 300) (r := r) hrfirst
  have h301 : findRange alice gappedRows "alice" 301 = none := by
    have h1 : firstRow 301 (NameHit "alice" 301) (fun _ d => d.2)
        [aliceRow 300 1, aliceRow 302 1] = none := by
      apply firstRow_none
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl <;> (intro h; exact absurd h.2 (by decide))
    have h2 : firstRow 301 (UidHit alice 301) (fun _ d => d.2)
        [aliceRow 300 1, aliceRow 302 1] = none := by
      apply firstRow_none
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl <;> (intro h; exact absurd h.2 (by decide))
    simp only [gappedRows, findRange]
    rw [h1]
    simp [h2]
  show haveRange (findRange alice gappedRows) "alice" 300 3 = false
  rw [haveRange_pos (findRange alice gappedRows) "alice" 300 3 (by decide)]
  rw [scan_advance (findRange alice gappedRows) "alice" 300 (300 + 3 - 1) (by decide)
    r h300 (by rw [hrow]; decide)]
  rw [hrow]
  exact scan_none (findRange alice gappedRows) "alice" 301 (300 + 3 - 1) (by decide) h301

theorem pilot_coverRows_grant :
    ∀ r ∈ ([parsedRow100, parsedRow102] : List ParsedRow),
      (FileBackend.scan alice coverRows).hasRange "alice" r.lower r.count = true := by
  intro r hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl
  · exact scanBackend_complete (snap := alice) (rows := coverRows) (owner := "alice")
      (start := 100) (count := 2) (by decide) (by decide)
      (coversDecision_sound (by decide))
  · exact scanBackend_complete (snap := alice) (rows := coverRows) (owner := "alice")
      (start := 102) (count := 2) (by decide) (by decide)
      (coversDecision_sound (by decide))

/-! ## The pilot bundles -/

def pilotTwoRow : Verifier :=
  pilotVerifier alice coverRows "alice" pilot_coverRows_coherent (by decide)

def pilotGapped : Verifier :=
  pilotVerifier alice gappedRows "alice" pilot_gapped_coherent (by decide)

def selfMapInputs : RowInputs := ⟨['1','0','0','0'], ['1','0','0','0'], ['1']⟩

def gapInputs : RowInputs := ⟨['3','0','0'], ['3','0','0'], ['3']⟩

/-! ## File authority and the request -/

/-- A positive answer from the file backend's scan, at a coherent snapshot whose
caller resolves into it, authorizes the parsed row at its policy view. -/
theorem pilot_file_authorized {snap : IdentitySnapshot} {rows : List Delegation}
    {owner : String} (hcoh : SnapshotCoherent rows snap) (howner : owner ∈ snap.names)
    {r : ParsedRow}
    (hgrant : (FileBackend.scan snap rows).hasRange owner r.lower r.count = true) :
    Authorized rows snap r.toMap := by
  have hpos : 0 < r.count := by
    by_cases hz : r.count = 0
    · have hf : (FileBackend.scan snap rows).hasRange owner r.lower 0 = false :=
        scanBackend_zero snap rows owner r.lower
      rw [hz, hf] at hgrant
      exact absurd hgrant Bool.false_ne_true
    · omega
  exact Authorized.of_covers hpos (scanBackend_covers hcoh howner hgrant)

/-- A request whose every parsed row the file scan grants is accepted by the
pilot bundle. -/
theorem pilot_inputs_of_scan {snap : IdentitySnapshot} {rows : List Delegation}
    {owner : String} (hcoh : SnapshotCoherent rows snap) (howner : owner ∈ snap.names)
    {is : List RowInputs} {rs : List ParsedRow} (hparse : parseRows is = some rs)
    (hgrant : ∀ r ∈ rs, (FileBackend.scan snap rows).hasRange owner r.lower r.count = true) :
    verifyInputs (pilotVerifier snap rows owner hcoh howner) is = some rs := by
  refine verifyInputs_some_iff.mpr ⟨hparse, ?_⟩
  intro r hr
  obtain ⟨-, -, hfile, hnss⟩ := pilotVerifier_fields snap rows owner hcoh howner
  have howner' : (pilotVerifier snap rows owner hcoh howner).owner = owner := rfl
  have hcount : r.toMap.count ≠ 0 := by
    obtain ⟨-, -, hc, -⟩ := parseRows_sound hparse r hr
    have hpos : 0 < r.toMap.count := hc
    exact Nat.pos_iff_ne_zero.mp hpos
  refine (verifyRange_true_iff _ _).mpr ⟨hcount, Or.inl ?_⟩
  rw [hnss, hfile, howner', haveSubUids_file]
  exact hgrant r hr

/-- An accepted request issues the write request: the bytes decode to the
verified rows, every row is authorized, and the `write_full` boundary's pre and
post hold. -/
theorem pilot_accepted_request {v : Verifier} {is : List RowInputs} {rs : List ParsedRow}
    {m : Mem} (hv : verifyInputs v is = some rs) (hm : Mem.nextFresh m = true) {fd : Nat} :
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
          m' (.int 0) m' := by
  have hparse : parseRows is = some rs := (verifyInputs_some_iff.mp hv).1
  have hb : RowsBounded (RowsToC rs) := rowsBounded_toC_of_parseRows hparse
  obtain ⟨buf, m', hreq, -⟩ := newuidmapWrite_requested hv hb hm
  obtain ⟨-, -, -, hbytes, hinit, hdec, hauth⟩ := writeRequest_authorized hreq
  obtain ⟨hpre, hpost⟩ := writeRequest_post (fd := fd) hreq (Or.inl rfl)
  exact ⟨buf, m', hreq, hbytes, hinit, hdec, hauth, hpre, hpost⟩

/-- The pilot theorem: parse, per-row file grant, acceptance, the request bytes,
per-row authorization at the store's own rows, and the `write_full` call step. -/
theorem pilot_compose {snap : IdentitySnapshot} {rows : List Delegation} {owner : String}
    {is : List RowInputs} {rs : List ParsedRow}
    (hcoh : SnapshotCoherent rows snap) (howner : owner ∈ snap.names)
    (hparse : parseRows is = some rs)
    (hgrant : ∀ r ∈ rs, (FileBackend.scan snap rows).hasRange owner r.lower r.count = true)
    {m : Mem} (hm : Mem.nextFresh m = true) {fd : Nat}
    (env : Env) (dest : Option VarName) (k : Cont) :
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
  refine ⟨hacc, ?_⟩
  obtain ⟨buf, m', hreq, hbytes, hinit, hdec, hauth, hpre, hpost⟩ :=
    pilot_accepted_request (v := pilotVerifier snap rows owner hcoh howner) hacc hm (fd := fd)
  obtain ⟨hrows, hsnap, -, -⟩ := pilotVerifier_fields snap rows owner hcoh howner
  refine ⟨buf, m', hreq, hbytes, hinit, hdec, ?_, hpre, hpost, ?_⟩
  · intro c hc
    have h := hauth c hc
    rwa [hrows, hsnap] at h
  · exact writeRequest_step (fd := fd) hreq (Or.inl rfl) env dest k

/-- A parsed row the scan refuses, and which the singleton self-map cannot admit,
rejects the request and issues none. -/
theorem pilot_rejected {snap : IdentitySnapshot} {rows : List Delegation} {owner : String}
    (hcoh : SnapshotCoherent rows snap) (howner : owner ∈ snap.names)
    {is : List RowInputs} {rs : List ParsedRow} (hparse : parseRows is = some rs)
    (hmiss : ∃ r ∈ rs,
      (FileBackend.scan snap rows).hasRange owner r.lower r.count = false ∧
        ¬ (r.count = 1 ∧ r.lower = snap.uid))
    (m : Mem) :
    newuidmapWrite (pilotVerifier snap rows owner hcoh howner) is m = .rejected ∧
      ¬ WriteResult.IsRequest
        (newuidmapWrite (pilotVerifier snap rows owner hcoh howner) is m) := by
  obtain ⟨r, hr, hfalse, hself⟩ := hmiss
  obtain ⟨-, -, hfile, hnss⟩ := pilotVerifier_fields snap rows owner hcoh howner
  have howner' : (pilotVerifier snap rows owner hcoh howner).owner = owner := rfl
  have hsnap' : (pilotVerifier snap rows owner hcoh howner).snap = snap :=
    (pilotVerifier_fields snap rows owner hcoh howner).2.1
  have hrow : verifyRange (pilotVerifier snap rows owner hcoh howner) r.toMap = false := by
    refine (verifyRange_eq_false_iff _ _).mpr (Or.inr ⟨?_, ?_⟩)
    · rw [hnss, hfile, howner', haveSubUids_file]
      exact hfalse
    · intro h
      rw [hsnap'] at h
      exact hself ⟨h.1, h.2⟩
  have hnone : verifyInputs (pilotVerifier snap rows owner hcoh howner) is = none :=
    verifyInputs_none_iff.mpr (Or.inr ⟨rs, hparse, r, hr, hrow⟩)
  exact ⟨newuidmapWrite_rejected hnone m, writeRequest_rejected hnone m⟩

/-! ## The three witnesses -/

/-- Witness: a file-granted two-row write reaches the boundary with the verified
bytes. -/
theorem pilot_write_witness :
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
          m' (.int 0) m' := by
  have hparse : parseRows [row100, row102] = some [parsedRow100, parsedRow102] := by decide
  have hv : verifyInputs pilotTwoRow [row100, row102] =
      some [parsedRow100, parsedRow102] := by
    have h := pilot_inputs_of_scan (snap := alice) (rows := coverRows) (owner := "alice")
      (hcoh := pilot_coverRows_coherent) (howner := by decide)
      (is := [row100, row102]) (rs := [parsedRow100, parsedRow102])
      hparse pilot_coverRows_grant
    simpa only [pilotTwoRow] using h
  obtain ⟨buf, m', hreq, hbytes, hinit, hdec, hauth, hpre, hpost⟩ :=
    pilot_accepted_request (v := pilotTwoRow) (m := Mem.empty) hv (by decide) (fd := 1)
  have hrows : pilotTwoRow.rows = coverRows := rfl
  have hsnap : pilotTwoRow.snap = alice := rfl
  refine ⟨buf, m', hreq, hbytes, hinit, hdec, ?_, hpre, hpost⟩
  intro c hc
  have h := hauth c hc
  rwa [hrows, hsnap] at h

/-- Witness: a singleton self-map is authorized by the policy's second branch
while the file scan refuses it. -/
theorem pilot_selfmap_request :
    ∃ buf m',
      newuidmapWrite pilotTwoRow [selfMapInputs] Mem.empty =
          .request [⟨1000, 1000, 1⟩] buf m' ∧
      BytesAt m' buf 0 (requestBytes [⟨1000, 1000, 1⟩]) ∧
      decode (requestBytes [⟨1000, 1000, 1⟩]) = some (RowsToC [⟨1000, 1000, 1⟩]) ∧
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
  have hv : verifyInputs pilotTwoRow [selfMapInputs] = some [⟨1000, 1000, 1⟩] := by
    refine verifyInputs_some_iff.mpr ⟨hparse, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    subst hr
    refine (verifyRange_true_iff _ _).mpr ⟨by decide, Or.inr ⟨by decide, by decide⟩⟩
  obtain ⟨buf, m', hreq, hbytes, -, hdec, hauth, hpre, hpost⟩ :=
    pilot_accepted_request (v := pilotTwoRow) (m := Mem.empty) hv (by decide) (fd := 1)
  refine ⟨buf, m', hreq, hbytes, hdec, ?_, ?_, pilot_scan_selfmap, hpre, hpost⟩
  · have h := hauth ⟨1000, 1000, 1⟩ (by simp [RowsToC, ParsedRow.toC])
    rw [show pilotTwoRow.rows = coverRows from rfl,
      show pilotTwoRow.snap = alice from rfl] at h
    exact h
  · intro hcov
    obtain ⟨d, hd, -, hin⟩ := hcov 1000 (by decide)
    simp only [coverRows, List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl <;> exact absurd hin (by decide)

/-- Witness: the gapped request is rejected after the scan walks its frontier,
with rows stored at both requested endpoints. -/
theorem pilot_reject_gapped :
    (FileBackend.scan alice gappedRows).hasRange "alice" 300 3 = false ∧
      newuidmapWrite pilotGapped [gapInputs] Mem.empty = .rejected ∧
      ¬ WriteResult.IsRequest (newuidmapWrite pilotGapped [gapInputs] Mem.empty) ∧
      aliceRow 300 1 ∈ gappedRows ∧ aliceRow 302 1 ∈ gappedRows := by
  have hparse : parseRows [gapInputs] = some [⟨300, 300, 3⟩] := by decide
  have hmiss : ∃ r ∈ ([⟨300, 300, 3⟩] : List ParsedRow),
      (FileBackend.scan alice gappedRows).hasRange "alice" r.lower r.count = false ∧
        ¬ (r.count = 1 ∧ r.lower = alice.uid) := by
    refine ⟨⟨300, 300, 3⟩, by simp, pilot_scan_gapped, ?_⟩
    decide
  obtain ⟨hrej, hnotreq⟩ := pilot_rejected (snap := alice) (rows := gappedRows)
    (owner := "alice") pilot_gapped_coherent (by decide) hparse hmiss Mem.empty
  exact ⟨pilot_scan_gapped, hrej, hnotreq, by simp [gappedRows], by simp [gappedRows]⟩

end Sealean.Newuidmap
