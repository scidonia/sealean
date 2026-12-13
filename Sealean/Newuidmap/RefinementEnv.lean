/-
The environment refinement: the pinned `/etc/subuid` line parse and owner
resolution against the theory's `parseLine`, `resolveName`, `rowsOf`, `snapOf`
and the file backend's covering decision.

`subordinate_parse` (`lib/subordinateio.c:97-130`) and
`getpw_uid_or_nam` (`lib/shadow/passwd/getpw.h:21-27`) are transcribed at the
admitted vocabulary. `find_range` and `have_range`
(`lib/subordinateio.c:200-273`, `:560-606`) are transcribed independently: the
first pass compares the stored owner bytes with the caller's name, the second
resolves both through `getpw_uid_or_nam` and compares uids. Their correspondence
to the admitted typed IR bodies is a trusted-transcription boundary checked by
`tests/newuidmap/refinement/env`, not proof evidence.

The parse and the resolution refine the theory for every input. The owner
matching and the covering decision refine it for every input whose store carries
no numeric owner field and whose passwd snapshot carries no numeric login name;
`numericName_cGrants_modelDenies` and `numericName_cRefuses_modelGrants` prove
that the excluded regime realizes disagreement in both directions, so no uniform
correspondence over all admitted inputs exists.
-/

import Sealean.Newuidmap.Env
import Sealean.Newuidmap.Refinement
import Init.Omega

namespace Sealean.Newuidmap

/-! ## The field split -/

private theorem dropWhile_tail_len {p : Char → Bool} :
    ∀ {cs tl : List Char} {x : Char}, cs.dropWhile p = x :: tl → tl.length < cs.length
  | [], _, _, h => by cases h
  | c :: cs, tl, x, h => by
      cases hc : p c
      · simp only [List.dropWhile_cons, hc] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [List.length_cons]
        omega
      · simp only [List.dropWhile_cons, hc] at h
        have ih := dropWhile_tail_len (p := p) (cs := cs) (tl := tl) (x := x) h
        simp only [List.length_cons]
        omega

/-- `strsep2arr_a(line, ":", fields)`: consume a maximal separator-free field,
then the separator, then the rest. The separator test is the byte comparison
`c ≠ ':'`; the helper succeeds exactly when the field count is three. -/
def cSplitColon : List Char → List (List Char)
  | [] => [[]]
  | cs =>
      let f := cs.takeWhile (fun c => decide (c ≠ ':'))
      let r := cs.dropWhile (fun c => decide (c ≠ ':'))
      match h : r with
      | [] => [f]
      | _ :: tl => f :: cSplitColon tl
termination_by cs => cs.length
decreasing_by
  simp_wf
  exact dropWhile_tail_len h

private theorem colon_of_isColon {c : Char} (h : isColon c = true) : c = ':' := by
  have h2 : c.toNat = 58 := by simpa [isColon] using h
  exact Char.toNat_inj.mp (by rw [h2]; rfl)

private theorem notColon_of_ne {c : Char} (h : c ≠ ':') : (!isColon c) = true := by
  cases hc : isColon c with
  | true => exact absurd (colon_of_isColon hc) h
  | false => rfl

private theorem decide_neColon_eq_notIsColon (c : Char) :
    (decide (c ≠ ':')) = (!isColon c) := by
  by_cases h : c = ':'
  · subst h
    rfl
  · rw [decide_eq_true h, notColon_of_ne h]

private theorem takeWhile_congr {p q : Char → Bool} {cs : List Char}
    (h : ∀ c ∈ cs, p c = q c) : cs.takeWhile p = cs.takeWhile q := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      have hc := h c (by simp)
      have hrest : ∀ x ∈ cs, p x = q x := fun x hx => h x (by simp [hx])
      simp [List.takeWhile_cons, hc, ih hrest]

private theorem dropWhile_congr {p q : Char → Bool} {cs : List Char}
    (h : ∀ c ∈ cs, p c = q c) : cs.dropWhile p = cs.dropWhile q := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      have hc := h c (by simp)
      have hrest : ∀ x ∈ cs, p x = q x := fun x hx => h x (by simp [hx])
      simp [List.dropWhile_cons, hc, ih hrest]

theorem cSplitColon_eq (l : List Char) : cSplitColon l = splitColon l := by
  suffices h : ∀ n, ∀ l, l.length = n → cSplitColon l = splitColon l from h l.length l rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro l hl
    match l with
    | [] => rw [cSplitColon, splitColon]
    | c :: cs =>
        have htw : (c :: cs).takeWhile (fun x => decide (x ≠ ':')) =
            (c :: cs).takeWhile (fun x => !isColon x) :=
          takeWhile_congr (fun x _ => decide_neColon_eq_notIsColon x)
        have hdw : (c :: cs).dropWhile (fun x => decide (x ≠ ':')) =
            (c :: cs).dropWhile (fun x => !isColon x) :=
          dropWhile_congr (fun x _ => decide_neColon_eq_notIsColon x)
        rw [cSplitColon.eq_def, splitColon.eq_def]
        dsimp only
        rw [htw, hdw]
        cases hdrop : (c :: cs).dropWhile (fun x => !isColon x) with
        | nil => rfl
        | cons x tl =>
            simp only [hdrop]
            rw [ih tl.length (by
              have := dropWhile_tail_len (p := fun x => !isColon x) hdrop
              omega) tl (by rfl)]

/-! ## The line parse -/

/-- `subordinate_parse` below the newline: the length guard, the three-field
refusal, and the two `a2i(unsigned long, …, 0, …)` calls transcribed by R5's
`cA2i`. The field split is N13's `splitColon`, the frozen model of
`strsep2arr_a(line, ":", fields)`. -/
def cParseLine (l : List Char) : Option RawRow :=
  if l.length < 1024 then
    match cSplitColon l with
    | [f0, f1, f2] =>
        if f0 = [] ∨ f1 = [] ∨ f2 = [] then none
        else
          match cA2i f1 0 idMax with
          | ⟨.ok, st⟩ =>
              match cA2i f2 0 (Nat.min (idMax + 1 - st) idMax) with
              | ⟨.ok, ct⟩ => some ⟨String.ofList f0, st, ct⟩
              | _ => none
          | _ => none
    | _ => none
  else none

/-- `commonio_open`'s load with the transcribed parse. -/
def cLoadRows (ls : List (List Char)) : List RawRow :=
  (ls.filter (fun l => !nisLine l)).filterMap cParseLine

/-! ## Owner resolution -/

/-- The base-10 `strtoumax` scan: optional whitespace, optional sign, a maximal
digit run, and the rest of the field. -/
def cScanDec (s : List Char) : Option Scan :=
  let t := s.dropWhile isSpace
  let p := stripSign t
  let body := p.2.takeWhile isDig
  let rest := p.2.dropWhile isDig
  if body = [] then none else some ⟨p.1, decVal body, rest⟩

/-- `strtou_(s, NULL, 10, lo, hi, status)`. -/
def cStrtouDec (s : List Char) (lo hi : Nat) : ConvResult :=
  match cScanDec s with
  | none => ⟨ConvStatus.canceled, clamp lo hi 0⟩
  | some sc =>
      if sc.value < lo ∨ hi < sc.value then ⟨ConvStatus.range, clamp lo hi sc.value⟩
      else if sc.rest ≠ [] then ⟨ConvStatus.notsup, sc.value⟩
      else ⟨ConvStatus.ok, sc.value⟩

/-- `strtoi_(s, NULL, 10, 0, 1, status)`, the probe of `strtou_noneg`. -/
def cStrtoiProbeDec (s : List Char) : Int × ConvStatus :=
  match cScanDec s with
  | none => (0, ConvStatus.canceled)
  | some sc =>
      if sc.sign = Sign.minus ∧ 0 < sc.value then (0, ConvStatus.range)
      else if 1 < sc.value then (1, ConvStatus.range)
      else if sc.rest = [] then ((sc.value : Int), ConvStatus.ok)
      else ((sc.value : Int), ConvStatus.notsup)

/-- `strtou_noneg`. -/
def cStrtoUNonegDec (s : List Char) (lo hi : Nat) : ConvResult :=
  match cStrtoiProbeDec s with
  | (0, ConvStatus.range) => ⟨ConvStatus.range, lo⟩
  | _ => cStrtouDec s lo hi

/-- `a2i(uid_t, &uid, str, NULL, 10, , )`: one decimal token, the whole field,
a sign admitted only for zero, and a value within `uid_t`. The `cStrtouDec`
bounds are `minof(uid_t)=0` and `maxof(uid_t)=convU32Max`. -/
def cGetUid (s : List Char) : Option Nat :=
  match cScanDec s with
  | none => none
  | some sc =>
      if sc.rest = [] ∧ (sc.sign ≠ Sign.minus ∨ sc.value = 0) ∧ sc.value ≤ convU32Max
      then some sc.value else none

private theorem takeWhile_empty_cases {s : List Char} (h : s.takeWhile isDig = []) :
    s = [] ∨ s.all isDig = false := by
  cases s with
  | nil => exact Or.inl rfl
  | cons c cs =>
      right
      have hc : isDig c = false := by
        by_cases hd : isDig c = true
        · rw [List.takeWhile_cons, hd] at h
          cases h
        · cases hh : isDig c with
          | false => rfl
          | true => exact absurd hh hd
      rw [List.all_eq_false]
      exact ⟨c, by simp, by simpa using hc⟩

private theorem dropWhile_head_not {p : Char → Bool} :
    ∀ {s : List Char} {c : Char} {cs : List Char}, s.dropWhile p = c :: cs → p c = false
  | [], _, _, h => by cases h
  | a :: as, c, cs, h => by
      by_cases ha : p a = true
      · simp only [List.dropWhile_cons, ha] at h
        exact dropWhile_head_not h
      · have haf : p a = false := by
          cases hp : p a with
          | false => rfl
          | true => exact absurd hp ha
        simp only [List.dropWhile_cons, haf] at h
        obtain ⟨rfl, rfl⟩ := h
        exact haf

private theorem not_all_dropWhile {s : List Char} (h : s.dropWhile isDig ≠ []) :
    s.all isDig = false := by
  obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil h
  have hc : isDig c = false := dropWhile_head_not hcs
  have hjoin := List.takeWhile_append_dropWhile (p := isDig) (l := s)
  rw [hcs] at hjoin
  rw [← hjoin]
  simp [List.all_append, hc]

private theorem signok_iff (sg : Sign) (v : Nat) :
    signOk sg v = true ↔ (sg ≠ Sign.minus ∨ v = 0) := by
  cases sg <;> simp [signOk]

private theorem takeWhile_eq_self_of_all {s : List Char} (h : s.all isDig = true) :
    s.takeWhile isDig = s := by
  induction s with
  | nil => rfl
  | cons c cs ih =>
      have hc : isDig c = true := List.all_eq_true.mp h c (by simp)
      have ht : cs.all isDig = true :=
        List.all_eq_true.mpr (fun x hx => List.all_eq_true.mp h x (by simp [hx]))
      simp [List.takeWhile_cons, hc, ih ht]

theorem cGetUid_eq (s : List Char) : cGetUid s = numField s := by
  generalize ht : stripSign (s.dropWhile isSpace) = t
  have hscan : cScanDec s =
      (if t.2.takeWhile isDig = [] then none
       else some ⟨t.1, decVal (t.2.takeWhile isDig), t.2.dropWhile isDig⟩) := by
    unfold cScanDec
    dsimp only
    rw [ht]
  have hnum : numField s =
      (if (t.2.isEmpty || !t.2.all isDig) = true then none
       else if (signOk t.1 (decVal t.2) && decide (decVal t.2 ≤ convU32Max)) = true
         then some (decVal t.2) else none) := by
    unfold numField
    dsimp only
    rw [ht]
  rw [cGetUid, hscan, hnum]
  cases hb : t.2.takeWhile isDig with
  | nil =>
      have hcases := takeWhile_empty_cases hb
      rcases hcases with hnil | hall
      · simp [hb, hnil]
      · simp [hb, hall]
  | cons c cs =>
      rw [if_neg (by simp : ¬ ((c :: cs) = []))]
      dsimp only
      have hjoin : t.2 = t.2.takeWhile isDig ++ t.2.dropWhile isDig :=
        (List.takeWhile_append_dropWhile (p := isDig) (l := t.2)).symm
      cases hr : t.2.dropWhile isDig with
      | cons d ds =>
          have hnotall : t.2.all isDig = false := by
            apply not_all_dropWhile
            rw [hr]; simp
          simp [hr, hnotall]
      | nil =>
          have hall : t.2.all isDig = true := by
            rw [hjoin, hr, List.append_nil]
            exact List.all_takeWhile
          have hpe : t.2 = t.2.takeWhile isDig := (takeWhile_eq_self_of_all hall).symm
          have hval : decVal t.2 = decVal (c :: cs) := by rw [hpe, hb]
          have hemp : t.2.isEmpty = false := by rw [hpe, hb]; rfl
          have hnot : (!t.2.all isDig) = false := by rw [hall]; rfl
          rw [hval]
          simp only [hemp, hnot, Bool.false_or, Bool.false_eq_true, ite_false]
          simp only [List.nil_eq, true_and]
          by_cases hsign : (t.1 ≠ Sign.minus ∨ decVal (c :: cs) = 0)
          · by_cases hbnd : decVal (c :: cs) ≤ convU32Max
            · have hs : signOk t.1 (decVal (c :: cs)) = true :=
                (signok_iff _ _).mpr hsign
              have hd : decide (decVal (c :: cs) ≤ convU32Max) = true :=
                decide_eq_true hbnd
              simp [hsign, hbnd, hs, hd]
            · have hs : signOk t.1 (decVal (c :: cs)) = true :=
                (signok_iff _ _).mpr hsign
              have hd : decide (decVal (c :: cs) ≤ convU32Max) = false :=
                decide_eq_false hbnd
              simp [hsign, hbnd, hs, hd]
          · have hsm : t.1 = Sign.minus := by
              cases h : t.1 with
              | minus => rfl
              | plus => rw [h] at hsign; simp at hsign
              | none => rw [h] at hsign; simp at hsign
            have hv0 : decVal (c :: cs) ≠ 0 := by
              intro h
              exact hsign (Or.inr h)
            have hs : signOk t.1 (decVal (c :: cs)) = false := by
              rw [hsm]; simpa [signOk] using hv0
            by_cases hbnd : decVal (c :: cs) ≤ convU32Max
            · have hd : decide (decVal (c :: cs) ≤ convU32Max) = true :=
                decide_eq_true hbnd
              simp [hsign, hbnd, hs, hd]
            · have hd : decide (decVal (c :: cs) ≤ convU32Max) = false :=
                decide_eq_false hbnd
              simp [hsign, hbnd, hs, hd]

/-- `getpw_uid_or_nam`: `getpwuid` on a numeric field, `getpwnam` otherwise. -/
def cResolveName (db : List PwEntry) (field : String) : Option Principal :=
  match cGetUid field.toList with
  | some u => (pwByUid db u).map principal
  | none => (pwByName db field).map principal

/-- `is_same_user`: both strings resolve through `getpw_uid_or_nam`, and the
uids compare equal. -/
def cSameUser (db : List PwEntry) (a b : String) : Bool :=
  match cResolveName db a, cResolveName db b with
  | some pa, some pb => decide (pa.uid = pb.uid)
  | _, _ => false

/-! ## The store and the lookup -/

/-- A stored raw row containing the queried uid. -/
structure CRowAt (u : Nat) where
  row : RawRow
  mem : InRange row.start row.count u

/-- The first matching raw row. -/
def firstRaw (u : Nat) (p : RawRow → Prop) [DecidablePred p]
    (hp : ∀ r, p r → InRange r.start r.count u) :
    List RawRow → Option (CRowAt u)
  | [] => none
  | r :: rs => if h : p r then some ⟨r, hp r h⟩ else firstRaw u p hp rs

/-- `find_range`'s first pass: exact stored-bytes match, `val` inside the row. -/
def cFirstPass (owner : String) (u : Nat) : List RawRow → Option (CRowAt u) :=
  firstRaw u (fun r => r.count ≠ 0 ∧ r.ownerField = owner ∧ InRange r.start r.count u)
    (fun _ h => h.2.2)

/-- `find_range`'s second pass: `val` inside the row and `is_same_user`. -/
def cSecondPass (db : List PwEntry) (owner : String) (u : Nat) :
    List RawRow → Option (CRowAt u) :=
  firstRaw u (fun r => r.count ≠ 0 ∧ InRange r.start r.count u ∧
      cSameUser db r.ownerField owner = true)
    (fun _ h => h.2.1)

/-- `find_range`: the first pass, then the uid pass. -/
def cFindRange (db : List PwEntry) (ls : List (List Char)) (owner : String) (u : Nat) :
    Option (CRowAt u) :=
  match cFirstPass owner u (cLoadRows ls) with
  | some r => some r
  | none => cSecondPass db owner u (cLoadRows ls)

/-- `have_range`'s loop over `find_range`: an answered row that reaches `stop`
accepts, otherwise the frontier moves to the row's exclusive end. -/
def cScan (db : List PwEntry) (ls : List (List Char)) (owner : String)
    (start stop : Nat) : Bool :=
  if _h : stop < start then false
  else
    match cFindRange db ls owner start with
    | none => false
    | some r =>
        if hfin : stop ≤ r.row.start + r.row.count - 1 then true
        else cScan db ls owner (r.row.start + r.row.count) stop
termination_by stop - start
decreasing_by
  obtain ⟨hle, hmem⟩ := r.mem
  have hlast : r.row.start + r.row.count - 1 < stop := Nat.lt_of_not_le hfin
  omega

/-- `have_range`: the zero-count refusal, else the loop over `start … start+count-1`. -/
def cHaveRange (db : List PwEntry) (ls : List (List Char)) (owner : String)
    (start count : Nat) : Bool :=
  if count = 0 then false else cScan db ls owner start (start + count - 1)

/-! ## The admitted non-numeric regime -/

/-- No passwd entry's login name is a decimal numeral, so `getpw_uid_or_nam`
always takes the `getpwnam` branch on a snapshot name. -/
def NonNumericNames (db : List PwEntry) : Prop :=
  ∀ e ∈ db, numField e.name.toList = none

/-- No stored owner field is a decimal numeral, so a row's stored bytes are the
name its resolution carries. -/
def NonNumericOwners (db : List PwEntry) (ls : List (List Char)) : Prop :=
  ∀ r ∈ loadRows ls, numField r.ownerField.toList = none

/-- The raw store's row resolved into a policy delegation, if it resolves. -/
def resolvedRaw (db : List PwEntry) (r : RawRow) : Option Delegation :=
  match resolveName db r.ownerField with
  | some p => some ⟨p, r.start, r.count⟩
  | none => none

private theorem rowsOf_eq_filterMap (db : List PwEntry) (ls : List (List Char)) :
    rowsOf db ls = (loadRows ls).filterMap (resolvedRaw db) := rfl

/-- The first-match search of a raw list against a filtered, resolved image.
Rows that do not resolve never match on the raw side, and a resolving row
matches exactly when its delegation matches, with the same interval. -/
private theorem firstRaw_filterMap_correspond {u : Nat} (l : List RawRow)
    (res : RawRow → Option Delegation) (pr : RawRow → Prop) [DecidablePred pr]
    (pm : Delegation → Prop) [DecidablePred pm]
    (hp : ∀ r, pr r → InRange r.start r.count u)
    (hpm : ∀ d, pm d → InRange d.start d.count u)
    (hres : ∀ a ∈ l, res a = none → ¬ pr a)
    (hiff : ∀ a ∈ l, ∀ b, res a = some b → (pr a ↔ pm b))
    (hkey : ∀ a ∈ l, ∀ b, res a = some b → b.start = a.start ∧ b.count = a.count) :
    (firstRaw u pr hp l).map (fun r => (r.row.start, r.row.count)) =
      (firstRow u pm hpm (l.filterMap res)).map (fun r => (r.row.start, r.row.count)) := by
  induction l with
  | nil => simp [firstRaw, firstRow]
  | cons a as ih =>
      cases hra : res a with
      | none =>
          have hnp : ¬ pr a := hres a (by simp) hra
          simp only [List.filterMap_cons, hra]
          rw [show firstRaw u pr hp (a :: as) = firstRaw u pr hp as by simp [firstRaw, hnp]]
          simpa using ih (fun a ha => hres a (by simp [ha]))
            (fun a ha b h => hiff a (by simp [ha]) b h)
            (fun a ha b h => hkey a (by simp [ha]) b h)
      | some b =>
          by_cases hpa : pr a
          · have hpmb : pm b := (hiff a (by simp) b hra).mp hpa
            simp only [List.filterMap_cons, hra]
            rw [show firstRaw u pr hp (a :: as) = some ⟨a, hp a hpa⟩ by simp [firstRaw, hpa]]
            rw [show firstRow u pm hpm (b :: List.filterMap res as) =
                some ⟨b, hpm b hpmb⟩ by simp [firstRow, hpmb]]
            simp only [Option.map_some]
            obtain ⟨h1, h2⟩ := hkey a (by simp) b hra
            rw [h1, h2]
          · have hpmb : ¬ pm b := fun h => hpa ((hiff a (by simp) b hra).mpr h)
            simp only [List.filterMap_cons, hra]
            rw [show firstRaw u pr hp (a :: as) = firstRaw u pr hp as by simp [firstRaw, hpa]]
            rw [show firstRow u pm hpm (b :: List.filterMap res as) =
                firstRow u pm hpm (List.filterMap res as) by simp [firstRow, hpmb]]
            simpa using ih (fun a ha => hres a (by simp [ha]))
              (fun a ha b h => hiff a (by simp [ha]) b h)
              (fun a ha b h => hkey a (by simp [ha]) b h)

/-! ## The regime's resolution facts -/

theorem cResolveName_eq (db : List PwEntry) (field : String) :
    cResolveName db field = resolveName db field := by
  unfold cResolveName resolveName
  rw [cGetUid_eq]
  rfl

/-- A unique snapshot's name lookup returns the entry carrying that name. -/
private theorem pwByName_some_of_unique {db : List PwEntry} (hdb : PwNamesUnique db)
    {e : PwEntry} {owner : String} (he : e ∈ db) (hname : e.name = owner) :
    pwByName db owner = some e := by
  induction db with
  | nil => simp at he
  | cons d ds ih =>
      by_cases hd : decide (d.name = owner) = true
      · have hdd : d.name = owner := of_decide_eq_true hd
        have hde : d = e := hdb d (by simp) e (by simp [he]) (by rw [hdd, hname])
        subst hde
        simp [pwByName, hd]
      · have htail : e ∈ ds := by
          rcases List.mem_cons.mp he with rfl | hmem
          · exact absurd (decide_eq_true hname) hd
          · exact hmem
        have := ih (fun a ha b hb h => hdb a (by simp [ha]) b (by simp [hb]) h) htail
        simpa [pwByName, List.find?_cons, hd] using this

/-- Under a unique, non-numeric snapshot a name in the caller's snapshot
resolves to exactly the caller's entry. -/
private theorem resolveName_owner {db : List PwEntry} (hdb : PwNamesUnique db)
    (hn : NonNumericNames db) {u : Nat} {owner : String}
    (howner : owner ∈ (snapOf db u).names) :
    resolveName db owner = some ⟨u, owner⟩ := by
  unfold snapOf namesOfUid at howner
  obtain ⟨e, he, hname⟩ := List.mem_map.mp howner
  obtain ⟨hedb, huid⟩ := List.mem_filter.mp he
  have huid' : e.uid = u := of_decide_eq_true huid
  have heq : e.name = owner := hname
  have hnume : numField owner.toList = none := by
    rw [← heq]; exact hn e hedb
  have hfind : pwByName db owner = some e := pwByName_some_of_unique hdb hedb heq
  unfold resolveName
  rw [hnume]
  simp only
  rw [hfind]
  simp [principal, heq, huid']

/-- A non-numeric owner field's resolution carries that field as its name. -/
private theorem resolveName_field_name {db : List PwEntry} {ls : List (List Char)}
    (ho : NonNumericOwners db ls) {r : RawRow} (hr : r ∈ loadRows ls)
    {p : Principal} (hp : resolveName db r.ownerField = some p) :
    p.name = r.ownerField := by
  have hnume : numField r.ownerField.toList = none := ho r hr
  unfold resolveName at hp
  rw [hnume] at hp
  simp only at hp
  obtain ⟨e, he, hpe⟩ := Option.map_eq_some_iff.mp hp
  have hname : e.name = r.ownerField := by
    have := List.find?_some he
    simpa using of_decide_eq_true this
  rw [← hpe]
  exact hname

/-- `is_same_user` on a resolved field and the caller's snapshot name. -/
private theorem cSameUser_true_iff {db : List PwEntry} (hdb : PwNamesUnique db)
    (hn : NonNumericNames db) {u : Nat} {owner : String}
    (howner : owner ∈ (snapOf db u).names) {field : String} :
    cSameUser db field owner = true ↔
      ∃ p : Principal, resolveName db field = some p ∧ p.uid = u := by
  have hown := resolveName_owner hdb hn howner
  unfold cSameUser
  rw [cResolveName_eq, cResolveName_eq, hown]
  cases h : resolveName db field with
  | none => simp
  | some p => simp [h]

/-! ## The first and second passes -/

/-- The first pass selects, from the raw store, the delegation the model's
exact-name pass selects, under a non-numeric store and snapshot. -/
private theorem cFirstPass_corresponds {db : List PwEntry} {ls : List (List Char)}
    {u : Nat} (hdb : PwNamesUnique db) (hn : NonNumericNames db)
    (ho : NonNumericOwners db ls) {owner : String}
    (howner : owner ∈ (snapOf db u).names) (v : Nat) :
    (cFirstPass owner v (loadRows ls)).map (fun r => (r.row.start, r.row.count)) =
      (firstRow v (NameHit owner v) (fun _ h => h.2) (rowsOf db ls)).map
        (fun r => (r.row.start, r.row.count)) := by
  rw [rowsOf_eq_filterMap]
  have h := firstRaw_filterMap_correspond (u := v) (l := loadRows ls)
    (res := resolvedRaw db)
    (pr := fun r => r.count ≠ 0 ∧ r.ownerField = owner ∧ InRange r.start r.count v)
    (pm := NameHit owner v) (fun r hr => hr.2.2) (fun d hd => hd.2)
    (fun a ha hra hpr => by
      obtain ⟨-, hfield, -⟩ := hpr
      have hown := resolveName_owner hdb hn howner
      unfold resolvedRaw at hra
      rw [hfield, hown] at hra
      simp at hra)
    (fun a ha b hra => by
      unfold resolvedRaw at hra
      cases hres : resolveName db a.ownerField with
      | none => simp [hres] at hra
      | some p =>
          rw [hres] at hra
          obtain rfl := (Option.some.inj hra).symm
          have hpname : p.name = a.ownerField :=
            resolveName_field_name ho ha hres
          constructor
          · rintro ⟨hc, hf, hin⟩
            exact ⟨by rw [hpname, hf], hin⟩
          · rintro ⟨hbn, hin⟩
            have hin' : InRange a.start a.count v := hin
            refine ⟨?_, ?_, hin'⟩
            · have := hin'.2; omega
            · rw [hpname] at hbn; exact hbn)
    (fun a ha b hra => by
      unfold resolvedRaw at hra
      cases hres : resolveName db a.ownerField
      · rw [hres] at hra; simp at hra
      · rw [hres] at hra
        obtain rfl := (Option.some.inj hra).symm
        exact ⟨rfl, rfl⟩)
  simpa [cFirstPass] using h

/-- The second pass selects, from the raw store, the delegation the model's uid
pass selects. -/
private theorem cSecondPass_corresponds {db : List PwEntry} {ls : List (List Char)}
    {u : Nat} (hdb : PwNamesUnique db) (hn : NonNumericNames db)
    {owner : String} (howner : owner ∈ (snapOf db u).names) (v : Nat) :
    (cSecondPass db owner v (loadRows ls)).map (fun r => (r.row.start, r.row.count)) =
      (firstRow v (UidHit (snapOf db u) v) (fun _ h => h.2)
        (rowsOf db ls)).map (fun r => (r.row.start, r.row.count)) := by
  rw [rowsOf_eq_filterMap]
  have h := firstRaw_filterMap_correspond (u := v) (l := loadRows ls)
    (res := resolvedRaw db)
    (pr := fun r => r.count ≠ 0 ∧ InRange r.start r.count v ∧
      cSameUser db r.ownerField owner = true)
    (pm := UidHit (snapOf db u) v) (fun r hr => hr.2.1) (fun d hd => hd.2)
    (fun a ha hra hpr => by
      obtain ⟨-, -, hsame⟩ := hpr
      unfold resolvedRaw at hra
      cases hres : resolveName db a.ownerField with
      | none =>
          unfold cSameUser at hsame
          rw [cResolveName_eq, cResolveName_eq] at hsame
          rw [hres] at hsame
          simp at hsame
      | some p => rw [hres] at hra; simp at hra)
    (fun a ha b hra => by
      unfold resolvedRaw at hra
      cases hres : resolveName db a.ownerField with
      | none => simp [hres] at hra
      | some p =>
          rw [hres] at hra
          obtain rfl := (Option.some.inj hra).symm
          have hsame := cSameUser_true_iff hdb hn howner (field := a.ownerField)
          constructor
          · rintro ⟨hc, hin, hs⟩
            obtain ⟨q, hq, hqu⟩ := hsame.mp hs
            rw [hres] at hq
            exact ⟨(Option.some.inj hq).symm ▸ hqu, hin⟩
          · rintro ⟨hu, hin⟩
            have hin' : InRange a.start a.count v := hin
            refine ⟨?_, hin', ?_⟩
            · have := hin'.2; omega
            · exact hsame.mpr ⟨p, hres, hu⟩)
    (fun a ha b hra => by
      unfold resolvedRaw at hra
      cases hres : resolveName db a.ownerField
      · rw [hres] at hra; simp at hra
      · rw [hres] at hra
        obtain rfl := (Option.some.inj hra).symm
        exact ⟨rfl, rfl⟩)
  simpa [cSecondPass] using h

/-! ## The parse and the resolution refine for every input -/

theorem cParseLine_eq (l : List Char) : cParseLine l = parseLine l := by
  unfold cParseLine parseLine
  rw [cSplitColon_eq]
  by_cases hlen : l.length < 1024
  · rw [ite_eq_left hlen, ite_eq_left hlen]
    cases hsp : splitColon l with
    | nil => simp [hsp]
    | cons a as =>
      cases as with
      | nil => simp [hsp]
      | cons b bs =>
        cases bs with
        | nil => simp [hsp]
        | cons c cs =>
          cases cs with
          | cons d ds => simp [hsp]
          | nil =>
            simp only [hsp]
            by_cases hemp : a = [] ∨ b = [] ∨ c = []
            · rw [ite_eq_left hemp, ite_eq_left hemp]
            · rw [ite_eq_right hemp, ite_eq_right hemp]
              rw [a2i_refines b 0 idMax (by decide) (by decide)]
              cases hp : parseRef b 0 idMax with
              | mk sb vb =>
                cases sb <;> simp [okValue, hp]
                rw [a2i_refines c 0 (Nat.min (idMax + 1 - vb) idMax) (by omega)
                  (by exact Nat.le_trans (Nat.min_le_right _ _) (by decide))]
                cases hq : parseRef c 0 (Nat.min (idMax + 1 - vb) idMax) with
                | mk sc vc => cases sc <;> simp [okValue, hq]
  · rw [ite_eq_right hlen, ite_eq_right hlen]

theorem cLoadRows_eq (ls : List (List Char)) : cLoadRows ls = loadRows ls := by
  unfold cLoadRows loadRows
  rw [show cParseLine = parseLine from funext cParseLine_eq]


/-! ## The owner matching and the covering decision -/

theorem cFindRange_corresponds {db : List PwEntry} {ls : List (List Char)} {u : Nat}
    (hdb : PwNamesUnique db) (hn : NonNumericNames db) (ho : NonNumericOwners db ls)
    {owner : String} (howner : owner ∈ (snapOf db u).names) (v : Nat) :
    (cFindRange db ls owner v).map (fun r => (r.row.start, r.row.count)) =
      (findRange (snapOf db u) (rowsOf db ls) owner v).map
        (fun r => (r.row.start, r.row.count)) := by
  have h1 := cFirstPass_corresponds (db := db) (ls := ls) (u := u)
    hdb hn ho howner v
  have h2 := cSecondPass_corresponds (db := db) (ls := ls) (u := u)
    hdb hn howner v
  rw [rowsOf_eq_filterMap] at h1
  rw [rowsOf_eq_filterMap] at h2
  rw [rowsOf_eq_filterMap]
  unfold cFindRange findRange
  rw [cLoadRows_eq]
  cases hfp : cFirstPass owner v (loadRows ls) with
  | some r =>
      have hmr : (firstRow v (NameHit owner v) (fun _ h => h.2)
          (List.filterMap (resolvedRaw db) (loadRows ls))).map
            (fun r => (r.row.start, r.row.count)) = some (r.row.start, r.row.count) := by
        rw [← h1, hfp]; rfl
      cases hfr : firstRow v (NameHit owner v) (fun _ h => h.2)
          (List.filterMap (resolvedRaw db) (loadRows ls)) with
      | none => rw [hfr] at hmr; simp at hmr
      | some m =>
          have hmk : (m.row.start, m.row.count) = (r.row.start, r.row.count) := by
            simpa [hfr] using hmr
          simp only [hfp, hfr, Option.map_some]
          rw [hmk]
  | none =>
      have hmr : (firstRow v (NameHit owner v) (fun _ h => h.2)
          (List.filterMap (resolvedRaw db) (loadRows ls))).map
            (fun r => (r.row.start, r.row.count)) = none := by
        rw [← h1, hfp]; rfl
      have hfrnone : firstRow v (NameHit owner v) (fun _ h => h.2)
          (List.filterMap (resolvedRaw db) (loadRows ls)) = none := by
        cases hfr : firstRow v (NameHit owner v) (fun _ h => h.2)
            (List.filterMap (resolvedRaw db) (loadRows ls)) with
        | none => rfl
        | some m => rw [hfr] at hmr; simp at hmr
      simp only [hfp, hfrnone, howner, ite_true, Option.map_none]
      exact h2

private theorem cScan_exhausted (db : List PwEntry) (ls : List (List Char))
    (owner : String) (start stop : Nat) (h : stop < start) :
    cScan db ls owner start stop = false := by
  rw [cScan.eq_def]
  simp only [dif_pos h]

private theorem cScan_none (db : List PwEntry) (ls : List (List Char))
    (owner : String) (start stop : Nat) (hr : ¬ stop < start)
    (hL : cFindRange db ls owner start = none) :
    cScan db ls owner start stop = false := by
  rw [cScan.eq_def]
  simp only [dif_neg hr, hL]

private theorem cScan_final (db : List PwEntry) (ls : List (List Char))
    (owner : String) (start stop : Nat) (hr : ¬ stop < start) (r : CRowAt start)
    (hL : cFindRange db ls owner start = some r)
    (hfin : stop ≤ r.row.start + r.row.count - 1) :
    cScan db ls owner start stop = true := by
  rw [cScan.eq_def]
  simp only [dif_neg hr, hL, dif_pos hfin]

private theorem cScan_advance (db : List PwEntry) (ls : List (List Char))
    (owner : String) (start stop : Nat) (hr : ¬ stop < start) (r : CRowAt start)
    (hL : cFindRange db ls owner start = some r)
    (hlt : ¬ stop ≤ r.row.start + r.row.count - 1) :
    cScan db ls owner start stop = cScan db ls owner (r.row.start + r.row.count) stop := by
  rw [cScan.eq_def]
  simp only [dif_neg hr, hL, dif_neg hlt]

theorem cScan_eq {db : List PwEntry} {ls : List (List Char)} {u : Nat}
    (hdb : PwNamesUnique db) (hn : NonNumericNames db) (ho : NonNumericOwners db ls)
    {owner : String} (howner : owner ∈ (snapOf db u).names) (start stop : Nat) :
    cScan db ls owner start stop =
      scan (findRange (snapOf db u) (rowsOf db ls)) owner start stop := by
  refine cScan.induct db ls owner stop
    (motive := fun x => cScan db ls owner x stop =
      scan (findRange (snapOf db u) (rowsOf db ls)) owner x stop) ?_ ?_ ?_ ?_ start
  · intro x hx
    rw [cScan_exhausted db ls owner x stop hx,
      scan_exhausted (findRange (snapOf db u) (rowsOf db ls)) owner x stop hx]
  · intro x hx hL
    have hcorr := cFindRange_corresponds (db := db) (ls := ls) (u := u)
      hdb hn ho howner x
    have hm : findRange (snapOf db u) (rowsOf db ls) owner x = none := by
      cases hf : findRange (snapOf db u) (rowsOf db ls) owner x with
      | none => rfl
      | some m => rw [hf] at hcorr; simp [hL] at hcorr
    rw [cScan_none db ls owner x stop hx hL,
      scan_none (findRange (snapOf db u) (rowsOf db ls)) owner x stop hx hm]
  · intro x hx r hL hfin
    have hcorr := cFindRange_corresponds (db := db) (ls := ls) (u := u)
      hdb hn ho howner x
    cases hf : findRange (snapOf db u) (rowsOf db ls) owner x with
    | none => rw [hL, hf] at hcorr; simp at hcorr
    | some m =>
        have hmk : (r.row.start, r.row.count) = (m.row.start, m.row.count) := by
          simpa [hL, hf] using hcorr
        have hs : r.row.start = m.row.start := congrArg Prod.fst hmk
        have hc : r.row.count = m.row.count := congrArg Prod.snd hmk
        have hfin' : stop ≤ m.row.start + m.row.count - 1 := by rw [← hs, ← hc]; exact hfin
        rw [cScan_final db ls owner x stop hx r hL hfin,
          scan_final (findRange (snapOf db u) (rowsOf db ls)) owner x stop hx m hf hfin']
  · intro x hx r hL hlt ih
    have hcorr := cFindRange_corresponds (db := db) (ls := ls) (u := u)
      hdb hn ho howner x
    cases hf : findRange (snapOf db u) (rowsOf db ls) owner x with
    | none => rw [hL, hf] at hcorr; simp at hcorr
    | some m =>
        have hmk : (r.row.start, r.row.count) = (m.row.start, m.row.count) := by
          simpa [hL, hf] using hcorr
        have hs : r.row.start = m.row.start := congrArg Prod.fst hmk
        have hc : r.row.count = m.row.count := congrArg Prod.snd hmk
        have hlt' : ¬ stop ≤ m.row.start + m.row.count - 1 := by rw [← hs, ← hc]; exact hlt
        rw [cScan_advance db ls owner x stop hx r hL hlt,
          scan_advance (findRange (snapOf db u) (rowsOf db ls)) owner x stop hx m hf hlt']
        rw [show m.row.start + m.row.count = r.row.start + r.row.count by rw [← hs, ← hc]]
        exact ih

theorem cHaveRange_eq {db : List PwEntry} {ls : List (List Char)} {u : Nat}
    (hdb : PwNamesUnique db) (hn : NonNumericNames db) (ho : NonNumericOwners db ls)
    {owner : String} (howner : owner ∈ (snapOf db u).names) (start count : Nat) :
    cHaveRange db ls owner start count =
      (FileBackend.scan (snapOf db u) (rowsOf db ls)).hasRange owner start count := by
  unfold cHaveRange
  by_cases h : count = 0
  · subst h
    rw [ite_eq_left rfl]
    change false = haveRange (findRange (snapOf db u) (rowsOf db ls)) owner start 0
    rw [haveRange_zero]
  · rw [ite_eq_right h]
    change cScan db ls owner start (start + count - 1) =
      haveRange (findRange (snapOf db u) (rowsOf db ls)) owner start count
    rw [haveRange_pos _ _ _ _ h]
    exact cScan_eq hdb hn ho howner start (start + count - 1)

theorem cHaveRange_covers {db : List PwEntry} {ls : List (List Char)} {u : Nat}
    (hdb : PwNamesUnique db) (hn : NonNumericNames db) (ho : NonNumericOwners db ls)
    {owner : String} (howner : owner ∈ (snapOf db u).names) {start count : Nat}
    (hpos : cHaveRange db ls owner start count = true) :
    Covers (rowsOf db ls) (snapOf db u) ⟨0, start, count⟩ := by
  rw [cHaveRange_eq hdb hn ho howner start count] at hpos
  exact scanBackend_covers (snapshotCoherent_rowsOf hdb) howner hpos

theorem cHaveRange_iff_covers {db : List PwEntry} {ls : List (List Char)} {u : Nat}
    (hdb : PwNamesUnique db) (hn : NonNumericNames db) (ho : NonNumericOwners db ls)
    {owner : String} (howner : owner ∈ (snapOf db u).names) {start count : Nat}
    (hcount : 0 < count) :
    cHaveRange db ls owner start count = true ↔
      Covers (rowsOf db ls) (snapOf db u) ⟨0, start, count⟩ := by
  constructor
  · intro hpos
    exact cHaveRange_covers hdb hn ho howner hpos
  · intro hcov
    rw [cHaveRange_eq hdb hn ho howner start count]
    exact scanBackend_complete howner hcount hcov

theorem cEnv_authorized {db : List PwEntry} {ls : List (List Char)} {u : Nat}
    (hdb : PwNamesUnique db) (hn : NonNumericNames db) (ho : NonNumericOwners db ls)
    {owner : String} (howner : owner ∈ (snapOf db u).names) {r : ParsedRow}
    (hgrant : cHaveRange db ls owner r.lower r.count = true) :
    Authorized (rowsOf db ls) (snapOf db u) r.toMap := by
  have hgrant' : (FileBackend.scan (snapOf db u) (rowsOf db ls)).hasRange
      owner r.lower r.count = true := by
    rw [← cHaveRange_eq hdb hn ho howner r.lower r.count]
    exact hgrant
  exact pilot_file_authorized (snapshotCoherent_rowsOf hdb) howner hgrant'

/-! ## The numeric-login-name disposition -/

/-- The observed database of N13's A5: the entry named `"1000"` has uid `7`. -/
def numericDb : List PwEntry := [⟨"1000", 7⟩]

def numericLineOwner : List Char := ['1','0','0','0',':','1','0','0',':','2']

def numericLineUid : List Char := ['7',':','1','0','0',':','2']

private theorem accepts100 : Accepts ['1','0','0'] 0 idMax 100 := by
  refine ⟨?_, by decide, by decide⟩
  refine ⟨[], .none, ['1','0','0'], ?_, ?_, ?_, ?_⟩
  · simp [Sign.toChars]
  · simp [AllSpace]
  · simp [SignAllows]
  · have h1 : 48 < ('1' : Char).toNat := by decide
    have h2 : ('1' : Char).toNat ≤ 57 := by decide
    have hall : AllDigits isDig ['0','0'] := by decide
    have hv : decVal ['1','0','0'] = 100 := by decide
    simpa [hv] using DenotesBody.dec (c := '1') (cs := ['0','0']) h1 h2 hall

private theorem acceptsCount : Accepts ['2'] 0 (Nat.min (idMax + 1 - 100) idMax) 2 := by
  refine ⟨?_, by decide, by decide⟩
  refine ⟨[], .none, ['2'], ?_, ?_, ?_, ?_⟩
  · simp [Sign.toChars]
  · simp [AllSpace]
  · simp [SignAllows]
  · have h1 : 48 < ('2' : Char).toNat := by decide
    have h2 : ('2' : Char).toNat ≤ 57 := by decide
    have hall : AllDigits isDig [] := by decide
    have hv : decVal ['2'] = 2 := by decide
    simpa [hv] using DenotesBody.dec (c := '2') (cs := []) h1 h2 hall

private theorem splitColon_owner :
    splitColon numericLineOwner = [['1','0','0','0'],['1','0','0'],['2']] := by
  apply splitColon_complete (l := numericLineOwner)
  · rfl
  · intro c hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> decide
  · intro c hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  · intro c hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    subst hc
    decide

private theorem splitColon_uid :
    splitColon numericLineUid = [['7'],['1','0','0'],['2']] := by
  apply splitColon_complete (l := numericLineUid)
  · rfl
  · intro c hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    subst hc
    decide
  · intro c hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  · intro c hc
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    subst hc
    decide

private theorem parseLine_owner : parseLine numericLineOwner = some ⟨"1000", 100, 2⟩ := by
  apply parseLine_complete (f0 := ['1','0','0','0']) (f1 := ['1','0','0']) (f2 := ['2'])
  · exact splitColon_owner
  · simp
  · simp
  · simp
  · decide
  · exact accepts100
  · exact acceptsCount

private theorem parseLine_uid : parseLine numericLineUid = some ⟨"7", 100, 2⟩ := by
  apply parseLine_complete (f0 := ['7']) (f1 := ['1','0','0']) (f2 := ['2'])
  · exact splitColon_uid
  · simp
  · simp
  · simp
  · decide
  · exact accepts100
  · exact acceptsCount

private theorem loadRows_owner : loadRows [numericLineOwner] = [⟨"1000", 100, 2⟩] := by
  unfold loadRows
  have hnis : nisLine numericLineOwner = false := by decide
  rw [show List.filter (fun l => !nisLine l) [numericLineOwner] = [numericLineOwner] by
    simp [hnis]]
  simp [parseLine_owner]

private theorem loadRows_uid : loadRows [numericLineUid] = [⟨"7", 100, 2⟩] := by
  unfold loadRows
  have hnis : nisLine numericLineUid = false := by decide
  rw [show List.filter (fun l => !nisLine l) [numericLineUid] = [numericLineUid] by
    simp [hnis]]
  simp [parseLine_uid]

private theorem rowsOf_owner_nil : rowsOf numericDb [numericLineOwner] = [] := by
  rw [rowsOf_eq_filterMap, loadRows_owner]
  decide

private theorem rowsOf_uid :
    rowsOf numericDb [numericLineUid] = [⟨⟨7, "1000"⟩, 100, 2⟩] := by
  rw [rowsOf_eq_filterMap, loadRows_uid]
  decide

private theorem cSameUser_numeric : cSameUser numericDb "7" "1000" = false := by
  unfold cSameUser cResolveName
  have hg7 : cGetUid ("7" : String).toList = some 7 := by decide
  have hg1000 : cGetUid ("1000" : String).toList = some 1000 := by decide
  have hpw7 : pwByUid numericDb 7 = some ⟨"1000", 7⟩ := by decide
  have hpw1000 : pwByUid numericDb 1000 = none := by decide
  rw [hg7, hg1000]
  dsimp only
  rw [hpw7, hpw1000]
  rfl

private theorem numericDb_unique : PwNamesUnique numericDb := by
  intro e1 h1 e2 h2 hname
  simp only [numericDb, List.mem_cons, List.mem_nil_iff, or_false] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp_all

private theorem numericDb_name_mem : ("1000" : String) ∈ (snapOf numericDb 7).names := by
  decide

/-- C grants and the model refuses: the stored bytes match the caller's name, but
the field is a numeral that resolves to no entry. -/
theorem numericName_cGrants_modelDenies :
    PwNamesUnique numericDb ∧ ("1000" : String) ∈ (snapOf numericDb 7).names ∧
      cHaveRange numericDb [numericLineOwner] "1000" 100 2 = true ∧
      (FileBackend.scan (snapOf numericDb 7)
        (rowsOf numericDb [numericLineOwner])).hasRange "1000" 100 2 = false := by
  refine ⟨numericDb_unique, numericDb_name_mem, ?_, ?_⟩
  · have hload : cLoadRows [numericLineOwner] = [⟨"1000", 100, 2⟩] := by
      rw [cLoadRows_eq, loadRows_owner]
    have hfind : cFindRange numericDb [numericLineOwner] "1000" 100 =
        some ⟨⟨"1000", 100, 2⟩, by decide⟩ := by
      rw [cFindRange, hload, cFirstPass, firstRaw]
      rw [dif_pos (show (⟨"1000", 100, 2⟩ : RawRow).count ≠ 0 ∧
          (⟨"1000", 100, 2⟩ : RawRow).ownerField = "1000" ∧ InRange 100 2 100 from
        ⟨by decide, rfl, by decide⟩)]
    unfold cHaveRange
    rw [ite_eq_right (by decide : ¬ (2 : Nat) = 0)]
    rw [cScan_final numericDb [numericLineOwner] "1000" 100 101 (by decide)
      ⟨⟨"1000", 100, 2⟩, by decide⟩ hfind (by decide)]
  · have hrows : rowsOf numericDb [numericLineOwner] = [] := rowsOf_owner_nil
    have hfr : findRange (snapOf numericDb 7) (rowsOf numericDb [numericLineOwner])
        "1000" 100 = none := by
      rw [hrows]; simp [findRange, firstRow]
    change haveRange (findRange (snapOf numericDb 7)
      (rowsOf numericDb [numericLineOwner])) "1000" 100 2 = false
    rw [haveRange_pos _ _ _ _ (by decide)]
    rw [scan_none _ _ _ _ (by decide) hfr]

/-- C refuses and the model grants: the field is a numeral resolving to the
caller's entry by uid, but C resolves the caller's own name numerically. -/
theorem numericName_cRefuses_modelGrants :
    PwNamesUnique numericDb ∧ ("1000" : String) ∈ (snapOf numericDb 7).names ∧
      cHaveRange numericDb [numericLineUid] "1000" 100 2 = false ∧
      (FileBackend.scan (snapOf numericDb 7)
        (rowsOf numericDb [numericLineUid])).hasRange "1000" 100 2 = true := by
  refine ⟨numericDb_unique, numericDb_name_mem, ?_, ?_⟩
  · have hload : cLoadRows [numericLineUid] = [⟨"7", 100, 2⟩] := by
      rw [cLoadRows_eq, loadRows_uid]
    have hfirst : cFirstPass "1000" 100 (cLoadRows [numericLineUid]) = none := by
      rw [hload, cFirstPass, firstRaw]
      rw [dif_neg (show ¬ ((⟨"7", 100, 2⟩ : RawRow).count ≠ 0 ∧
          (⟨"7", 100, 2⟩ : RawRow).ownerField = "1000" ∧ InRange 100 2 100) from by
        rintro ⟨-, hf, -⟩
        exact absurd hf (by decide))]
      rfl
    have hsecond : cSecondPass numericDb "1000" 100 (cLoadRows [numericLineUid]) = none := by
      rw [hload, cSecondPass, firstRaw]
      rw [dif_neg (show ¬ ((⟨"7", 100, 2⟩ : RawRow).count ≠ 0 ∧
          InRange 100 2 100 ∧ cSameUser numericDb "7" "1000" = true) from by
        rintro ⟨-, -, hs⟩
        rw [cSameUser_numeric] at hs
        exact absurd hs (by decide))]
      rfl
    have hfind : cFindRange numericDb [numericLineUid] "1000" 100 = none := by
      rw [cFindRange, hfirst]
      exact hsecond
    unfold cHaveRange
    rw [ite_eq_right (by decide : ¬ (2 : Nat) = 0)]
    rw [cScan_none numericDb [numericLineUid] "1000" 100 101 (by decide) hfind]
  · have hrows : rowsOf numericDb [numericLineUid] = [⟨⟨7, "1000"⟩, 100, 2⟩] := rowsOf_uid
    have hfr : findRange (snapOf numericDb 7) (rowsOf numericDb [numericLineUid])
        "1000" 100 = some ⟨⟨⟨7, "1000"⟩, 100, 2⟩, by decide⟩ := by
      rw [hrows, findRange, firstRow]
      rw [dif_pos (show NameHit "1000" 100 ⟨⟨7, "1000"⟩, 100, 2⟩ from
        ⟨rfl, by decide⟩)]
    change haveRange (findRange (snapOf numericDb 7)
      (rowsOf numericDb [numericLineUid])) "1000" 100 2 = true
    rw [haveRange_pos _ _ _ _ (by decide)]
    rw [scan_final _ _ _ _ (by decide) ⟨⟨⟨7, "1000"⟩, 100, 2⟩, by decide⟩ hfr (by decide)]

/-- The disposition, two-sided: both disagreements are realized at the same
admitted database and caller. -/
theorem numericName_two_sided :
    (PwNamesUnique numericDb ∧ ("1000" : String) ∈ (snapOf numericDb 7).names ∧
      cHaveRange numericDb [numericLineOwner] "1000" 100 2 = true ∧
      (FileBackend.scan (snapOf numericDb 7)
        (rowsOf numericDb [numericLineOwner])).hasRange "1000" 100 2 = false) ∧
    (PwNamesUnique numericDb ∧ ("1000" : String) ∈ (snapOf numericDb 7).names ∧
      cHaveRange numericDb [numericLineUid] "1000" 100 2 = false ∧
      (FileBackend.scan (snapOf numericDb 7)
        (rowsOf numericDb [numericLineUid])).hasRange "1000" 100 2 = true) :=
  ⟨numericName_cGrants_modelDenies, numericName_cRefuses_modelGrants⟩

/-- No uniform grant-or-refusal correspondence holds over the admitted inputs. -/
theorem numericName_no_uniform_correspondence :
    ¬ (∀ (db : List PwEntry) (ls : List (List Char)) (u : Nat) (owner : String)
        (start count : Nat), PwNamesUnique db → owner ∈ (snapOf db u).names →
        cHaveRange db ls owner start count =
          (FileBackend.scan (snapOf db u) (rowsOf db ls)).hasRange owner start count) := by
  intro h
  have hd := h numericDb [numericLineOwner] 7 "1000" 100 2 numericDb_unique numericDb_name_mem
  rw [numericName_cGrants_modelDenies.2.2.1,
    numericName_cGrants_modelDenies.2.2.2] at hd
  exact Bool.noConfusion hd

end Sealean.Newuidmap
