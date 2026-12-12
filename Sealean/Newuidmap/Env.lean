/-
The environment the file backend scans: the `/etc/subuid` line parse and owner
resolution.

`subordinate_parse` (lib/subordinateio.c:97-130) turns one line into a
`struct subordinate_range`, and `getpw_uid_or_nam` (lib/shadow/passwd/getpw.h:21-27)
resolves the stored owner field through `getpwuid` or `getpwnam`. This module
builds the row store the file backend scans, as `commonio_open` would load it,
and the passwd snapshot the caller is resolved against, so that
`SnapshotCoherent` and the store's bounds are derived from a text and a passwd
snapshot rather than assumed.
-/

import Sealean.Newuidmap.Conversion
import Sealean.Newuidmap.Pilot
import Init.Omega

namespace Sealean.Newuidmap

/-! ## Vocabulary -/

/-- A resolved passwd entry: the two fields this item reads. -/
structure PwEntry where
  name : String
  uid : Nat
  deriving DecidableEq, Repr

/-- `struct subordinate_range` before owner resolution: the stored owner field and
the two converted numbers. -/
structure RawRow where
  ownerField : String
  start : Nat
  count : Nat
  deriving DecidableEq, Repr

/-- `maxof(id_t)`: `uid_t`'s maximum on the admitted LP64 profile. -/
def idMax : Nat := convU32Max

def isColon (c : Char) : Bool := c.toNat = 58

def ColonFree (cs : List Char) : Prop := ∀ c ∈ cs, c ≠ ':'

/-- A `dropWhile` result that begins with a character is shorter than the list it
was taken from, so its tail is a strictly shorter list. -/
private theorem dropWhile_tail_length_lt {p : Char → Bool} :
    ∀ {cs tl : List Char} {x : Char}, cs.dropWhile p = x :: tl → tl.length < cs.length
  | [], _, _, h => by cases h
  | c :: cs, tl, x, h => by
      cases hc : p c
      · simp only [List.dropWhile_cons, hc] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [List.length_cons]
        omega
      · simp only [List.dropWhile_cons, hc] at h
        have ih := dropWhile_tail_length_lt (p := p) (cs := cs) (tl := tl) (x := x) h
        simp only [List.length_cons]
        omega

/-- `strsep2arr(line, ":", fields)` for `SUBID_NFIELDS = 3`: the line split at every
`':'`, so a trailing separator yields a final empty field, exactly as `strsep` does. -/
def splitColon : List Char → List (List Char)
  | [] => [[]]
  | cs =>
      let f := cs.takeWhile (fun c => !isColon c)
      let r := cs.dropWhile (fun c => !isColon c)
      match _h : r with
      | [] => [f]
      | _ :: tl => f :: splitColon tl
termination_by cs => cs.length
decreasing_by
  simp_wf
  exact dropWhile_tail_length_lt _h

/-- `name_is_nis`: a line whose first byte is `+` or `-` carries no row. -/
def nisLine : List Char → Bool
  | [] => false
  | c :: _ => c.toNat = 43 ∨ c.toNat = 45

/-- `subordinate_parse` on the line content that `stpsep` already stripped of its
newline: a failing line yields no row and does not fail the load. -/
def parseLine (l : List Char) : Option RawRow :=
  if l.length < 1024 then
    match splitColon l with
    | [f0, f1, f2] =>
        if f0 = [] ∨ f1 = [] ∨ f2 = [] then none
        else
          match okValue (parseRef f1 0 idMax) with
          | none => none
          | some st =>
              match okValue (parseRef f2 0 (Nat.min (idMax + 1 - st) idMax)) with
              | none => none
              | some ct => some ⟨String.ofList f0, st, ct⟩
    | _ => none
  else none

/-- `commonio_open`'s load over already-split lines: NIS lines are skipped before
`cio_parse`, and a line `cio_parse` refuses contributes no row. -/
def loadRows (ls : List (List Char)) : List RawRow :=
  (ls.filter (fun l => !nisLine l)).filterMap parseLine

/-- The name→uid tie the snapshot needs: a name identifies one entry. -/
def PwNamesUnique (db : List PwEntry) : Prop :=
  ∀ e₁ ∈ db, ∀ e₂ ∈ db, e₁.name = e₂.name → e₁ = e₂

def pwByName (db : List PwEntry) (name : String) : Option PwEntry :=
  db.find? (fun e => decide (e.name = name))

def pwByUid (db : List PwEntry) (uid : Nat) : Option PwEntry :=
  db.find? (fun e => decide (e.uid = uid))

def principal (e : PwEntry) : Principal := ⟨e.uid, e.name⟩

/-- `get_uid`'s accepted language: optional leading whitespace, an optional sign that
is only allowed for zero, a nonempty digit run (base 10), the whole field consumed,
and a value that fits `uid_t`. -/
def NumField (s : List Char) (v : Nat) : Prop :=
  ∃ (pre : List Char) (sg : Sign) (body : List Char),
    s = pre ++ Sign.toChars sg ++ body ∧ AllSpace pre ∧
      body ≠ [] ∧ AllDigits isDig body ∧ v = decVal body ∧ SignAllows sg v ∧
      v ≤ convU32Max

/-- The executable form of `NumField`. -/
def signOk : Sign → Nat → Bool
  | .minus, v => v = 0
  | _, _ => true

def numField (s : List Char) : Option Nat :=
  let t := s.dropWhile isSpace
  let p := stripSign t
  if p.2.isEmpty || !(p.2.all isDig) then none
  else
    let v := decVal p.2
    if signOk p.1 v && decide (v ≤ convU32Max) then some v else none

/-- `getpw_uid_or_nam`: a decimal numeral resolves through `getpwuid`, anything else
through `getpwnam`. -/
def resolveName (db : List PwEntry) (field : String) : Option Principal :=
  match numField field.toList with
  | some u => (pwByUid db u).map principal
  | none => (pwByName db field).map principal

def namesOfUid (db : List PwEntry) (u : Nat) : List String :=
  (db.filter (fun e => decide (e.uid = u))).map (fun e => e.name)

/-- The snapshot of the caller `u` in the admitted passwd database. -/
def snapOf (db : List PwEntry) (u : Nat) : IdentitySnapshot := ⟨u, namesOfUid db u⟩

/-- The store the file backend scans: every line that parsed, with its owner field
resolved into a principal; an unresolvable field contributes no row. -/
def rowsOf (db : List PwEntry) (ls : List (List Char)) : List Delegation :=
  (loadRows ls).filterMap (fun r =>
    match resolveName db r.ownerField with
    | some p => some ⟨p, r.start, r.count⟩
    | none => none)


/-! ## The field split -/

/-- The line rebuilt from its split fields. -/
private def joinColon : List (List Char) → List Char
  | [] => []
  | [f] => f
  | f :: g :: gs => f ++ ':' :: joinColon (g :: gs)

private theorem colon_of_isColon {c : Char} (h : isColon c = true) : c = ':' := by
  have h2 : c.toNat = 58 := by simpa [isColon] using h
  exact Char.toNat_inj.mp (by rw [h2]; rfl)

private theorem not_colon_of_isColon {c : Char} (h : isColon c = false) : c ≠ ':' := by
  intro hcol
  subst hcol
  simp [isColon] at h

private theorem isColon_false_of_ne {c : Char} (h : c ≠ ':') : isColon c = false := by
  cases hc : isColon c with
  | true => exact absurd (colon_of_isColon hc) h
  | false => rfl

private theorem notColon_true_of_ne {c : Char} (h : c ≠ ':') :
    (fun x => !isColon x) c = true := by
  have hf : isColon c = false := isColon_false_of_ne h
  show !isColon c = true
  rw [hf]
  rfl

private theorem colonFree_takeWhile (cs : List Char) :
    ColonFree (cs.takeWhile (fun c => !isColon c)) := by
  intro c hc
  have hall := List.all_takeWhile (p := fun c => !isColon c) (l := cs)
  have hp : (fun c => !isColon c) c = true := List.all_eq_true.mp hall c hc
  have hh : isColon c = false := by simpa using hp
  exact not_colon_of_isColon hh

/-- The head of a nonempty `dropWhile` result is a character the predicate refuses,
and comes from the input list. -/
private theorem dropWhile_head {p : Char → Bool} :
    ∀ {cs : List Char} {head : Char} {tl : List Char}, cs.dropWhile p = head :: tl →
      head ∈ cs ∧ p head = false
  | [], _, _, h => by simp [List.dropWhile_nil] at h
  | c :: cs, head, tl, h => by
      by_cases hpc : p c = true
      · rw [List.dropWhile_cons, ite_eq_left hpc] at h
        obtain ⟨hmem, hp⟩ := dropWhile_head h
        exact ⟨by simp [hmem], hp⟩
      · have hpf : p c = false := by
          cases hp : p c with
          | false => rfl
          | true => exact absurd hp hpc
        rw [List.dropWhile_cons, ite_eq_right hpc] at h
        simp only [List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨by simp, hpf⟩

private theorem splitColon_of_dropWhile_nil {cs : List Char}
    (h : cs.dropWhile (fun c => !isColon c) = []) :
    splitColon cs = [cs.takeWhile (fun c => !isColon c)] := by
  cases cs with
  | nil => rw [splitColon.eq_1]; rfl
  | cons c cs =>
    rw [splitColon.eq_2 (c :: cs) (by simp), h]

private theorem splitColon_of_dropWhile_cons {cs : List Char} {head : Char} {tl : List Char}
    (h : cs.dropWhile (fun c => !isColon c) = head :: tl) :
    splitColon cs = cs.takeWhile (fun c => !isColon c) :: splitColon tl := by
  cases cs with
  | nil => rw [List.dropWhile_nil] at h; exact absurd h (by simp)
  | cons c cs =>
    rw [splitColon.eq_2 (c :: cs) (by simp), h]

/-- A split result rebuilds its input, and every field it holds is colon-free. -/
private theorem splitColon_sound_aux (l : List Char) :
    ∀ fs : List (List Char), splitColon l = fs →
      fs ≠ [] ∧ l = joinColon fs ∧ ∀ f ∈ fs, ColonFree f := by
  refine splitColon.induct
    (motive := fun l => ∀ fs : List (List Char), splitColon l = fs →
      fs ≠ [] ∧ l = joinColon fs ∧ ∀ f ∈ fs, ColonFree f)
    (fun fs h => ?_) (fun cs hne hr => ?_) (fun cs hne head tl hr ih => ?_) l
  · rw [splitColon.eq_1] at h
    cases h
    refine ⟨by simp, ?_, ?_⟩
    · simp [joinColon]
    · intro f hf
      rw [List.mem_singleton] at hf
      subst hf
      intro c hc
      simp at hc
  · intro fs h
    rw [splitColon_of_dropWhile_nil hr] at h
    cases h
    refine ⟨by simp, ?_, ?_⟩
    · simp only [joinColon]
      have h1 : cs.takeWhile (fun c => !isColon c) ++ cs.dropWhile (fun c => !isColon c) = cs :=
        List.takeWhile_append_dropWhile
      rw [hr, List.append_nil] at h1
      exact h1.symm
    · intro f hf
      rw [List.mem_singleton] at hf
      subst hf
      exact colonFree_takeWhile cs
  · intro fs h
    rw [splitColon_of_dropWhile_cons hr] at h
    cases h
    obtain ⟨hne', hjoin, hcf⟩ := ih (splitColon tl) rfl
    refine ⟨by simp, ?_, ?_⟩
    · cases hsp : splitColon tl with
      | nil => exact absurd hsp hne'
      | cons g gs =>
        have hh : isColon head = true := by
          simpa using (dropWhile_head (p := fun c => !isColon c) hr).2
        have hhead : head = ':' := colon_of_isColon hh
        rw [hsp] at hjoin
        have hJ : joinColon (cs.takeWhile (fun c => !isColon c) :: g :: gs)
            = cs.takeWhile (fun c => !isColon c) ++ ':' :: tl := by
          rw [hjoin]
          simp only [joinColon]
        have hdd : cs.takeWhile (fun c => !isColon c) ++ ':' :: tl = cs := by
          rw [← hhead, ← hr]
          exact List.takeWhile_append_dropWhile
        rw [hJ, hdd]
    · intro f hf
      rw [List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact colonFree_takeWhile cs
      · exact hcf f hf

/-- A colon-free line is one field. -/
private theorem splitColon_colonFree {l : List Char} (hf : ColonFree l) : splitColon l = [l] := by
  refine splitColon.induct (motive := fun l => ColonFree l → splitColon l = [l])
    (fun _ => ?_) (fun cs hne hr => ?_) (fun cs hne head tl hr ih => ?_) l hf
  · rw [splitColon.eq_1]
  · intro hf
    rw [splitColon_of_dropWhile_nil hr]
    have h2 : cs.takeWhile (fun c => !isColon c) = cs := by
      have h3 := List.takeWhile_append_dropWhile (p := fun c => !isColon c) (l := cs)
      rw [hr, List.append_nil] at h3
      exact h3
    rw [h2]
  · intro hf
    obtain ⟨hmem, hp⟩ := dropWhile_head (p := fun c => !isColon c) hr
    have hh : isColon head = true := by simpa using hp
    exact absurd (colon_of_isColon hh) (hf head hmem)

/-- A separator's own field is empty. -/
private theorem takeWhile_notColon_cons (rest : List Char) :
    ((':' :: rest).takeWhile (fun c => !isColon c)) = [] := by
  rw [List.takeWhile_cons]
  rfl

/-- A colon-free field followed by a separator is one split field. -/
private theorem splitColon_append_colon {f : List Char} (hf : ColonFree f) (rest : List Char) :
    splitColon (f ++ ':' :: rest) = f :: splitColon rest := by
  induction f with
  | nil =>
    rw [List.nil_append]
    have hdrop : ((':' :: rest).dropWhile (fun c => !isColon c)) = ':' :: rest := by
      rw [List.dropWhile_cons]
      rfl
    have htw : ((':' :: rest).takeWhile (fun c => !isColon c)) = [] :=
      takeWhile_notColon_cons rest
    rw [splitColon_of_dropWhile_cons hdrop, htw]
  | cons c cs ih =>
    have hc : c ≠ ':' := fun hc => hf c (by simp) hc
    have hcf : ColonFree cs := fun x hx => hf x (by simp [hx])
    have hpc : (fun c => !isColon c) c = true := notColon_true_of_ne hc
    have hdropX : (cs ++ ':' :: rest).dropWhile (fun c => !isColon c) = ':' :: rest := by
      rw [List.dropWhile_append_of_pos (p := fun c => !isColon c)
        (fun a ha => notColon_true_of_ne (hcf a ha)), List.dropWhile_cons]
      rfl
    have htwX : (cs ++ ':' :: rest).takeWhile (fun c => !isColon c) = cs := by
      rw [List.takeWhile_append_of_pos (p := fun c => !isColon c)
        (fun a ha => notColon_true_of_ne (hcf a ha)), takeWhile_notColon_cons, List.append_nil]
    have hdrop : ((c :: cs) ++ ':' :: rest).dropWhile (fun c => !isColon c) = ':' :: rest := by
      rw [List.cons_append, List.dropWhile_cons, ite_eq_left hpc]
      exact hdropX
    have htw : ((c :: cs) ++ ':' :: rest).takeWhile (fun c => !isColon c) = c :: cs := by
      rw [List.cons_append, List.takeWhile_cons, ite_eq_left hpc, htwX]
    rw [splitColon_of_dropWhile_cons hdrop, htw]

/-- Every colon-free field list is the split of its rebuild. -/
private theorem splitColon_complete_aux :
    ∀ fs : List (List Char), fs ≠ [] → (∀ f ∈ fs, ColonFree f) →
      splitColon (joinColon fs) = fs := by
  intro fs
  induction fs with
  | nil => intro hne _; exact absurd rfl hne
  | cons f fs ih =>
    intro hne hcf
    cases fs with
    | nil =>
      show splitColon f = [f]
      exact splitColon_colonFree (hcf f (by simp))
    | cons g gs =>
      show splitColon (f ++ ':' :: joinColon (g :: gs)) = f :: g :: gs
      rw [splitColon_append_colon (hcf f (by simp))]
      rw [ih (by simp) (fun x hx => hcf x (by simp [hx]))]

/-! ## The line format -/

theorem splitColon_spec {l f0 f1 f2 : List Char} (h : splitColon l = [f0, f1, f2]) : l = f0 ++ ':' :: (f1 ++ ':' :: f2) ∧ ColonFree f0 ∧ ColonFree f1 ∧ ColonFree f2 := by
  obtain ⟨hne, hjoin, hcf⟩ := splitColon_sound_aux l [f0, f1, f2] h
  refine ⟨?_, hcf f0 (by simp), hcf f1 (by simp), hcf f2 (by simp)⟩
  rw [hjoin]
  simp [joinColon]

theorem splitColon_complete {l f0 f1 f2 : List Char} (hl : l = f0 ++ ':' :: (f1 ++ ':' :: f2)) (h0 : ColonFree f0) (h1 : ColonFree f1) (h2 : ColonFree f2) : splitColon l = [f0, f1, f2] := by
  have h := splitColon_complete_aux [f0, f1, f2] (by simp) (by
    intro f hf
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2)
  rw [hl]
  simpa [joinColon] using h

theorem parseLine_sound {l : List Char} {r : RawRow} (h : parseLine l = some r) : l.length < 1024 ∧ ∃ f0 f1 f2 : List Char, splitColon l = [f0, f1, f2] ∧ f0 ≠ [] ∧ f1 ≠ [] ∧ f2 ≠ [] ∧ r.ownerField = String.ofList f0 ∧ Accepts f1 0 idMax r.start ∧ Accepts f2 0 (Nat.min (idMax + 1 - r.start) idMax) r.count := by
  unfold parseLine at h
  by_cases hlen : l.length < 1024
  · rw [ite_eq_left hlen] at h
    cases hsp : splitColon l with
    | nil => rw [hsp] at h; exact absurd h (by simp)
    | cons a as =>
      cases as with
      | nil => rw [hsp] at h; exact absurd h (by simp)
      | cons b bs =>
        cases bs with
        | nil => rw [hsp] at h; exact absurd h (by simp)
        | cons c cs =>
          cases cs with
          | cons d ds => rw [hsp] at h; exact absurd h (by simp)
          | nil =>
            rw [hsp] at h
            dsimp only at h
            by_cases hemp : a = [] ∨ b = [] ∨ c = []
            · rw [ite_eq_left hemp] at h; exact absurd h (by simp)
            · rw [ite_eq_right hemp] at h
              cases hv : okValue (parseRef b 0 idMax) with
              | none => rw [hv] at h; exact absurd h (by simp)
              | some st =>
                rw [hv] at h
                dsimp only at h
                cases hw : okValue (parseRef c 0 (Nat.min (idMax + 1 - st) idMax)) with
                | none => rw [hw] at h; exact absurd h (by simp)
                | some ct =>
                  rw [hw] at h
                  dsimp only at h
                  cases h
                  obtain ⟨hok1, hval1⟩ := okValue_eq_some.mp hv
                  obtain ⟨hok2, hval2⟩ := okValue_eq_some.mp hw
                  refine ⟨hlen, a, b, c, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · rfl
                  · intro hh; exact hemp (Or.inl hh)
                  · intro hh; exact hemp (Or.inr (Or.inl hh))
                  · intro hh; exact hemp (Or.inr (Or.inr hh))
                  · rfl
                  · exact hval1 ▸ parseRef_sound hok1
                  · exact hval2 ▸ parseRef_sound hok2
  · rw [ite_eq_right hlen] at h
    exact absurd h (by simp)

theorem parseLine_complete {l f0 f1 f2 : List Char} {st ct : Nat} (hsplit : splitColon l = [f0, f1, f2]) (h0 : f0 ≠ []) (h1 : f1 ≠ []) (h2 : f2 ≠ []) (hlen : l.length < 1024) (hs : Accepts f1 0 idMax st) (hc : Accepts f2 0 (Nat.min (idMax + 1 - st) idMax) ct) : parseLine l = some ⟨String.ofList f0, st, ct⟩ := by
  have hid : idMax ≤ convU64Max := by unfold idMax convU32Max convU64Max; decide
  have hmin : Nat.min (idMax + 1 - st) idMax ≤ convU64Max :=
    Nat.le_trans (Nat.min_le_right _ _) hid
  have hv1 : okValue (parseRef f1 0 idMax) = some st :=
    okValue_eq_some.mpr (parseRef_complete hid hs)
  have hv2 : okValue (parseRef f2 0 (Nat.min (idMax + 1 - st) idMax)) = some ct :=
    okValue_eq_some.mpr (parseRef_complete hmin hc)
  unfold parseLine
  rw [ite_eq_left hlen, hsplit]
  dsimp only
  simp only [hv1, hv2]
  rw [ite_eq_right (by
    intro hemp
    rcases hemp with hh | hh | hh
    · exact h0 hh
    · exact h1 hh
    · exact h2 hh)]

theorem loadRows_sound {ls : List (List Char)} {r : RawRow} (h : r ∈ loadRows ls) : ∃ l ∈ ls, nisLine l = false ∧ parseLine l = some r := by
  unfold loadRows at h
  obtain ⟨l, hl, hparse⟩ := List.mem_filterMap.mp h
  obtain ⟨hlmem, hnis⟩ := List.mem_filter.mp hl
  exact ⟨l, hlmem, by simpa using hnis, hparse⟩


/-! ## The numeric field -/

/-- A sign's characters, split from the rest of a numeral. -/
private theorem stripSign_spec' (t : List Char) :
    t = Sign.toChars (stripSign t).1 ++ (stripSign t).2 := by
  cases t with
  | nil => rfl
  | cons c cs =>
    by_cases h45 : c.toNat = 45
    · have hc : c = '-' := Char.toNat_inj.mp (by rw [h45]; rfl)
      subst hc
      rfl
    · by_cases h43 : c.toNat = 43
      · have hc : c = '+' := Char.toNat_inj.mp (by rw [h43]; rfl)
        subst hc
        rfl
      · simp only [stripSign]
        rw [ite_eq_right h45, ite_eq_right h43]
        rfl

private theorem isSpace_false_of_ge {c : Char} (h : 48 ≤ c.toNat) : isSpace c = false := by
  have h32 : c.toNat ≠ 32 := by omega
  have h9 : c.toNat ≠ 9 := by omega
  have h10 : c.toNat ≠ 10 := by omega
  have h11 : c.toNat ≠ 11 := by omega
  have h12 : c.toNat ≠ 12 := by omega
  have h13 : c.toNat ≠ 13 := by omega
  simp [isSpace, h32, h9, h10, h11, h12, h13]

private theorem dropWhile_self_of_head {c : Char} {cs : List Char} (h : isSpace c = false) :
    (c :: cs).dropWhile isSpace = c :: cs := by
  rw [List.dropWhile_cons, ite_eq_right]
  rw [h]
  simp

private theorem dropWhile_spaces_append {pre rest : List Char} (h : AllSpace pre) :
    (pre ++ rest).dropWhile isSpace = rest.dropWhile isSpace := by
  rw [List.dropWhile_append_of_pos (p := isSpace) (List.all_eq_true.mp h)]

private theorem dropWhile_toChars_digits {sg : Sign} {body : List Char}
    (hne : body ≠ []) (hall : AllDigits isDig body) :
    (Sign.toChars sg ++ body).dropWhile isSpace = Sign.toChars sg ++ body := by
  cases sg with
  | none =>
    simp only [Sign.toChars, List.nil_append]
    cases body with
    | nil => exact absurd rfl hne
    | cons c cs =>
      apply dropWhile_self_of_head
      have hc : isDig c = true := List.all_eq_true.mp hall c (by simp)
      have hb : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by simpa [isDig] using hc
      exact isSpace_false_of_ge hb.1
  | plus =>
    simp only [Sign.toChars]
    exact dropWhile_self_of_head (by decide : isSpace '+' = false)
  | minus =>
    simp only [Sign.toChars]
    exact dropWhile_self_of_head (by decide : isSpace '-' = false)

private theorem stripSign_toChars_digits {sg : Sign} {body : List Char}
    (hne : body ≠ []) (hall : AllDigits isDig body) :
    stripSign (Sign.toChars sg ++ body) = (sg, body) := by
  cases sg with
  | none =>
    simp only [Sign.toChars, List.nil_append]
    cases body with
    | nil => exact absurd rfl hne
    | cons c cs =>
      have hc : isDig c = true := List.all_eq_true.mp hall c (by simp)
      have hb : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by simpa [isDig] using hc
      simp only [stripSign]
      rw [ite_eq_right (by omega : ¬(c.toNat = 45)),
        ite_eq_right (by omega : ¬(c.toNat = 43))]
  | plus =>
    simp only [Sign.toChars]
    rfl
  | minus =>
    simp only [Sign.toChars]
    rfl

private theorem signOk_spec {sg : Sign} {v : Nat} (h : signOk sg v = true) : SignAllows sg v := by
  cases sg with
  | minus =>
    have hv : v = 0 := by simpa [signOk] using h
    simpa [SignAllows] using hv
  | plus => trivial
  | none => trivial

private theorem signOk_of_allows {sg : Sign} {v : Nat} (h : SignAllows sg v) : signOk sg v = true := by
  cases sg with
  | minus => simpa [signOk, SignAllows] using h
  | plus => rfl
  | none => rfl

/-! ## Owner resolution -/

theorem numField_sound {s : List Char} {v : Nat} (h : numField s = some v) : NumField s v := by
  unfold numField at h
  dsimp only at h
  by_cases hempty : ((stripSign (s.dropWhile isSpace)).2.isEmpty ||
      !((stripSign (s.dropWhile isSpace)).2.all isDig)) = true
  · rw [ite_eq_left hempty] at h
    exact absurd h (by simp)
  · rw [ite_eq_right hempty] at h
    have hempf : ((stripSign (s.dropWhile isSpace)).2.isEmpty ||
        !((stripSign (s.dropWhile isSpace)).2.all isDig)) = false := by
      cases hh : ((stripSign (s.dropWhile isSpace)).2.isEmpty ||
          !((stripSign (s.dropWhile isSpace)).2.all isDig)) <;> simp_all
    by_cases hok : (signOk (stripSign (s.dropWhile isSpace)).1
        (decVal (stripSign (s.dropWhile isSpace)).2) &&
        decide (decVal (stripSign (s.dropWhile isSpace)).2 ≤ convU32Max)) = true
    · rw [ite_eq_left hok] at h
      cases h
      obtain ⟨hemp1, hemp2⟩ := Bool.or_eq_false_iff.mp hempf
      have hne : (stripSign (s.dropWhile isSpace)).2 ≠ [] :=
        List.isEmpty_eq_false_iff.mp hemp1
      have hall : ((stripSign (s.dropWhile isSpace)).2.all isDig) = true := by
        simpa using hemp2
      rw [Bool.and_eq_true] at hok
      obtain ⟨hsign, hle⟩ := hok
      have hle' : decVal (stripSign (s.dropWhile isSpace)).2 ≤ convU32Max :=
        of_decide_eq_true hle
      refine ⟨s.takeWhile isSpace, (stripSign (s.dropWhile isSpace)).1,
        (stripSign (s.dropWhile isSpace)).2, ?_, List.all_takeWhile, hne, hall, rfl,
        signOk_spec hsign, hle'⟩
      have hspec := stripSign_spec' (s.dropWhile isSpace)
      have h1 : s.takeWhile isSpace ++ s.dropWhile isSpace = s :=
        List.takeWhile_append_dropWhile
      rw [hspec] at h1
      rw [List.append_assoc]
      exact h1.symm
    · rw [ite_eq_right hok] at h
      exact absurd h (by simp)

theorem numField_complete {s : List Char} {v : Nat} (h : NumField s v) : numField s = some v := by
  obtain ⟨pre, sg, body, hs, hsp, hne, hall, hv, hallow, hle⟩ := h
  have hd : s.dropWhile isSpace = Sign.toChars sg ++ body := by
    rw [hs, List.append_assoc, dropWhile_spaces_append hsp, dropWhile_toChars_digits hne hall]
  have hsign : stripSign (s.dropWhile isSpace) = (sg, body) := by
    rw [hd]
    exact stripSign_toChars_digits hne hall
  have hempty : ((stripSign (s.dropWhile isSpace)).2.isEmpty ||
      !((stripSign (s.dropWhile isSpace)).2.all isDig)) = false := by
    rw [hsign]
    rw [List.isEmpty_eq_false_iff.mpr hne]
    simp [hall]
  have hbody : (stripSign (s.dropWhile isSpace)).2 = body := by rw [hsign]
  have hok : (signOk (stripSign (s.dropWhile isSpace)).1
      (decVal (stripSign (s.dropWhile isSpace)).2) &&
      decide (decVal (stripSign (s.dropWhile isSpace)).2 ≤ convU32Max)) = true := by
    rw [hsign]
    rw [show signOk sg (decVal body) = true from ?_]
    · rw [decide_eq_true_iff.mpr (by rwa [← hv])]
      rfl
    · rw [← hv]
      exact signOk_of_allows hallow
  unfold numField
  dsimp only
  rw [ite_eq_right]
  · rw [ite_eq_left]
    · rw [hv, hbody]
    · exact hok
  · intro hemp
    rw [hempty] at hemp
    exact absurd hemp (by simp)

theorem resolveName_spec {db : List PwEntry} {field : String} {p : Principal} (h : resolveName db field = some p) : (∃ e ∈ db, p = principal e) ∧ ((∃ u, numField field.toList = some u ∧ p.uid = u) ∨ p.name = field) := by
  unfold resolveName at h
  cases hf : numField field.toList with
  | none =>
    rw [hf] at h
    obtain ⟨e, he, hp⟩ := Option.map_eq_some_iff.mp h
    have hep : p = principal e := hp.symm
    have hmem : e ∈ db := List.mem_of_find?_eq_some he
    have hname : e.name = field := by
      have hq := List.find?_some he
      simpa using hq
    exact ⟨⟨e, hmem, hep⟩, Or.inr (by rw [hep]; exact hname)⟩
  | some u =>
    rw [hf] at h
    obtain ⟨e, he, hp⟩ := Option.map_eq_some_iff.mp h
    have hep : p = principal e := hp.symm
    have hmem : e ∈ db := List.mem_of_find?_eq_some he
    have huid : e.uid = u := by
      have hq := List.find?_some he
      simpa using hq
    exact ⟨⟨e, hmem, hep⟩, Or.inl ⟨u, rfl, by rw [hep]; exact huid⟩⟩

/-! ## The store and the snapshot -/

theorem rowsOf_sound {db : List PwEntry} {ls : List (List Char)} {d : Delegation} (h : d ∈ rowsOf db ls) : ∃ r ∈ loadRows ls, resolveName db r.ownerField = some d.owner ∧ d.start = r.start ∧ d.count = r.count := by
  unfold rowsOf at h
  obtain ⟨r, hr, hsome⟩ := List.mem_filterMap.mp h
  cases hres : resolveName db r.ownerField with
  | none => rw [hres] at hsome; exact absurd hsome (by simp)
  | some p =>
    rw [hres] at hsome
    cases hsome
    exact ⟨r, hr, hres, rfl, rfl⟩

theorem rowsOf_complete {db : List PwEntry} {ls : List (List Char)} {l : List Char} {r : RawRow} {p : Principal} (hl : l ∈ ls) (hnis : nisLine l = false) (hp : parseLine l = some r) (hres : resolveName db r.ownerField = some p) : ⟨p, r.start, r.count⟩ ∈ rowsOf db ls := by
  unfold rowsOf
  apply List.mem_filterMap.mpr
  refine ⟨r, ?_, ?_⟩
  · apply List.mem_filterMap.mpr
    refine ⟨l, ?_, hp⟩
    exact List.mem_filter.mpr ⟨hl, by simpa using hnis⟩
  · rw [hres]

theorem rowsOf_bounds {db : List PwEntry} {ls : List (List Char)} {d : Delegation} (h : d ∈ rowsOf db ls) : d.start ≤ idMax ∧ d.count ≤ idMax ∧ d.count ≤ idMax + 1 - d.start := by
  obtain ⟨r, hr, hres, hstart, hcount⟩ := rowsOf_sound h
  obtain ⟨l, hl, hnis, hp⟩ := loadRows_sound hr
  obtain ⟨hlen, f0, f1, f2, hsplit, h0, h1, h2, hf, hs, hc⟩ := parseLine_sound hp
  refine ⟨?_, ?_, ?_⟩
  · rw [hstart]; exact hs.2.2
  · rw [hcount]; exact Nat.le_trans hc.2.2 (Nat.min_le_right _ _)
  · rw [hstart, hcount]; exact Nat.le_trans hc.2.2 (Nat.min_le_left _ _)

theorem snapshotCoherent_rowsOf {db : List PwEntry} {ls : List (List Char)} {u : Nat} (hdb : PwNamesUnique db) : SnapshotCoherent (rowsOf db ls) (snapOf db u) := by
  intro d hd
  obtain ⟨r, hr, hres, hstart, hcount⟩ := rowsOf_sound hd
  obtain ⟨e, he, hpe⟩ := (resolveName_spec hres).1
  have hname : d.owner.name = e.name := by rw [hpe]; rfl
  have huid : d.owner.uid = e.uid := by rw [hpe]; rfl
  constructor
  · intro hmem
    obtain ⟨e2, he2, hname2⟩ := List.mem_map.mp hmem
    obtain ⟨he2db, he2uid⟩ := List.mem_filter.mp he2
    have he2uid' : e2.uid = u := of_decide_eq_true he2uid
    have heq : e2 = e := hdb e2 he2db e he (by rw [hname2, hname])
    rw [huid]
    exact heq ▸ he2uid'
  · intro hu
    apply List.mem_map.mpr
    refine ⟨e, ?_, hname.symm⟩
    apply List.mem_filter.mpr
    refine ⟨he, ?_⟩
    exact decide_eq_true_iff.mpr (huid.symm.trans hu)

/-! ## The environment theorems -/

theorem env_scan_covers {db : List PwEntry} {ls : List (List Char)} {u : Nat} (hdb : PwNamesUnique db) {owner : String} (howner : owner ∈ (snapOf db u).names) {start count : Nat} (hpos : (FileBackend.scan (snapOf db u) (rowsOf db ls)).hasRange owner start count = true) : Covers (rowsOf db ls) (snapOf db u) ⟨0, start, count⟩ :=
  scanBackend_covers (snapshotCoherent_rowsOf hdb) howner hpos

theorem env_authorized {db : List PwEntry} {ls : List (List Char)} {u : Nat} (hdb : PwNamesUnique db) {owner : String} (howner : owner ∈ (snapOf db u).names) {r : ParsedRow} (hgrant : (FileBackend.scan (snapOf db u) (rowsOf db ls)).hasRange owner r.lower r.count = true) : Authorized (rowsOf db ls) (snapOf db u) r.toMap :=
  pilot_file_authorized (snapshotCoherent_rowsOf hdb) howner hgrant

end Sealean.Newuidmap
