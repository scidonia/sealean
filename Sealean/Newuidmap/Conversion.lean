/-
The pinned unsigned conversion behind `newuidmap`'s three `a2i` calls.

`a2i(unsigned long, &v, s, NULL, 0, lo, hi)` dispatches to `strtou_noneg`
(lib/atoi/a2i.h:30-39), which intercepts a negative numeral through a
`strtoi_` probe bounded by `[0, 1]` and otherwise delegates to `strtou_`
(lib/atoi/strtoi/strtou_noneg.h:33-36). `strtou_` parses with `strtoumax`
(base 0) and classifies `ECANCELED`, `ERANGE`, `ENOTSUP`, success in that
order (lib/atoi/strtoi/strtou.h:47-56). The module gives that chain an
executable reference, the accepted language, and the parser's three calls.
-/

import Init.Omega
import Init.Data.List.Lemmas

namespace Sealean.Newuidmap

/-! ## Status, error and bounds -/

inductive ConvStatus where
  | ok
  | canceled
  | range
  | notsup
  deriving DecidableEq, Repr

structure ConvResult where
  status : ConvStatus
  value : Nat
  deriving DecidableEq, Repr

inductive ConvErr where
  | canceled
  | range
  | notsup
  deriving DecidableEq, Repr

def ConvStatus.toErr : ConvStatus → Option ConvErr
  | .ok => none
  | .canceled => some .canceled
  | .range => some .range
  | .notsup => some .notsup

def convU32Max : Nat := 2 ^ 32 - 1

def convU64Max : Nat := 2 ^ 64 - 1

/-! ## Characters, digit values and whitespace -/

def isSpace (c : Char) : Bool :=
  c.toNat = 32 ∨ c.toNat = 9 ∨ c.toNat = 10 ∨ c.toNat = 11 ∨ c.toNat = 12 ∨ c.toNat = 13

def isDig (c : Char) : Bool := 48 ≤ c.toNat ∧ c.toNat ≤ 57

def isOct (c : Char) : Bool := 48 ≤ c.toNat ∧ c.toNat ≤ 55

def isHexAlpha (c : Char) : Bool :=
  (97 ≤ c.toNat ∧ c.toNat ≤ 102) ∨ (65 ≤ c.toNat ∧ c.toNat ≤ 70)

def isHex (c : Char) : Bool := isDig c ∨ isHexAlpha c

def digVal (c : Char) : Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then c.toNat - 48
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then c.toNat - 87
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then c.toNat - 55
  else 0

def valOf (base : Nat) (cs : List Char) : Nat :=
  cs.foldl (fun acc c => acc * base + digVal c) 0

def hexVal (cs : List Char) : Nat := valOf 16 cs

def octVal (cs : List Char) : Nat := valOf 8 cs

def decVal (cs : List Char) : Nat := valOf 10 cs

/-! ## The numeral-body scan (`strtoumax` with base 0) -/

def scanBody : List Char → Option (Nat × List Char)
  | [] => none
  | c :: cs =>
      if c.toNat = 48 then
        match cs with
        | [] => some (0, [])
        | x :: rest =>
            if x.toNat = 120 ∨ x.toNat = 88 then
              if (rest.takeWhile isHex).isEmpty then
                some (0, x :: rest)
              else
                some (hexVal (rest.takeWhile isHex), rest.dropWhile isHex)
            else if isOct x then
              some (octVal (x :: rest.takeWhile isOct), rest.dropWhile isOct)
            else
              some (0, x :: rest)
      else if isDig c then
        some (decVal (c :: cs.takeWhile isDig), cs.dropWhile isDig)
      else
        none

/-! ## Sign, scan and the reference parser -/

inductive Sign where
  | none
  | plus
  | minus
  deriving DecidableEq, Repr

def Sign.toChars : Sign → List Char
  | .none => []
  | .plus => ['+']
  | .minus => ['-']

def SignAllows (sg : Sign) (v : Nat) : Prop :=
  match sg with
  | .minus => v = 0
  | _ => True

def stripSign : List Char → Sign × List Char
  | [] => (Sign.none, [])
  | c :: cs =>
      if c.toNat = 45 then (Sign.minus, cs)
      else if c.toNat = 43 then (Sign.plus, cs)
      else (Sign.none, c :: cs)

structure Scan where
  sign : Sign
  value : Nat
  rest : List Char
  deriving DecidableEq, Repr

def scanSignedNum (s : List Char) : Option Scan :=
  let t := s.dropWhile isSpace
  let p := stripSign t
  match scanBody p.2 with
  | none => none
  | some (v, rest) => some ⟨p.1, v, rest⟩

def clamp (lo hi n : Nat) : Nat := Nat.max lo (Nat.min hi n)

def parseRef (s : List Char) (lo hi : Nat) : ConvResult :=
  match scanSignedNum s with
  | none => ⟨ConvStatus.canceled, clamp lo hi 0⟩
  | some ⟨sg, v, rest⟩ =>
      if sg = Sign.minus ∧ 0 < v then ⟨ConvStatus.range, lo⟩
      else if convU64Max < v then ⟨ConvStatus.range, clamp lo hi convU64Max⟩
      else if v < lo ∨ hi < v then ⟨ConvStatus.range, clamp lo hi v⟩
      else if rest = [] then ⟨ConvStatus.ok, v⟩
      else ⟨ConvStatus.notsup, v⟩

def a2iRef (s : List Char) (lo hi : Nat) : Int :=
  if (parseRef s lo hi).status = ConvStatus.ok then (0 : Int) else (-1 : Int)

def a2iErrno (s : List Char) (lo hi : Nat) : Option ConvErr :=
  (parseRef s lo hi).status.toErr

/-! ## The accepted language -/

def AllDigits (p : Char → Bool) (cs : List Char) : Prop := cs.all p = true

def AllSpace (cs : List Char) : Prop := cs.all isSpace = true

attribute [reducible] AllDigits AllSpace

inductive DenotesBody : List Char → Nat → Prop where
  | hex {x : Char} {cs : List Char}
      (hx : x.toNat = 120 ∨ x.toNat = 88)
      (hne : cs ≠ [])
      (hall : AllDigits isHex cs) :
      DenotesBody ('0' :: x :: cs) (hexVal cs)
  | oct {cs : List Char} (hall : AllDigits isOct cs) :
      DenotesBody ('0' :: cs) (octVal cs)
  | dec {c : Char} {cs : List Char}
      (h0 : 48 < c.toNat) (h9 : c.toNat ≤ 57)
      (hall : AllDigits isDig cs) :
      DenotesBody (c :: cs) (decVal (c :: cs))

def Denotes (s : List Char) (v : Nat) : Prop :=
  ∃ (pre : List Char) (sg : Sign) (body : List Char),
    s = pre ++ Sign.toChars sg ++ body ∧ AllSpace pre ∧ SignAllows sg v ∧
      DenotesBody body v

def Accepts (s : List Char) (lo hi v : Nat) : Prop :=
  Denotes s v ∧ lo ≤ v ∧ v ≤ hi

/-! ## The parser's three calls -/

def rowUpperMax : Nat := convU32Max - 1

structure RowInputs where
  upper : List Char
  lower : List Char
  count : List Char

structure ParsedRow where
  upper : Nat
  lower : Nat
  count : Nat
  deriving DecidableEq, Repr

def okValue (r : ConvResult) : Option Nat :=
  if r.status = ConvStatus.ok then some r.value else none

def parseRow (i : RowInputs) : Option ParsedRow :=
  match okValue (parseRef i.upper 0 rowUpperMax) with
  | none => none
  | some u =>
      match okValue (parseRef i.lower 0 rowUpperMax) with
      | none => none
      | some l =>
          match okValue (parseRef i.count 1 (convU32Max - Nat.max l u)) with
          | none => none
          | some c => some ⟨u, l, c⟩

def parseRows : List RowInputs → Option (List ParsedRow)
  | [] => some []
  | i :: is =>
      match parseRow i, parseRows is with
      | some r, some rs => some (r :: rs)
      | _, _ => none

def RowsAccept : List RowInputs → List ParsedRow → Prop
  | [], [] => True
  | i :: is, r :: rs =>
      Accepts i.upper 0 rowUpperMax r.upper ∧
      Accepts i.lower 0 rowUpperMax r.lower ∧
      Accepts i.count 1 (convU32Max - Nat.max r.lower r.upper) r.count ∧
      RowsAccept is rs
  | _, _ => False

/-! ## Proof lemmas -/

private theorem takeWhile_eq_self_of_all {p : Char → Bool} {l : List Char}
    (h : l.all p = true) : l.takeWhile p = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.all_cons] at h
    rw [Bool.and_eq_true] at h
    rw [List.takeWhile_cons, ite_eq_left h.1, ih h.2]

private theorem dropWhile_eq_nil_of_all {p : Char → Bool} {l : List Char}
    (h : l.all p = true) : l.dropWhile p = [] := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    rw [List.all_cons] at h
    rw [Bool.and_eq_true] at h
    rw [List.dropWhile_cons, ite_eq_left h.1, ih h.2]

private theorem char_eq_of_toNat_45 {c : Char} (h : c.toNat = 45) : c = '-' :=
  Char.toNat_inj.mp (by rw [h]; decide)

private theorem char_eq_of_toNat_43 {c : Char} (h : c.toNat = 43) : c = '+' :=
  Char.toNat_inj.mp (by rw [h]; decide)

private theorem char_eq_of_toNat_48 {c : Char} (h : c.toNat = 48) : c = '0' :=
  Char.toNat_inj.mp (by rw [h]; decide)

private theorem stripSign_cons_of_other {c : Char} {cs : List Char}
    (h45 : c.toNat ≠ 45) (h43 : c.toNat ≠ 43) :
    stripSign (c :: cs) = (Sign.none, c :: cs) := by
  simp only [stripSign]
  rw [ite_eq_right h45, ite_eq_right h43]

private theorem stripSign_plus (body : List Char) :
    stripSign ('+' :: body) = (Sign.plus, body) := by
  simp [stripSign]

private theorem stripSign_minus (body : List Char) :
    stripSign ('-' :: body) = (Sign.minus, body) := by
  simp [stripSign]

private theorem stripSign_spec (t : List Char) :
    t = Sign.toChars (stripSign t).1 ++ (stripSign t).2 := by
  cases t with
  | nil => rfl
  | cons c cs =>
    by_cases h45 : c.toNat = 45
    · have hc : c = '-' := char_eq_of_toNat_45 h45
      subst hc
      rfl
    · by_cases h43 : c.toNat = 43
      · have hc : c = '+' := char_eq_of_toNat_43 h43
        subst hc
        rfl
      · rw [stripSign_cons_of_other h45 h43]
        rfl

private theorem stripSign_toChars_append_of_denotes {sg : Sign} {body : List Char}
    {v : Nat} (h : DenotesBody body v) :
    stripSign (Sign.toChars sg ++ body) = (sg, body) := by
  cases sg with
  | none =>
    simp only [Sign.toChars, List.nil_append]
    cases h with
    | hex hx hne hall => exact stripSign_cons_of_other (by decide) (by decide)
    | oct hall => exact stripSign_cons_of_other (by decide) (by decide)
    | dec h0 h9 hall => exact stripSign_cons_of_other (by omega) (by omega)
  | plus =>
    simp only [Sign.toChars, List.cons_append, List.nil_append]
    exact stripSign_plus body
  | minus =>
    simp only [Sign.toChars, List.cons_append, List.nil_append]
    exact stripSign_minus body

private theorem isSpace_false_of_ge {c : Char} (h : 48 ≤ c.toNat) :
    isSpace c = false :=
  decide_eq_false_iff_not.mpr (by
    intro hp
    omega)

private theorem dropWhile_eq_self_of_head {c : Char} {cs : List Char}
    (h : isSpace c = false) : (c :: cs).dropWhile isSpace = c :: cs := by
  have hne : ¬ (isSpace c = true) := by rw [h]; decide
  rw [List.dropWhile_cons, ite_eq_right hne]

private theorem dropWhile_toChars_append_of_denotes {sg : Sign} {body : List Char}
    {v : Nat} (h : DenotesBody body v) :
    (Sign.toChars sg ++ body).dropWhile isSpace = Sign.toChars sg ++ body := by
  cases sg with
  | none =>
    simp only [Sign.toChars, List.nil_append]
    cases h with
    | hex hx hne hall =>
      exact dropWhile_eq_self_of_head (by decide : isSpace '0' = false)
    | oct hall =>
      exact dropWhile_eq_self_of_head (by decide : isSpace '0' = false)
    | dec h0 h9 hall =>
      exact dropWhile_eq_self_of_head (isSpace_false_of_ge (by omega))
  | plus =>
    simp only [Sign.toChars, List.cons_append, List.nil_append]
    exact dropWhile_eq_self_of_head (by decide : isSpace '+' = false)
  | minus =>
    simp only [Sign.toChars, List.cons_append, List.nil_append]
    exact dropWhile_eq_self_of_head (by decide : isSpace '-' = false)

private theorem scanBody_cons_eq (c : Char) (cs : List Char) :
    scanBody (c :: cs) =
      (if c.toNat = 48 then
        (match cs with
          | [] => some (0, [])
          | x :: rest =>
            (if x.toNat = 120 ∨ x.toNat = 88 then
              (if (rest.takeWhile isHex).isEmpty = true then some (0, x :: rest)
               else some (hexVal (rest.takeWhile isHex), rest.dropWhile isHex))
             else if isOct x = true then
               some (octVal (x :: rest.takeWhile isOct), rest.dropWhile isOct)
             else some (0, x :: rest)))
       else if isDig c = true then
         some (decVal (c :: cs.takeWhile isDig), cs.dropWhile isDig)
       else none) := rfl

private theorem scanBody_nil : scanBody ([] : List Char) = none := rfl

private theorem scanBody_zero_nil : scanBody ['0'] = some (0, []) := rfl

private theorem scanBody_zero_cons (x : Char) (cs : List Char) :
    scanBody ('0' :: x :: cs) =
      (if x.toNat = 120 ∨ x.toNat = 88 then
        (if (cs.takeWhile isHex).isEmpty = true then some (0, x :: cs)
         else some (hexVal (cs.takeWhile isHex), cs.dropWhile isHex))
       else if isOct x = true then
         some (octVal (x :: cs.takeWhile isOct), cs.dropWhile isOct)
       else some (0, x :: cs)) := by
  simp only [scanBody_cons_eq, ite_eq_left (by decide : ('0' : Char).toNat = 48)]

private theorem scanBody_zero_hex (x : Char) (cs : List Char)
    (hx : x.toNat = 120 ∨ x.toNat = 88)
    (hne : ¬ (cs.takeWhile isHex).isEmpty = true) :
    scanBody ('0' :: x :: cs) =
      some (hexVal (cs.takeWhile isHex), cs.dropWhile isHex) := by
  simp only [scanBody_zero_cons, ite_eq_left hx, ite_eq_right hne]

private theorem scanBody_zero_hex_nil (x : Char) (cs : List Char)
    (hx : x.toNat = 120 ∨ x.toNat = 88)
    (hemp : (cs.takeWhile isHex).isEmpty = true) :
    scanBody ('0' :: x :: cs) = some (0, x :: cs) := by
  simp only [scanBody_zero_cons, ite_eq_left hx, ite_eq_left hemp]

private theorem scanBody_zero_oct (x : Char) (cs : List Char)
    (hx : ¬ (x.toNat = 120 ∨ x.toNat = 88)) (ho : isOct x = true) :
    scanBody ('0' :: x :: cs) =
      some (octVal (x :: cs.takeWhile isOct), cs.dropWhile isOct) := by
  simp only [scanBody_zero_cons, ite_eq_right hx, ite_eq_left ho]

private theorem scanBody_zero_other (x : Char) (cs : List Char)
    (hx : ¬ (x.toNat = 120 ∨ x.toNat = 88)) (ho : ¬ isOct x = true) :
    scanBody ('0' :: x :: cs) = some (0, x :: cs) := by
  simp only [scanBody_zero_cons, ite_eq_right hx, ite_eq_right ho]

private theorem scanBody_dig {c : Char} {cs : List Char}
    (hc : c.toNat ≠ 48) (hd : isDig c = true) :
    scanBody (c :: cs) =
      some (decVal (c :: cs.takeWhile isDig), cs.dropWhile isDig) := by
  simp only [scanBody_cons_eq, ite_eq_right hc, ite_eq_left hd]

private theorem scanBody_not_dig {c : Char} {cs : List Char}
    (hc : c.toNat ≠ 48) (hd : ¬ isDig c = true) :
    scanBody (c :: cs) = none := by
  simp only [scanBody_cons_eq, ite_eq_right hc, ite_eq_right hd]

private theorem parseRef_none {s : List Char} {lo hi : Nat} (h : scanSignedNum s = none) :
    parseRef s lo hi = ⟨ConvStatus.canceled, clamp lo hi 0⟩ := by
  simp only [parseRef, h]

private theorem parseRef_some {s : List Char} {sg : Sign} {v : Nat} {rest : List Char}
    {lo hi : Nat} (h : scanSignedNum s = some ⟨sg, v, rest⟩) :
    parseRef s lo hi =
      (if sg = Sign.minus ∧ 0 < v then ⟨ConvStatus.range, lo⟩
      else if convU64Max < v then ⟨ConvStatus.range, clamp lo hi convU64Max⟩
      else if v < lo ∨ hi < v then ⟨ConvStatus.range, clamp lo hi v⟩
      else if rest = [] then ⟨ConvStatus.ok, v⟩
      else ⟨ConvStatus.notsup, v⟩) := by
  simp only [parseRef, h]

theorem scanBody_denotes_body {u : List Char} {v : Nat} {rest : List Char}
    (h : scanBody u = some (v, rest)) :
    ∃ body, u = body ++ rest ∧ DenotesBody body v := by
  cases u with
  | nil =>
    rw [scanBody_nil] at h
    cases h
  | cons c cs =>
    by_cases hc : c.toNat = 48
    · have hc0 : c = '0' := char_eq_of_toNat_48 hc
      rw [hc0] at h ⊢
      cases cs with
      | nil =>
        rw [scanBody_zero_nil] at h
        cases h
        exact ⟨['0'], rfl, DenotesBody.oct (by decide)⟩
      | cons x tl =>
        by_cases hx : x.toNat = 120 ∨ x.toNat = 88
        · by_cases hemp : (tl.takeWhile isHex).isEmpty = true
          · rw [scanBody_zero_hex_nil x tl hx hemp] at h
            cases h
            exact ⟨['0'], rfl, DenotesBody.oct (by decide)⟩
          · rw [scanBody_zero_hex x tl hx hemp] at h
            cases h
            refine ⟨'0' :: x :: tl.takeWhile isHex, ?_, ?_⟩
            · simp
            · exact DenotesBody.hex hx (fun hnil => hemp (List.isEmpty_iff.mpr hnil))
                List.all_takeWhile
        · by_cases ho : isOct x = true
          · rw [scanBody_zero_oct x tl hx ho] at h
            cases h
            refine ⟨'0' :: x :: tl.takeWhile isOct, ?_, ?_⟩
            · simp
            · refine DenotesBody.oct ?_
              show (x :: tl.takeWhile isOct).all isOct = true
              rw [List.all_cons, Bool.and_eq_true]
              exact ⟨ho, List.all_takeWhile⟩
          · rw [scanBody_zero_other x tl hx ho] at h
            cases h
            exact ⟨['0'], rfl, DenotesBody.oct (by decide)⟩
    · by_cases hd : isDig c = true
      · rw [scanBody_dig hc hd] at h
        cases h
        refine ⟨c :: cs.takeWhile isDig, ?_, ?_⟩
        · simp
        · have hb : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := decide_eq_true_iff.mp hd
          exact DenotesBody.dec (by omega) hb.2 List.all_takeWhile
      · rw [scanBody_not_dig hc hd] at h
        cases h

private theorem scanBody_denotes_hex {x : Char} {cs : List Char}
    (hx : x.toNat = 120 ∨ x.toNat = 88) (hne : cs ≠ [])
    (hall : AllDigits isHex cs) :
    scanBody ('0' :: x :: cs) = some (hexVal cs, []) := by
  have htw : cs.takeWhile isHex = cs := takeWhile_eq_self_of_all hall
  have hne' : ¬ (cs.takeWhile isHex).isEmpty = true := by
    rw [htw]
    intro hemp
    exact hne (List.isEmpty_iff.mp hemp)
  rw [scanBody_zero_hex x cs hx hne', htw, dropWhile_eq_nil_of_all hall]

private theorem scanBody_denotes_oct {cs : List Char} (hall : AllDigits isOct cs) :
    scanBody ('0' :: cs) = some (octVal cs, []) := by
  cases cs with
  | nil => exact scanBody_zero_nil
  | cons x tl =>
    have hxall : isOct x = true ∧ tl.all isOct = true := by
      have h' : (isOct x && tl.all isOct) = true := hall
      rw [Bool.and_eq_true] at h'
      exact h'
    have hxne : ¬ (x.toNat = 120 ∨ x.toNat = 88) := by
      have hb : 48 ≤ x.toNat ∧ x.toNat ≤ 55 := decide_eq_true_iff.mp hxall.1
      omega
    rw [scanBody_zero_oct x tl hxne hxall.1, takeWhile_eq_self_of_all hxall.2,
      dropWhile_eq_nil_of_all hxall.2]

private theorem scanBody_denotes_dec {c : Char} {cs : List Char}
    (h0 : 48 < c.toNat) (h9 : c.toNat ≤ 57) (hall : AllDigits isDig cs) :
    scanBody (c :: cs) = some (decVal (c :: cs), []) := by
  have hd : isDig c = true := decide_eq_true_iff.mpr ⟨by omega, h9⟩
  rw [scanBody_dig (by omega : c.toNat ≠ 48) hd, takeWhile_eq_self_of_all hall,
    dropWhile_eq_nil_of_all hall]

theorem scanBody_of_denotes_body {body : List Char} {v : Nat}
    (h : DenotesBody body v) : scanBody body = some (v, []) := by
  cases h with
  | hex hx hne hall => exact scanBody_denotes_hex hx hne hall
  | oct hall => exact scanBody_denotes_oct hall
  | dec h0 h9 hall => exact scanBody_denotes_dec h0 h9 hall

private theorem scan_of_denotes {pre : List Char} {sg : Sign} {body : List Char} {v : Nat}
    (hsp : AllSpace pre) (hb : DenotesBody body v) :
    scanSignedNum (pre ++ Sign.toChars sg ++ body) = some ⟨sg, v, []⟩ := by
  simp only [scanSignedNum]
  have hdrop : (pre ++ Sign.toChars sg ++ body).dropWhile isSpace =
      Sign.toChars sg ++ body := by
    rw [List.append_assoc, List.dropWhile_append_of_pos (List.all_eq_true.mp hsp)]
    exact dropWhile_toChars_append_of_denotes hb
  rw [hdrop, stripSign_toChars_append_of_denotes hb, scanBody_of_denotes_body hb]

theorem scan_some_denotes {s : List Char} {sg : Sign} {v : Nat} {rest : List Char}
    (h : scanSignedNum s = some ⟨sg, v, rest⟩) :
    ∃ pre body, s = pre ++ Sign.toChars sg ++ body ++ rest ∧ AllSpace pre ∧
      DenotesBody body v := by
  simp only [scanSignedNum] at h
  cases hb : scanBody (stripSign (s.dropWhile isSpace)).2 with
  | none =>
    simp only [hb] at h
    cases h
  | some p =>
    obtain ⟨v', rest'⟩ := p
    simp only [hb] at h
    cases h
    obtain ⟨body, hsplit, hden⟩ := scanBody_denotes_body hb
    have hpair : s.dropWhile isSpace =
        Sign.toChars (stripSign (s.dropWhile isSpace)).1 ++ (body ++ rest) :=
      (stripSign_spec (s.dropWhile isSpace)).trans (by rw [hsplit])
    refine ⟨s.takeWhile isSpace, body, ?_, List.all_takeWhile, hden⟩
    exact (List.takeWhile_append_dropWhile).symm.trans
      ((congrArg (fun t => s.takeWhile isSpace ++ t) hpair).trans
        (by simp [List.append_assoc]))

theorem parseRef_sound {s : List Char} {lo hi : Nat}
    (h : (parseRef s lo hi).status = ConvStatus.ok) :
    Accepts s lo hi (parseRef s lo hi).value := by
  cases hs : scanSignedNum s with
  | none =>
    rw [parseRef_none hs] at h
    cases h
  | some p =>
    obtain ⟨sg, v, rest⟩ := p
    rw [parseRef_some hs] at h
    by_cases hneg : sg = Sign.minus ∧ 0 < v
    · rw [ite_eq_left hneg] at h
      cases h
    · rw [ite_eq_right hneg] at h
      by_cases hov : convU64Max < v
      · rw [ite_eq_left hov] at h
        cases h
      · rw [ite_eq_right hov] at h
        by_cases hr : v < lo ∨ hi < v
        · rw [ite_eq_left hr] at h
          cases h
        · rw [ite_eq_right hr] at h
          by_cases hrest : rest = []
          · rw [parseRef_some hs, ite_eq_right hneg, ite_eq_right hov, ite_eq_right hr, ite_eq_left hrest]
            show Denotes s v ∧ lo ≤ v ∧ v ≤ hi
            obtain ⟨pre, body, hseq, hsp, hbd⟩ := scan_some_denotes hs
            have hallows : SignAllows sg v := by
              cases sg with
              | minus =>
                have hpos : ¬ 0 < v := fun hp => hneg ⟨rfl, hp⟩
                show v = 0
                omega
              | plus => trivial
              | none => trivial
            have h1 : ¬ (v < lo) := fun hv => hr (Or.inl hv)
            have h2 : ¬ (hi < v) := fun hv => hr (Or.inr hv)
            exact ⟨⟨pre, sg, body, by rw [hseq, hrest, List.append_nil], hsp, hallows,
              hbd⟩, by omega, by omega⟩
          · rw [ite_eq_right hrest] at h
            cases h

theorem parseRef_complete {s : List Char} {lo hi v : Nat} (hhi : hi ≤ convU64Max)
    (h : Accepts s lo hi v) :
    (parseRef s lo hi).status = ConvStatus.ok ∧ (parseRef s lo hi).value = v := by
  obtain ⟨hden, hlo, hhi'⟩ := h
  obtain ⟨pre, sg, body, hs, hsp, hallows, hbd⟩ := hden
  have hscan : scanSignedNum s = some ⟨sg, v, []⟩ := by
    rw [hs]
    exact scan_of_denotes hsp hbd
  have hnotneg : ¬ (sg = Sign.minus ∧ 0 < v) := by
    rintro ⟨rfl, hpos⟩
    have hv0 : v = 0 := hallows
    omega
  have hnotov : ¬ convU64Max < v := by omega
  have h1 : ¬ (v < lo) := by omega
  have h2 : ¬ (hi < v) := by omega
  have hnotrange : ¬ (v < lo ∨ hi < v) := fun hh => hh.elim h1 h2
  rw [parseRef_some hscan, ite_eq_right hnotneg, ite_eq_right hnotov, ite_eq_right hnotrange, ite_eq_left rfl]
  exact ⟨rfl, rfl⟩

theorem parseRef_ok_iff {s : List Char} {lo hi v : Nat} (hhi : hi ≤ convU64Max) :
    (parseRef s lo hi).status = ConvStatus.ok ∧ (parseRef s lo hi).value = v ↔
      Accepts s lo hi v := by
  constructor
  · rintro ⟨h1, h2⟩
    exact h2 ▸ parseRef_sound h1
  · intro h
    exact parseRef_complete hhi h

theorem parseRef_range_of_negative {s : List Char} {lo hi v : Nat} {rest : List Char}
    (h : scanSignedNum s = some ⟨Sign.minus, v, rest⟩) (hpos : 0 < v) :
    (parseRef s lo hi).status = ConvStatus.range := by
  rw [parseRef_some h, ite_eq_left (show Sign.minus = Sign.minus ∧ 0 < v from ⟨rfl, hpos⟩)]

theorem parseRef_range_of_overflow {s : List Char} {lo hi v : Nat} {sg : Sign}
    {rest : List Char} (h : scanSignedNum s = some ⟨sg, v, rest⟩) (hov : convU64Max < v) :
    (parseRef s lo hi).status = ConvStatus.range := by
  rw [parseRef_some h]
  by_cases hneg : sg = Sign.minus ∧ 0 < v
  · rw [ite_eq_left hneg]
  · rw [ite_eq_right hneg, ite_eq_left hov]

theorem parseRef_range_of_lt_lo {s : List Char} {lo hi v : Nat} {sg : Sign}
    {rest : List Char} (h : scanSignedNum s = some ⟨sg, v, rest⟩) (hlt : v < lo) :
    (parseRef s lo hi).status = ConvStatus.range := by
  rw [parseRef_some h]
  by_cases hneg : sg = Sign.minus ∧ 0 < v
  · rw [ite_eq_left hneg]
  · rw [ite_eq_right hneg]
    by_cases hov : convU64Max < v
    · rw [ite_eq_left hov]
    · rw [ite_eq_right hov, ite_eq_left (show v < lo ∨ hi < v from Or.inl hlt)]

theorem parseRef_range_of_gt_hi {s : List Char} {lo hi v : Nat} {sg : Sign}
    {rest : List Char} (h : scanSignedNum s = some ⟨sg, v, rest⟩) (hgt : hi < v) :
    (parseRef s lo hi).status = ConvStatus.range := by
  rw [parseRef_some h]
  by_cases hneg : sg = Sign.minus ∧ 0 < v
  · rw [ite_eq_left hneg]
  · rw [ite_eq_right hneg]
    by_cases hov : convU64Max < v
    · rw [ite_eq_left hov]
    · rw [ite_eq_right hov, ite_eq_left (show v < lo ∨ hi < v from Or.inr hgt)]

theorem parseRef_canceled_iff {s : List Char} {lo hi : Nat} :
    (parseRef s lo hi).status = ConvStatus.canceled ↔ scanSignedNum s = none := by
  constructor
  · intro hst
    cases hs : scanSignedNum s with
    | none => rfl
    | some p =>
      obtain ⟨sg, v, rest⟩ := p
      rw [parseRef_some hs] at hst
      by_cases hneg : sg = Sign.minus ∧ 0 < v
      · rw [ite_eq_left hneg] at hst
        cases hst
      · rw [ite_eq_right hneg] at hst
        by_cases hov : convU64Max < v
        · rw [ite_eq_left hov] at hst
          cases hst
        · rw [ite_eq_right hov] at hst
          by_cases hr : v < lo ∨ hi < v
          · rw [ite_eq_left hr] at hst
            cases hst
          · rw [ite_eq_right hr] at hst
            by_cases hrest : rest = []
            · rw [ite_eq_left hrest] at hst
              cases hst
            · rw [ite_eq_right hrest] at hst
              cases hst
  · intro hs
    rw [parseRef_none hs]

theorem parseRef_notsup_iff {s : List Char} {lo hi : Nat} :
    (parseRef s lo hi).status = ConvStatus.notsup ↔
      ∃ (sg : Sign) (v : Nat) (rest : List Char),
        scanSignedNum s = some ⟨sg, v, rest⟩ ∧ rest ≠ [] ∧ ¬ (sg = Sign.minus ∧ 0 < v) ∧
          v ≤ convU64Max ∧ lo ≤ v ∧ v ≤ hi := by
  constructor
  · intro hst
    cases hs : scanSignedNum s with
    | none =>
      rw [parseRef_none hs] at hst
      cases hst
    | some p =>
      obtain ⟨sg, v, rest⟩ := p
      rw [parseRef_some hs] at hst
      by_cases hneg : sg = Sign.minus ∧ 0 < v
      · rw [ite_eq_left hneg] at hst
        cases hst
      · rw [ite_eq_right hneg] at hst
        by_cases hov : convU64Max < v
        · rw [ite_eq_left hov] at hst
          cases hst
        · rw [ite_eq_right hov] at hst
          by_cases hr : v < lo ∨ hi < v
          · rw [ite_eq_left hr] at hst
            cases hst
          · rw [ite_eq_right hr] at hst
            by_cases hrest : rest = []
            · rw [ite_eq_left hrest] at hst
              cases hst
            · rw [ite_eq_right hrest] at hst
              have h1 : ¬ (v < lo) := fun hv => hr (Or.inl hv)
              have h2 : ¬ (hi < v) := fun hv => hr (Or.inr hv)
              exact ⟨sg, v, rest, rfl, hrest, hneg, by omega, by omega, by omega⟩
  · rintro ⟨sg, v, rest, hs, hrest, hneg, hv64, hlo, hhi⟩
    rw [parseRef_some hs, ite_eq_right hneg, ite_eq_right (by omega : ¬ convU64Max < v),
      ite_eq_right (by omega : ¬ (v < lo ∨ hi < v)), ite_eq_right hrest]

theorem a2iRef_eq_zero_iff {s : List Char} {lo hi : Nat} :
    a2iRef s lo hi = 0 ↔ (parseRef s lo hi).status = ConvStatus.ok := by
  unfold a2iRef
  by_cases h : (parseRef s lo hi).status = ConvStatus.ok
  · rw [ite_eq_left h]
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [ite_eq_right h]
    exact ⟨fun hz => by omega, fun hok => absurd hok h⟩

theorem a2iRef_eq_neg_one_iff {s : List Char} {lo hi : Nat} :
    a2iRef s lo hi = -1 ↔ (parseRef s lo hi).status ≠ ConvStatus.ok := by
  unfold a2iRef
  by_cases h : (parseRef s lo hi).status = ConvStatus.ok
  · rw [ite_eq_left h]
    exact ⟨fun hz => by omega, fun hne => absurd h hne⟩
  · rw [ite_eq_right h]
    exact ⟨fun _ => h, fun _ => rfl⟩

theorem a2iErrno_eq_range_iff {s : List Char} {lo hi : Nat} :
    a2iErrno s lo hi = some ConvErr.range ↔
      (parseRef s lo hi).status = ConvStatus.range := by
  unfold a2iErrno
  cases hst : (parseRef s lo hi).status <;> simp [ConvStatus.toErr]

theorem okValue_eq_some {r : ConvResult} {v : Nat} :
    okValue r = some v ↔ r.status = ConvStatus.ok ∧ r.value = v := by
  unfold okValue
  by_cases h : r.status = ConvStatus.ok
  · rw [ite_eq_left h, Option.some.injEq]
    exact ⟨fun hv => ⟨h, hv⟩, fun ⟨_, hv⟩ => hv⟩
  · rw [ite_eq_right h]
    exact ⟨fun hv => absurd hv (by simp), fun ⟨hok, _⟩ => absurd hok h⟩

private theorem parseRow_eq_some {i : RowInputs} {u l c : Nat}
    (h1 : okValue (parseRef i.upper 0 rowUpperMax) = some u)
    (h2 : okValue (parseRef i.lower 0 rowUpperMax) = some l)
    (h3 : okValue (parseRef i.count 1 (convU32Max - Nat.max l u)) = some c) :
    parseRow i = some ⟨u, l, c⟩ := by
  simp only [parseRow, h1, h2, h3]

private theorem parseRow_eq_none_upper {i : RowInputs}
    (h1 : okValue (parseRef i.upper 0 rowUpperMax) = none) : parseRow i = none := by
  simp only [parseRow, h1]

private theorem parseRow_eq_none_lower {i : RowInputs} {u : Nat}
    (h1 : okValue (parseRef i.upper 0 rowUpperMax) = some u)
    (h2 : okValue (parseRef i.lower 0 rowUpperMax) = none) : parseRow i = none := by
  simp only [parseRow, h1, h2]

private theorem parseRow_eq_none_count {i : RowInputs} {u l : Nat}
    (h1 : okValue (parseRef i.upper 0 rowUpperMax) = some u)
    (h2 : okValue (parseRef i.lower 0 rowUpperMax) = some l)
    (h3 : okValue (parseRef i.count 1 (convU32Max - Nat.max l u)) = none) :
    parseRow i = none := by
  simp only [parseRow, h1, h2, h3]

theorem parseRow_spec {i : RowInputs} {r : ParsedRow} (h : parseRow i = some r) :
    Accepts i.upper 0 rowUpperMax r.upper ∧
      Accepts i.lower 0 rowUpperMax r.lower ∧
      Accepts i.count 1 (convU32Max - Nat.max r.lower r.upper) r.count := by
  cases h1 : okValue (parseRef i.upper 0 rowUpperMax) with
  | none =>
    rw [parseRow_eq_none_upper h1] at h
    cases h
  | some u =>
    cases h2 : okValue (parseRef i.lower 0 rowUpperMax) with
    | none =>
      rw [parseRow_eq_none_lower h1 h2] at h
      cases h
    | some l =>
      cases h3 : okValue (parseRef i.count 1 (convU32Max - Nat.max l u)) with
      | none =>
        rw [parseRow_eq_none_count h1 h2 h3] at h
        cases h
      | some c =>
        rw [parseRow_eq_some h1 h2 h3] at h
        cases h
        obtain ⟨hsu, hvu⟩ := okValue_eq_some.mp h1
        obtain ⟨hsl, hvl⟩ := okValue_eq_some.mp h2
        obtain ⟨hsc, hvc⟩ := okValue_eq_some.mp h3
        exact ⟨hvu ▸ parseRef_sound hsu, hvl ▸ parseRef_sound hsl,
          hvc ▸ parseRef_sound hsc⟩

theorem parseRow_sound {i : RowInputs} {r : ParsedRow} (h : parseRow i = some r) :
    r.upper ≤ rowUpperMax ∧ r.lower ≤ rowUpperMax ∧ 1 ≤ r.count ∧
      r.lower + r.count ≤ convU32Max ∧ r.upper + r.count ≤ convU32Max := by
  obtain ⟨⟨_, _, hu⟩, ⟨_, _, hl⟩, ⟨_, hc1, hc2⟩⟩ := parseRow_spec h
  have h32 : convU32Max = 4294967295 := by decide
  have hrow : rowUpperMax = 4294967294 := by decide
  have hkmax : Nat.max r.lower r.upper ≤ convU32Max := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hsum : r.count + Nat.max r.lower r.upper ≤ convU32Max :=
    (Nat.le_sub_iff_add_le hkmax).mp hc2
  have hlm : r.lower ≤ Nat.max r.lower r.upper := Nat.le_max_left _ _
  have hum : r.upper ≤ Nat.max r.lower r.upper := Nat.le_max_right _ _
  exact ⟨hu, hl, hc1, by omega, by omega⟩

theorem parseRow_complete (i : RowInputs) {u l c : Nat}
    (hu : Accepts i.upper 0 rowUpperMax u)
    (hl : Accepts i.lower 0 rowUpperMax l)
    (hc : Accepts i.count 1 (convU32Max - Nat.max l u) c) :
    parseRow i = some ⟨u, l, c⟩ := by
  have hru : rowUpperMax ≤ convU64Max := by decide
  have hle : convU32Max ≤ convU64Max := by decide
  have hrc : convU32Max - Nat.max l u ≤ convU64Max :=
    Nat.sub_le_iff_le_add.mpr (by omega)
  have hu' := parseRef_complete hru hu
  have hl' := parseRef_complete hru hl
  have hc' := parseRef_complete hrc hc
  simp only [parseRow, okValue_eq_some.mpr hu', okValue_eq_some.mpr hl',
    okValue_eq_some.mpr hc']

theorem parseRow_none_of_upper {i : RowInputs}
    (h : (parseRef i.upper 0 rowUpperMax).status ≠ ConvStatus.ok) :
    parseRow i = none := by
  have hnone : okValue (parseRef i.upper 0 rowUpperMax) = none := by
    unfold okValue
    rw [ite_eq_right h]
  exact parseRow_eq_none_upper hnone

theorem parseRow_none_of_lower {i : RowInputs} {u : Nat}
    (hu : (parseRef i.upper 0 rowUpperMax).status = ConvStatus.ok)
    (huv : (parseRef i.upper 0 rowUpperMax).value = u)
    (h : (parseRef i.lower 0 rowUpperMax).status ≠ ConvStatus.ok) :
    parseRow i = none := by
  have h1 : okValue (parseRef i.upper 0 rowUpperMax) = some u :=
    okValue_eq_some.mpr ⟨hu, huv⟩
  have h2 : okValue (parseRef i.lower 0 rowUpperMax) = none := by
    unfold okValue
    rw [ite_eq_right h]
  exact parseRow_eq_none_lower h1 h2

theorem parseRow_none_of_count {i : RowInputs} {u l : Nat}
    (hu : (parseRef i.upper 0 rowUpperMax).status = ConvStatus.ok)
    (huv : (parseRef i.upper 0 rowUpperMax).value = u)
    (hl : (parseRef i.lower 0 rowUpperMax).status = ConvStatus.ok)
    (hlv : (parseRef i.lower 0 rowUpperMax).value = l)
    (hc : (parseRef i.count 1 (convU32Max - Nat.max l u)).status ≠ ConvStatus.ok) :
    parseRow i = none := by
  have h1 : okValue (parseRef i.upper 0 rowUpperMax) = some u :=
    okValue_eq_some.mpr ⟨hu, huv⟩
  have h2 : okValue (parseRef i.lower 0 rowUpperMax) = some l :=
    okValue_eq_some.mpr ⟨hl, hlv⟩
  have h3 : okValue (parseRef i.count 1 (convU32Max - Nat.max l u)) = none := by
    unfold okValue
    rw [ite_eq_right hc]
  exact parseRow_eq_none_count h1 h2 h3

private theorem parseRows_nil : parseRows ([] : List RowInputs) = some [] := rfl

private theorem parseRows_cons (i : RowInputs) (is : List RowInputs) :
    parseRows (i :: is) =
      (match parseRow i, parseRows is with
       | some r, some rs => some (r :: rs)
       | _, _ => none) := rfl

theorem parseRows_spec {is : List RowInputs} {rs : List ParsedRow}
    (h : parseRows is = some rs) : RowsAccept is rs := by
  induction is generalizing rs with
  | nil =>
    rw [parseRows_nil] at h
    cases h
    trivial
  | cons i is ih =>
    rw [parseRows_cons] at h
    cases hrow : parseRow i with
    | none =>
      simp only [hrow] at h
      cases h
    | some r0 =>
      cases hrs : parseRows is with
      | none =>
        simp only [hrow, hrs] at h
        cases h
      | some rs' =>
        simp only [hrow, hrs] at h
        cases h
        obtain ⟨hau, hal, hac⟩ := parseRow_spec hrow
        exact ⟨hau, hal, hac, ih hrs⟩

theorem parseRows_sound {is : List RowInputs} {rs : List ParsedRow}
    (h : parseRows is = some rs) :
    ∀ r ∈ rs, r.upper ≤ rowUpperMax ∧ r.lower ≤ rowUpperMax ∧ 1 ≤ r.count ∧
      r.lower + r.count ≤ convU32Max ∧ r.upper + r.count ≤ convU32Max := by
  induction is generalizing rs with
  | nil =>
    rw [parseRows_nil] at h
    cases h
    intro r hr
    exact absurd hr (by simp)
  | cons i is ih =>
    rw [parseRows_cons] at h
    cases hrow : parseRow i with
    | none =>
      simp only [hrow] at h
      cases h
    | some r0 =>
      cases hrs : parseRows is with
      | none =>
        simp only [hrow, hrs] at h
        cases h
      | some rs' =>
        simp only [hrow, hrs] at h
        cases h
        intro r hr
        rcases List.mem_cons.mp hr with hhead | htail
        · rw [hhead]
          exact parseRow_sound hrow
        · exact ih hrs r htail

theorem parseRows_complete {is : List RowInputs} {rs : List ParsedRow}
    (h : RowsAccept is rs) : parseRows is = some rs := by
  induction is generalizing rs with
  | nil =>
    cases rs with
    | nil => rw [parseRows_nil]
    | cons r rs' => exact absurd h (by simp [RowsAccept])
  | cons i is ih =>
    cases rs with
    | nil => exact absurd h (by simp [RowsAccept])
    | cons r rs' =>
      simp only [RowsAccept] at h
      obtain ⟨hu, hl, hc, hrest⟩ := h
      have hrow : parseRow i = some r := by
        simpa using parseRow_complete i hu hl hc
      rw [parseRows_cons]
      simp only [hrow, ih hrest]

/-! ## Checked witnesses -/

example : ∃ body, (['0','x','1','0'] : List Char) = body ++ [] ∧ DenotesBody body 16 :=
  scanBody_denotes_body (by decide)

example : scanBody ['0','x','1','0'] = some (16, []) :=
  scanBody_of_denotes_body (DenotesBody.hex (x := 'x') (cs := ['1','0'])
    (by decide) (by decide) (by decide))

example : ∃ pre body, ([' ','+','4','2'] : List Char) = pre ++ Sign.toChars Sign.plus ++ body ++ [] ∧
    AllSpace pre ∧ DenotesBody body 42 :=
  scan_some_denotes (by decide)

example : Accepts ['0','x','1','0'] 0 99 16 :=
  (by decide : (parseRef ['0','x','1','0'] 0 99).value = 16) ▸
    parseRef_sound (s := ['0','x','1','0']) (lo := 0) (hi := 99) (by decide)

example : (parseRef ['+','4','2'] 0 99).status = ConvStatus.ok ∧
    (parseRef ['+','4','2'] 0 99).value = 42 :=
  parseRef_complete (hhi := by decide) (s := ['+','4','2']) (lo := 0) (hi := 99) (v := 42)
    (h := by
      refine ⟨⟨[], Sign.plus, ['4','2'], ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · decide
      · decide
      · trivial
      · exact DenotesBody.dec (by decide) (by decide) (by decide)
      · decide
      · decide)

example : (parseRef ['0','x','1','0'] 0 99).status = ConvStatus.ok ∧
    (parseRef ['0','x','1','0'] 0 99).value = 16 ↔ Accepts ['0','x','1','0'] 0 99 16 :=
  parseRef_ok_iff (hhi := by decide) (s := ['0','x','1','0']) (lo := 0) (hi := 99) (v := 16)

example : (parseRef ['-','1'] 0 99).status = ConvStatus.range :=
  parseRef_range_of_negative (s := ['-','1']) (lo := 0) (hi := 99) (v := 1) (rest := [])
    (by decide) (by decide)

example : (parseRef
    ['1','8','4','4','6','7','4','4','0','7','3','7','0','9','5','5','1','6','1','6']
    0 convU64Max).status = ConvStatus.range :=
  parseRef_range_of_overflow (s :=
    ['1','8','4','4','6','7','4','4','0','7','3','7','0','9','5','5','1','6','1','6'])
    (lo := 0) (hi := convU64Max) (v := 2 ^ 64) (sg := Sign.none) (rest := [])
    (by decide) (by decide)

example : (parseRef ['0'] 1 99).status = ConvStatus.range :=
  parseRef_range_of_lt_lo (s := ['0']) (lo := 1) (hi := 99) (v := 0)
    (sg := Sign.none) (rest := []) (by decide) (by decide)

example : (parseRef ['4','2','9','4','9','6','7','2','9','5'] 0 rowUpperMax).status =
    ConvStatus.range :=
  parseRef_range_of_gt_hi (s := ['4','2','9','4','9','6','7','2','9','5']) (lo := 0)
    (hi := rowUpperMax) (v := 4294967295) (sg := Sign.none) (rest := [])
    (by decide) (by decide)

example : (parseRef [] 0 99).status = ConvStatus.canceled :=
  parseRef_canceled_iff.mpr (by decide)

example : (parseRef ['1','x'] 0 99).status = ConvStatus.notsup :=
  parseRef_notsup_iff.mpr
    ⟨Sign.none, 1, ['x'], by decide, by decide, by decide, by decide, by decide, by decide⟩

example : a2iRef ['0','x','1','0'] 0 99 = 0 :=
  a2iRef_eq_zero_iff.mpr (by decide)

example : a2iRef ['-','1'] 0 99 = -1 :=
  a2iRef_eq_neg_one_iff.mpr (by decide)

example : a2iErrno ['-','1'] 0 99 = some ConvErr.range :=
  a2iErrno_eq_range_iff.mpr (by decide)

example : okValue ⟨ConvStatus.ok, 16⟩ = some 16 :=
  okValue_eq_some.mpr ⟨rfl, rfl⟩

example : okValue ⟨ConvStatus.range, 0⟩ = none := by decide

example : Accepts ['1','0','0','0'] 0 rowUpperMax 1000 ∧
    Accepts ['2','0','0','0'] 0 rowUpperMax 2000 ∧
    Accepts ['5'] 1 (convU32Max - Nat.max 2000 1000) 5 :=
  parseRow_spec (i := ⟨['1','0','0','0'],['2','0','0','0'],['5']⟩)
    (r := ⟨1000,2000,5⟩) (by decide)

example : (1000 : Nat) ≤ rowUpperMax ∧ (2000 : Nat) ≤ rowUpperMax ∧ 1 ≤ 5 ∧
    2000 + 5 ≤ convU32Max ∧ 1000 + 5 ≤ convU32Max :=
  parseRow_sound (i := ⟨['1','0','0','0'],['2','0','0','0'],['5']⟩)
    (r := ⟨1000,2000,5⟩) (by decide)

example : parseRow ⟨['1','0','0','0'],['2','0','0','0'],['5']⟩ = some ⟨1000,2000,5⟩ := by
  apply parseRow_complete
  · have hv : (parseRef ['1','0','0','0'] 0 rowUpperMax).value = 1000 := by decide
    exact hv ▸ parseRef_sound (s := ['1','0','0','0']) (lo := 0) (hi := rowUpperMax)
      (by decide)
  · have hv : (parseRef ['2','0','0','0'] 0 rowUpperMax).value = 2000 := by decide
    exact hv ▸ parseRef_sound (s := ['2','0','0','0']) (lo := 0) (hi := rowUpperMax)
      (by decide)
  · have hv : (parseRef ['5'] 1 (convU32Max - Nat.max 2000 1000)).value = 5 := by decide
    exact hv ▸ parseRef_sound (s := ['5']) (lo := 1) (hi := convU32Max - Nat.max 2000 1000)
      (by decide)

example : parseRow ⟨['x'],['0'],['1']⟩ = none :=
  parseRow_none_of_upper (i := ⟨['x'],['0'],['1']⟩) (by decide)

example : parseRow ⟨['0'],['x'],['1']⟩ = none :=
  parseRow_none_of_lower (i := ⟨['0'],['x'],['1']⟩) (u := 0)
    (by decide) (by decide) (by decide)

example : parseRow
    ⟨['4','2','9','4','9','6','7','2','9','4'],['4','2','9','4','9','6','7','2','9','4'],
      ['2']⟩ = none :=
  parseRow_none_of_count
    (i := ⟨['4','2','9','4','9','6','7','2','9','4'],
      ['4','2','9','4','9','6','7','2','9','4'], ['2']⟩)
    (u := 4294967294) (l := 4294967294)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example : RowsAccept
    [⟨['1','0','0','0'],['2','0','0','0'],['5']⟩, ⟨['1','0','0','0'],['2','0','0','0'],['5']⟩]
    [⟨1000,2000,5⟩, ⟨1000,2000,5⟩] :=
  parseRows_spec (by decide)

example : ∀ r ∈ ([⟨1000,2000,5⟩, ⟨1000,2000,5⟩] : List ParsedRow),
    r.upper ≤ rowUpperMax ∧ r.lower ≤ rowUpperMax ∧ 1 ≤ r.count ∧
      r.lower + r.count ≤ convU32Max ∧ r.upper + r.count ≤ convU32Max :=
  parseRows_sound (is := [⟨['1','0','0','0'],['2','0','0','0'],['5']⟩,
      ⟨['1','0','0','0'],['2','0','0','0'],['5']⟩])
    (rs := ([⟨1000,2000,5⟩, ⟨1000,2000,5⟩] : List ParsedRow)) (by decide)

example : parseRows
    [⟨['1','0','0','0'],['2','0','0','0'],['5']⟩, ⟨['1','0','0','0'],['2','0','0','0'],['5']⟩] =
    some [⟨1000,2000,5⟩, ⟨1000,2000,5⟩] :=
  parseRows_complete (parseRows_spec (by decide))

end Sealean.Newuidmap
