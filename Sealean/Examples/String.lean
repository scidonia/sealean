/-
The JSON string scanner: a pure byte-level specification and a concrete C
function `scan_string(const uint8_t *p, size_t start, size_t n)` proved total
correct at its contract.

`scanAhead` is a *strict* UTF-8 well-formedness validator over the bytes of a
string tail: two-byte leads `C2..DF`, three-byte leads `E0..EF` with the
RFC 3629 second-byte restriction (`E0` needs `A0..BF`, `ED` needs `80..9F`),
four-byte leads `F0..F4` with `F0` needing `90..BF` and `F4` needing `80..8F`,
and every continuation byte `80..BF`. Overlong two-byte leads (`C0`, `C1`) and
leads `F5..FF` are rejected.

A `\uXXXX` escape accepts four hexadecimal digits only. It performs no
surrogate-pair validation and no Unicode normalization, and the scanner does
not unescape: it returns an index, not a decoded string. Treating `\u` as a
syntactic four-digit escape is the JSON grammar's reading and is a stated
limit of this specification.

The C entry contract admits only lengths `n` with `n + 6 < 2^64` (equivalently
`n ≤ 2^64 - 7`, excluding the six largest `size_t` lengths). The body forms the
bounds `i + 1`, `i + 2`, `i + 3`, `i + 5` and the advances `i + 1` through
`i + 6` in `u64`; with `i ≤ n` the bound makes each of those sums exact, so a
bounds test is the natural-number comparison it reads as and a checked read is
in bounds. Admitting the full `size_t` range would need the body to test
`n - i` instead, which is a separate change.
-/

import Sealean.Proofs.While
import Sealean.Contracts.Contract

namespace Sealean.Examples

open Sealean
open Sealean.Contracts
open Sealean.Proofs

/-! ## The pure specification -/

/-- The closing-quote test. -/
def isQuote (c : UInt8) : Bool := decide (c.toNat = 0x22)

/-- The escape-introducer test. -/
def isBackslash (c : UInt8) : Bool := decide (c.toNat = 0x5C)

/-- The `u` of a `\uXXXX` escape. -/
def isU (c : UInt8) : Bool := decide (c.toNat = 0x75)

/-- Whether the byte is an unescaped control byte JSON forbids. -/
def isControl (c : UInt8) : Bool := decide (c.toNat < 0x20)

/-- Whether the byte is raw ASCII. -/
def isAscii (c : UInt8) : Bool := decide (c.toNat < 0x80)

/-- The eight JSON single-character escapes `\" \\ \/ \b \f \n \r \t`. -/
def isSimpleEscape (c : UInt8) : Bool :=
  decide (c.toNat = 0x22) || decide (c.toNat = 0x5C) ||
  decide (c.toNat = 0x2F) || decide (c.toNat = 0x62) ||
  decide (c.toNat = 0x66) || decide (c.toNat = 0x6E) ||
  decide (c.toNat = 0x72) || decide (c.toNat = 0x74)

/-- A hexadecimal digit of `\uXXXX`. -/
def isHexDigit (c : UInt8) : Bool :=
  (decide (0x30 ≤ c.toNat) && decide (c.toNat ≤ 0x39)) ||
  (decide (0x41 ≤ c.toNat) && decide (c.toNat ≤ 0x46)) ||
  (decide (0x61 ≤ c.toNat) && decide (c.toNat ≤ 0x66))

/-- A UTF-8 continuation byte. -/
def isCont (c : UInt8) : Bool :=
  decide (0x80 ≤ c.toNat) && decide (c.toNat ≤ 0xBF)

/-- The RFC 3629 second-byte restriction for a three-byte sequence. -/
def second3Ok (c b1 : UInt8) : Bool :=
  (decide (c.toNat ≠ 0xE0) || decide (0xA0 ≤ b1.toNat)) &&
  (decide (c.toNat ≠ 0xED) || decide (b1.toNat ≤ 0x9F))

/-- The RFC 3629 second-byte restriction for a four-byte sequence. -/
def second4Ok (c b1 : UInt8) : Bool :=
  (decide (c.toNat ≠ 0xF0) || decide (0x90 ≤ b1.toNat)) &&
  (decide (c.toNat ≠ 0xF4) || decide (b1.toNat ≤ 0x8F))

/-- Scan a JSON string tail: `some k` counts the bytes through the closing
quote, and `none` is an unterminated string, a bad escape, a control byte or
invalid UTF-8. -/
def scanAhead : List UInt8 → Option Nat
  | [] => none
  | c :: rest =>
      if isQuote c then some 1
      else if isBackslash c then
        match rest with
        | [] => none
        | e :: rest' =>
            if isSimpleEscape e then (scanAhead rest').map (2 + ·)
            else if isU e then
              match rest' with
              | d1 :: d2 :: d3 :: d4 :: rest'' =>
                  if isHexDigit d1 && (isHexDigit d2 && (isHexDigit d3 && isHexDigit d4))
                  then (scanAhead rest'').map (6 + ·)
                  else none
              | _ => none
            else none
      else if isControl c then none
      else if isAscii c then (scanAhead rest).map (1 + ·)
      else if decide (c.toNat < 0xC2) then none
      else if decide (c.toNat < 0xE0) then
        match rest with
        | b1 :: rest' =>
            if isCont b1 then (scanAhead rest').map (2 + ·) else none
        | [] => none
      else if decide (c.toNat < 0xF0) then
        match rest with
        | b1 :: b2 :: rest' =>
            if isCont b1 && (isCont b2 && second3Ok c b1)
            then (scanAhead rest').map (3 + ·) else none
        | _ => none
      else if decide (c.toNat < 0xF5) then
        match rest with
        | b1 :: b2 :: b3 :: rest' =>
            if isCont b1 && (isCont b2 && (isCont b3 && second4Ok c b1))
            then (scanAhead rest').map (4 + ·) else none
        | _ => none
      else none

/-! ## Specification arm lemmas -/

/-- Unfolding equation for `scanAhead` at a cons cell. The equation compiler
splits the nested matches into one equation for `[]`, one for lists of two to
five elements and one for six or more, so this restatement is what the arm
lemmas rewrite with. -/
private theorem scanAhead_cons (c : UInt8) (rest : List UInt8) :
    scanAhead (c :: rest) =
      (if isQuote c then some 1
       else if isBackslash c then
         match rest with
         | [] => none
         | e :: rest' =>
             if isSimpleEscape e then (scanAhead rest').map (2 + ·)
             else if isU e then
               match rest' with
               | d1 :: d2 :: d3 :: d4 :: rest'' =>
                   if isHexDigit d1 && (isHexDigit d2 && (isHexDigit d3 && isHexDigit d4))
                   then (scanAhead rest'').map (6 + ·)
                   else none
               | _ => none
             else none
       else if isControl c then none
       else if isAscii c then (scanAhead rest).map (1 + ·)
       else if decide (c.toNat < 0xC2) then none
       else if decide (c.toNat < 0xE0) then
         match rest with
         | b1 :: rest' =>
             if isCont b1 then (scanAhead rest').map (2 + ·) else none
         | [] => none
       else if decide (c.toNat < 0xF0) then
         match rest with
         | b1 :: b2 :: rest' =>
             if isCont b1 && (isCont b2 && second3Ok c b1)
             then (scanAhead rest').map (3 + ·) else none
         | _ => none
       else if decide (c.toNat < 0xF5) then
         match rest with
         | b1 :: b2 :: b3 :: rest' =>
             if isCont b1 && (isCont b2 && (isCont b3 && second4Ok c b1))
             then (scanAhead rest').map (4 + ·) else none
         | _ => none
       else none) := by
  rcases rest with _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, tl⟩⟩⟩⟩⟩
  · rw [scanAhead.eq_2]
  · rw [scanAhead.eq_4]
    · intro d1 d2 d3 d4 rest'' h
      simp at h
  · rw [scanAhead.eq_4]
    · intro d1 d2 d3 d4 rest'' h
      simp at h
  · rw [scanAhead.eq_4]
    · intro d1 d2 d3 d4 rest'' h
      simp at h
  · rw [scanAhead.eq_4]
    · intro d1 d2 d3 d4 rest'' h
      simp at h
  · rw [scanAhead.eq_3]

/-- A `\u` introducer is not one of the single-character escapes. -/
private theorem isSimpleEscape_eq_false_of_isU {e : UInt8} (hu : isU e = true) :
    isSimpleEscape e = false := by
  have he : e.toNat = 0x75 := by simpa [isU] using hu
  simp [isSimpleEscape, he]

theorem scanAhead_quote (c : UInt8) (rest : List UInt8) (h : isQuote c = true) :
    scanAhead (c :: rest) = some 1 := by
  rw [scanAhead_cons]
  simp [h]

theorem scanAhead_raw (c : UInt8) (rest : List UInt8)
    (hq : isQuote c = false) (hb : isBackslash c = false)
    (hc : isControl c = false) (ha : isAscii c = true) :
    scanAhead (c :: rest) = (scanAhead rest).map (1 + ·) := by
  rw [scanAhead_cons]
  simp [hq, hb, hc, ha]

theorem scanAhead_control (c : UInt8) (rest : List UInt8)
    (hq : isQuote c = false) (hb : isBackslash c = false)
    (hc : isControl c = true) :
    scanAhead (c :: rest) = none := by
  rw [scanAhead_cons]
  simp [hq, hb, hc]

theorem scanAhead_escape_simple (c e : UInt8) (rest' : List UInt8)
    (hq : isQuote c = false) (hb : isBackslash c = true)
    (hs : isSimpleEscape e = true) :
    scanAhead (c :: e :: rest') = (scanAhead rest').map (2 + ·) := by
  rw [scanAhead_cons]
  simp [hq, hb, hs]

theorem scanAhead_escape_bad (c e : UInt8) (rest' : List UInt8)
    (hq : isQuote c = false) (hb : isBackslash c = true)
    (hs : isSimpleEscape e = false) (hu : isU e = false) :
    scanAhead (c :: e :: rest') = none := by
  rw [scanAhead_cons]
  simp [hq, hb, hs, hu]

theorem scanAhead_escape_end (c : UInt8)
    (hq : isQuote c = false) (hb : isBackslash c = true) :
    scanAhead [c] = none := by
  rw [scanAhead_cons]
  simp [hq, hb]

theorem scanAhead_unicode (c e d1 d2 d3 d4 : UInt8) (rest'' : List UInt8)
    (hq : isQuote c = false) (hb : isBackslash c = true) (hu : isU e = true)
    (h1 : isHexDigit d1 = true) (h2 : isHexDigit d2 = true)
    (h3 : isHexDigit d3 = true) (h4 : isHexDigit d4 = true) :
    scanAhead (c :: e :: d1 :: d2 :: d3 :: d4 :: rest'') =
      (scanAhead rest'').map (6 + ·) := by
  have hs := isSimpleEscape_eq_false_of_isU hu
  rw [scanAhead_cons]
  simp [hq, hb, hs, hu, h1, h2, h3, h4]

theorem scanAhead_unicode_bad (c e d1 d2 d3 d4 : UInt8) (rest'' : List UInt8)
    (hq : isQuote c = false) (hb : isBackslash c = true) (hu : isU e = true)
    (h : (isHexDigit d1 && (isHexDigit d2 && (isHexDigit d3 && isHexDigit d4))) = false) :
    scanAhead (c :: e :: d1 :: d2 :: d3 :: d4 :: rest'') = none := by
  have hs := isSimpleEscape_eq_false_of_isU hu
  rw [scanAhead.eq_3, h]
  simp [hq, hb, hs, hu]

theorem scanAhead_unicode_truncated (c e : UInt8) (l : List UInt8)
    (hq : isQuote c = false) (hb : isBackslash c = true) (hu : isU e = true)
    (hl : l.length < 4) :
    scanAhead (c :: e :: l) = none := by
  have hs := isSimpleEscape_eq_false_of_isU hu
  rcases l with _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, l'⟩⟩⟩⟩
  · rw [scanAhead_cons]
    simp [hq, hb, hs, hu]
  · rw [scanAhead_cons]
    simp [hq, hb, hs, hu]
  · rw [scanAhead_cons]
    simp [hq, hb, hs, hu]
  · rw [scanAhead_cons]
    simp [hq, hb, hs, hu]
  · simp only [List.length_cons] at hl
    omega

theorem scanAhead_utf8_2 (c b1 : UInt8) (rest' : List UInt8)
    (hq : isQuote c = false) (hb : isBackslash c = false)
    (hc : isControl c = false) (ha : isAscii c = false)
    (h1 : decide (c.toNat < 0xC2) = false) (h2 : decide (c.toNat < 0xE0) = true) :
    scanAhead (c :: b1 :: rest') =
      (if isCont b1 then (scanAhead rest').map (2 + ·) else none) := by
  rw [scanAhead_cons]
  simp [hq, hb, hc, ha, h1, h2]

theorem scanAhead_utf8_2_truncated (c : UInt8)
    (hq : isQuote c = false) (hb : isBackslash c = false)
    (hc : isControl c = false) (ha : isAscii c = false)
    (h1 : decide (c.toNat < 0xC2) = false) (h2 : decide (c.toNat < 0xE0) = true) :
    scanAhead [c] = none := by
  rw [scanAhead_cons]
  simp [hq, hb, hc, ha, h1, h2]

theorem scanAhead_utf8_3 (c b1 b2 : UInt8) (rest' : List UInt8)
    (hq : isQuote c = false) (hb : isBackslash c = false)
    (hc : isControl c = false) (ha : isAscii c = false)
    (h1 : decide (c.toNat < 0xC2) = false) (h2 : decide (c.toNat < 0xE0) = false)
    (h3 : decide (c.toNat < 0xF0) = true) :
    scanAhead (c :: b1 :: b2 :: rest') =
      (if isCont b1 && (isCont b2 && second3Ok c b1)
       then (scanAhead rest').map (3 + ·) else none) := by
  rw [scanAhead_cons]
  simp [hq, hb, hc, ha, h1, h2, h3]

theorem scanAhead_utf8_3_truncated (c : UInt8) (l : List UInt8) (hl : l.length < 2)
    (hq : isQuote c = false) (hb : isBackslash c = false)
    (hc : isControl c = false) (ha : isAscii c = false)
    (h1 : decide (c.toNat < 0xC2) = false) (h2 : decide (c.toNat < 0xE0) = false)
    (h3 : decide (c.toNat < 0xF0) = true) :
    scanAhead (c :: l) = none := by
  rcases l with _ | ⟨b1, _ | ⟨b2, l'⟩⟩
  · rw [scanAhead_cons]
    simp [hq, hb, hc, ha, h1, h2, h3]
  · rw [scanAhead_cons]
    simp [hq, hb, hc, ha, h1, h2, h3]
  · simp only [List.length_cons] at hl
    omega

theorem scanAhead_utf8_4 (c b1 b2 b3 : UInt8) (rest' : List UInt8)
    (hq : isQuote c = false) (hb : isBackslash c = false)
    (hc : isControl c = false) (ha : isAscii c = false)
    (h1 : decide (c.toNat < 0xC2) = false) (h2 : decide (c.toNat < 0xE0) = false)
    (h3 : decide (c.toNat < 0xF0) = false) (h4 : decide (c.toNat < 0xF5) = true) :
    scanAhead (c :: b1 :: b2 :: b3 :: rest') =
      (if isCont b1 && (isCont b2 && (isCont b3 && second4Ok c b1))
       then (scanAhead rest').map (4 + ·) else none) := by
  rw [scanAhead_cons]
  simp [hq, hb, hc, ha, h1, h2, h3, h4]

theorem scanAhead_utf8_4_truncated (c : UInt8) (l : List UInt8) (hl : l.length < 3)
    (hq : isQuote c = false) (hb : isBackslash c = false)
    (hc : isControl c = false) (ha : isAscii c = false)
    (h1 : decide (c.toNat < 0xC2) = false) (h2 : decide (c.toNat < 0xE0) = false)
    (h3 : decide (c.toNat < 0xF0) = false) (h4 : decide (c.toNat < 0xF5) = true) :
    scanAhead (c :: l) = none := by
  rcases l with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, l'⟩⟩⟩
  · rw [scanAhead_cons]
    simp [hq, hb, hc, ha, h1, h2, h3, h4]
  · rw [scanAhead_cons]
    simp [hq, hb, hc, ha, h1, h2, h3, h4]
  · rw [scanAhead_cons]
    simp [hq, hb, hc, ha, h1, h2, h3, h4]
  · simp only [List.length_cons] at hl
    omega

theorem scanAhead_utf8_bad_low (c : UInt8) (rest : List UInt8)
    (hq : isQuote c = false) (hb : isBackslash c = false)
    (hc : isControl c = false) (ha : isAscii c = false)
    (h1 : decide (c.toNat < 0xC2) = true) :
    scanAhead (c :: rest) = none := by
  rw [scanAhead_cons]
  simp [hq, hb, hc, ha, h1]

theorem scanAhead_utf8_bad_high (c : UInt8) (rest : List UInt8)
    (hq : isQuote c = false) (hb : isBackslash c = false)
    (hc : isControl c = false) (ha : isAscii c = false)
    (h1 : decide (c.toNat < 0xC2) = false) (h2 : decide (c.toNat < 0xE0) = false)
    (h3 : decide (c.toNat < 0xF0) = false) (h4 : decide (c.toNat < 0xF5) = false) :
    scanAhead (c :: rest) = none := by
  rw [scanAhead_cons]
  simp [hq, hb, hc, ha, h1, h2, h3, h4]

theorem Option.map_add_comp (x : Option Nat) (j m : Nat) :
    (x.map (fun k => m + k)).map (fun k => j + k) = x.map (fun k => (j + m) + k) := by
  cases x with
  | none => rfl
  | some k => simp [Nat.add_assoc]

theorem drop_eq_cons_drop {α : Type} (l : List α) (j : Nat) (h : j < l.length) :
    l.drop j = l.get ⟨j, h⟩ :: l.drop (j + 1) := by
  rw [List.drop_eq_getElem_cons h]
  rfl

/-! ## The C program: expressions -/

def iEx : Expr := .var "i" .u64

def nEx : Expr := .var "n" .u64

def litU64 (k : Nat) : Expr := .const (.int (k : Int)) .u64

def litU8 (k : Nat) : Expr := .const (.int (k : Int)) .u8

def addU64 (a b : Expr) : Expr := .arith .add a b .u64

def stringByteAt (idx : Expr) : Expr :=
  .deref (.addrOf (.index (.var "p" (.ptr .u8)) idx .u8)) .u8

def exprAnd (a b : Expr) : Expr := .andThen a b

def exprOr (a b : Expr) : Expr := .orElse a b

def exprEqU8 (e : Expr) (k : Nat) : Expr := .cmp .eq e (litU8 k)

def exprLtU8 (e : Expr) (k : Nat) : Expr := .cmp .lt e (litU8 k)

def exprEqU64 (e : Expr) (k : Nat) : Expr := .cmp .eq e (litU64 k)

def exprLtU64 (a b : Expr) : Expr := .cmp .lt a b

def exprLeU8 (e : Expr) (k : Nat) : Expr := .cmp .le e (litU8 k)

def exprLeU8Const (k : Nat) (e : Expr) : Expr := .cmp .le (litU8 k) e

def exprNeU8 (e : Expr) (k : Nat) : Expr := .cmp .ne e (litU8 k)

def exprIsSimpleEscape (e : Expr) : Expr :=
  exprOr (exprEqU8 e 0x22) (exprOr (exprEqU8 e 0x5C)
    (exprOr (exprEqU8 e 0x2F) (exprOr (exprEqU8 e 0x62)
      (exprOr (exprEqU8 e 0x66) (exprOr (exprEqU8 e 0x6E)
        (exprOr (exprEqU8 e 0x72) (exprEqU8 e 0x74)))))))

def exprIsHex (e : Expr) : Expr :=
  exprOr (exprAnd (exprLeU8Const 0x30 e) (exprLeU8 e 0x39))
    (exprOr (exprAnd (exprLeU8Const 0x41 e) (exprLeU8 e 0x46))
            (exprAnd (exprLeU8Const 0x61 e) (exprLeU8 e 0x66)))

def exprIsCont (e : Expr) : Expr :=
  exprAnd (exprLeU8Const 0x80 e) (exprLeU8 e 0xBF)

def exprSecond3Ok (c b1 : Expr) : Expr :=
  exprAnd (exprOr (exprNeU8 c 0xE0) (exprLeU8Const 0xA0 b1))
          (exprOr (exprNeU8 c 0xED) (exprLeU8 b1 0x9F))

def exprSecond4Ok (c b1 : Expr) : Expr :=
  exprAnd (exprOr (exprNeU8 c 0xF0) (exprLeU8Const 0x90 b1))
          (exprOr (exprNeU8 c 0xF4) (exprLeU8 b1 0x8F))

/-! ## Evaluation lemmas -/

theorem eval_eq_u8 (env : Env) (m : Mem) (e : Expr) (c : UInt8) (k : Nat)
    (he : evalExpr env m e = .ok (.int (c.toNat : Int))) :
    evalCond env m (exprEqU8 e k) = .ok (decide (c.toNat = k)) := by
  simp [evalCond, evalExpr, exprEqU8, litU8, he, Val.compare, Val.truthy, Int.ofNat_inj]

theorem eval_ne_u8 (env : Env) (m : Mem) (e : Expr) (c : UInt8) (k : Nat)
    (he : evalExpr env m e = .ok (.int (c.toNat : Int))) :
    evalCond env m (exprNeU8 e k) = .ok (decide (c.toNat ≠ k)) := by
  simp [evalCond, evalExpr, exprNeU8, litU8, he, Val.compare, Val.truthy, Int.ofNat_inj]

theorem eval_lt_u8 (env : Env) (m : Mem) (e : Expr) (c : UInt8) (k : Nat)
    (hk : k < 256) (hty : e.ty = .u8) (he : evalExpr env m e = .ok (.int (c.toNat : Int))) :
    evalCond env m (exprLtU8 e k) = .ok (decide (c.toNat < k)) := by
  have hc8 : ((c.toNat : Int) % 256) = (c.toNat : Int) := by
    rw [show (256 : Int) = (2 : Int) ^ 8 by rfl, Int.emod_eq_of_lt]
    · exact Int.natCast_nonneg _
    · exact_mod_cast c.toNat_lt
  have hk8 : ((k : Int) % 256) = (k : Int) := by
    rw [show (256 : Int) = (2 : Int) ^ 8 by rfl, Int.emod_eq_of_lt]
    · exact Int.natCast_nonneg _
    · exact_mod_cast (by simpa using hk : k < 2 ^ 8)
  simp [evalCond, evalExpr, exprLtU8, litU8, he, Val.compare, Ty.interpret, Ty.isSigned,
    Ty.bitWidth, Val.normalize, hty, hc8, hk8, Val.truthy, Int.ofNat_lt, decide_eq_true_eq]

theorem eval_le_u8 (env : Env) (m : Mem) (e : Expr) (c : UInt8) (k : Nat)
    (hk : k < 256) (hty : e.ty = .u8) (he : evalExpr env m e = .ok (.int (c.toNat : Int))) :
    evalCond env m (exprLeU8 e k) = .ok (decide (c.toNat ≤ k)) := by
  have hc8 : ((c.toNat : Int) % 256) = (c.toNat : Int) := by
    rw [show (256 : Int) = (2 : Int) ^ 8 by rfl, Int.emod_eq_of_lt]
    · exact Int.natCast_nonneg _
    · exact_mod_cast c.toNat_lt
  have hk8 : ((k : Int) % 256) = (k : Int) := by
    rw [show (256 : Int) = (2 : Int) ^ 8 by rfl, Int.emod_eq_of_lt]
    · exact Int.natCast_nonneg _
    · exact_mod_cast (by simpa using hk : k < 2 ^ 8)
  simp [evalCond, evalExpr, exprLeU8, litU8, he, Val.compare, Ty.interpret, Ty.isSigned,
    Ty.bitWidth, Val.normalize, hty, hc8, hk8, Val.truthy, Int.ofNat_le, decide_eq_true_eq]

theorem eval_le_u8_const (env : Env) (m : Mem) (e : Expr) (c : UInt8) (k : Nat)
    (hk : k < 256) (he : evalExpr env m e = .ok (.int (c.toNat : Int))) :
    evalCond env m (exprLeU8Const k e) = .ok (decide (k ≤ c.toNat)) := by
  have hc8 : ((c.toNat : Int) % 256) = (c.toNat : Int) := by
    rw [show (256 : Int) = (2 : Int) ^ 8 by rfl, Int.emod_eq_of_lt]
    · exact Int.natCast_nonneg _
    · exact_mod_cast c.toNat_lt
  have hk8 : ((k : Int) % 256) = (k : Int) := by
    rw [show (256 : Int) = (2 : Int) ^ 8 by rfl, Int.emod_eq_of_lt]
    · exact Int.natCast_nonneg _
    · exact_mod_cast (by simpa using hk : k < 2 ^ 8)
  simp [evalCond, evalExpr, exprLeU8Const, litU8, he, Val.compare, Expr.ty, Ty.interpret,
    Ty.isSigned, Ty.bitWidth, Val.normalize, hc8, hk8, Val.truthy, Int.ofNat_le,
    decide_eq_true_eq]

theorem eval_lt_u64 (env : Env) (m : Mem) (a b : Expr) (i j : Nat)
    (hi64 : i < 2 ^ 64) (hj64 : j < 2 ^ 64) (hty : a.ty = .u64)
    (ha : evalExpr env m a = .ok (.int (i : Int)))
    (hb : evalExpr env m b = .ok (.int (j : Int))) :
    evalCond env m (exprLtU64 a b) = .ok (decide (i < j)) := by
  have hi : ((i : Int) % (2 : Int) ^ 64) = (i : Int) := by
    rw [Int.emod_eq_of_lt]
    · exact Int.natCast_nonneg _
    · exact_mod_cast hi64
  have hj : ((j : Int) % (2 : Int) ^ 64) = (j : Int) := by
    rw [Int.emod_eq_of_lt]
    · exact Int.natCast_nonneg _
    · exact_mod_cast hj64
  simp [evalCond, evalExpr, exprLtU64, ha, hb, Val.compare, Ty.interpret, Ty.isSigned,
    Ty.bitWidth, Val.normalize, hty, Val.truthy, decide_eq_true_eq]
  have hiN : ((i : Int) % 18446744073709551616) = (i : Int) := by simpa using hi
  have hjN : ((j : Int) % 18446744073709551616) = (j : Int) := by simpa using hj
  rw [hiN, hjN]
  exact Int.ofNat_lt

theorem eval_eq_u64 (env : Env) (m : Mem) (e : Expr) (i : Nat) (k : Nat)
    (hi64 : i < 2 ^ 64) (hk : k < 2 ^ 64)
    (he : evalExpr env m e = .ok (.int (i : Int))) :
    evalCond env m (exprEqU64 e k) = .ok (decide (i = k)) := by
  simp [evalCond, evalExpr, exprEqU64, litU64, he, Val.compare, Val.truthy, Int.ofNat_inj]

theorem eval_and (env : Env) (m : Mem) (a b : Expr) (x y : Bool)
    (ha : evalCond env m a = .ok x) (hb : evalCond env m b = .ok y) :
    evalCond env m (exprAnd a b) = .ok (x && y) := by
  obtain ⟨va, hva, htva⟩ : ∃ va, evalExpr env m a = .ok va ∧ Val.truthy va = .ok x := by
    unfold evalCond at ha
    cases h : evalExpr env m a with
    | error f => simp [h] at ha
    | ok va => exact ⟨va, rfl, by simpa [h] using ha⟩
  obtain ⟨vb, hvb, htvb⟩ : ∃ vb, evalExpr env m b = .ok vb ∧ Val.truthy vb = .ok y := by
    unfold evalCond at hb
    cases h : evalExpr env m b with
    | error f => simp [h] at hb
    | ok vb => exact ⟨vb, rfl, by simpa [h] using hb⟩
  cases x <;> cases y <;>
    simp [evalCond, evalExpr, exprAnd, hva, htva, hvb, htvb] <;>
    simp [Val.truthy]

theorem eval_or (env : Env) (m : Mem) (a b : Expr) (x y : Bool)
    (ha : evalCond env m a = .ok x) (hb : evalCond env m b = .ok y) :
    evalCond env m (exprOr a b) = .ok (x || y) := by
  obtain ⟨va, hva, htva⟩ : ∃ va, evalExpr env m a = .ok va ∧ Val.truthy va = .ok x := by
    unfold evalCond at ha
    cases h : evalExpr env m a with
    | error f => simp [h] at ha
    | ok va => exact ⟨va, rfl, by simpa [h] using ha⟩
  obtain ⟨vb, hvb, htvb⟩ : ∃ vb, evalExpr env m b = .ok vb ∧ Val.truthy vb = .ok y := by
    unfold evalCond at hb
    cases h : evalExpr env m b with
    | error f => simp [h] at hb
    | ok vb => exact ⟨vb, rfl, by simpa [h] using hb⟩
  cases x <;> cases y <;>
    simp [evalCond, evalExpr, exprOr, hva, htva, hvb, htvb] <;>
    simp [Val.truthy]

theorem eval_byte_at (env : Env) (m : Mem) (b : Nat) (blk : Alloc) (o : Nat)
    (ix : Expr) (i : Nat) (c : UInt8)
    (hp : env "p" = some (.ptr b o))
    (hix : evalExpr env m ix = .ok (.int (i : Int)))
    (hi64 : i < 2 ^ 64)
    (hty : ix.ty = .u64)
    (hblk : m.blocks b = some blk)
    (hb : o + i < blk.size)
    (hc : m.cell? b (o + i) = some (.byte c)) :
    evalExpr env m (stringByteAt ix) = .ok (.int (c.toNat : Int)) := by
  have hmod : ((i : Int) % (2 : Int) ^ 64) = (i : Int) := by
    rw [Int.emod_eq_of_lt]
    · exact Int.natCast_nonneg _
    · exact_mod_cast hi64
  have hinterp : Ty.interpret ix.ty (i : Int) = (i : Int) := by
    rw [hty]
    simp [Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize]
    exact hmod
  have hdata : blk.data (o + i) = .byte c := by
    have h := hc
    simp [Mem.cell?, hblk, hb] at h
    exact h
  have hneg : ¬ ((o : Int) + (i : Int) < 0) := by omega
  have htoNat : ((o : Int) + (i : Int)).toNat = o + i := by
    have hcast : ((o + i : Nat) : Int) = (o : Int) + (i : Int) := by
      push_cast
      rfl
    rw [← hcast, Int.toNat_natCast]
  have hle : o + i ≤ blk.size := by omega
  have hb1 : ¬ blk.size < o + i + 1 := by omega
  have hmod8 : ((c.toNat : Int) % 256) = (c.toNat : Int) := by
    rw [show (256 : Int) = (2 : Int) ^ 8 by rfl, Int.emod_eq_of_lt]
    · exact Int.natCast_nonneg _
    · exact_mod_cast c.toNat_lt
  simp [evalExpr, evalAddr, stringByteAt, Chunk.ofTy?, Mem.load, Mem.ptrAdd, hp, hix, hinterp,
    hblk, hdata, hneg, htoNat, hle, hb1, hmod8, Nat.mod_one, Chunk.decode, Chunk.decodeBytes,
    Chunk.interpret, Val.normalize]

theorem eval_add_u64 (env : Env) (m : Mem) (a b : Expr) (i j : Nat)
    (hi64 : i < 2 ^ 64) (hj64 : j < 2 ^ 64) (hij : i + j < 2 ^ 64)
    (ha : evalExpr env m a = .ok (.int (i : Int)))
    (hb : evalExpr env m b = .ok (.int (j : Int))) :
    evalExpr env m (addU64 a b) = .ok (.int ((i + j : Nat) : Int)) := by
  have hi : ((i : Int) % (2 : Int) ^ 64) = (i : Int) := by
    rw [Int.emod_eq_of_lt]
    · exact Int.natCast_nonneg _
    · exact_mod_cast hi64
  have hj : ((j : Int) % (2 : Int) ^ 64) = (j : Int) := by
    rw [Int.emod_eq_of_lt]
    · exact Int.natCast_nonneg _
    · exact_mod_cast hj64
  have hs : ((i : Int) + (j : Int)) % (2 : Int) ^ 64 = (i : Int) + (j : Int) := by
    rw [Int.emod_eq_of_lt]
    · omega
    · exact_mod_cast hij
  simp [evalExpr, addU64, ha, hb, Val.arith, Val.ofSigned, Ty.isSigned, Ty.bitWidth,
    Ty.interpret, Val.normalize]
  rw [show (18446744073709551616 : Int) = (2 : Int) ^ 64 by rfl, hs]

theorem int_mod_2_8 (a : Nat) (h : a < 2 ^ 8) :
    (a : Int) % (2 ^ 8 : Int) = (a : Int) := by
  rw [Int.emod_eq_of_lt]
  · exact Int.natCast_nonneg a
  · exact_mod_cast h

theorem int_mod_2_64 (a : Nat) (h : a < 2 ^ 64) :
    (a : Int) % (2 ^ 64 : Int) = (a : Int) := by
  rw [Int.emod_eq_of_lt]
  · exact Int.natCast_nonneg a
  · exact_mod_cast h

/-! ## The C program: statements -/

def setBad : Stmt :=
  .seq (.assign (.local "bad") (litU64 1)) (.assign (.local "i") (litU64 0))

def setAccept : Stmt :=
  .seq (.assign (.local "bad") (litU64 2))
       (.assign (.local "i") (addU64 iEx (litU64 1)))

def incI (k : Nat) : Stmt := .assign (.local "i") (addU64 iEx (litU64 k))

def scanUnicode : Stmt :=
  .ite (exprLtU64 (addU64 iEx (litU64 5)) nEx)
   (.ite (exprAnd (exprIsHex (stringByteAt (addU64 iEx (litU64 2))))
            (exprAnd (exprIsHex (stringByteAt (addU64 iEx (litU64 3))))
             (exprAnd (exprIsHex (stringByteAt (addU64 iEx (litU64 4))))
              (exprIsHex (stringByteAt (addU64 iEx (litU64 5)))))))
     (incI 6) setBad)
   setBad

def scanEscape : Stmt :=
  .ite (exprLtU64 (addU64 iEx (litU64 1)) nEx)
   (.ite (exprIsSimpleEscape (stringByteAt (addU64 iEx (litU64 1)))) (incI 2)
    (.ite (exprEqU8 (stringByteAt (addU64 iEx (litU64 1))) 0x75) scanUnicode setBad))
   setBad

def scanUtf8_2 : Stmt :=
  .ite (exprLtU64 (addU64 iEx (litU64 1)) nEx)
   (.ite (exprIsCont (stringByteAt (addU64 iEx (litU64 1)))) (incI 2) setBad)
   setBad

def scanUtf8_3 : Stmt :=
  .ite (exprLtU64 (addU64 iEx (litU64 2)) nEx)
   (.ite (exprAnd (exprIsCont (stringByteAt (addU64 iEx (litU64 1))))
            (exprAnd (exprIsCont (stringByteAt (addU64 iEx (litU64 2))))
              (exprSecond3Ok (stringByteAt iEx) (stringByteAt (addU64 iEx (litU64 1))))))
     (incI 3) setBad)
   setBad

def scanUtf8_4 : Stmt :=
  .ite (exprLtU64 (addU64 iEx (litU64 3)) nEx)
   (.ite (exprAnd (exprIsCont (stringByteAt (addU64 iEx (litU64 1))))
            (exprAnd (exprIsCont (stringByteAt (addU64 iEx (litU64 2))))
              (exprAnd (exprIsCont (stringByteAt (addU64 iEx (litU64 3))))
                (exprSecond4Ok (stringByteAt iEx) (stringByteAt (addU64 iEx (litU64 1)))))))
     (incI 4) setBad)
   setBad

def scanUtf8 : Stmt :=
  .ite (exprLtU8 (stringByteAt iEx) 0xC2) setBad
   (.ite (exprLtU8 (stringByteAt iEx) 0xE0) scanUtf8_2
    (.ite (exprLtU8 (stringByteAt iEx) 0xF0) scanUtf8_3
     (.ite (exprLtU8 (stringByteAt iEx) 0xF5) scanUtf8_4 setBad)))

def scanBody : Stmt :=
  .ite (exprEqU8 (stringByteAt iEx) 0x22) setAccept
   (.ite (exprEqU8 (stringByteAt iEx) 0x5C) scanEscape
    (.ite (exprLtU8 (stringByteAt iEx) 0x20) setBad
     (.ite (exprLtU8 (stringByteAt iEx) 0x80) (incI 1) scanUtf8)))

def scanCond : Expr :=
  exprAnd (exprLtU64 iEx nEx) (exprEqU64 (.var "bad" .u64) 0)

def scanFinalIf : Stmt :=
  .ite (exprEqU64 (.var "bad" .u64) 2) (.ret (some (.var "i" .u64)))
       (.ret (some (litU64 0)))

def scanStringFunc : Func where
  name := "scan_string"
  params := [{ name := "p", ty := .ptr .u8 }, { name := "start", ty := .u64 },
             { name := "n", ty := .u64 }]
  ret := .u64
  body :=
    .seq (.assign (.local "i") (addU64 (.var "start" .u64) (litU64 1)))
     (.seq (.assign (.local "bad") (litU64 0))
      (.seq (.while scanCond scanBody) scanFinalIf))

def scanK : Cont := .seq scanFinalIf .stop

/-! ## The contract and invariant -/

def scanPre (bs : List UInt8) (args : List Val) (m : Mem) : Prop :=
  ∃ (b o start n : Nat),
    args = [.ptr b o, .int (start : Int), .int (n : Int)] ∧
    bs.length = n ∧ start < n ∧ n < 2 ^ 64 ∧ n + 6 < 2 ^ 64 ∧
    (∃ blk, m.blocks b = some blk ∧ o + n ≤ blk.size) ∧
    (Assertion.bytes b o bs).holds m ∧
    bs[start]? = some 0x22

def scanPost (bs : List UInt8) (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  ∃ (b o start n : Nat),
    args = [.ptr b o, .int (start : Int), .int (n : Int)] ∧
    bs.length = n ∧
    ((∃ k, scanAhead (bs.drop (start + 1)) = some k ∧
        v = .int ((start + 1 + k : Nat) : Int) ∧ m' = m) ∨
     (scanAhead (bs.drop (start + 1)) = none ∧ v = .int 0 ∧ m' = m))

def scanContract (bs : List UInt8) : Contract where
  pre := scanPre bs
  post := scanPost bs

def scanVar (env : Env) (_m : Mem) : Nat :=
  match env "n", env "i" with
  | some (.int n), some (.int i) => n.toNat - i.toNat
  | _, _ => 0

def scanInv (bs : List UInt8) (b o start n : Nat) (m₀ : Mem)
    (env : Env) (m : Mem) : Prop :=
  m = m₀ ∧ bs.length = n ∧ start < n ∧ n < 2 ^ 64 ∧ n + 6 < 2 ^ 64 ∧
  (∃ blk, m.blocks b = some blk ∧ o + n ≤ blk.size) ∧
  (Assertion.bytes b o bs).holds m ∧
  ∃ (i bad j : Nat),
    env "p" = some (.ptr b o) ∧
    env "start" = some (.int (start : Int)) ∧
    env "n" = some (.int (n : Int)) ∧
    env "i" = some (.int (i : Int)) ∧
    env "bad" = some (.int (bad : Int)) ∧
    bad = 0 ∧ i ≤ n ∧ i = start + 1 + j ∧
    j ≤ (bs.drop (start + 1)).length ∧
    scanAhead (bs.drop (start + 1)) =
      (scanAhead ((bs.drop (start + 1)).drop j)).map (fun k => j + k)

def scanHaltsPost (bs : List UInt8) (start : Nat) (m₀ : Mem) : Outcome → Prop :=
  fun out =>
    (∃ k, scanAhead (bs.drop (start + 1)) = some k ∧
      out = .ret (.int ((start + 1 + k : Nat) : Int)) m₀) ∨
    (scanAhead (bs.drop (start + 1)) = none ∧ out = .ret (.int 0) m₀)

def scanBodyStart (env : Env) (m : Mem) : State :=
  ⟨env, m, scanBody, .loop scanCond scanBody scanK⟩

def scanStartEnv (b o start n : Nat) : Env :=
  Env.update
    (Env.update
      (bindArgs scanStringFunc.params [.ptr b o, .int (start : Int), .int (n : Int)])
      "i" (.int ((start + 1 : Nat) : Int)))
    "bad" (.int 0)

/-! ## Proofs -/

/-- A bound local evaluates to its value. -/
private theorem evalExpr_var (env : Env) (m : Mem) (x : String) (t : Ty) (v : Val)
    (h : env x = some v) : evalExpr env m (.var x t) = .ok v := by
  simp only [evalExpr]
  rw [h]

/-- The parameter environment of the entry state. -/
private theorem scanStartEnv_p (b o start n : Nat) :
    scanStartEnv b o start n "p" = some (.ptr b o) := by
  simp [scanStartEnv, Env.update, bindArgs, scanStringFunc]

private theorem scanStartEnv_start (b o start n : Nat) :
    scanStartEnv b o start n "start" = some (.int (start : Int)) := by
  simp [scanStartEnv, Env.update, bindArgs, scanStringFunc]

private theorem scanStartEnv_n (b o start n : Nat) :
    scanStartEnv b o start n "n" = some (.int (n : Int)) := by
  simp [scanStartEnv, Env.update, bindArgs, scanStringFunc]

private theorem scanStartEnv_i (b o start n : Nat) :
    scanStartEnv b o start n "i" = some (.int ((start + 1 : Nat) : Int)) := by
  simp [scanStartEnv, Env.update]

private theorem scanStartEnv_bad (b o start n : Nat) :
    scanStartEnv b o start n "bad" = some (.int 0) := by
  simp [scanStartEnv, Env.update]

theorem eval_scan_cond (env : Env) (m : Mem) (i n bad : Nat)
    (hi64 : i < 2 ^ 64) (hn64 : n < 2 ^ 64) (hb64 : bad < 2 ^ 64)
    (hi : env "i" = some (.int (i : Int)))
    (hn : env "n" = some (.int (n : Int)))
    (hbad : env "bad" = some (.int (bad : Int))) :
    evalCond env m scanCond = .ok (decide (i < n) && decide (bad = 0)) := by
  have h1 : evalCond env m (exprLtU64 iEx nEx) = .ok (decide (i < n)) :=
    eval_lt_u64 env m iEx nEx i n hi64 hn64 rfl
      (evalExpr_var env m "i" .u64 (.int (i : Int)) hi)
      (evalExpr_var env m "n" .u64 (.int (n : Int)) hn)
  have hk64 : (0 : Nat) < 2 ^ 64 := by decide
  have h2 : evalCond env m (exprEqU64 (.var "bad" .u64) 0) = .ok (decide (bad = 0)) :=
    eval_eq_u64 env m (.var "bad" .u64) bad 0 hb64 hk64
      (evalExpr_var env m "bad" .u64 (.int (bad : Int)) hbad)
  simpa [scanCond, exprAnd] using
    eval_and env m (exprLtU64 iEx nEx) (exprEqU64 (.var "bad" .u64) 0)
      (decide (i < n)) (decide (bad = 0)) h1 h2

theorem eval_scan_cond_total (env : Env) (m : Mem) (i n bad : Nat)
    (hi : env "i" = some (.int (i : Int)))
    (hn : env "n" = some (.int (n : Int)))
    (hbad : env "bad" = some (.int (bad : Int))) :
    ∃ b, evalCond env m scanCond = .ok b := by
  have h1 : ∃ x, evalCond env m (exprLtU64 iEx nEx) = .ok x := by
    simp [evalCond, evalExpr, exprLtU64, iEx, nEx, Expr.ty, hi, hn, Val.compare,
      Ty.interpret, Ty.isSigned, Ty.bitWidth, Val.normalize, Val.truthy]
  have h2 : ∃ x, evalCond env m (exprEqU64 (.var "bad" .u64) 0) = .ok x := by
    simp [evalCond, evalExpr, exprEqU64, litU64, hbad, Val.compare, Val.truthy]
  obtain ⟨x, hx⟩ := h1
  obtain ⟨y, hy⟩ := h2
  exact ⟨x && y, eval_and env m (exprLtU64 iEx nEx) (exprEqU64 (.var "bad" .u64) 0) x y hx hy⟩

private theorem Option.map_zero_add (x : Option Nat) :
    x.map (fun k => 0 + k) = x := by
  cases x <;> simp

theorem scanInv_init (bs : List UInt8) (b o start n : Nat) (m : Mem)
    (hpre : scanPre bs [.ptr b o, .int (start : Int), .int (n : Int)] m) :
    scanInv bs b o start n m (scanStartEnv b o start n) m := by
  rcases hpre with ⟨b', o', start', n', hargs, hlen, hstart, hn64, hn66, hblk, hbytes, hq⟩
  have hargs' : (b = b' ∧ o = o') ∧ (↑start : Int) = ↑start' ∧ (↑n : Int) = ↑n' := by
    simpa using hargs
  obtain ⟨⟨hb, ho⟩, hst, hn⟩ := hargs'
  have hst' : start' = start := by exact_mod_cast hst.symm
  have hn' : n' = n := by exact_mod_cast hn.symm
  rw [hb, ho, ← hst', ← hn']
  refine ⟨rfl, hlen, hstart, hn64, hn66, hblk, hbytes, start' + 1, 0, 0,
    scanStartEnv_p b' o' start' n', scanStartEnv_start b' o' start' n',
    scanStartEnv_n b' o' start' n', scanStartEnv_i b' o' start' n',
    scanStartEnv_bad b' o' start' n', rfl, by omega, by omega, by simp, ?_⟩
  show scanAhead (bs.drop (start' + 1)) =
    (scanAhead ((bs.drop (start' + 1)).drop 0)).map (fun k => 0 + k)
  rw [List.drop_zero, Option.map_zero_add]

theorem steps_entry (b o start n : Nat) (m : Mem) (hstart : start + 1 < 2 ^ 64) :
    Steps (initState scanStringFunc [.ptr b o, .int (start : Int), .int (n : Int)] m)
      ⟨scanStartEnv b o start n, m, .while scanCond scanBody, scanK⟩ := by
  let env0 : Env := bindArgs scanStringFunc.params
    [.ptr b o, .int (start : Int), .int (n : Int)]
  have henv_start : env0 "start" = some (.int (start : Int)) := by
    simp [env0, bindArgs, scanStringFunc]
  have hstart64 : start < 2 ^ 64 := by omega
  have hone : (1 : Nat) < 2 ^ 64 := by decide
  have he1 : evalExpr env0 m (addU64 (.var "start" .u64) (litU64 1)) =
      .ok (.int ((start + 1 : Nat) : Int)) := by
    have h := eval_add_u64 env0 m (.var "start" .u64) (litU64 1) start 1
      hstart64 hone hstart (by simp [evalExpr, henv_start]) (by simp [evalExpr, litU64])
    simpa using h
  have he2 : evalExpr (env0.update "i" (.int ((start + 1 : Nat) : Int))) m (litU64 0) =
      .ok (.int 0) := by
    simp [evalExpr, litU64]
  refine Steps.step Step.seq ?_
  refine Steps.step (Step.assignLocal he1 (Resume.seq _ _ _ _)) ?_
  refine Steps.step Step.seq ?_
  refine Steps.step (Step.assignLocal he2 (Resume.seq _ _ _ _)) ?_
  refine Steps.step Step.seq ?_
  exact Steps.refl _

theorem steps_final_accept (env : Env) (m : Mem) (i : Nat)
    (hi : env "i" = some (.int (i : Int)))
    (hbad : env "bad" = some (.int 2)) :
    HaltsTo ⟨env, m, scanFinalIf, .stop⟩ (.ret (.int (i : Int)) m) := by
  have h2 : (2 : Nat) < 2 ^ 64 := by decide
  have hcond : evalCond env m (exprEqU64 (.var "bad" .u64) 2) = .ok true := by
    have h := eval_eq_u64 env m (.var "bad" .u64) 2 2 h2 h2
      (evalExpr_var env m "bad" .u64 (.int 2) hbad)
    simpa using h
  exact HaltsTo.step (Step.iteTrue hcond)
    (HaltsTo.ret (Step.retSome (evalExpr_var env m "i" .u64 (.int (i : Int)) hi)))

theorem steps_final_refuse (env : Env) (m : Mem) (bad : Nat)
    (hb64 : bad < 2 ^ 64)
    (hbad : env "bad" = some (.int (bad : Int)))
    (hne : bad ≠ 2) :
    HaltsTo ⟨env, m, scanFinalIf, .stop⟩ (.ret (.int 0) m) := by
  have h2 : (2 : Nat) < 2 ^ 64 := by decide
  have hdec : decide (bad = 2) = false := by simp [hne]
  have hcond : evalCond env m (exprEqU64 (.var "bad" .u64) 2) = .ok false := by
    have h := eval_eq_u64 env m (.var "bad" .u64) bad 2 hb64 h2
      (evalExpr_var env m "bad" .u64 (.int (bad : Int)) hbad)
    simpa [hdec] using h
  exact HaltsTo.step (Step.iteFalse hcond)
    (HaltsTo.ret (Step.retSome (by simp [evalExpr, litU64])))


/-- Transitivity of the finite-run relation. -/
private theorem Steps_trans {s t u : State} (h : Steps s t) (h' : Steps t u) : Steps s u := by
  induction h with
  | refl => exact h'
  | step hs _ ih => exact Steps.step hs (ih h')

private theorem steps_ite_true {env : Env} {m : Mem} {c : Expr} {t e : Stmt} {k : Cont}
    (h : evalCond env m c = .ok true) :
    Steps ⟨env, m, .ite c t e, k⟩ ⟨env, m, t, k⟩ :=
  Steps.step (Step.iteTrue h) (Steps.refl _)

private theorem steps_ite_false {env : Env} {m : Mem} {c : Expr} {t e : Stmt} {k : Cont}
    (h : evalCond env m c = .ok false) :
    Steps ⟨env, m, .ite c t e, k⟩ ⟨env, m, e, k⟩ :=
  Steps.step (Step.iteFalse h) (Steps.refl _)

/-- Entering `setAccept` and stepping through it to the final `if` returns the
index one past the closing quote. -/
private theorem halts_setAccept (env : Env) (m : Mem) (i n : Nat)
    (hi : env "i" = some (.int (i : Int)))
    (hn : env "n" = some (.int (n : Int)))
    (_hbad : env "bad" = some (.int 0))
    (hi64 : i + 1 < 2 ^ 64) (hn64 : n < 2 ^ 64) :
    HaltsTo ⟨env, m, setAccept, .loop scanCond scanBody scanK⟩
      (.ret (.int ((i + 1 : Nat) : Int)) m) := by
  have henvb_i : (env.update "bad" (.int (2 : Int))) "i" = some (.int (i : Int)) := by
    simp [Env.update, hi]
  have he1 : evalExpr env m (litU64 2) = .ok (.int 2) := by
    simp [evalExpr, litU64]
  have he2 : evalExpr (env.update "bad" (.int (2 : Int))) m
      (addU64 iEx (litU64 1)) = .ok (.int ((i + 1 : Nat) : Int)) :=
    eval_add_u64 (env.update "bad" (.int (2 : Int))) m iEx (litU64 1) i 1
      (by omega) (by decide) hi64
      (evalExpr_var (env.update "bad" (.int (2 : Int))) m "i" .u64 (.int (i : Int)) henvb_i)
      (by simp [evalExpr, litU64])
  have hcond : evalCond ((env.update "bad" (.int (2 : Int))).update "i"
        (.int ((i + 1 : Nat) : Int))) m scanCond = .ok false := by
    have hc := eval_scan_cond ((env.update "bad" (.int (2 : Int))).update "i"
        (.int ((i + 1 : Nat) : Int))) m (i + 1) n 2
      (by omega) hn64 (by decide)
      (by simp [Env.update]) (by simp [Env.update, hn]) (by simp [Env.update])
    simpa using hc
  refine HaltsTo.step Step.seq ?_
  refine HaltsTo.step (Step.assignLocal (x := "bad") (v := .int 2) he1
    (Resume.seq (env.update "bad" (.int 2)) m
      (Stmt.assign (.local "i") (addU64 iEx (litU64 1)))
      (.loop scanCond scanBody scanK))) ?_
  refine HaltsTo.step (Step.assignLocal (x := "i") (v := .int ((i + 1 : Nat) : Int)) he2
    (Resume.loopFalse hcond (Resume.seq _ _ _ _))) ?_
  exact steps_final_accept _ _ _ (by simp [Env.update]) (by simp [Env.update])

/-- Entering `setBad` sets `bad = 1`, `i = 0`, exits the loop and returns `0`. -/
private theorem halts_setBad (env : Env) (m : Mem) (n : Nat)
    (hn : env "n" = some (.int (n : Int)))
    (hn64 : n < 2 ^ 64) :
    HaltsTo ⟨env, m, setBad, .loop scanCond scanBody scanK⟩ (.ret (.int 0) m) := by
  have he1 : evalExpr env m (litU64 1) = .ok (.int 1) := by
    simp [evalExpr, litU64]
  have he2 : evalExpr (env.update "bad" (.int (1 : Int))) m (litU64 0) =
      .ok (.int 0) := by
    simp [evalExpr, litU64]
  have hcond : evalCond (((env.update "bad" (.int (1 : Int))).update "i"
        (.int (0 : Int)))) m scanCond = .ok false := by
    have hc := eval_scan_cond (((env.update "bad" (.int (1 : Int))).update "i"
        (.int (0 : Int)))) m 0 n 1 (by decide) hn64 (by decide)
      (by simp [Env.update]) (by simp [Env.update, hn]) (by simp [Env.update])
    simpa using hc
  refine HaltsTo.step Step.seq ?_
  refine HaltsTo.step (Step.assignLocal (x := "bad") (v := .int 1) he1
    (Resume.seq (env.update "bad" (.int 1)) m
      (Stmt.assign (.local "i") (litU64 0)) (.loop scanCond scanBody scanK))) ?_
  refine HaltsTo.step (Step.assignLocal (x := "i") (v := .int 0) he2
    (Resume.loopFalse hcond (Resume.seq _ _ _ _))) ?_
  exact steps_final_refuse _ _ 1 (by decide) (by simp [Env.update]) (by decide)

/-- One advance of the loop counter that keeps the condition true reaches the
next body start. -/
private theorem steps_inc_left (env : Env) (m : Mem) (k i n bad : Nat)
    (hi : env "i" = some (.int (i : Int)))
    (hn : env "n" = some (.int (n : Int)))
    (hbad : env "bad" = some (.int (bad : Int)))
    (hi64 : i < 2 ^ 64) (hk64 : i + k < 2 ^ 64) (hn64 : n < 2 ^ 64)
    (hbad64 : bad < 2 ^ 64) (hbad0 : bad = 0) (hlt : i + k < n) :
    Steps ⟨env, m, incI k, .loop scanCond scanBody scanK⟩
      ⟨env.update "i" (.int ((i + k : Nat) : Int)), m, scanBody,
        .loop scanCond scanBody scanK⟩ := by
  have he : evalExpr env m (addU64 iEx (litU64 k)) = .ok (.int ((i + k : Nat) : Int)) :=
    eval_add_u64 env m iEx (litU64 k) i k hi64 (by omega) hk64
      (evalExpr_var env m "i" .u64 (.int (i : Int)) hi) (by simp [evalExpr, litU64])
  have hcond : evalCond (env.update "i" (.int ((i + k : Nat) : Int))) m scanCond =
      .ok true := by
    have hc := eval_scan_cond (env.update "i" (.int ((i + k : Nat) : Int))) m (i + k) n bad
      (by omega) hn64 hbad64
      (by simp [Env.update]) (by simp [Env.update, hn]) (by simp [Env.update, hbad])
    simpa [hbad0, hlt] using hc
  exact Steps.step (Step.assignLocal he (Resume.loopTrue hcond)) (Steps.refl _)

/-- An advance that reaches `n` exits the loop and refuses. -/
private theorem halts_inc_right (env : Env) (m : Mem) (k i n bad : Nat)
    (hi : env "i" = some (.int (i : Int)))
    (hn : env "n" = some (.int (n : Int)))
    (hbad : env "bad" = some (.int (bad : Int)))
    (hi64 : i < 2 ^ 64) (hk64 : i + k < 2 ^ 64) (hn64 : n < 2 ^ 64)
    (hbad64 : bad < 2 ^ 64) (hbad0 : bad = 0) (heq : i + k = n) :
    HaltsTo ⟨env, m, incI k, .loop scanCond scanBody scanK⟩ (.ret (.int 0) m) := by
  have he : evalExpr env m (addU64 iEx (litU64 k)) = .ok (.int ((i + k : Nat) : Int)) :=
    eval_add_u64 env m iEx (litU64 k) i k hi64 (by omega) hk64
      (evalExpr_var env m "i" .u64 (.int (i : Int)) hi) (by simp [evalExpr, litU64])
  have hcond : evalCond (env.update "i" (.int ((i + k : Nat) : Int))) m scanCond =
      .ok false := by
    have hc := eval_scan_cond (env.update "i" (.int ((i + k : Nat) : Int))) m (i + k) n bad
      (by omega) hn64 hbad64
      (by simp [Env.update]) (by simp [Env.update, hn]) (by simp [Env.update, hbad])
    have h1 : decide (i + k < n) = false := by simp [heq]
    have h2 : decide (bad = 0) = true := by simp [hbad0]
    simpa [h1, h2] using hc
  have hbadE : (env.update "i" (.int ((i + k : Nat) : Int))) "bad" = some (.int 0) := by
    simp [Env.update, hbad, hbad0]
  refine HaltsTo.step (Step.assignLocal he
    (Resume.loopFalse hcond (Resume.seq _ _ _ _))) ?_
  exact steps_final_refuse _ _ 0 (by decide) hbadE (by decide)


/-- `exprIsSimpleEscape` evaluates to the pure single-character-escape test. -/
private theorem eval_exprIsSimpleEscape (env : Env) (m : Mem) (e : Expr) (c : UInt8)
    (he : evalExpr env m e = .ok (.int (c.toNat : Int))) :
    evalCond env m (exprIsSimpleEscape e) = .ok (isSimpleEscape c) := by
  have h22 := eval_eq_u8 env m e c 0x22 he
  have h5C := eval_eq_u8 env m e c 0x5C he
  have h2F := eval_eq_u8 env m e c 0x2F he
  have h62 := eval_eq_u8 env m e c 0x62 he
  have h66 := eval_eq_u8 env m e c 0x66 he
  have h6E := eval_eq_u8 env m e c 0x6E he
  have h72 := eval_eq_u8 env m e c 0x72 he
  have h74 := eval_eq_u8 env m e c 0x74 he
  have h72_ := eval_or env m (exprEqU8 e 0x72) (exprEqU8 e 0x74)
    (decide (c.toNat = 0x72)) (decide (c.toNat = 0x74)) h72 h74
  have h6E_ := eval_or env m (exprEqU8 e 0x6E)
    (exprOr (exprEqU8 e 0x72) (exprEqU8 e 0x74))
    (decide (c.toNat = 0x6E)) (decide (c.toNat = 0x72) || decide (c.toNat = 0x74))
    h6E h72_
  have h66_ := eval_or env m (exprEqU8 e 0x66)
    (exprOr (exprEqU8 e 0x6E)
      (exprOr (exprEqU8 e 0x72) (exprEqU8 e 0x74)))
    (decide (c.toNat = 0x66))
    (decide (c.toNat = 0x6E) || (decide (c.toNat = 0x72) || decide (c.toNat = 0x74)))
    h66 h6E_
  have h62_ := eval_or env m (exprEqU8 e 0x62)
    (exprOr (exprEqU8 e 0x66)
      (exprOr (exprEqU8 e 0x6E)
        (exprOr (exprEqU8 e 0x72) (exprEqU8 e 0x74))))
    (decide (c.toNat = 0x62))
    (decide (c.toNat = 0x66) || (decide (c.toNat = 0x6E) ||
      (decide (c.toNat = 0x72) || decide (c.toNat = 0x74))))
    h62 h66_
  have h2F_ := eval_or env m (exprEqU8 e 0x2F)
    (exprOr (exprEqU8 e 0x62)
      (exprOr (exprEqU8 e 0x66)
        (exprOr (exprEqU8 e 0x6E)
          (exprOr (exprEqU8 e 0x72) (exprEqU8 e 0x74)))))
    (decide (c.toNat = 0x2F))
    (decide (c.toNat = 0x62) || (decide (c.toNat = 0x66) ||
      (decide (c.toNat = 0x6E) || (decide (c.toNat = 0x72) || decide (c.toNat = 0x74)))))
    h2F h62_
  have h5C_ := eval_or env m (exprEqU8 e 0x5C)
    (exprOr (exprEqU8 e 0x2F)
      (exprOr (exprEqU8 e 0x62)
        (exprOr (exprEqU8 e 0x66)
          (exprOr (exprEqU8 e 0x6E)
            (exprOr (exprEqU8 e 0x72) (exprEqU8 e 0x74))))))
    (decide (c.toNat = 0x5C))
    (decide (c.toNat = 0x2F) || (decide (c.toNat = 0x62) ||
      (decide (c.toNat = 0x66) || (decide (c.toNat = 0x6E) ||
        (decide (c.toNat = 0x72) || decide (c.toNat = 0x74))))))
    h5C h2F_
  have h22_ := eval_or env m (exprEqU8 e 0x22)
    (exprOr (exprEqU8 e 0x5C)
      (exprOr (exprEqU8 e 0x2F)
        (exprOr (exprEqU8 e 0x62)
          (exprOr (exprEqU8 e 0x66)
            (exprOr (exprEqU8 e 0x6E)
              (exprOr (exprEqU8 e 0x72) (exprEqU8 e 0x74)))))))
    (decide (c.toNat = 0x22))
    (decide (c.toNat = 0x5C) || (decide (c.toNat = 0x2F) ||
      (decide (c.toNat = 0x62) || (decide (c.toNat = 0x66) ||
        (decide (c.toNat = 0x6E) || (decide (c.toNat = 0x72) || decide (c.toNat = 0x74)))))))
    h22 h5C_
  simpa [exprIsSimpleEscape, isSimpleEscape, Bool.or_assoc] using h22_

/-- `exprIsHex` evaluates to the pure hexadecimal-digit test. -/
private theorem eval_exprIsHex (env : Env) (m : Mem) (e : Expr) (c : UInt8)
    (hty : e.ty = .u8)
    (he : evalExpr env m e = .ok (.int (c.toNat : Int))) :
    evalCond env m (exprIsHex e) = .ok (isHexDigit c) := by
  have h30 := eval_le_u8_const env m e c 0x30 (by decide) he
  have h39 := eval_le_u8 env m e c 0x39 (by decide) hty he
  have h41 := eval_le_u8_const env m e c 0x41 (by decide) he
  have h46 := eval_le_u8 env m e c 0x46 (by decide) hty he
  have h61 := eval_le_u8_const env m e c 0x61 (by decide) he
  have h66 := eval_le_u8 env m e c 0x66 (by decide) hty he
  have hX := eval_and env m (exprLeU8Const 0x30 e) (exprLeU8 e 0x39)
    (decide (0x30 ≤ c.toNat)) (decide (c.toNat ≤ 0x39)) h30 h39
  have hY := eval_and env m (exprLeU8Const 0x41 e) (exprLeU8 e 0x46)
    (decide (0x41 ≤ c.toNat)) (decide (c.toNat ≤ 0x46)) h41 h46
  have hZ := eval_and env m (exprLeU8Const 0x61 e) (exprLeU8 e 0x66)
    (decide (0x61 ≤ c.toNat)) (decide (c.toNat ≤ 0x66)) h61 h66
  have hYZ := eval_or env m (exprAnd (exprLeU8Const 0x41 e) (exprLeU8 e 0x46))
    (exprAnd (exprLeU8Const 0x61 e) (exprLeU8 e 0x66))
    (decide (0x41 ≤ c.toNat) && decide (c.toNat ≤ 0x46))
    (decide (0x61 ≤ c.toNat) && decide (c.toNat ≤ 0x66)) hY hZ
  have hX_ := eval_or env m (exprAnd (exprLeU8Const 0x30 e) (exprLeU8 e 0x39))
    (exprOr (exprAnd (exprLeU8Const 0x41 e) (exprLeU8 e 0x46))
      (exprAnd (exprLeU8Const 0x61 e) (exprLeU8 e 0x66)))
    (decide (0x30 ≤ c.toNat) && decide (c.toNat ≤ 0x39))
    ((decide (0x41 ≤ c.toNat) && decide (c.toNat ≤ 0x46)) ||
      (decide (0x61 ≤ c.toNat) && decide (c.toNat ≤ 0x66))) hX hYZ
  simpa [exprIsHex, isHexDigit, Bool.or_assoc, Bool.and_assoc] using hX_

/-- `exprIsCont` evaluates to the pure continuation-byte test. -/
private theorem eval_exprIsCont (env : Env) (m : Mem) (e : Expr) (c : UInt8)
    (hty : e.ty = .u8)
    (he : evalExpr env m e = .ok (.int (c.toNat : Int))) :
    evalCond env m (exprIsCont e) = .ok (isCont c) := by
  have h80 := eval_le_u8_const env m e c 0x80 (by decide) he
  have hBF := eval_le_u8 env m e c 0xBF (by decide) hty he
  have h := eval_and env m (exprLeU8Const 0x80 e) (exprLeU8 e 0xBF)
    (decide (0x80 ≤ c.toNat)) (decide (c.toNat ≤ 0xBF)) h80 hBF
  simpa [exprIsCont, isCont, Bool.and_assoc] using h

/-- `exprSecond3Ok` evaluates to the pure three-byte second-byte restriction. -/
private theorem eval_exprSecond3Ok (env : Env) (m : Mem) (a b : Expr) (ca cb : UInt8)
    (htyb : b.ty = .u8)
    (ha : evalExpr env m a = .ok (.int (ca.toNat : Int)))
    (hb : evalExpr env m b = .ok (.int (cb.toNat : Int))) :
    evalCond env m (exprSecond3Ok a b) = .ok (second3Ok ca cb) := by
  have hE0 := eval_ne_u8 env m a ca 0xE0 ha
  have hA0 := eval_le_u8_const env m b cb 0xA0 (by decide) hb
  have hED := eval_ne_u8 env m a ca 0xED ha
  have h9F := eval_le_u8 env m b cb 0x9F (by decide) htyb hb
  have hL := eval_or env m (exprNeU8 a 0xE0) (exprLeU8Const 0xA0 b)
    (decide (ca.toNat ≠ 0xE0)) (decide (0xA0 ≤ cb.toNat)) hE0 hA0
  have hR := eval_or env m (exprNeU8 a 0xED) (exprLeU8 b 0x9F)
    (decide (ca.toNat ≠ 0xED)) (decide (cb.toNat ≤ 0x9F)) hED h9F
  have h := eval_and env m (exprOr (exprNeU8 a 0xE0) (exprLeU8Const 0xA0 b))
    (exprOr (exprNeU8 a 0xED) (exprLeU8 b 0x9F))
    (decide (ca.toNat ≠ 0xE0) || decide (0xA0 ≤ cb.toNat))
    (decide (ca.toNat ≠ 0xED) || decide (cb.toNat ≤ 0x9F)) hL hR
  simpa [exprSecond3Ok, second3Ok, Bool.or_assoc, Bool.and_assoc] using h

/-- `exprSecond4Ok` evaluates to the pure four-byte second-byte restriction. -/
private theorem eval_exprSecond4Ok (env : Env) (m : Mem) (a b : Expr) (ca cb : UInt8)
    (htyb : b.ty = .u8)
    (ha : evalExpr env m a = .ok (.int (ca.toNat : Int)))
    (hb : evalExpr env m b = .ok (.int (cb.toNat : Int))) :
    evalCond env m (exprSecond4Ok a b) = .ok (second4Ok ca cb) := by
  have hF0 := eval_ne_u8 env m a ca 0xF0 ha
  have h90 := eval_le_u8_const env m b cb 0x90 (by decide) hb
  have hF4 := eval_ne_u8 env m a ca 0xF4 ha
  have h8F := eval_le_u8 env m b cb 0x8F (by decide) htyb hb
  have hL := eval_or env m (exprNeU8 a 0xF0) (exprLeU8Const 0x90 b)
    (decide (ca.toNat ≠ 0xF0)) (decide (0x90 ≤ cb.toNat)) hF0 h90
  have hR := eval_or env m (exprNeU8 a 0xF4) (exprLeU8 b 0x8F)
    (decide (ca.toNat ≠ 0xF4)) (decide (cb.toNat ≤ 0x8F)) hF4 h8F
  have h := eval_and env m (exprOr (exprNeU8 a 0xF0) (exprLeU8Const 0x90 b))
    (exprOr (exprNeU8 a 0xF4) (exprLeU8 b 0x8F))
    (decide (ca.toNat ≠ 0xF0) || decide (0x90 ≤ cb.toNat))
    (decide (ca.toNat ≠ 0xF4) || decide (cb.toNat ≤ 0x8F)) hL hR
  simpa [exprSecond4Ok, second4Ok, Bool.or_assoc, Bool.and_assoc] using h

/-! ## One pass of the loop body -/

/-- The list-empty equation of `scanAhead`, for reducing a completed tail. -/
private theorem scanAhead_nil : scanAhead [] = none := rfl

/-- The byte assertion exposes the current head byte. -/
private theorem eval_read_head (env : Env) (m : Mem) (bs : List UInt8) (b o n i : Nat)
    (blk : Alloc) (c : UInt8)
    (hp : env "p" = some (.ptr b o))
    (hie : env "i" = some (.int (i : Int)))
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hblk : m.blocks b = some blk)
    (hsized : o + n ≤ blk.size)
    (hlen : bs.length = n)
    (hi64 : i < 2 ^ 64) (hin : i < n)
    (hb : bs[i]? = some c) :
    evalExpr env m (stringByteAt iEx) = .ok (.int (c.toNat : Int)) := by
  have hlt : i < bs.length := by omega
  have hcell : m.cell? b (o + i) = some (.byte c) := by
    have h0 := hbytes i hlt
    have h1 : bs.get ⟨i, hlt⟩ = c := by
      have h2 := List.getElem?_eq_getElem (l := bs) (i := i) hlt
      rw [hb] at h2
      exact (Option.some.inj h2).symm
    rw [h1] at h0
    exact h0
  exact eval_byte_at env m b blk o iEx i c hp
    (evalExpr_var env m "i" .u64 (.int (i : Int)) hie) hi64 rfl hblk (by omega) hcell

/-- The byte assertion exposes the byte at a fixed offset from the head. -/
private theorem eval_read_off (env : Env) (m : Mem) (bs : List UInt8) (b o n i : Nat)
    (blk : Alloc) (k : Nat) (c : UInt8)
    (hp : env "p" = some (.ptr b o))
    (hie : env "i" = some (.int (i : Int)))
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hblk : m.blocks b = some blk)
    (hsized : o + n ≤ blk.size)
    (hlen : bs.length = n)
    (hi64 : i < 2 ^ 64) (hn64 : n < 2 ^ 64) (hin : i + k < n)
    (hb : bs[i + k]? = some c) :
    evalExpr env m (stringByteAt (addU64 iEx (litU64 k))) = .ok (.int (c.toNat : Int)) := by
  have hk64 : i + k < 2 ^ 64 := by omega
  have hk64' : k < 2 ^ 64 := by omega
  have hlt : i + k < bs.length := by omega
  have hcell : m.cell? b (o + (i + k)) = some (.byte c) := by
    have h0 := hbytes (i + k) hlt
    have h1 : bs.get ⟨i + k, hlt⟩ = c := by
      have h2 := List.getElem?_eq_getElem (l := bs) (i := i + k) hlt
      rw [hb] at h2
      exact (Option.some.inj h2).symm
    rw [h1] at h0
    exact h0
  have he : evalExpr env m (addU64 iEx (litU64 k)) = .ok (.int ((i + k : Nat) : Int)) :=
    eval_add_u64 env m iEx (litU64 k) i k hi64 hk64' hk64
      (evalExpr_var env m "i" .u64 (.int (i : Int)) hie) (by simp [evalExpr, litU64])
  exact eval_byte_at env m b blk o (addU64 iEx (litU64 k)) (i + k) c hp he hk64 rfl hblk
    (by omega) hcell

/-- The bytes of the dropped tail, read at an offset from the head. -/
private theorem bs_read (bs : List UInt8) (start i j k : Nat)
    (hieq : i = start + 1 + j) (h : j + k < (bs.drop (start + 1)).length) :
    bs[i + k]? = some ((bs.drop (start + 1)).get ⟨j + k, h⟩) := by
  have hgd : (bs.drop (start + 1))[j + k]? = bs[(start + 1) + (j + k)]? := List.getElem?_drop
  have hik : i + k = (start + 1) + (j + k) := by omega
  rw [hik, ← hgd]
  exact List.getElem?_eq_getElem h

/-- The head byte, read through the dropped tail. -/
private theorem bs_read_head (bs : List UInt8) (start i j : Nat)
    (hieq : i = start + 1 + j) (h : j < (bs.drop (start + 1)).length) :
    bs[i]? = some ((bs.drop (start + 1)).get ⟨j, h⟩) := by
  have hgd : (bs.drop (start + 1))[j]? = bs[(start + 1) + j]? := List.getElem?_drop
  have hi : i = (start + 1) + j := by omega
  rw [hi, ← hgd]
  exact List.getElem?_eq_getElem h

/-- The body's bound tests evaluate to the natural-number comparison. -/
private theorem eval_bound_at (env : Env) (m : Mem) (i n k : Nat)
    (hie : env "i" = some (.int (i : Int)))
    (hne : env "n" = some (.int (n : Int)))
    (hik64 : i + k < 2 ^ 64) (hn64 : n < 2 ^ 64) :
    evalCond env m (exprLtU64 (addU64 iEx (litU64 k)) nEx) = .ok (decide (i + k < n)) := by
  have hi64 : i < 2 ^ 64 := by omega
  have he : evalExpr env m (addU64 iEx (litU64 k)) = .ok (.int ((i + k : Nat) : Int)) :=
    eval_add_u64 env m iEx (litU64 k) i k hi64 (by omega) hik64
      (evalExpr_var env m "i" .u64 (.int (i : Int)) hie) (by simp [evalExpr, litU64])
  exact eval_lt_u64 env m (addU64 iEx (litU64 k)) nEx (i + k) n hik64 hn64 rfl he
    (evalExpr_var env m "n" .u64 (.int (n : Int)) hne)

/-- The loop condition holds after advancing the head by a positive count. -/
private theorem cond_inc (env : Env) (m : Mem) (i n bad k : Nat)
    (hne : env "n" = some (.int (n : Int)))
    (hbade : env "bad" = some (.int (bad : Int)))
    (hb0 : bad = 0) (hik : i + k < n) (hn64 : n < 2 ^ 64) :
    evalCond (env.update "i" (.int ((i + k : Nat) : Int))) m scanCond = .ok true := by
  have hc := eval_scan_cond (env.update "i" (.int ((i + k : Nat) : Int))) m (i + k) n bad
    (by omega) hn64 (by omega)
    (by simp [Env.update]) (by simp [Env.update, hne]) (by simp [Env.update, hbade])
  simpa [hb0, hik] using hc

/-- The loop variant strictly decreases on an advance. -/
private theorem variant_inc (env : Env) (m : Mem) (i n k : Nat)
    (hie : env "i" = some (.int (i : Int)))
    (hne : env "n" = some (.int (n : Int)))
    (hik : i + k < n) (hk0 : 0 < k) :
    scanVar (env.update "i" (.int ((i + k : Nat) : Int))) m < scanVar env m := by
  simp [scanVar, Env.update, hie, hne]
  omega

/-- Re-establishing the invariant after an advance. -/
private theorem scanInv_inc (bs : List UInt8) (b o start n : Nat) (m : Mem) (env : Env)
    (i bad j k : Nat)
    (hlen : bs.length = n) (hstart : start < n) (hn64 : n < 2 ^ 64) (hn66 : n + 6 < 2 ^ 64)
    (hblk : ∃ blk, m.blocks b = some blk ∧ o + n ≤ blk.size)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hp : env "p" = some (.ptr b o))
    (hstarte : env "start" = some (.int (start : Int)))
    (hne : env "n" = some (.int (n : Int)))
    (hie : env "i" = some (.int (i : Int)))
    (hbade : env "bad" = some (.int (bad : Int)))
    (hb0 : bad = 0) (hieq : i = start + 1 + j) (hik : i + k < n)
    (hmap : scanAhead (bs.drop (start + 1)) =
      (scanAhead ((bs.drop (start + 1)).drop (j + k))).map (fun k' => (j + k) + k')) :
    scanInv bs b o start n m (env.update "i" (.int ((i + k : Nat) : Int))) m := by
  have htlen : (bs.drop (start + 1)).length = n - (start + 1) := by
    rw [List.length_drop, hlen]
  refine ⟨rfl, hlen, hstart, hn64, hn66, hblk, hbytes, i + k, bad, j + k, ?_, ?_, ?_, ?_, ?_,
    hb0, ?_, ?_, ?_, hmap⟩
  · simp [Env.update, hp]
  · simp [Env.update, hstarte]
  · simp [Env.update, hne]
  · simp [Env.update]
  · simp [Env.update, hbade]
  · omega
  · omega
  · rw [htlen]; omega

/-- The left disjunct of the loop-pass rule for an advance. -/
private theorem scan_left (bs : List UInt8) (b o start n : Nat) (m : Mem) (env : Env)
    (i bad j k : Nat) (hk0 : 0 < k)
    (hlen : bs.length = n) (hstart : start < n) (hn64 : n < 2 ^ 64) (hn66 : n + 6 < 2 ^ 64)
    (hblk : ∃ blk, m.blocks b = some blk ∧ o + n ≤ blk.size)
    (hbytes : (Assertion.bytes b o bs).holds m)
    (hp : env "p" = some (.ptr b o))
    (hstarte : env "start" = some (.int (start : Int)))
    (hne : env "n" = some (.int (n : Int)))
    (hie : env "i" = some (.int (i : Int)))
    (hbade : env "bad" = some (.int (bad : Int)))
    (hb0 : bad = 0) (hieq : i = start + 1 + j) (hik : i + k < n)
    (hmap : scanAhead (bs.drop (start + 1)) =
      (scanAhead ((bs.drop (start + 1)).drop (j + k))).map (fun k' => (j + k) + k'))
    (hsteps : Steps (scanBodyStart env m)
      ⟨env.update "i" (.int ((i + k : Nat) : Int)), m, scanBody,
        .loop scanCond scanBody scanK⟩) :
    ∃ env' m', scanInv bs b o start n m env' m' ∧
      evalCond env' m' scanCond = .ok true ∧
      scanVar env' m' < scanVar env m ∧
      Steps (scanBodyStart env m) (scanBodyStart env' m') :=
  ⟨env.update "i" (.int ((i + k : Nat) : Int)), m,
    scanInv_inc bs b o start n m env i bad j k hlen hstart hn64 hn66 hblk hbytes hp hstarte hne
      hie hbade hb0 hieq hik hmap,
    cond_inc env m i n bad k hne hbade hb0 hik hn64,
    variant_inc env m i n k hie hne hik hk0,
    hsteps⟩

/-- The right disjunct: a refusal after `setBad`. -/
private theorem scan_halts_badset (bs : List UInt8) (start n : Nat) (m : Mem) (env : Env)
    (hn : env "n" = some (.int (n : Int))) (hn64 : n < 2 ^ 64)
    (hsteps : Steps (scanBodyStart env m) ⟨env, m, setBad, .loop scanCond scanBody scanK⟩)
    (hnone : scanAhead (bs.drop (start + 1)) = none) :
    ∃ out, scanHaltsPost bs start m out ∧ HaltsTo (scanBodyStart env m) out :=
  ⟨.ret (.int 0) m, Or.inr ⟨hnone, rfl⟩,
    Steps.sound hsteps (halts_setBad env m n hn hn64)⟩

/-- The right disjunct: an accepted string. -/
private theorem scan_halts_accept (bs : List UInt8) (start i n j bad : Nat) (m : Mem) (env : Env)
    (hie : env "i" = some (.int (i : Int)))
    (hne : env "n" = some (.int (n : Int)))
    (hbade : env "bad" = some (.int (bad : Int))) (hb0 : bad = 0)
    (hin : i < n) (hn64 : n < 2 ^ 64)
    (hsteps : Steps (scanBodyStart env m) ⟨env, m, setAccept, .loop scanCond scanBody scanK⟩)
    (hsome : scanAhead (bs.drop (start + 1)) = some (j + 1))
    (hieq : i = start + 1 + j) :
    ∃ out, scanHaltsPost bs start m out ∧ HaltsTo (scanBodyStart env m) out := by
  refine ⟨.ret (.int ((i + 1 : Nat) : Int)) m, Or.inl ⟨j + 1, hsome, ?_⟩, ?_⟩
  · have harith : i + 1 = start + 1 + (j + 1) := by omega
    rw [harith]
  · exact Steps.sound hsteps
      (halts_setAccept env m i n hie hne (by simpa [hb0] using hbade) (by omega) hn64)

/-- The right disjunct: an advance that reaches `n` and refuses. -/
private theorem scan_halts_refuse (bs : List UInt8) (start k : Nat) (m : Mem) (env : Env)
    (hsteps : Steps (scanBodyStart env m) ⟨env, m, incI k, .loop scanCond scanBody scanK⟩)
    (hterm : HaltsTo ⟨env, m, incI k, .loop scanCond scanBody scanK⟩ (.ret (.int 0) m))
    (hnone : scanAhead (bs.drop (start + 1)) = none) :
    ∃ out, scanHaltsPost bs start m out ∧ HaltsTo (scanBodyStart env m) out :=
  ⟨.ret (.int 0) m, Or.inr ⟨hnone, rfl⟩, Steps.sound hsteps hterm⟩

theorem scan_step (bs : List UInt8) (b o start n : Nat) (m₀ : Mem) :
    ∀ (env : Env) (m : Mem), scanInv bs b o start n m₀ env m →
      evalCond env m scanCond = .ok true →
      (∃ env' m', scanInv bs b o start n m₀ env' m' ∧
        evalCond env' m' scanCond = .ok true ∧
        scanVar env' m' < scanVar env m ∧
        Steps (scanBodyStart env m) (scanBodyStart env' m')) ∨
      (∃ out, scanHaltsPost bs start m₀ out ∧
        HaltsTo (scanBodyStart env m) out) := by
  intro env m hI hcond
  rcases hI with ⟨hm, hlen, hstart, hn64, hn66, hblk, hbytes, i, bad, j, hp, hstarte, hne,
    hie, hbade, hb0, hile, hieq, hjle, hmap⟩
  obtain ⟨blk, hblk, hsized⟩ := hblk
  subst hm
  have htlen : (bs.drop (start + 1)).length = n - (start + 1) := by
    rw [List.length_drop, hlen]
  have hi64 : i < 2 ^ 64 := by omega
  have hi6 : i + 6 < 2 ^ 64 := by omega
  have hcondv := eval_scan_cond env m i n bad (by omega) hn64 (by omega) hie hne hbade
  rw [hcondv] at hcond
  have hctrue : (decide (i < n) && decide (bad = 0)) = true := Except.ok.inj hcond
  have hin : i < n := by
    have h1 : decide (i < n) = true := (Bool.and_eq_true_iff.mp hctrue).1
    simpa using h1
  have hj_lt : j < (bs.drop (start + 1)).length := by
    rw [htlen]; omega
  let c := (bs.drop (start + 1)).get ⟨j, hj_lt⟩
  have hcons : (bs.drop (start + 1)).drop j =
      c :: (bs.drop (start + 1)).drop (j + 1) :=
    drop_eq_cons_drop (bs.drop (start + 1)) j hj_lt
  have hmap₀ : scanAhead (bs.drop (start + 1)) =
      (scanAhead (c :: (bs.drop (start + 1)).drop (j + 1))).map (fun k => j + k) := by
    have h := hmap
    rw [hcons] at h
    exact h
  have hbs_c : bs[i]? = some c := bs_read_head bs start i j hieq hj_lt
  have hr_head : evalExpr env m (stringByteAt iEx) = .ok (.int (c.toNat : Int)) :=
    eval_read_head env m bs b o n i blk c hp hie hbytes hblk hsized hlen hi64 hin hbs_c
  have hqev : evalCond env m (exprEqU8 (stringByteAt iEx) 0x22) = .ok (decide (c.toNat = 0x22)) :=
    eval_eq_u8 env m (stringByteAt iEx) c 0x22 hr_head
  cases hq : decide (c.toNat = 0x22) with
  | true =>
      have hqT : evalCond env m (exprEqU8 (stringByteAt iEx) 0x22) = .ok true := by
        simpa [hq] using hqev
      have hsteps : Steps (scanBodyStart env m)
          ⟨env, m, setAccept, .loop scanCond scanBody scanK⟩ :=
        Steps.step (Step.iteTrue hqT) (Steps.refl _)
      have hsome : scanAhead (bs.drop (start + 1)) = some (j + 1) := by
        have h := hmap₀
        rw [scanAhead_quote c ((bs.drop (start + 1)).drop (j + 1)) hq] at h
        simpa using h
      exact Or.inr (scan_halts_accept bs start i n j bad m env hie hne hbade hb0 hin hn64
        hsteps hsome hieq)
  | false =>
      have hqF : evalCond env m (exprEqU8 (stringByteAt iEx) 0x22) = .ok false := by
        simpa [hq] using hqev
      have hbev : evalCond env m (exprEqU8 (stringByteAt iEx) 0x5C) = .ok (decide (c.toNat = 0x5C)) :=
        eval_eq_u8 env m (stringByteAt iEx) c 0x5C hr_head
      cases hb : decide (c.toNat = 0x5C) with
      | true =>
          have hbT : evalCond env m (exprEqU8 (stringByteAt iEx) 0x5C) = .ok true := by
            simpa [hb] using hbev
          have hent1 : Steps (scanBodyStart env m)
              ⟨env, m, scanEscape, .loop scanCond scanBody scanK⟩ :=
            Steps.step (Step.iteFalse hqF) (Steps.step (Step.iteTrue hbT) (Steps.refl _))
          have hbnd1 : evalCond env m (exprLtU64 (addU64 iEx (litU64 1)) nEx) =
              .ok (decide (i + 1 < n)) :=
            eval_bound_at env m i n 1 hie hne (by omega) hn64
          cases hb1 : decide (i + 1 < n) with
          | true =>
              have hb1T : evalCond env m (exprLtU64 (addU64 iEx (litU64 1)) nEx) = .ok true := by
                simpa [hb1] using hbnd1
              have hlt1 : i + 1 < n := of_decide_eq_true hb1
              have hj1 : j + 1 < (bs.drop (start + 1)).length := by rw [htlen]; omega
              let e := (bs.drop (start + 1)).get ⟨j + 1, hj1⟩
              have hcons1 : (bs.drop (start + 1)).drop (j + 1) =
                  e :: (bs.drop (start + 1)).drop (j + 2) :=
                drop_eq_cons_drop (bs.drop (start + 1)) (j + 1) hj1
              have hbs_e : bs[i + 1]? = some e := bs_read bs start i j 1 hieq hj1
              have hreade : evalExpr env m (stringByteAt (addU64 iEx (litU64 1))) =
                  .ok (.int (e.toNat : Int)) :=
                eval_read_off env m bs b o n i blk 1 e hp hie hbytes hblk hsized hlen hi64
                  hn64 (by omega) hbs_e
              have hse : evalCond env m
                    (exprIsSimpleEscape (stringByteAt (addU64 iEx (litU64 1)))) =
                  .ok (isSimpleEscape e) :=
                eval_exprIsSimpleEscape env m (stringByteAt (addU64 iEx (litU64 1))) e hreade
              cases hs : isSimpleEscape e with
              | true =>
                  have hsT : evalCond env m
                        (exprIsSimpleEscape (stringByteAt (addU64 iEx (litU64 1)))) = .ok true := by
                    simpa [hs] using hse
                  have hsub : Steps ⟨env, m, scanEscape, .loop scanCond scanBody scanK⟩
                      ⟨env, m, incI 2, .loop scanCond scanBody scanK⟩ :=
                    Steps_trans (steps_ite_true hb1T)
                      (Steps.step (Step.iteTrue hsT) (Steps.refl _))
                  by_cases hik2 : i + 2 < n
                  · have hmapnew : scanAhead (bs.drop (start + 1)) =
                        (scanAhead ((bs.drop (start + 1)).drop (j + 2))).map
                          (fun k => (j + 2) + k) := by
                      have h := hmap₀
                      rw [hcons1, scanAhead_escape_simple c e
                        ((bs.drop (start + 1)).drop (j + 2)) hq hb hs,
                        Option.map_add_comp] at h
                      simpa using h
                    have hinc : Steps ⟨env, m, incI 2, .loop scanCond scanBody scanK⟩
                        ⟨env.update "i" (.int ((i + 2 : Nat) : Int)), m, scanBody,
                          .loop scanCond scanBody scanK⟩ :=
                      steps_inc_left env m 2 i n bad hie hne hbade (by omega) (by omega) hn64
                        (by omega) hb0 hik2
                    exact Or.inl (scan_left bs b o start n m env i bad j 2 (by decide) hlen
                      hstart hn64 hn66 ⟨blk, hblk, hsized⟩ hbytes hp hstarte hne hie hbade hb0
                      hieq hik2 hmapnew (Steps_trans hent1 (Steps_trans hsub hinc)))
                  · have hikn : i + 2 = n := by omega
                    have hdrop : (bs.drop (start + 1)).drop (j + 2) = [] := by
                      apply List.drop_eq_nil_of_le
                      rw [htlen]; omega
                    have hnone : scanAhead (bs.drop (start + 1)) = none := by
                      have h := hmap₀
                      rw [hcons1, scanAhead_escape_simple c e
                        ((bs.drop (start + 1)).drop (j + 2)) hq hb hs, hdrop] at h
                      simpa [scanAhead_nil] using h
                    exact Or.inr (scan_halts_refuse bs start 2 m env
                      (Steps_trans hent1 hsub)
                      (halts_inc_right env m 2 i n bad hie hne hbade (by omega) (by omega) hn64
                        (by omega) hb0 hikn) hnone)
              | false =>
                  have hsF : evalCond env m
                        (exprIsSimpleEscape (stringByteAt (addU64 iEx (litU64 1)))) = .ok false := by
                    simpa [hs] using hse
                  have huev : evalCond env m
                        (exprEqU8 (stringByteAt (addU64 iEx (litU64 1))) 0x75) =
                      .ok (decide (e.toNat = 0x75)) :=
                    eval_eq_u8 env m (stringByteAt (addU64 iEx (litU64 1))) e 0x75 hreade
                  have hsub1 : Steps ⟨env, m, scanEscape, .loop scanCond scanBody scanK⟩
                      ⟨env, m, .ite (exprEqU8 (stringByteAt (addU64 iEx (litU64 1))) 0x75)
                        scanUnicode setBad, .loop scanCond scanBody scanK⟩ :=
                    Steps_trans (steps_ite_true hb1T) (steps_ite_false hsF)
                  cases hu : decide (e.toNat = 0x75) with
                  | true =>
                      have huT : evalCond env m
                            (exprEqU8 (stringByteAt (addU64 iEx (litU64 1))) 0x75) = .ok true := by
                        simpa [hu] using huev
                      have hsub2 : Steps ⟨env, m, .ite
                            (exprEqU8 (stringByteAt (addU64 iEx (litU64 1))) 0x75) scanUnicode setBad,
                            .loop scanCond scanBody scanK⟩
                          ⟨env, m, scanUnicode, .loop scanCond scanBody scanK⟩ :=
                        Steps.step (Step.iteTrue huT) (Steps.refl _)
                      have hbnd5 : evalCond env m (exprLtU64 (addU64 iEx (litU64 5)) nEx) =
                          .ok (decide (i + 5 < n)) :=
                        eval_bound_at env m i n 5 hie hne (by omega) hn64
                      cases hb5 : decide (i + 5 < n) with
                      | true =>
                          have hb5T : evalCond env m
                                (exprLtU64 (addU64 iEx (litU64 5)) nEx) = .ok true := by
                            simpa [hb5] using hbnd5
                          have hlt5 : i + 5 < n := of_decide_eq_true hb5
                          have hj2 : j + 2 < (bs.drop (start + 1)).length := by rw [htlen]; omega
                          have hj3 : j + 3 < (bs.drop (start + 1)).length := by rw [htlen]; omega
                          have hj4 : j + 4 < (bs.drop (start + 1)).length := by rw [htlen]; omega
                          have hj5 : j + 5 < (bs.drop (start + 1)).length := by rw [htlen]; omega
                          let d1 := (bs.drop (start + 1)).get ⟨j + 2, hj2⟩
                          let d2 := (bs.drop (start + 1)).get ⟨j + 3, hj3⟩
                          let d3 := (bs.drop (start + 1)).get ⟨j + 4, hj4⟩
                          let d4 := (bs.drop (start + 1)).get ⟨j + 5, hj5⟩
                          have hdrop4 : (bs.drop (start + 1)).drop (j + 2) =
                              ((bs.drop (start + 1)).get ⟨j + 2, hj2⟩) ::
                              ((bs.drop (start + 1)).get ⟨j + 3, hj3⟩) ::
                              ((bs.drop (start + 1)).get ⟨j + 4, hj4⟩) ::
                              ((bs.drop (start + 1)).get ⟨j + 5, hj5⟩) ::
                              (bs.drop (start + 1)).drop (j + 6) := by
                            rw [show (bs.drop (start + 1)).drop (j + 2) =
                                ((bs.drop (start + 1)).get ⟨j + 2, hj2⟩) ::
                                  (bs.drop (start + 1)).drop (j + 3) from
                              drop_eq_cons_drop _ _ hj2]
                            rw [show (bs.drop (start + 1)).drop (j + 3) =
                                ((bs.drop (start + 1)).get ⟨j + 3, hj3⟩) ::
                                  (bs.drop (start + 1)).drop (j + 4) from
                              drop_eq_cons_drop _ _ hj3]
                            rw [show (bs.drop (start + 1)).drop (j + 4) =
                                ((bs.drop (start + 1)).get ⟨j + 4, hj4⟩) ::
                                  (bs.drop (start + 1)).drop (j + 5) from
                              drop_eq_cons_drop _ _ hj4]
                            rw [show (bs.drop (start + 1)).drop (j + 5) =
                                ((bs.drop (start + 1)).get ⟨j + 5, hj5⟩) ::
                                  (bs.drop (start + 1)).drop (j + 6) from
                              drop_eq_cons_drop _ _ hj5]
                          have hrd1 : evalExpr env m (stringByteAt (addU64 iEx (litU64 2))) =
                              .ok (.int (d1.toNat : Int)) :=
                            eval_read_off env m bs b o n i blk 2 d1 hp hie hbytes hblk hsized hlen
                              hi64 hn64 (by omega) (bs_read bs start i j 2 hieq hj2)
                          have hrd2 : evalExpr env m (stringByteAt (addU64 iEx (litU64 3))) =
                              .ok (.int (d2.toNat : Int)) :=
                            eval_read_off env m bs b o n i blk 3 d2 hp hie hbytes hblk hsized hlen
                              hi64 hn64 (by omega) (bs_read bs start i j 3 hieq hj3)
                          have hrd3 : evalExpr env m (stringByteAt (addU64 iEx (litU64 4))) =
                              .ok (.int (d3.toNat : Int)) :=
                            eval_read_off env m bs b o n i blk 4 d3 hp hie hbytes hblk hsized hlen
                              hi64 hn64 (by omega) (bs_read bs start i j 4 hieq hj4)
                          have hrd4 : evalExpr env m (stringByteAt (addU64 iEx (litU64 5))) =
                              .ok (.int (d4.toNat : Int)) :=
                            eval_read_off env m bs b o n i blk 5 d4 hp hie hbytes hblk hsized hlen
                              hi64 hn64 (by omega) (bs_read bs start i j 5 hieq hj5)
                          have hhd1 : evalCond env m
                                (exprIsHex (stringByteAt (addU64 iEx (litU64 2)))) =
                              .ok (isHexDigit d1) :=
                            eval_exprIsHex env m (stringByteAt (addU64 iEx (litU64 2))) d1 rfl hrd1
                          have hhd2 : evalCond env m
                                (exprIsHex (stringByteAt (addU64 iEx (litU64 3)))) =
                              .ok (isHexDigit d2) :=
                            eval_exprIsHex env m (stringByteAt (addU64 iEx (litU64 3))) d2 rfl hrd2
                          have hhd3 : evalCond env m
                                (exprIsHex (stringByteAt (addU64 iEx (litU64 4)))) =
                              .ok (isHexDigit d3) :=
                            eval_exprIsHex env m (stringByteAt (addU64 iEx (litU64 4))) d3 rfl hrd3
                          have hhd4 : evalCond env m
                                (exprIsHex (stringByteAt (addU64 iEx (litU64 5)))) =
                              .ok (isHexDigit d4) :=
                            eval_exprIsHex env m (stringByteAt (addU64 iEx (litU64 5))) d4 rfl hrd4
                          have hhex34 : evalCond env m
                                (exprAnd (exprIsHex (stringByteAt (addU64 iEx (litU64 4))))
                                  (exprIsHex (stringByteAt (addU64 iEx (litU64 5))))) =
                              .ok (isHexDigit d3 && isHexDigit d4) :=
                            eval_and env m _ _ _ _ hhd3 hhd4
                          have hhex234 : evalCond env m
                                (exprAnd (exprIsHex (stringByteAt (addU64 iEx (litU64 3))))
                                  (exprAnd (exprIsHex (stringByteAt (addU64 iEx (litU64 4))))
                                    (exprIsHex (stringByteAt (addU64 iEx (litU64 5)))))) =
                              .ok (isHexDigit d2 && (isHexDigit d3 && isHexDigit d4)) :=
                            eval_and env m _ _ _ _ hhd2 hhex34
                          have hhex : evalCond env m
                                (exprAnd (exprIsHex (stringByteAt (addU64 iEx (litU64 2))))
                                  (exprAnd (exprIsHex (stringByteAt (addU64 iEx (litU64 3))))
                                    (exprAnd (exprIsHex (stringByteAt (addU64 iEx (litU64 4))))
                                      (exprIsHex (stringByteAt (addU64 iEx (litU64 5))))))) =
                              .ok (isHexDigit d1 &&
                                (isHexDigit d2 && (isHexDigit d3 && isHexDigit d4))) :=
                            eval_and env m _ _ _ _ hhd1 hhex234
                          cases hhexv : isHexDigit d1 &&
                              (isHexDigit d2 && (isHexDigit d3 && isHexDigit d4)) with
                          | true =>
                              have hhexT : evalCond env m
                                    (exprAnd (exprIsHex (stringByteAt (addU64 iEx (litU64 2))))
                                      (exprAnd (exprIsHex (stringByteAt (addU64 iEx (litU64 3))))
                                        (exprAnd (exprIsHex (stringByteAt (addU64 iEx (litU64 4))))
                                          (exprIsHex (stringByteAt (addU64 iEx (litU64 5)))))))
                                  = .ok true := by
                                simpa [hhexv] using hhex
                              have hd1T : isHexDigit d1 = true :=
                                (Bool.and_eq_true_iff.mp hhexv).1
                              have hrest : isHexDigit d2 &&
                                  (isHexDigit d3 && isHexDigit d4) = true :=
                                (Bool.and_eq_true_iff.mp hhexv).2
                              have hd2T : isHexDigit d2 = true :=
                                (Bool.and_eq_true_iff.mp hrest).1
                              have hrest2 : isHexDigit d3 && isHexDigit d4 = true :=
                                (Bool.and_eq_true_iff.mp hrest).2
                              have hd3T : isHexDigit d3 = true :=
                                (Bool.and_eq_true_iff.mp hrest2).1
                              have hd4T : isHexDigit d4 = true :=
                                (Bool.and_eq_true_iff.mp hrest2).2
                              have hsub3 : Steps ⟨env, m, scanUnicode,
                                    .loop scanCond scanBody scanK⟩
                                  ⟨env, m, incI 6, .loop scanCond scanBody scanK⟩ :=
                                Steps_trans (steps_ite_true hb5T)
                                  (Steps.step (Step.iteTrue hhexT) (Steps.refl _))
                              by_cases hik6 : i + 6 < n
                              · have hmapnew : scanAhead (bs.drop (start + 1)) =
                                    (scanAhead ((bs.drop (start + 1)).drop (j + 6))).map
                                      (fun k => (j + 6) + k) := by
                                  have h := hmap₀
                                  rw [hcons1, hdrop4, scanAhead_unicode c e d1 d2 d3 d4
                                    ((bs.drop (start + 1)).drop (j + 6)) hq hb hu hd1T hd2T hd3T
                                    hd4T, Option.map_add_comp] at h
                                  simpa using h
                                have hinc : Steps ⟨env, m, incI 6,
                                      .loop scanCond scanBody scanK⟩
                                    ⟨env.update "i" (.int ((i + 6 : Nat) : Int)), m, scanBody,
                                      .loop scanCond scanBody scanK⟩ :=
                                  steps_inc_left env m 6 i n bad hie hne hbade (by omega) (by omega)
                                    hn64 (by omega) hb0 hik6
                                exact Or.inl (scan_left bs b o start n m env i bad j 6 (by decide)
                                  hlen hstart hn64 hn66 ⟨blk, hblk, hsized⟩ hbytes hp hstarte hne
                                  hie hbade hb0 hieq hik6 hmapnew
                                  (Steps_trans hent1 (Steps_trans hsub1
                                    (Steps_trans hsub2 (Steps_trans hsub3 hinc)))))
                              · have hikn : i + 6 = n := by omega
                                have hdrop : (bs.drop (start + 1)).drop (j + 6) = [] := by
                                  apply List.drop_eq_nil_of_le
                                  rw [htlen]; omega
                                have hnone : scanAhead (bs.drop (start + 1)) = none := by
                                  have h := hmap₀
                                  rw [hcons1, hdrop4, scanAhead_unicode c e d1 d2 d3 d4
                                    ((bs.drop (start + 1)).drop (j + 6)) hq hb hu hd1T hd2T hd3T
                                    hd4T, hdrop] at h
                                  simpa [scanAhead_nil] using h
                                exact Or.inr (scan_halts_refuse bs start 6 m env
                                  (Steps_trans hent1 (Steps_trans hsub1
                                    (Steps_trans hsub2 hsub3)))
                                  (halts_inc_right env m 6 i n bad hie hne hbade (by omega)
                                    (by omega) hn64 (by omega) hb0 hikn) hnone)
                          | false =>
                              have hhexF : evalCond env m
                                    (exprAnd (exprIsHex (stringByteAt (addU64 iEx (litU64 2))))
                                      (exprAnd (exprIsHex (stringByteAt (addU64 iEx (litU64 3))))
                                        (exprAnd (exprIsHex (stringByteAt (addU64 iEx (litU64 4))))
                                          (exprIsHex (stringByteAt (addU64 iEx (litU64 5)))))))
                                  = .ok false := by
                                simpa [hhexv] using hhex
                              have harm : scanAhead (c :: e :: d1 :: d2 :: d3 :: d4 ::
                                  ((bs.drop (start + 1)).drop (j + 6))) = none := by
                                have hqI : isQuote c = false := hq
                                have hbI : isBackslash c = true := hb
                                have huI : isU e = true := hu
                                rw [scanAhead.eq_3, hhexv]
                                simp [hqI, hbI, hs, huI]
                              have hnone : scanAhead (bs.drop (start + 1)) = none := by
                                have h := hmap₀
                                rw [hcons1, hdrop4, harm] at h
                                simpa using h
                              exact Or.inr (scan_halts_badset bs start n m env hne hn64
                                (Steps_trans hent1 (Steps_trans hsub1 (Steps_trans hsub2
                                  (Steps_trans (steps_ite_true hb5T)
                                    (steps_ite_false hhexF))))) hnone)
                      | false =>
                          have hb5F : evalCond env m
                                (exprLtU64 (addU64 iEx (litU64 5)) nEx) = .ok false := by
                            simpa [hb5] using hbnd5
                          have hge : n ≤ i + 5 := by
                            have h := of_decide_eq_false hb5
                            omega
                          have hl : ((bs.drop (start + 1)).drop (j + 2)).length < 4 := by
                            rw [List.length_drop, htlen]
                            omega
                          have hnone : scanAhead (bs.drop (start + 1)) = none := by
                            have h := hmap₀
                            rw [hcons1, scanAhead_unicode_truncated c e
                              ((bs.drop (start + 1)).drop (j + 2)) hq hb hu hl] at h
                            simpa using h
                          exact Or.inr (scan_halts_badset bs start n m env hne hn64
                            (Steps_trans hent1 (Steps_trans hsub1
                              (Steps_trans hsub2 (steps_ite_false hb5F)))) hnone)
                  | false =>
                      have huF : evalCond env m
                            (exprEqU8 (stringByteAt (addU64 iEx (litU64 1))) 0x75) = .ok false := by
                        simpa [hu] using huev
                      have hnone : scanAhead (bs.drop (start + 1)) = none := by
                        have h := hmap₀
                        rw [hcons1, scanAhead_escape_bad c e ((bs.drop (start + 1)).drop (j + 2))
                          hq hb hs hu] at h
                        simpa using h
                      exact Or.inr (scan_halts_badset bs start n m env hne hn64
                        (Steps_trans hent1 (Steps_trans hsub1 (steps_ite_false huF))) hnone)
          | false =>
              have hb1F : evalCond env m (exprLtU64 (addU64 iEx (litU64 1)) nEx) = .ok false := by
                simpa [hb1] using hbnd1
              have hdrop : (bs.drop (start + 1)).drop (j + 1) = [] := by
                apply List.drop_eq_nil_of_le
                rw [htlen]
                have h := of_decide_eq_false hb1
                omega
              have hnone : scanAhead (bs.drop (start + 1)) = none := by
                have h := hmap₀
                rw [hdrop, scanAhead_escape_end c hq hb] at h
                simpa using h
              exact Or.inr (scan_halts_badset bs start n m env hne hn64
                (Steps_trans hent1 (steps_ite_false hb1F)) hnone)
      | false =>
          have hbF : evalCond env m (exprEqU8 (stringByteAt iEx) 0x5C) = .ok false := by
            simpa [hb] using hbev
          have hcev : evalCond env m (exprLtU8 (stringByteAt iEx) 0x20) =
              .ok (decide (c.toNat < 0x20)) :=
            eval_lt_u8 env m (stringByteAt iEx) c 0x20 (by decide) rfl hr_head
          cases hc : decide (c.toNat < 0x20) with
          | true =>
              have hcT : evalCond env m (exprLtU8 (stringByteAt iEx) 0x20) = .ok true := by
                simpa [hc] using hcev
              have hnone : scanAhead (bs.drop (start + 1)) = none := by
                have h := hmap₀
                rw [scanAhead_control c ((bs.drop (start + 1)).drop (j + 1)) hq hb hc] at h
                simpa using h
              exact Or.inr (scan_halts_badset bs start n m env hne hn64
                (Steps.step (Step.iteFalse hqF) (Steps.step (Step.iteFalse hbF)
                  (Steps.step (Step.iteTrue hcT) (Steps.refl _)))) hnone)
          | false =>
              have hcF : evalCond env m (exprLtU8 (stringByteAt iEx) 0x20) = .ok false := by
                simpa [hc] using hcev
              have haev : evalCond env m (exprLtU8 (stringByteAt iEx) 0x80) =
                  .ok (decide (c.toNat < 0x80)) :=
                eval_lt_u8 env m (stringByteAt iEx) c 0x80 (by decide) rfl hr_head
              cases ha : decide (c.toNat < 0x80) with
              | true =>
                  have haT : evalCond env m (exprLtU8 (stringByteAt iEx) 0x80) = .ok true := by
                    simpa [ha] using haev
                  have hent : Steps (scanBodyStart env m)
                      ⟨env, m, incI 1, .loop scanCond scanBody scanK⟩ :=
                    Steps.step (Step.iteFalse hqF) (Steps.step (Step.iteFalse hbF)
                      (Steps.step (Step.iteFalse hcF)
                        (Steps.step (Step.iteTrue haT) (Steps.refl _))))
                  have hmapnew : scanAhead (bs.drop (start + 1)) =
                      (scanAhead ((bs.drop (start + 1)).drop (j + 1))).map
                        (fun k => (j + 1) + k) := by
                    have h := hmap₀
                    rw [scanAhead_raw c ((bs.drop (start + 1)).drop (j + 1)) hq hb hc ha,
                      Option.map_add_comp] at h
                    simpa using h
                  by_cases hik1 : i + 1 < n
                  · have hinc : Steps ⟨env, m, incI 1, .loop scanCond scanBody scanK⟩
                        ⟨env.update "i" (.int ((i + 1 : Nat) : Int)), m, scanBody,
                          .loop scanCond scanBody scanK⟩ :=
                      steps_inc_left env m 1 i n bad hie hne hbade (by omega) (by omega) hn64
                        (by omega) hb0 hik1
                    exact Or.inl (scan_left bs b o start n m env i bad j 1 (by decide) hlen
                      hstart hn64 hn66 ⟨blk, hblk, hsized⟩ hbytes hp hstarte hne hie hbade hb0
                      hieq hik1 hmapnew (Steps_trans hent hinc))
                  · have hikn : i + 1 = n := by omega
                    have hdrop : (bs.drop (start + 1)).drop (j + 1) = [] := by
                      apply List.drop_eq_nil_of_le
                      rw [htlen]; omega
                    have hnone : scanAhead (bs.drop (start + 1)) = none := by
                      have h := hmap₀
                      rw [scanAhead_raw c ((bs.drop (start + 1)).drop (j + 1)) hq hb hc ha,
                        hdrop] at h
                      simpa [scanAhead_nil] using h
                    exact Or.inr (scan_halts_refuse bs start 1 m env hent
                      (halts_inc_right env m 1 i n bad hie hne hbade (by omega) (by omega) hn64
                        (by omega) hb0 hikn) hnone)
              | false =>
                  have haF : evalCond env m (exprLtU8 (stringByteAt iEx) 0x80) = .ok false := by
                    simpa [ha] using haev
                  have huent1 : Steps (scanBodyStart env m)
                      ⟨env, m, scanUtf8, .loop scanCond scanBody scanK⟩ :=
                    Steps.step (Step.iteFalse hqF) (Steps.step (Step.iteFalse hbF)
                      (Steps.step (Step.iteFalse hcF)
                        (Steps.step (Step.iteFalse haF) (Steps.refl _))))
                  have hL1ev : evalCond env m (exprLtU8 (stringByteAt iEx) 0xC2) =
                      .ok (decide (c.toNat < 0xC2)) :=
                    eval_lt_u8 env m (stringByteAt iEx) c 0xC2 (by decide) rfl hr_head
                  cases hL1 : decide (c.toNat < 0xC2) with
                  | true =>
                      have hL1T : evalCond env m (exprLtU8 (stringByteAt iEx) 0xC2) = .ok true := by
                        simpa [hL1] using hL1ev
                      have hnone : scanAhead (bs.drop (start + 1)) = none := by
                        have h := hmap₀
                        rw [scanAhead_utf8_bad_low c ((bs.drop (start + 1)).drop (j + 1))
                          hq hb hc ha hL1] at h
                        simpa using h
                      exact Or.inr (scan_halts_badset bs start n m env hne hn64
                        (Steps_trans huent1 (steps_ite_true hL1T)) hnone)
                  | false =>
                      have hL1F : evalCond env m (exprLtU8 (stringByteAt iEx) 0xC2) = .ok false := by
                        simpa [hL1] using hL1ev
                      have hL2ev : evalCond env m (exprLtU8 (stringByteAt iEx) 0xE0) =
                          .ok (decide (c.toNat < 0xE0)) :=
                        eval_lt_u8 env m (stringByteAt iEx) c 0xE0 (by decide) rfl hr_head
                      cases hL2 : decide (c.toNat < 0xE0) with
                      | true =>
                          have hL2T : evalCond env m (exprLtU8 (stringByteAt iEx) 0xE0) = .ok true := by
                            simpa [hL2] using hL2ev
                          have hent2 : Steps ⟨env, m, scanUtf8,
                                .loop scanCond scanBody scanK⟩
                              ⟨env, m, scanUtf8_2, .loop scanCond scanBody scanK⟩ :=
                            Steps.step (Step.iteFalse hL1F)
                              (Steps.step (Step.iteTrue hL2T) (Steps.refl _))
                          have hbnd1' : evalCond env m
                                (exprLtU64 (addU64 iEx (litU64 1)) nEx) =
                              .ok (decide (i + 1 < n)) :=
                            eval_bound_at env m i n 1 hie hne (by omega) hn64
                          cases hb1' : decide (i + 1 < n) with
                          | true =>
                              have hb1T' : evalCond env m
                                    (exprLtU64 (addU64 iEx (litU64 1)) nEx) = .ok true := by
                                simpa [hb1'] using hbnd1'
                              have hlt1' : i + 1 < n := of_decide_eq_true hb1'
                              have hj1 : j + 1 < (bs.drop (start + 1)).length := by
                                rw [htlen]; omega
                              let u1 := (bs.drop (start + 1)).get ⟨j + 1, hj1⟩
                              have hcons1 : (bs.drop (start + 1)).drop (j + 1) =
                                  u1 :: (bs.drop (start + 1)).drop (j + 2) :=
                                drop_eq_cons_drop (bs.drop (start + 1)) (j + 1) hj1
                              have hbs_u1 : bs[i + 1]? = some u1 :=
                                bs_read bs start i j 1 hieq hj1
                              have hru1 : evalExpr env m
                                    (stringByteAt (addU64 iEx (litU64 1))) =
                                  .ok (.int (u1.toNat : Int)) :=
                                eval_read_off env m bs b o n i blk 1 u1 hp hie hbytes hblk
                                  hsized hlen hi64 hn64 (by omega) hbs_u1
                              have hcontEval : evalCond env m
                                    (exprIsCont (stringByteAt (addU64 iEx (litU64 1)))) =
                                  .ok (isCont u1) :=
                                eval_exprIsCont env m (stringByteAt (addU64 iEx (litU64 1))) u1 rfl
                                  hru1
                              cases hcont : isCont u1 with
                              | true =>
                                  have hcontT : evalCond env m
                                        (exprIsCont (stringByteAt (addU64 iEx (litU64 1)))) =
                                      .ok true := by
                                    simpa [hcont] using hcontEval
                                  have hsubi : Steps ⟨env, m, scanUtf8_2,
                                        .loop scanCond scanBody scanK⟩
                                      ⟨env, m, incI 2, .loop scanCond scanBody scanK⟩ :=
                                    Steps_trans (steps_ite_true hb1T')
                                      (Steps.step (Step.iteTrue hcontT) (Steps.refl _))
                                  by_cases hik2 : i + 2 < n
                                  · have hmapnew : scanAhead (bs.drop (start + 1)) =
                                        (scanAhead ((bs.drop (start + 1)).drop (j + 2))).map
                                          (fun k => (j + 2) + k) := by
                                      have h := hmap₀
                                      rw [hcons1, scanAhead_utf8_2 c u1
                                        ((bs.drop (start + 1)).drop (j + 2)) hq hb hc ha
                                        hL1 hL2] at h
                                      simp only [hcont, ite_true] at h
                                      rw [Option.map_add_comp] at h
                                      exact h
                                    have hinc : Steps ⟨env, m, incI 2,
                                          .loop scanCond scanBody scanK⟩
                                        ⟨env.update "i" (.int ((i + 2 : Nat) : Int)), m,
                                          scanBody, .loop scanCond scanBody scanK⟩ :=
                                      steps_inc_left env m 2 i n bad hie hne hbade (by omega)
                                        (by omega) hn64 (by omega) hb0 hik2
                                    exact Or.inl (scan_left bs b o start n m env i bad j 2
                                      (by decide) hlen hstart hn64 hn66 ⟨blk, hblk, hsized⟩
                                      hbytes hp hstarte hne hie hbade hb0 hieq hik2 hmapnew
                                      (Steps_trans huent1 (Steps_trans hent2
                                        (Steps_trans hsubi hinc))))
                                  · have hikn : i + 2 = n := by omega
                                    have hdrop : (bs.drop (start + 1)).drop (j + 2) = [] := by
                                      apply List.drop_eq_nil_of_le
                                      rw [htlen]; omega
                                    have hnone : scanAhead (bs.drop (start + 1)) = none := by
                                      have h := hmap₀
                                      rw [hcons1, scanAhead_utf8_2 c u1
                                        ((bs.drop (start + 1)).drop (j + 2)) hq hb hc ha
                                        hL1 hL2] at h
                                      simp only [hcont, ite_true, hdrop, scanAhead_nil] at h
                                      simpa using h
                                    exact Or.inr (scan_halts_refuse bs start 2 m env
                                      (Steps_trans huent1 (Steps_trans hent2 hsubi))
                                      (halts_inc_right env m 2 i n bad hie hne hbade
                                        (by omega) (by omega) hn64 (by omega) hb0 hikn) hnone)
                              | false =>
                                  have hcontF : evalCond env m
                                        (exprIsCont (stringByteAt (addU64 iEx (litU64 1)))) =
                                      .ok false := by
                                    simpa [hcont] using hcontEval
                                  have hnone : scanAhead (bs.drop (start + 1)) = none := by
                                    have h := hmap₀
                                    rw [hcons1, scanAhead_utf8_2 c u1
                                      ((bs.drop (start + 1)).drop (j + 2)) hq hb hc ha
                                      hL1 hL2] at h
                                    simpa [hcont] using h
                                  exact Or.inr (scan_halts_badset bs start n m env hne hn64
                                    (Steps_trans huent1 (Steps_trans hent2
                                      (Steps_trans (steps_ite_true hb1T')
                                        (steps_ite_false hcontF)))) hnone)
                          | false =>
                              have hb1F' : evalCond env m
                                    (exprLtU64 (addU64 iEx (litU64 1)) nEx) = .ok false := by
                                simpa [hb1'] using hbnd1'
                              have hdrop : (bs.drop (start + 1)).drop (j + 1) = [] := by
                                apply List.drop_eq_nil_of_le
                                rw [htlen]
                                have h := of_decide_eq_false hb1'
                                omega
                              have hnone : scanAhead (bs.drop (start + 1)) = none := by
                                have h := hmap₀
                                rw [hdrop, scanAhead_utf8_2_truncated c hq hb hc ha hL1 hL2]
                                  at h
                                simpa using h
                              exact Or.inr (scan_halts_badset bs start n m env hne hn64
                                (Steps_trans huent1 (Steps_trans hent2
                                  (steps_ite_false hb1F'))) hnone)
                      | false =>
                          have hL2F : evalCond env m (exprLtU8 (stringByteAt iEx) 0xE0) = .ok false := by
                            simpa [hL2] using hL2ev
                          have hL3ev : evalCond env m (exprLtU8 (stringByteAt iEx) 0xF0) =
                              .ok (decide (c.toNat < 0xF0)) :=
                            eval_lt_u8 env m (stringByteAt iEx) c 0xF0 (by decide) rfl hr_head
                          cases hL3 : decide (c.toNat < 0xF0) with
                          | true =>
                              have hL3T : evalCond env m (exprLtU8 (stringByteAt iEx) 0xF0) = .ok true := by
                                simpa [hL3] using hL3ev
                              have hent3 : Steps ⟨env, m, scanUtf8,
                                    .loop scanCond scanBody scanK⟩
                                  ⟨env, m, scanUtf8_3, .loop scanCond scanBody scanK⟩ :=
                                Steps.step (Step.iteFalse hL1F) (Steps.step (Step.iteFalse hL2F)
                                  (Steps.step (Step.iteTrue hL3T) (Steps.refl _)))
                              have hbnd2 : evalCond env m
                                    (exprLtU64 (addU64 iEx (litU64 2)) nEx) =
                                  .ok (decide (i + 2 < n)) :=
                                eval_bound_at env m i n 2 hie hne (by omega) hn64
                              cases hb2 : decide (i + 2 < n) with
                              | true =>
                                  have hb2T : evalCond env m
                                        (exprLtU64 (addU64 iEx (litU64 2)) nEx) = .ok true := by
                                    simpa [hb2] using hbnd2
                                  have hlt2 : i + 2 < n := of_decide_eq_true hb2
                                  have hj1 : j + 1 < (bs.drop (start + 1)).length := by
                                    rw [htlen]; omega
                                  have hj2 : j + 2 < (bs.drop (start + 1)).length := by
                                    rw [htlen]; omega
                                  let u1 := (bs.drop (start + 1)).get ⟨j + 1, hj1⟩
                                  let u2 := (bs.drop (start + 1)).get ⟨j + 2, hj2⟩
                                  have hcons1 : (bs.drop (start + 1)).drop (j + 1) =
                                      u1 :: (bs.drop (start + 1)).drop (j + 2) :=
                                    drop_eq_cons_drop _ _ hj1
                                  have hcons2 : (bs.drop (start + 1)).drop (j + 2) =
                                      u2 :: (bs.drop (start + 1)).drop (j + 3) :=
                                    drop_eq_cons_drop _ _ hj2
                                  have hru1 : evalExpr env m
                                        (stringByteAt (addU64 iEx (litU64 1))) =
                                      .ok (.int (u1.toNat : Int)) :=
                                    eval_read_off env m bs b o n i blk 1 u1 hp hie hbytes hblk
                                      hsized hlen hi64 hn64 (by omega)
                                      (bs_read bs start i j 1 hieq hj1)
                                  have hru2 : evalExpr env m
                                        (stringByteAt (addU64 iEx (litU64 2))) =
                                      .ok (.int (u2.toNat : Int)) :=
                                    eval_read_off env m bs b o n i blk 2 u2 hp hie hbytes hblk
                                      hsized hlen hi64 hn64 (by omega)
                                      (bs_read bs start i j 2 hieq hj2)
                                  have hcont1 : evalCond env m
                                        (exprIsCont (stringByteAt (addU64 iEx (litU64 1)))) =
                                      .ok (isCont u1) :=
                                    eval_exprIsCont env m (stringByteAt (addU64 iEx (litU64 1))) u1
                                      rfl hru1
                                  have hcont2 : evalCond env m
                                        (exprIsCont (stringByteAt (addU64 iEx (litU64 2)))) =
                                      .ok (isCont u2) :=
                                    eval_exprIsCont env m (stringByteAt (addU64 iEx (litU64 2))) u2
                                      rfl hru2
                                  have hsec3 : evalCond env m
                                        (exprSecond3Ok (stringByteAt iEx)
                                          (stringByteAt (addU64 iEx (litU64 1)))) =
                                      .ok (second3Ok c u1) :=
                                    eval_exprSecond3Ok env m (stringByteAt iEx)
                                      (stringByteAt (addU64 iEx (litU64 1))) c u1 rfl hr_head hru1
                                  have hinner2 : evalCond env m
                                        (exprAnd (exprIsCont (stringByteAt (addU64 iEx (litU64 2))))
                                          (exprSecond3Ok (stringByteAt iEx)
                                            (stringByteAt (addU64 iEx (litU64 1))))) =
                                      .ok (isCont u2 && second3Ok c u1) :=
                                    eval_and env m _ _ _ _ hcont2 hsec3
                                  have hinner : evalCond env m
                                        (exprAnd (exprIsCont (stringByteAt (addU64 iEx (litU64 1))))
                                          (exprAnd (exprIsCont (stringByteAt (addU64 iEx (litU64 2))))
                                            (exprSecond3Ok (stringByteAt iEx)
                                              (stringByteAt (addU64 iEx (litU64 1)))))) =
                                      .ok (isCont u1 && (isCont u2 && second3Ok c u1)) :=
                                    eval_and env m _ _ _ _ hcont1 hinner2
                                  cases hinnerV : isCont u1 &&
                                      (isCont u2 && second3Ok c u1) with
                                  | true =>
                                      have hinnerT : evalCond env m
                                            (exprAnd
                                              (exprIsCont (stringByteAt (addU64 iEx (litU64 1))))
                                              (exprAnd
                                                (exprIsCont (stringByteAt (addU64 iEx (litU64 2))))
                                                (exprSecond3Ok (stringByteAt iEx)
                                                  (stringByteAt (addU64 iEx (litU64 1)))))) =
                                          .ok true := by
                                        simpa [hinnerV] using hinner
                                      have hsubi : Steps ⟨env, m, scanUtf8_3,
                                            .loop scanCond scanBody scanK⟩
                                          ⟨env, m, incI 3, .loop scanCond scanBody scanK⟩ :=
                                        Steps_trans (steps_ite_true hb2T)
                                          (Steps.step (Step.iteTrue hinnerT) (Steps.refl _))
                                      by_cases hik3 : i + 3 < n
                                      · have hmapnew : scanAhead (bs.drop (start + 1)) =
                                            (scanAhead ((bs.drop (start + 1)).drop (j + 3))).map
                                              (fun k => (j + 3) + k) := by
                                          have h := hmap₀
                                          rw [hcons1, hcons2, scanAhead_utf8_3 c u1 u2
                                            ((bs.drop (start + 1)).drop (j + 3)) hq hb hc ha
                                            hL1 hL2 hL3] at h
                                          simp only [hinnerV, ite_true] at h
                                          rw [Option.map_add_comp] at h
                                          exact h
                                        have hinc : Steps ⟨env, m, incI 3,
                                              .loop scanCond scanBody scanK⟩
                                            ⟨env.update "i" (.int ((i + 3 : Nat) : Int)), m,
                                              scanBody, .loop scanCond scanBody scanK⟩ :=
                                          steps_inc_left env m 3 i n bad hie hne hbade (by omega)
                                            (by omega) hn64 (by omega) hb0 hik3
                                        exact Or.inl (scan_left bs b o start n m env i bad j 3
                                          (by decide) hlen hstart hn64 hn66 ⟨blk, hblk, hsized⟩
                                          hbytes hp hstarte hne hie hbade hb0 hieq hik3 hmapnew
                                          (Steps_trans huent1 (Steps_trans hent3
                                            (Steps_trans hsubi hinc))))
                                      · have hikn : i + 3 = n := by omega
                                        have hdrop : (bs.drop (start + 1)).drop (j + 3) = [] := by
                                          apply List.drop_eq_nil_of_le
                                          rw [htlen]; omega
                                        have hnone : scanAhead (bs.drop (start + 1)) = none := by
                                          have h := hmap₀
                                          rw [hcons1, hcons2, scanAhead_utf8_3 c u1 u2
                                            ((bs.drop (start + 1)).drop (j + 3)) hq hb hc ha
                                            hL1 hL2 hL3] at h
                                          simp only [hinnerV, ite_true, hdrop, scanAhead_nil] at h
                                          simpa using h
                                        exact Or.inr (scan_halts_refuse bs start 3 m env
                                          (Steps_trans huent1 (Steps_trans hent3 hsubi))
                                          (halts_inc_right env m 3 i n bad hie hne hbade
                                            (by omega) (by omega) hn64 (by omega) hb0 hikn)
                                          hnone)
                                  | false =>
                                      have hinnerF : evalCond env m
                                            (exprAnd
                                              (exprIsCont (stringByteAt (addU64 iEx (litU64 1))))
                                              (exprAnd
                                                (exprIsCont (stringByteAt (addU64 iEx (litU64 2))))
                                                (exprSecond3Ok (stringByteAt iEx)
                                                  (stringByteAt (addU64 iEx (litU64 1)))))) =
                                          .ok false := by
                                        simpa [hinnerV] using hinner
                                      have hnone : scanAhead (bs.drop (start + 1)) = none := by
                                        have h := hmap₀
                                        rw [hcons1, hcons2, scanAhead_utf8_3 c u1 u2
                                          ((bs.drop (start + 1)).drop (j + 3)) hq hb hc ha
                                          hL1 hL2 hL3] at h
                                        simpa [hinnerV] using h
                                      exact Or.inr (scan_halts_badset bs start n m env hne hn64
                                        (Steps_trans huent1 (Steps_trans hent3
                                          (Steps_trans (steps_ite_true hb2T)
                                            (steps_ite_false hinnerF)))) hnone)
                              | false =>
                                  have hb2F : evalCond env m
                                        (exprLtU64 (addU64 iEx (litU64 2)) nEx) = .ok false := by
                                    simpa [hb2] using hbnd2
                                  have hge : n ≤ i + 2 := by
                                    have h := of_decide_eq_false hb2
                                    omega
                                  have hl : ((bs.drop (start + 1)).drop (j + 1)).length < 2 := by
                                    rw [List.length_drop, htlen]
                                    omega
                                  have hnone : scanAhead (bs.drop (start + 1)) = none := by
                                    have h := hmap₀
                                    rw [scanAhead_utf8_3_truncated c
                                      ((bs.drop (start + 1)).drop (j + 1)) hl hq hb hc ha hL1
                                      hL2 hL3] at h
                                    simpa using h
                                  exact Or.inr (scan_halts_badset bs start n m env hne hn64
                                    (Steps_trans huent1 (Steps_trans hent3
                                      (steps_ite_false hb2F))) hnone)
                          | false =>
                              have hL3F : evalCond env m (exprLtU8 (stringByteAt iEx) 0xF0) = .ok false := by
                                simpa [hL3] using hL3ev
                              have hL4ev : evalCond env m (exprLtU8 (stringByteAt iEx) 0xF5) =
                                  .ok (decide (c.toNat < 0xF5)) :=
                                eval_lt_u8 env m (stringByteAt iEx) c 0xF5 (by decide) rfl hr_head
                              cases hL4 : decide (c.toNat < 0xF5) with
                              | true =>
                                  have hL4T : evalCond env m (exprLtU8 (stringByteAt iEx) 0xF5) =
                                      .ok true := by
                                    simpa [hL4] using hL4ev
                                  have hent4 : Steps ⟨env, m, scanUtf8,
                                        .loop scanCond scanBody scanK⟩
                                      ⟨env, m, scanUtf8_4, .loop scanCond scanBody scanK⟩ :=
                                    Steps.step (Step.iteFalse hL1F)
                                      (Steps.step (Step.iteFalse hL2F)
                                        (Steps.step (Step.iteFalse hL3F)
                                          (Steps.step (Step.iteTrue hL4T) (Steps.refl _))))
                                  have hbnd3 : evalCond env m
                                        (exprLtU64 (addU64 iEx (litU64 3)) nEx) =
                                      .ok (decide (i + 3 < n)) :=
                                    eval_bound_at env m i n 3 hie hne (by omega) hn64
                                  cases hb3 : decide (i + 3 < n) with
                                  | true =>
                                      have hb3T : evalCond env m
                                            (exprLtU64 (addU64 iEx (litU64 3)) nEx) = .ok true := by
                                        simpa [hb3] using hbnd3
                                      have hlt3 : i + 3 < n := of_decide_eq_true hb3
                                      have hj1 : j + 1 < (bs.drop (start + 1)).length := by
                                        rw [htlen]; omega
                                      have hj2 : j + 2 < (bs.drop (start + 1)).length := by
                                        rw [htlen]; omega
                                      have hj3 : j + 3 < (bs.drop (start + 1)).length := by
                                        rw [htlen]; omega
                                      let u1 := (bs.drop (start + 1)).get ⟨j + 1, hj1⟩
                                      let u2 := (bs.drop (start + 1)).get ⟨j + 2, hj2⟩
                                      let u3 := (bs.drop (start + 1)).get ⟨j + 3, hj3⟩
                                      have hcons1 : (bs.drop (start + 1)).drop (j + 1) =
                                          u1 :: (bs.drop (start + 1)).drop (j + 2) :=
                                        drop_eq_cons_drop _ _ hj1
                                      have hcons2 : (bs.drop (start + 1)).drop (j + 2) =
                                          u2 :: (bs.drop (start + 1)).drop (j + 3) :=
                                        drop_eq_cons_drop _ _ hj2
                                      have hcons3 : (bs.drop (start + 1)).drop (j + 3) =
                                          u3 :: (bs.drop (start + 1)).drop (j + 4) :=
                                        drop_eq_cons_drop _ _ hj3
                                      have hru1 : evalExpr env m
                                            (stringByteAt (addU64 iEx (litU64 1))) =
                                          .ok (.int (u1.toNat : Int)) :=
                                        eval_read_off env m bs b o n i blk 1 u1 hp hie hbytes
                                          hblk hsized hlen hi64 hn64 (by omega)
                                          (bs_read bs start i j 1 hieq hj1)
                                      have hru2 : evalExpr env m
                                            (stringByteAt (addU64 iEx (litU64 2))) =
                                          .ok (.int (u2.toNat : Int)) :=
                                        eval_read_off env m bs b o n i blk 2 u2 hp hie hbytes
                                          hblk hsized hlen hi64 hn64 (by omega)
                                          (bs_read bs start i j 2 hieq hj2)
                                      have hru3 : evalExpr env m
                                            (stringByteAt (addU64 iEx (litU64 3))) =
                                          .ok (.int (u3.toNat : Int)) :=
                                        eval_read_off env m bs b o n i blk 3 u3 hp hie hbytes
                                          hblk hsized hlen hi64 hn64 (by omega)
                                          (bs_read bs start i j 3 hieq hj3)
                                      have hcont1 : evalCond env m
                                            (exprIsCont (stringByteAt (addU64 iEx (litU64 1)))) =
                                          .ok (isCont u1) :=
                                        eval_exprIsCont env m (stringByteAt (addU64 iEx (litU64 1)))
                                          u1 rfl hru1
                                      have hcont2 : evalCond env m
                                            (exprIsCont (stringByteAt (addU64 iEx (litU64 2)))) =
                                          .ok (isCont u2) :=
                                        eval_exprIsCont env m (stringByteAt (addU64 iEx (litU64 2)))
                                          u2 rfl hru2
                                      have hcont3 : evalCond env m
                                            (exprIsCont (stringByteAt (addU64 iEx (litU64 3)))) =
                                          .ok (isCont u3) :=
                                        eval_exprIsCont env m (stringByteAt (addU64 iEx (litU64 3)))
                                          u3 rfl hru3
                                      have hsec4 : evalCond env m
                                            (exprSecond4Ok (stringByteAt iEx)
                                              (stringByteAt (addU64 iEx (litU64 1)))) =
                                          .ok (second4Ok c u1) :=
                                        eval_exprSecond4Ok env m (stringByteAt iEx)
                                          (stringByteAt (addU64 iEx (litU64 1))) c u1 rfl hr_head hru1
                                      have hinner34 : evalCond env m
                                            (exprAnd
                                              (exprIsCont (stringByteAt (addU64 iEx (litU64 3))))
                                              (exprSecond4Ok (stringByteAt iEx)
                                                (stringByteAt (addU64 iEx (litU64 1))))) =
                                          .ok (isCont u3 && second4Ok c u1) :=
                                        eval_and env m _ _ _ _ hcont3 hsec4
                                      have hinner234 : evalCond env m
                                            (exprAnd
                                              (exprIsCont (stringByteAt (addU64 iEx (litU64 2))))
                                              (exprAnd
                                                (exprIsCont (stringByteAt (addU64 iEx (litU64 3))))
                                                (exprSecond4Ok (stringByteAt iEx)
                                                  (stringByteAt (addU64 iEx (litU64 1)))))) =
                                          .ok (isCont u2 && (isCont u3 && second4Ok c u1)) :=
                                        eval_and env m _ _ _ _ hcont2 hinner34
                                      have hinner : evalCond env m
                                            (exprAnd
                                              (exprIsCont (stringByteAt (addU64 iEx (litU64 1))))
                                              (exprAnd
                                                (exprIsCont (stringByteAt (addU64 iEx (litU64 2))))
                                                (exprAnd
                                                  (exprIsCont (stringByteAt (addU64 iEx (litU64 3))))
                                                  (exprSecond4Ok (stringByteAt iEx)
                                                    (stringByteAt (addU64 iEx (litU64 1))))))) =
                                          .ok (isCont u1 &&
                                            (isCont u2 && (isCont u3 && second4Ok c u1))) :=
                                        eval_and env m _ _ _ _ hcont1 hinner234
                                      cases hinnerV : isCont u1 &&
                                          (isCont u2 && (isCont u3 && second4Ok c u1)) with
                                      | true =>
                                          have hinnerT : evalCond env m
                                                (exprAnd
                                                  (exprIsCont
                                                    (stringByteAt (addU64 iEx (litU64 1))))
                                                  (exprAnd
                                                    (exprIsCont
                                                      (stringByteAt (addU64 iEx (litU64 2))))
                                                    (exprAnd
                                                      (exprIsCont
                                                        (stringByteAt (addU64 iEx (litU64 3))))
                                                      (exprSecond4Ok (stringByteAt iEx)
                                                        (stringByteAt (addU64 iEx (litU64 1))))))) =
                                              .ok true := by
                                            simpa [hinnerV] using hinner
                                          have hsubi : Steps ⟨env, m, scanUtf8_4,
                                                .loop scanCond scanBody scanK⟩
                                              ⟨env, m, incI 4, .loop scanCond scanBody scanK⟩ :=
                                            Steps_trans (steps_ite_true hb3T)
                                              (Steps.step (Step.iteTrue hinnerT) (Steps.refl _))
                                          by_cases hik4 : i + 4 < n
                                          · have hmapnew : scanAhead (bs.drop (start + 1)) =
                                                (scanAhead
                                                  ((bs.drop (start + 1)).drop (j + 4))).map
                                                  (fun k => (j + 4) + k) := by
                                              have h := hmap₀
                                              rw [hcons1, hcons2, hcons3,
                                                scanAhead_utf8_4 c u1 u2 u3
                                                  ((bs.drop (start + 1)).drop (j + 4)) hq hb hc
                                                  ha hL1 hL2 hL3 hL4] at h
                                              simp only [hinnerV, ite_true] at h
                                              rw [Option.map_add_comp] at h
                                              exact h
                                            have hinc : Steps ⟨env, m, incI 4,
                                                  .loop scanCond scanBody scanK⟩
                                                ⟨env.update "i" (.int ((i + 4 : Nat) : Int)), m,
                                                  scanBody, .loop scanCond scanBody scanK⟩ :=
                                              steps_inc_left env m 4 i n bad hie hne hbade
                                                (by omega) (by omega) hn64 (by omega) hb0 hik4
                                            exact Or.inl (scan_left bs b o start n m env i bad j 4
                                              (by decide) hlen hstart hn64 hn66
                                              ⟨blk, hblk, hsized⟩ hbytes hp hstarte hne hie hbade
                                              hb0 hieq hik4 hmapnew
                                              (Steps_trans huent1 (Steps_trans hent4
                                                (Steps_trans hsubi hinc))))
                                          · have hikn : i + 4 = n := by omega
                                            have hdrop : (bs.drop (start + 1)).drop (j + 4) = [] := by
                                              apply List.drop_eq_nil_of_le
                                              rw [htlen]; omega
                                            have hnone : scanAhead (bs.drop (start + 1)) = none := by
                                              have h := hmap₀
                                              rw [hcons1, hcons2, hcons3,
                                                scanAhead_utf8_4 c u1 u2 u3
                                                  ((bs.drop (start + 1)).drop (j + 4)) hq hb hc
                                                  ha hL1 hL2 hL3 hL4] at h
                                              simp only [hinnerV, ite_true, hdrop, scanAhead_nil] at h
                                              simpa using h
                                            exact Or.inr (scan_halts_refuse bs start 4 m env
                                              (Steps_trans huent1 (Steps_trans hent4 hsubi))
                                              (halts_inc_right env m 4 i n bad hie hne hbade
                                                (by omega) (by omega) hn64 (by omega) hb0 hikn)
                                              hnone)
                                      | false =>
                                          have hinnerF : evalCond env m
                                                (exprAnd
                                                  (exprIsCont
                                                    (stringByteAt (addU64 iEx (litU64 1))))
                                                  (exprAnd
                                                    (exprIsCont
                                                      (stringByteAt (addU64 iEx (litU64 2))))
                                                    (exprAnd
                                                      (exprIsCont
                                                        (stringByteAt (addU64 iEx (litU64 3))))
                                                      (exprSecond4Ok (stringByteAt iEx)
                                                        (stringByteAt (addU64 iEx (litU64 1))))))) =
                                              .ok false := by
                                            simpa [hinnerV] using hinner
                                          have hnone : scanAhead (bs.drop (start + 1)) = none := by
                                            have h := hmap₀
                                            rw [hcons1, hcons2, hcons3,
                                              scanAhead_utf8_4 c u1 u2 u3
                                                ((bs.drop (start + 1)).drop (j + 4)) hq hb hc
                                                ha hL1 hL2 hL3 hL4] at h
                                            simpa [hinnerV] using h
                                          exact Or.inr (scan_halts_badset bs start n m env hne hn64
                                            (Steps_trans huent1 (Steps_trans hent4
                                              (Steps_trans (steps_ite_true hb3T)
                                                (steps_ite_false hinnerF)))) hnone)
                                  | false =>
                                      have hb3F : evalCond env m
                                            (exprLtU64 (addU64 iEx (litU64 3)) nEx) = .ok false := by
                                        simpa [hb3] using hbnd3
                                      have hge : n ≤ i + 3 := by
                                        have h := of_decide_eq_false hb3
                                        omega
                                      have hl : ((bs.drop (start + 1)).drop (j + 1)).length < 3 := by
                                        rw [List.length_drop, htlen]
                                        omega
                                      have hnone : scanAhead (bs.drop (start + 1)) = none := by
                                        have h := hmap₀
                                        rw [scanAhead_utf8_4_truncated c
                                          ((bs.drop (start + 1)).drop (j + 1)) hl hq hb hc ha hL1
                                          hL2 hL3 hL4] at h
                                        simpa using h
                                      exact Or.inr (scan_halts_badset bs start n m env hne hn64
                                        (Steps_trans huent1 (Steps_trans hent4
                                          (steps_ite_false hb3F))) hnone)
                              | false =>
                                  have hL4F : evalCond env m (exprLtU8 (stringByteAt iEx) 0xF5) =
                                      .ok false := by
                                    simpa [hL4] using hL4ev
                                  have hnone : scanAhead (bs.drop (start + 1)) = none := by
                                    have h := hmap₀
                                    rw [scanAhead_utf8_bad_high c
                                      ((bs.drop (start + 1)).drop (j + 1)) hq hb hc ha hL1 hL2 hL3
                                      hL4] at h
                                    simpa using h
                                  exact Or.inr (scan_halts_badset bs start n m env hne hn64
                                    (Steps_trans huent1 (Steps.step (Step.iteFalse hL1F)
                                      (Steps.step (Step.iteFalse hL2F)
                                        (Steps.step (Step.iteFalse hL3F)
                                          (steps_ite_false hL4F))))) hnone)

theorem scan_exit (bs : List UInt8) (b o start n : Nat) (m₀ : Mem) :
    ∀ (env : Env) (m : Mem), scanInv bs b o start n m₀ env m →
      evalCond env m scanCond = .ok false →
      ∃ out, scanHaltsPost bs start m₀ out ∧ HaltFrom (finish env m scanK) out := by
  intro env m hI hcond
  rcases hI with ⟨hm, hlen, hstart, hn64, hn66, hblk, hbytes, i, bad, j, hp, hstarte, hne,
    hie, hbade, hb0, hile, hieq, hjle, hmap⟩
  have hc := eval_scan_cond env m i n bad (by omega) hn64 (by omega) hie hne hbade
  rw [hc] at hcond
  have hcf : (decide (i < n) && decide (bad = 0)) = false := Except.ok.inj hcond
  have hdec : decide (i < n) = false := by
    have hcf' := hcf
    rw [hb0] at hcf'
    simpa using hcf'
  have hin : i = n := by
    have hnot : ¬ i < n := by simpa using hdec
    omega
  have htail : (bs.drop (start + 1)).length = n - (start + 1) := by
    rw [List.length_drop, hlen]
  have hj : j = (bs.drop (start + 1)).length := by omega
  have hnone : scanAhead (bs.drop (start + 1)) = none := by
    rw [hmap, hj, List.drop_length]
    rfl
  have hbadE : env "bad" = some (.int 0) := by simpa [hb0] using hbade
  have hfin : HaltFrom (finish env m scanK) (.ret (.int 0) m₀) := by
    refine HaltFrom.step (s := ⟨env, m, scanFinalIf, .stop⟩) ?_
    rw [← hm]
    exact steps_final_refuse env m 0 (by decide) hbadE (by decide)
  exact ⟨.ret (.int 0) m₀, Or.inr ⟨hnone, rfl⟩, hfin⟩

theorem scan_fault (bs : List UInt8) (b o start n : Nat) (m₀ : Mem) :
    ∀ (env : Env) (m : Mem) (f : Fault), scanInv bs b o start n m₀ env m →
      evalCond env m scanCond = .error f → scanHaltsPost bs start m₀ (.fault f) := by
  intro env m f hI herr
  rcases hI with ⟨hm, hlen, hstart, hn64, hn66, hblk, hbytes, i, bad, j, hp, hstarte, hne,
    hie, hbade, hb0, hile, hieq, hjle, hmap⟩
  obtain ⟨bb, hbb⟩ := eval_scan_cond_total env m i n bad hie hne hbade
  rw [hbb] at herr
  simp at herr

theorem scanString_totalCorrect (bs : List UInt8) :
    SatisfiesTotal scanStringFunc (scanContract bs) := by
  intro args m hpre
  rcases hpre with ⟨b, o, start, n, hargs, hlen, hstart, hn64, hn66, hblk, hbytes, hq⟩
  subst hargs
  have hstart1 : start + 1 < 2 ^ 64 := by omega
  have hinit : scanInv bs b o start n m (scanStartEnv b o start n) m :=
    scanInv_init bs b o start n m ⟨b, o, start, n, rfl, hlen, hstart, hn64, hn66, hblk, hbytes, hq⟩
  have hres := while_rule (c := scanCond) (body := scanBody) (k := scanK)
    (I := scanInv bs b o start n m) (V := scanVar) (P := scanHaltsPost bs start m)
    hinit (scan_step bs b o start n m) (scan_exit bs b o start n m)
    (scan_fault bs b o start n m)
  obtain ⟨out, hP, hH⟩ := hres
  have hH0 : HaltsTo (initState scanStringFunc
      [.ptr b o, .int (start : Int), .int (n : Int)] m) out :=
    Steps.sound (steps_entry b o start n m hstart1) hH
  rcases hP with ⟨k, hk, rfl⟩ | ⟨hk, rfl⟩
  · exact ⟨.int ((start + 1 + k : Nat) : Int), m, hH0,
      ⟨b, o, start, n, rfl, hlen, Or.inl ⟨k, hk, rfl, rfl⟩⟩⟩
  · exact ⟨.int 0, m, hH0, ⟨b, o, start, n, rfl, hlen, Or.inr ⟨hk, rfl, rfl⟩⟩⟩

theorem scan_refuse_unterminated (bs : List UInt8) (b o start n : Nat) (m₀ : Mem)
    (env : Env) (m : Mem) (hI : scanInv bs b o start n m₀ env m)
    (hi : env "i" = some (.int (n : Int))) :
    HaltsTo ⟨env, m, .while scanCond scanBody, scanK⟩ (.ret (.int 0) m) := by
  rcases hI with ⟨hm, hlen, hstart, hn64, hn66, hblk, hbytes, i, bad, j, hp, hstarte, hne,
    hie, hbade, hb0, hile, hieq, hjle, hmap⟩
  have hii : i = n := by
    have h := hi
    rw [hie] at h
    have heq : (i : Int) = (n : Int) := by
      simpa using (Option.some.inj h)
    exact_mod_cast heq
  have hcond : evalCond env m scanCond = .ok false := by
    have hc := eval_scan_cond env m i n bad (by omega) hn64 (by omega) hie hne hbade
    rw [hii] at hc
    simpa [hb0] using hc
  have hbadE : env "bad" = some (.int 0) := by simpa [hb0] using hbade
  refine HaltsTo.step (Step.whileEnter (Resume.loopFalse hcond (Resume.seq _ _ _ _))) ?_
  exact steps_final_refuse env m 0 (by decide) hbadE (by decide)

/-! ## Concrete witnesses -/

def memOf (bs : List UInt8) (cap : Nat) : Mem :=
  { blocks := fun b =>
      if b = 1 then
        some { size := cap,
               data := fun j => match bs[j]? with
                                | some x => .byte x
                                | none => .undef,
               writable := fun _ => true }
      else none,
    next := 2 }

theorem memOf_bytes (bs : List UInt8) (cap : Nat) (hcap : bs.length ≤ cap) :
    (Assertion.bytes 1 0 bs).holds (memOf bs cap) := by
  intro i hi
  have hlt : i < cap := by omega
  simp [memOf, Mem.cell?, hlt, List.getElem?_eq_getElem hi]

theorem memOf_pre (bs : List UInt8) (cap : Nat) (hcap : bs.length ≤ cap)
    (hlen : 0 < bs.length) (hq : bs[0]? = some 0x22)
    (h66 : bs.length + 6 < 2 ^ 64) :
    (scanContract bs).pre [.ptr 1 0, .int 0, .int (bs.length : Int)] (memOf bs cap) := by
  have h64 : bs.length < 2 ^ 64 := by omega
  refine ⟨1, 0, 0, bs.length, rfl, rfl, hlen, h64, h66, ?_,
    memOf_bytes bs cap hcap, hq⟩
  refine ⟨{ size := cap,
            data := fun j => match bs[j]? with
                             | some x => .byte x
                             | none => .undef,
            writable := fun _ => true }, ?_, ?_⟩
  · simp [memOf]
  · simpa using hcap

def acceptBytes : List UInt8 :=
  [0x22, 0x61, 0x5C, 0x6E, 0xC3, 0xA9, 0x22]

def escapeBadBytes : List UInt8 := [0x22, 0x61, 0x5C, 0x71]

def unterminatedBytes : List UInt8 := [0x22, 0x61, 0x62, 0x63]

theorem scanAhead_accept_example :
    scanAhead (acceptBytes.drop 1) = some 6 := by
  decide

theorem scanAhead_escape_refuse_example :
    scanAhead (escapeBadBytes.drop 1) = none := by
  decide

theorem scanAhead_unterminated_example :
    scanAhead (unterminatedBytes.drop 1) = none := by
  decide

theorem scan_accept_witness :
    HaltsTo (initState scanStringFunc [.ptr 1 0, .int 0, .int 7] (memOf acceptBytes 8))
      (.ret (.int 7) (memOf acceptBytes 8)) := by
  have hpre : (scanContract acceptBytes).pre [.ptr 1 0, .int 0, .int 7]
      (memOf acceptBytes 8) :=
    memOf_pre acceptBytes 8 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨v, m', hH, hpost⟩ :=
    scanString_totalCorrect acceptBytes [.ptr 1 0, .int 0, .int 7] (memOf acceptBytes 8) hpre
  rcases hpost with ⟨b', o', start', n', hargs, hlen, hdisj⟩
  have hargs' : (1 = b' ∧ 0 = o') ∧ (0 : Int) = (↑start' : Int) ∧ (7 : Int) = (↑n' : Int) := by
    simpa using hargs
  obtain ⟨⟨hb, ho⟩, hst, hn⟩ := hargs'
  have hstart' : start' = 0 := by exact_mod_cast hst.symm
  rw [hstart'] at hdisj
  have hspec : scanAhead (acceptBytes.drop 1) = some 6 := scanAhead_accept_example
  rcases hdisj with ⟨k, hk, hv, hm'⟩ | ⟨hk, hfloor⟩
  · rw [hspec] at hk
    have hk6 : k = 6 := by injection hk with h; omega
    subst hk6
    rw [hv, hm'] at hH
    exact hH
  · rw [hspec] at hk
    simp at hk

theorem scan_escape_refuse_witness :
    HaltsTo (initState scanStringFunc [.ptr 1 0, .int 0, .int 4] (memOf escapeBadBytes 8))
      (.ret (.int 0) (memOf escapeBadBytes 8)) := by
  have hpre : (scanContract escapeBadBytes).pre [.ptr 1 0, .int 0, .int 4]
      (memOf escapeBadBytes 8) :=
    memOf_pre escapeBadBytes 8 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨v, m', hH, hpost⟩ :=
    scanString_totalCorrect escapeBadBytes [.ptr 1 0, .int 0, .int 4]
      (memOf escapeBadBytes 8) hpre
  rcases hpost with ⟨b', o', start', n', hargs, hlen, hdisj⟩
  have hargs' : (1 = b' ∧ 0 = o') ∧ (0 : Int) = (↑start' : Int) ∧ (4 : Int) = (↑n' : Int) := by
    simpa using hargs
  obtain ⟨⟨hb, ho⟩, hst, hn⟩ := hargs'
  have hstart' : start' = 0 := by exact_mod_cast hst.symm
  rw [hstart'] at hdisj
  have hspec : scanAhead (escapeBadBytes.drop 1) = none := scanAhead_escape_refuse_example
  rcases hdisj with ⟨k, hk, hv, hm'⟩ | ⟨hk, hv, hm'⟩
  · rw [hspec] at hk
    simp at hk
  · rw [hv, hm'] at hH
    exact hH

theorem scan_unterminated_witness :
    HaltsTo (initState scanStringFunc [.ptr 1 0, .int 0, .int 4] (memOf unterminatedBytes 8))
      (.ret (.int 0) (memOf unterminatedBytes 8)) := by
  have hpre : (scanContract unterminatedBytes).pre [.ptr 1 0, .int 0, .int 4]
      (memOf unterminatedBytes 8) :=
    memOf_pre unterminatedBytes 8 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨v, m', hH, hpost⟩ :=
    scanString_totalCorrect unterminatedBytes [.ptr 1 0, .int 0, .int 4]
      (memOf unterminatedBytes 8) hpre
  rcases hpost with ⟨b', o', start', n', hargs, hlen, hdisj⟩
  have hargs' : (1 = b' ∧ 0 = o') ∧ (0 : Int) = (↑start' : Int) ∧ (4 : Int) = (↑n' : Int) := by
    simpa using hargs
  obtain ⟨⟨hb, ho⟩, hst, hn⟩ := hargs'
  have hstart' : start' = 0 := by exact_mod_cast hst.symm
  rw [hstart'] at hdisj
  have hspec : scanAhead (unterminatedBytes.drop 1) = none := scanAhead_unterminated_example
  rcases hdisj with ⟨k, hk, hv, hm'⟩ | ⟨hk, hv, hm'⟩
  · rw [hspec] at hk
    simp at hk
  · rw [hv, hm'] at hH
    exact hH

/-! ## Axiom report -/

#print axioms scanAhead_quote
#print axioms scanAhead_raw
#print axioms scanAhead_control
#print axioms scanAhead_escape_simple
#print axioms scanAhead_escape_bad
#print axioms scanAhead_escape_end
#print axioms scanAhead_unicode
#print axioms scanAhead_unicode_bad
#print axioms scanAhead_unicode_truncated
#print axioms scanAhead_utf8_2
#print axioms scanAhead_utf8_2_truncated
#print axioms scanAhead_utf8_3
#print axioms scanAhead_utf8_3_truncated
#print axioms scanAhead_utf8_4
#print axioms scanAhead_utf8_4_truncated
#print axioms scanAhead_utf8_bad_low
#print axioms scanAhead_utf8_bad_high
#print axioms Option.map_add_comp
#print axioms drop_eq_cons_drop
#print axioms eval_eq_u8
#print axioms eval_ne_u8
#print axioms eval_lt_u8
#print axioms eval_le_u8
#print axioms eval_le_u8_const
#print axioms eval_lt_u64
#print axioms eval_eq_u64
#print axioms eval_and
#print axioms eval_or
#print axioms eval_byte_at
#print axioms eval_add_u64
#print axioms int_mod_2_8
#print axioms int_mod_2_64
#print axioms eval_scan_cond
#print axioms eval_scan_cond_total
#print axioms scanInv_init
#print axioms steps_entry
#print axioms steps_final_accept
#print axioms steps_final_refuse
#print axioms scan_step
#print axioms scan_exit
#print axioms scan_fault
#print axioms scanString_totalCorrect
#print axioms scan_refuse_unterminated
#print axioms memOf_bytes
#print axioms memOf_pre
#print axioms scanAhead_accept_example
#print axioms scanAhead_escape_refuse_example
#print axioms scanAhead_unterminated_example
#print axioms scan_accept_witness
#print axioms scan_escape_refuse_witness
#print axioms scan_unterminated_witness
