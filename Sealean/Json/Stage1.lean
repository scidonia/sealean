/-
Stage-1 kernel contracts for the JSON producer: the classification masks, the
entry positions, the escape positions and the UTF-8 verdict contribution, as
named extern contracts over `Sealean.Kernel`, each with a proved
`Kernel.Satisfies`, bundled for the tape walk.

The four units are `kernel/json/s1_block.c`, `entry.c`, `escape.c` and `utf8.c`
at lean-llvm revision 649ec5b3c1e7a2072c5c17715ed41ffda6a07e2a; their
refinement proofs are `LeanLLVM/JSON/Refinement/JsonS1MasksSteps.lean`
(`s1_masks_refines`) and `JsonS1MasksIR.lean` (`s1_masks_decompose`),
`JsonEntrySteps.lean`
(`entry_pos8_refines`), `JsonB8Steps.lean` (`entry_b8_refines`),
`JsonEscapeListContract.lean` (`escape_positions_satisfies`) and
`JsonUtf8Steps.lean` (`utf8_stage_refines`). The specifications those theorems
refine are `JsonEntSpec.entryMask64`/`positionsOf`,
`JsonEscapeSpec.escapePositions`, `JsonUtf8Spec.klStage` and the C struct
`s1_masks {quote, delim, in_string, ws, backslash, ctl}` with carry
`s1_carry {esc_open, esc_ppar, im_carry}`. The citations are literals in this
file (see `leanllvmProvedRevision` and the `cite*` definitions): this repository
has no Lean-LLVM dependency and none is imported. What is not proved here is
that these Sealean definitions are equal to the Lean-LLVM ones; that equivalence
needs the dependency and is outside this item.

Each kernel's observable result is its output words packed sixty-four bits each,
low word first (`packWords`), and its frame is empty (`m' = m`).
-/

import Sealean.Core.Mem
import Sealean.Core.Stmt
import Sealean.Json.Contract

namespace Sealean.Json.Stage1

/-! ### Lane words and packing -/

/-- A lane mask: one bit per lane, in lane order. -/
abbrev Mask := List Bool

/-- A lane mask as its little-endian word: bit `i` is lane `i`. -/
def wordOf : Mask → Nat
  | [] => 0
  | b :: rest => (if b then 1 else 0) + 2 * wordOf rest

theorem wordOf_lt (mask : Mask) : wordOf mask < 2 ^ mask.length := by
  induction mask with
  | nil => simp [wordOf]
  | cons b rest ih =>
      simp only [wordOf, List.length_cons, Nat.pow_succ]
      split <;> omega

/-- A byte string as its little-endian natural number, one byte per eight bits. -/
def packBytes : Bytes → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * packBytes rest

theorem packBytes_lt (bs : Bytes) : packBytes bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [packBytes]
  | cons b rest ih =>
      simp only [packBytes, List.length_cons, Nat.pow_succ]
      have hb : b.toNat < 256 := b.toNat_lt
      have hP : packBytes rest + 1 ≤ 256 ^ rest.length := Nat.succ_le_of_lt ih
      have hmul : 256 * (packBytes rest + 1) ≤ 256 * 256 ^ rest.length :=
        Nat.mul_le_mul_left 256 hP
      calc
        b.toNat + 256 * packBytes rest < 256 + 256 * packBytes rest :=
          Nat.add_lt_add_right hb _
        _ = 256 * (packBytes rest + 1) := by omega
        _ ≤ 256 * 256 ^ rest.length := hmul
        _ = 256 ^ rest.length * 256 := by omega

/-- Byte `i` of a packed word is the digit a lane operand holds there. -/
theorem packBytes_digit (bs : Bytes) (i : Nat) :
    packBytes bs / 256 ^ i % 256 = (bs.getD i 0).toNat := by
  induction bs generalizing i with
  | nil => simp [packBytes]
  | cons b rest ih =>
      cases i with
      | zero =>
          simp [packBytes, Nat.mod_eq_of_lt b.toNat_lt]
      | succ i =>
          simp only [packBytes, Nat.pow_succ, List.getD_cons_succ]
          have hb : b.toNat < 256 := b.toNat_lt
          rw [Nat.mul_comm (256 ^ i) 256]
          rw [← Nat.div_div_eq_div_mul]
          rw [show b.toNat + 256 * packBytes rest = b.toNat + packBytes rest * 256 from by rw [Nat.mul_comm]]
          rw [Nat.add_mul_div_right _ _ (by decide : 0 < 256)]
          rw [Nat.div_eq_of_lt hb, Nat.zero_add]
          exact ih i

/-- The thirty-two bytes of a 256-bit lane operand, little-endian. -/
def decodeLane (x : Int) : List UInt8 :=
  (List.range 32).map fun i => UInt8.ofNat (x.toNat / 256 ^ i % 256)

theorem decodeLane_packBytes (bs : Bytes) (hlen : bs.length = 32) :
    decodeLane (packBytes bs : Int) = bs := by
  unfold decodeLane
  rw [Int.toNat_natCast]
  apply List.ext_getElem
  · simp [List.length_map, List.length_range, hlen]
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    rw [packBytes_digit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
    simp

/-- A block's sixty-four bytes: the two 256-bit lane operands. -/
def decodeBlock (lo hi : Int) : Bytes := decodeLane lo ++ decodeLane hi

theorem decodeBlock_packBytes (lo hi : Bytes) (hlo : lo.length = 32)
    (hhi : hi.length = 32) :
    decodeBlock (packBytes lo : Int) (packBytes hi : Int) = lo ++ hi := by
  unfold decodeBlock
  rw [decodeLane_packBytes lo hlo, decodeLane_packBytes hi hhi]

/-- A unit's output words as one integer, sixty-four bits each, low word first. -/
def packWords : List Nat → Int
  | [] => 0
  | w :: rest => (w : Int) + (2 : Int) ^ 64 * packWords rest

/-! ### Byte classes and the classifier -/

def isQuote (b : UInt8) : Bool := b == 0x22
def isBackslash (b : UInt8) : Bool := b == 0x5C
def isControl (b : UInt8) : Bool := decide (b < 0x20)
def isSpace (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D
def isDelim (b : UInt8) : Bool :=
  b == 0x2C || b == 0x3A || b == 0x5B || b == 0x5D || b == 0x7B || b == 0x7D

/-- The classifier's carry: a string is open, and the backslash run so far is
odd. The third C carry word `im_carry` is derived from `opened`. -/
structure ClassCarry where
  opened : Bool
  oddRun : Bool

/-- The carry after one byte. A quote inside a string closes it, outside opens
it; a backslash toggles the run parity; any other byte clears the parity. The
escape rule does not consult the string state. -/
def ClassCarry.step (c : ClassCarry) (b : UInt8) : ClassCarry :=
  if isBackslash b then { c with oddRun := !c.oddRun }
  else if isQuote b then
    if c.oddRun then { c with oddRun := false }
    else { opened := !c.opened, oddRun := false }
  else { c with oddRun := false }

/-- One lane's six mask bits. -/
structure LaneMask where
  quote : Bool
  delim : Bool
  inString : Bool
  ws : Bool
  backslash : Bool
  ctl : Bool

/-- The six bits a lane contributes under the carry it is entered with. -/
def laneMask (c : ClassCarry) (b : UInt8) : LaneMask where
  quote := isQuote b && !c.oddRun
  delim := isDelim b && !c.opened
  inString := c.opened
  ws := isSpace b
  backslash := isBackslash b
  ctl := isControl b

/-- A block's six lane masks. -/
structure BlockMasks where
  quote : Mask
  delim : Mask
  inString : Mask
  ws : Mask
  backslash : Mask
  ctl : Mask

/-- The six masks of a byte run, lane by lane, with the carry it leaves. -/
def classifyBlock (c : ClassCarry) (block : Bytes) : BlockMasks × ClassCarry :=
  block.foldl
    (fun (acc : BlockMasks × ClassCarry) b =>
      let m := laneMask acc.2 b
      ({ quote := acc.1.quote ++ [m.quote]
         delim := acc.1.delim ++ [m.delim]
         inString := acc.1.inString ++ [m.inString]
         ws := acc.1.ws ++ [m.ws]
         backslash := acc.1.backslash ++ [m.backslash]
         ctl := acc.1.ctl ++ [m.ctl] }, acc.2.step b))
    ({ quote := [], delim := [], inString := [], ws := [], backslash := [], ctl := [] }, c)

/-! ### Block-mask unit -/

/-- The unit's nine output words: the six masks, then the carry it leaves as
`(esc_open, esc_ppar, im_carry)` — the C `s1_masks` then `s1_carry` layout. -/
def masksOut (block : Bytes) (c : ClassCarry) : List Nat :=
  let r := classifyBlock c block
  [ wordOf r.1.quote, wordOf r.1.delim, wordOf r.1.inString, wordOf r.1.ws
  , wordOf r.1.backslash, wordOf r.1.ctl
  , if r.2.opened then 1 else 0
  , if r.2.oddRun then 1 else 0
  , if r.2.opened then 2 ^ 64 - 1 else 0 ]

/-- The block-mask unit's decoded arguments. -/
structure MasksArgs where
  block : Bytes
  carry : ClassCarry

def masksArgs? (args : List Val) : Option MasksArgs :=
  match args with
  | [.int lo, .int hi, .int opened, .int oddRun] =>
      if 0 ≤ lo ∧ lo < (2 : Int) ^ 256 ∧ 0 ≤ hi ∧ hi < (2 : Int) ^ 256 ∧
          (opened = 0 ∨ opened = 1) ∧ (oddRun = 0 ∨ oddRun = 1) then
        some { block := decodeBlock lo hi
             , carry := { opened := decide (opened = 1), oddRun := decide (oddRun = 1) } }
      else none
  | _ => none

def masksPre (args : List Val) (_ : Mem) : Bool :=
  match masksArgs? args with
  | some _ => true
  | none => false

def masksExec (args : List Val) (m : Mem) : KernelOutcome :=
  match masksArgs? args with
  | some a => .ok (.int (packWords (masksOut a.block a.carry))) m
  | none => .fault .undefinedValue

def masksPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  match masksArgs? args with
  | some a => v = .int (packWords (masksOut a.block a.carry)) ∧ m' = m
  | none => False

def masksKernel : Kernel where
  name := "s1_block"
  pre := masksPre
  exec := masksExec
  post := masksPost

theorem masksKernel_satisfies : Kernel.Satisfies masksKernel := by
  intro args m hpre
  dsimp [masksKernel, masksPre] at hpre
  cases h : masksArgs? args with
  | none => simp [h] at hpre
  | some a =>
      exact ⟨.int (packWords (masksOut a.block a.carry)), m,
        by simp [masksKernel, masksExec, h], by simp [masksKernel, masksPost, h]⟩

def masksVerified : VerifiedKernel := ⟨masksKernel, masksKernel_satisfies⟩

/-! ### Entry positions -/

/-- A mask intersection over the left operand's length. -/
def maskAnd (a b : Mask) : Mask :=
  (List.range a.length).map fun i => a.getD i false && b.getD i false

/-- The lanes below a block's window length: the entry unit's `lim` mask. -/
def limitMask (lim : Nat) : Mask := (List.range 64).map fun i => decide (i < lim)

/-- A mask's set lanes as positions from a block base, in increasing order. -/
def positionsOf (mask : Mask) (base : Nat) : List Nat :=
  ((List.range mask.length).filter fun i => mask.getD i false).map fun i => base + i

/-- The scalar word: the complement of the quote, delimiter, in-string and
whitespace words. -/
def scalarMask (bm : BlockMasks) : Mask :=
  (List.range bm.quote.length).map fun i =>
    !(bm.quote.getD i false || bm.delim.getD i false ||
      bm.inString.getD i false || bm.ws.getD i false)

/-- `S & ~((S << 1) | prevS)`: a scalar lane whose predecessor is not scalar. -/
def runStarts (s : Mask) (prevS : Bool) : Mask :=
  (List.range s.length).map fun i =>
    s.getD i false && !(if i = 0 then prevS else s.getD (i - 1) false)

/-- A block's entry word: unescaped quotes, delimiters outside strings, and
every scalar run start. -/
def entryMask (bm : BlockMasks) (prevS : Bool) : Mask :=
  (List.range bm.quote.length).map fun i =>
    bm.quote.getD i false ||
      (bm.delim.getD i false && !bm.inString.getD i false) ||
      (runStarts (scalarMask bm) prevS).getD i false

/-- A block's entry positions: its entry word, cut at the window's length, at
the block's base. -/
def entryPositionsOf (c : ClassCarry) (block : Bytes) (blk0 prevS lim : Nat) : List Nat :=
  let bm := (classifyBlock c block).1
  positionsOf (maskAnd (entryMask bm (decide (prevS ≠ 0))) (limitMask lim)) (blk0 * 64)

/-- The entry unit's decoded arguments. -/
structure EntryArgs where
  block : Bytes
  carry : ClassCarry
  blk0 : Nat
  prevS : Nat
  lim : Nat

def entryArgs? (args : List Val) : Option EntryArgs :=
  match args with
  | [.int lo, .int hi, .int opened, .int oddRun, .int blk0, .int prevS, .int lim] =>
      if 0 ≤ lo ∧ lo < (2 : Int) ^ 256 ∧ 0 ≤ hi ∧ hi < (2 : Int) ^ 256 ∧
          (opened = 0 ∨ opened = 1) ∧ (oddRun = 0 ∨ oddRun = 1) ∧
          0 ≤ blk0 ∧ (prevS = 0 ∨ prevS = 1) ∧ 0 ≤ lim ∧ lim ≤ 64 then
        some { block := decodeBlock lo hi
             , carry := { opened := decide (opened = 1), oddRun := decide (oddRun = 1) }
             , blk0 := blk0.toNat, prevS := prevS.toNat, lim := lim.toNat }
      else none
  | _ => none

def entryPre (args : List Val) (_ : Mem) : Bool :=
  match entryArgs? args with
  | some _ => true
  | none => false

def entryExec (args : List Val) (m : Mem) : KernelOutcome :=
  match entryArgs? args with
  | some a => .ok (.int (packWords (entryPositionsOf a.carry a.block a.blk0 a.prevS a.lim))) m
  | none => .fault .undefinedValue

def entryPost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  match entryArgs? args with
  | some a =>
      v = .int (packWords (entryPositionsOf a.carry a.block a.blk0 a.prevS a.lim)) ∧ m' = m
  | none => False

/-- The entry unit's mask-word interface. `leanllvm_json_entry_pos8` takes the
block's mask words; this kernel takes the block's bytes and recomputes the same
word with `classifyBlock`, which is the argument set the walk holds. -/
def entryKernel : Kernel where
  name := "s1_entry"
  pre := entryPre
  exec := entryExec
  post := entryPost

theorem entryKernel_satisfies : Kernel.Satisfies entryKernel := by
  intro args m hpre
  dsimp [entryKernel, entryPre] at hpre
  cases h : entryArgs? args with
  | none => simp [h] at hpre
  | some a =>
      exact ⟨.int (packWords (entryPositionsOf a.carry a.block a.blk0 a.prevS a.lim)), m,
        by simp [entryKernel, entryExec, h],
        by simp [entryKernel, entryPost, h]⟩

def entryVerified : VerifiedKernel := ⟨entryKernel, entryKernel_satisfies⟩

/-! ### Escape positions -/

/-- The escape lanes: inside a string, a control byte or the first backslash of
a run. -/
def escapeMask (c : ClassCarry) (block : Bytes) : Mask :=
  (block.foldl
    (fun (acc : Mask × ClassCarry) b =>
      let hit := acc.2.opened && (isControl b || (isBackslash b && !acc.2.oddRun))
      (acc.1 ++ [hit], acc.2.step b))
    ([], c)).1

/-- A block's escape positions: the escape lanes at the block's base, cut at the
window's length. -/
def escapePositionsOf (c : ClassCarry) (block : Bytes) (blk0 lim : Nat) : List Nat :=
  positionsOf (maskAnd (escapeMask c block) (limitMask lim)) (blk0 * 64)

/-- The escape unit's decoded arguments. -/
structure EscapeArgs where
  block : Bytes
  carry : ClassCarry
  blk0 : Nat
  lim : Nat

def escapeArgs? (args : List Val) : Option EscapeArgs :=
  match args with
  | [.int lo, .int hi, .int opened, .int oddRun, .int blk0, .int lim] =>
      if 0 ≤ lo ∧ lo < (2 : Int) ^ 256 ∧ 0 ≤ hi ∧ hi < (2 : Int) ^ 256 ∧
          (opened = 0 ∨ opened = 1) ∧ (oddRun = 0 ∨ oddRun = 1) ∧
          0 ≤ blk0 ∧ 0 ≤ lim ∧ lim ≤ 64 then
        some { block := decodeBlock lo hi
             , carry := { opened := decide (opened = 1), oddRun := decide (oddRun = 1) }
             , blk0 := blk0.toNat, lim := lim.toNat }
      else none
  | _ => none

def escapePre (args : List Val) (_ : Mem) : Bool :=
  match escapeArgs? args with
  | some _ => true
  | none => false

def escapeExec (args : List Val) (m : Mem) : KernelOutcome :=
  match escapeArgs? args with
  | some a => .ok (.int (packWords (escapePositionsOf a.carry a.block a.blk0 a.lim))) m
  | none => .fault .undefinedValue

def escapePost (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  match escapeArgs? args with
  | some a =>
      v = .int (packWords (escapePositionsOf a.carry a.block a.blk0 a.lim)) ∧ m' = m
  | none => False

/-- The escape-list unit. `leanllvm_json_escape_list` takes the classifier's
three words; this kernel takes the block's bytes and recomputes them. -/
def escapeKernel : Kernel where
  name := "s1_escape_list"
  pre := escapePre
  exec := escapeExec
  post := escapePost

theorem escapeKernel_satisfies : Kernel.Satisfies escapeKernel := by
  intro args m hpre
  dsimp [escapeKernel, escapePre] at hpre
  cases h : escapeArgs? args with
  | none => simp [h] at hpre
  | some a =>
      exact ⟨.int (packWords (escapePositionsOf a.carry a.block a.blk0 a.lim)), m,
        by simp [escapeKernel, escapeExec, h],
        by simp [escapeKernel, escapePost, h]⟩

def escapeVerified : VerifiedKernel := ⟨escapeKernel, escapeKernel_satisfies⟩

/-! ### UTF-8 verdict -/

/-- `UTF8-tail`: `0x80..0xBF`. -/
def isCont (b : UInt8) : Bool := decide (0x80 ≤ b ∧ b ≤ 0xBF)

/-- The continuation range a lead's first continuation must fall in: RFC 3629's
restrictions for `E0`, `ED`, `F0` and `F4`. -/
def firstCont (lead : UInt8) : UInt8 × UInt8 :=
  if lead == 0xE0 then (0xA0, 0xBF)
  else if lead == 0xED then (0x80, 0x9F)
  else if lead == 0xF0 then (0x90, 0xBF)
  else if lead == 0xF4 then (0x80, 0x8F)
  else (0x80, 0xBF)

/-- The scan state: continuations still required, the lead byte, and whether the
next byte is that character's first continuation. -/
structure Utf8State where
  need : Nat
  lead : UInt8
  first : Bool

/-- The entry state: nothing required, outside a character. -/
def Utf8State.entry : Utf8State := { need := 0, lead := 0, first := false }

/-- One byte's step; `none` is a local error. -/
def utf8Step (st : Utf8State) (b : UInt8) : Option Utf8State :=
  if st.need = 0 then
    if b < 0x80 then some { need := 0, lead := 0, first := false }
    else if 0xC2 ≤ b ∧ b ≤ 0xDF then some { need := 1, lead := b, first := true }
    else if 0xE0 ≤ b ∧ b ≤ 0xEF then some { need := 2, lead := b, first := true }
    else if 0xF0 ≤ b ∧ b ≤ 0xF4 then some { need := 3, lead := b, first := true }
    else none
  else if st.first then
    let lh := firstCont st.lead
    if lh.1 ≤ b ∧ b ≤ lh.2 then
      some { need := st.need - 1, lead := st.lead, first := false }
    else none
  else if isCont b then some { st with need := st.need - 1 }
  else none

/-- The scan of a byte string from a state; `none` if any byte is a local
error. -/
def utf8Scan (st : Utf8State) (bs : Bytes) : Option Utf8State :=
  bs.foldl (fun acc b => acc.bind fun s => utf8Step s b) (some st)

/-- A scan splits at a concatenation: the block loop is the document scan. -/
theorem utf8Scan_append (st : Utf8State) (a b : Bytes) :
    utf8Scan st (a ++ b) = (utf8Scan st a).bind (fun s => utf8Scan s b) := by
  have hnone : ∀ l : Bytes,
      l.foldl (fun acc b => acc.bind fun s => utf8Step s b) none = none := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih => simp [List.foldl, ih]
  have happend : ∀ (o : Option Utf8State) (a b : Bytes),
      (a ++ b).foldl (fun acc b => acc.bind fun s => utf8Step s b) o =
        (a.foldl (fun acc b => acc.bind fun s => utf8Step s b) o).bind
          (fun s => b.foldl (fun acc b => acc.bind fun s => utf8Step s b) (some s)) := by
    intro o a b
    induction a generalizing o with
    | nil =>
        cases o with
        | none => exact hnone b
        | some s => simp
    | cons x xs ih =>
        simp only [List.cons_append, List.foldl_cons]
        rw [ih]
  unfold utf8Scan
  exact happend (some st) a b

/-- Whether any byte of a byte string has its high bit set: the unit's skip
gate. -/
def anyHi (bs : Bytes) : Bool := bs.any fun b => decide (0x80 ≤ b)

/-- The UTF-8 verdict of a document: no local error, and the scan finishes on a
character boundary. -/
def utf8Verdict (bs : Bytes) : Bool :=
  match utf8Scan Utf8State.entry bs with
  | some st => st.need == 0
  | none => false

/-- The UTF-8 unit's two output words: the document verdict as 0 or 1, and the
ASCII gate word the caller's skip takes. -/
def utf8Out (bs : Bytes) : List Nat :=
  [ if utf8Verdict bs then 0 else 1, if anyHi bs then 1 else 0 ]

/-- A byte-valued argument as a byte; `none` for any other value. -/
def valByte? : Val → Option UInt8
  | .int n => if 0 ≤ n ∧ n < 256 then some (UInt8.ofNat n.toNat) else none
  | _ => none

/-- A document crossing the extern boundary: one byte-valued argument per byte. -/
def utf8Args? : List Val → Option Bytes
  | [] => some []
  | a :: rest =>
      match valByte? a, utf8Args? rest with
      | some b, some bs => some (b :: bs)
      | _, _ => none

def utf8Pre (args : List Val) (_ : Mem) : Bool :=
  match utf8Args? args with
  | some bs => decide (bs.length < 2 ^ 63)
  | none => false

def utf8Exec (args : List Val) (m : Mem) : KernelOutcome :=
  match utf8Args? args with
  | some bs => .ok (.int (packWords (utf8Out bs))) m
  | none => .fault .undefinedValue

def utf8Post (args : List Val) (m : Mem) (v : Val) (m' : Mem) : Prop :=
  match utf8Args? args with
  | some bs => v = .int (packWords (utf8Out bs)) ∧ m' = m
  | none => False

/-- The UTF-8 validity unit. `leanllvm_json_utf8` takes the document pointer, its
length and the gate switch, and returns the accumulated error word; this kernel
takes the document as one byte-valued argument per byte and returns the verdict
word and the gate word. `ungated` is not an argument, because the verdict does
not depend on it (upstream's gate lemma). -/
def utf8Kernel : Kernel where
  name := "s1_utf8"
  pre := utf8Pre
  exec := utf8Exec
  post := utf8Post

theorem utf8Kernel_satisfies : Kernel.Satisfies utf8Kernel := by
  intro args m hpre
  dsimp [utf8Kernel, utf8Pre] at hpre
  cases h : utf8Args? args with
  | none => simp [h] at hpre
  | some bs =>
      exact ⟨.int (packWords (utf8Out bs)), m,
        by simp [utf8Kernel, utf8Exec, h],
        by simp [utf8Kernel, utf8Post, h]⟩

def utf8Verified : VerifiedKernel := ⟨utf8Kernel, utf8Kernel_satisfies⟩

/-! ### Document-level stage facts -/

/-- The number of sixty-four-byte windows a document occupies. -/
def blockCount (bs : Bytes) : Nat := (bs.length + 63) / 64

/-- A window of the document, zero past its end. -/
def blockAt (bs : Bytes) (i : Nat) : Bytes :=
  (List.range 64).map fun k => bs.getD (64 * i + k) 0x00

/-- The document's entry positions: each block's entry word at its base, with the
classifier carry and the previous block's top scalar lane threaded. -/
def entryPositions (bs : Bytes) : List Nat :=
  ((List.range (blockCount bs)).foldl
    (fun (st : ClassCarry × Nat × List Nat) i =>
      let blk := blockAt bs i
      let r := classifyBlock st.1 blk
      (r.2, (if (scalarMask r.1).getD 63 false then 1 else 0),
        st.2.2 ++ entryPositionsOf st.1 blk i st.2.1 (bs.length - 64 * i)))
    ({ opened := false, oddRun := false }, 0, [])).2.2

/-- The document's escape positions, block by block. -/
def stagedEscapes (bs : Bytes) : List Nat :=
  ((List.range (blockCount bs)).foldl
    (fun (st : ClassCarry × List Nat) i =>
      let blk := blockAt bs i
      ((classifyBlock st.1 blk).2, st.2 ++ escapePositionsOf st.1 blk i (bs.length - 64 * i)))
    ({ opened := false, oddRun := false }, [])).2

/-! ### The walk-facing conjunction -/

/-- A kernel's output contract: under its precondition it returns exactly the
named output words, packed, and leaves the heap unchanged. -/
def OutputContract (kd : Kernel) (wordsOf : List Val → List Nat) : Prop :=
  ∀ args m, kd.pre args m = true →
    ∃ v m', kd.exec args m = .ok v m' ∧ v = .int (packWords (wordsOf args)) ∧ m' = m

def masksWordsOf (args : List Val) : List Nat :=
  match masksArgs? args with
  | some a => masksOut a.block a.carry
  | none => []

def entryWordsOf (args : List Val) : List Nat :=
  match entryArgs? args with
  | some a => entryPositionsOf a.carry a.block a.blk0 a.prevS a.lim
  | none => []

def escapeWordsOf (args : List Val) : List Nat :=
  match escapeArgs? args with
  | some a => escapePositionsOf a.carry a.block a.blk0 a.lim
  | none => []

def utf8WordsOf (args : List Val) : List Nat :=
  match utf8Args? args with
  | some bs => utf8Out bs
  | none => []

theorem masksOutputContract : OutputContract masksKernel masksWordsOf := by
  intro args m hpre
  cases h : masksArgs? args with
  | none =>
      dsimp [masksKernel, masksPre] at hpre
      simp [h] at hpre
  | some a =>
      obtain ⟨v, m', hexec, hpost⟩ := masksKernel_satisfies args m (by
        dsimp [masksKernel, masksPre]; simp [h])
      simp only [masksKernel, masksPost, h] at hpost
      have hw : masksWordsOf args = masksOut a.block a.carry := by simp [masksWordsOf, h]
      refine ⟨v, m', hexec, ?_, ?_⟩
      · rw [hw]; exact hpost.1
      · exact hpost.2

theorem entryOutputContract : OutputContract entryKernel entryWordsOf := by
  intro args m hpre
  cases h : entryArgs? args with
  | none =>
      dsimp [entryKernel, entryPre] at hpre
      simp [h] at hpre
  | some a =>
      obtain ⟨v, m', hexec, hpost⟩ := entryKernel_satisfies args m (by
        dsimp [entryKernel, entryPre]; simp [h])
      simp only [entryKernel, entryPost, h] at hpost
      have hw : entryWordsOf args = entryPositionsOf a.carry a.block a.blk0 a.prevS a.lim := by
        simp [entryWordsOf, h]
      refine ⟨v, m', hexec, ?_, ?_⟩
      · rw [hw]; exact hpost.1
      · exact hpost.2

theorem escapeOutputContract : OutputContract escapeKernel escapeWordsOf := by
  intro args m hpre
  cases h : escapeArgs? args with
  | none =>
      dsimp [escapeKernel, escapePre] at hpre
      simp [h] at hpre
  | some a =>
      obtain ⟨v, m', hexec, hpost⟩ := escapeKernel_satisfies args m (by
        dsimp [escapeKernel, escapePre]; simp [h])
      simp only [escapeKernel, escapePost, h] at hpost
      have hw : escapeWordsOf args = escapePositionsOf a.carry a.block a.blk0 a.lim := by
        simp [escapeWordsOf, h]
      refine ⟨v, m', hexec, ?_, ?_⟩
      · rw [hw]; exact hpost.1
      · exact hpost.2

theorem utf8OutputContract : OutputContract utf8Kernel utf8WordsOf := by
  intro args m hpre
  cases h : utf8Args? args with
  | none =>
      dsimp [utf8Kernel, utf8Pre] at hpre
      simp [h] at hpre
  | some bs =>
      have hpre' : utf8Pre args m = true := by simpa [utf8Kernel] using hpre
      obtain ⟨v, m', hexec, hpost⟩ := utf8Kernel_satisfies args m hpre'
      simp only [utf8Kernel, utf8Post, h] at hpost
      have hw : utf8WordsOf args = utf8Out bs := by simp [utf8WordsOf, h]
      refine ⟨v, m', hexec, ?_, ?_⟩
      · rw [hw]; exact hpost.1
      · exact hpost.2

/-- The four stage-1 units, each verified, each with its output contract. The
tape walk consumes this record: `sound` gives a result from a precondition and
the `*Contract` fields name the words it returns. -/
structure Stage1 where
  masks : VerifiedKernel
  entry : VerifiedKernel
  escapes : VerifiedKernel
  utf8 : VerifiedKernel
  masksContract : OutputContract masks.kernel masksWordsOf
  entryContract : OutputContract entry.kernel entryWordsOf
  escapeContract : OutputContract escapes.kernel escapeWordsOf
  utf8Contract : OutputContract utf8.kernel utf8WordsOf

def stage1 : Stage1 :=
  { masks := masksVerified
    entry := entryVerified
    escapes := escapeVerified
    utf8 := utf8Verified
    masksContract := masksOutputContract
    entryContract := entryOutputContract
    escapeContract := escapeOutputContract
    utf8Contract := utf8OutputContract }

@[simp] theorem stage1_masks_pre : stage1.masks.kernel.pre = masksPre := rfl
@[simp] theorem stage1_masks_post : stage1.masks.kernel.post = masksPost := rfl
@[simp] theorem stage1_entry_pre : stage1.entry.kernel.pre = entryPre := rfl
@[simp] theorem stage1_entry_post : stage1.entry.kernel.post = entryPost := rfl
@[simp] theorem stage1_escapes_pre : stage1.escapes.kernel.pre = escapePre := rfl
@[simp] theorem stage1_escapes_post : stage1.escapes.kernel.post = escapePost := rfl
@[simp] theorem stage1_utf8_pre : stage1.utf8.kernel.pre = utf8Pre := rfl
@[simp] theorem stage1_utf8_post : stage1.utf8.kernel.post = utf8Post := rfl

/-! ### Lean-LLVM pins and unit-specification citations -/

/-- The lean-llvm revision whose stage-1 unit refinements these contracts are
pinned to: the last revision carrying the measured flat lane
(`experiments/json-bench/build.sh`'s default `LEAN_LLVM_REV`, and the revision
`docs/json-correctness.md` records as proving the producer model). -/
def leanllvmProvedRevision : String := "649ec5b3c1e7a2072c5c17715ed41ffda6a07e2a"

/-- The lean-llvm revision inspected for the missing native entry: the recorded
verdict notes `LeanLLVM/JSON/Refinement/NativeEntry.lean` is absent there. -/
def leanllvmInspectedRevision : String := "1e416300d10920864f3fdaac707366ae7d413187"

def citeMasksRefines : String :=
  "LeanLLVM/JSON/Refinement/JsonS1MasksSteps.lean:s1_masks_refines"
def citeMasksDecompose : String :=
  "LeanLLVM/JSON/Refinement/JsonS1MasksIR.lean:s1_masks_decompose"
def citeMasksStruct : String :=
  "kernel/json/README.md:s1_masks {quote, delim, in_string, ws, backslash, ctl}"
def citeEntryMask : String :=
  "LeanLLVM/JSON/Refinement/JsonEntSpec.lean:entryMask64, positionsOf"
def citeEntryPos8 : String :=
  "LeanLLVM/JSON/Refinement/JsonEntrySteps.lean:entry_pos8_refines"
def citeEntryB8 : String :=
  "LeanLLVM/JSON/Refinement/JsonB8Steps.lean:entry_b8_refines"
def citeEscapeSpec : String :=
  "LeanLLVM/JSON/Refinement/JsonEscapeSpec.lean:escapePositions"
def citeEscapePost : String :=
  "LeanLLVM/JSON/Refinement/JsonEscapeSteps.lean:escapePositionsPost"
def citeEscapeContract : String :=
  "LeanLLVM/JSON/Refinement/JsonEscapeListContract.lean:escape_positions_satisfies"
def citeUtf8Spec : String :=
  "LeanLLVM/JSON/Refinement/JsonUtf8Spec.lean:klStage"
def citeUtf8Steps : String :=
  "LeanLLVM/JSON/Refinement/JsonUtf8Steps.lean:utf8_stage_refines"
def citeCUnits : String :=
  "kernel/json/{s1_block,entry,escape,utf8}.c at 649ec5b"

#guard leanllvmProvedRevision.length == 40
#guard leanllvmInspectedRevision.length == 40

/-! ### Non-triviality witnesses -/

/-- The mask precondition is satisfiable. -/
theorem masksPre_satisfiable :
    masksPre [.int 0, .int 0, .int 0, .int 0] Mem.empty = true := by
  decide

/-- An all-zero block: every lane is a control byte and nothing else. -/
theorem masksOut_zeros :
    masksOut (List.replicate 64 0x00) { opened := false, oddRun := false } =
      [0, 0, 0, 0, 0, 2 ^ 64 - 1, 0, 0, 0] := by
  decide

/-- An opening quote: lane 0 is an unescaped quote and lanes 1-63 are in the
string, so the in-string word has bits 1-63 set (`2 ^ 64 - 2`). The carry leaves
the string open, and the final `im_carry` word is all ones. -/
theorem masksOut_quote :
    masksOut (0x22 :: List.replicate 63 0x00) { opened := false, oddRun := false } =
      [1, 0, 2 ^ 64 - 2, 0, 0, 2 ^ 64 - 2, 1, 0, 2 ^ 64 - 1] := by
  decide

/-- The mask unit on the all-zero block returns the nine-word packing and leaves
the heap unchanged. -/
theorem masksKernel_zeros :
    masksKernel.exec [.int 0, .int 0, .int 0, .int 0] Mem.empty =
      .ok (.int (packWords [0, 0, 0, 0, 0, 2 ^ 64 - 1, 0, 0, 0])) Mem.empty := by
  rfl

/-- The mask postcondition is not `True`: the all-zero block's value fails it. -/
theorem masksPost_discriminates :
    ¬ masksPost [.int 0, .int 0, .int 0, .int 0] Mem.empty (.int 0) Mem.empty := by
  intro h
  simp [masksPost, masksArgs?, decodeBlock, decodeLane] at h
  have hval : masksOut (List.map (fun i => 0) (List.range 32) ++ List.map (fun i => 0) (List.range 32))
      { opened := false, oddRun := false } =
      [0, 0, 0, 0, 0, 2 ^ 64 - 1, 0, 0, 0] := by rfl
  rw [hval] at h
  simp [packWords] at h

/-- `[` and `]` are a document's two entry positions. -/
theorem entryPositions_delims : entryPositions [0x5B, 0x5D] = [0, 1] := by
  decide

/-- The entry unit on the same two bytes returns the packed positions. -/
theorem entryKernel_delims :
    entryKernel.exec
        [.int (packBytes [0x5B, 0x5D] : Int), .int 0, .int 0, .int 0, .int 0, .int 0, .int 2]
        Mem.empty = .ok (.int (packWords [0, 1])) Mem.empty := by
  rfl

/-- A quote, a backslash, a byte inside the string and a closing quote: the
backslash is the document's one escape position. -/
theorem escapePositions_quote :
    escapePositionsOf { opened := false, oddRun := false }
        (0x22 :: 0x5C :: 0x6E :: 0x22 :: List.replicate 60 0x00) 0 4 = [1] := by
  decide

/-- The escape unit on the same block returns the packed position. -/
theorem escapeKernel_escape :
    escapeKernel.exec
        [.int (packBytes [0x22, 0x5C, 0x6E, 0x22] : Int), .int 0, .int 0, .int 0, .int 0, .int 4]
        Mem.empty = .ok (.int (packWords [1])) Mem.empty := by
  rfl

theorem utf8Verdict_ascii : utf8Verdict [0x41, 0x42] = true := by
  decide
theorem utf8Verdict_euro : utf8Verdict [0xE2, 0x82, 0xAC] = true := by
  decide
theorem utf8Verdict_lone : utf8Verdict [0x80] = false := by
  decide
theorem utf8Verdict_overlong : utf8Verdict [0xC0, 0xAF] = false := by
  decide
theorem utf8Verdict_surrogate : utf8Verdict [0xED, 0xA0, 0x80] = false := by
  decide
theorem utf8Verdict_max : utf8Verdict [0xF4, 0x8F, 0xBF, 0xBF] = true := by
  decide

/-- The UTF-8 unit on a three-byte character: the document is valid, and the
gate word is set because a byte has its high bit set. -/
theorem utf8Kernel_euro :
    utf8Kernel.exec [.int 0xE2, .int 0x82, .int 0xAC] Mem.empty =
      .ok (.int (packWords [0, 1])) Mem.empty := by
  have hv := utf8Verdict_euro
  have hg : anyHi [0xE2, 0x82, 0xAC] = true := by decide
  simp [utf8Kernel, utf8Exec, utf8Args?, valByte?, utf8Out, hv, hg, packWords]

/-- The same unit on a lone continuation byte: the document is refused, so the
verdict word is 1 where the valid document's was 0. -/
theorem utf8Kernel_lone :
    utf8Kernel.exec [.int 0x80] Mem.empty =
      .ok (.int (packWords [1, 1])) Mem.empty := by
  have hv := utf8Verdict_lone
  have hg : anyHi [0x80] = true := by decide
  simp [utf8Kernel, utf8Exec, utf8Args?, valByte?, utf8Out, hv, hg, packWords]

/-! ### Axiom report

Every closed theorem in this module is checked to depend only on the axioms
`AGENTS.md` admits: `propext`, `Classical.choice` and `Quot.sound`. -/

#print axioms wordOf_lt
#print axioms packBytes_lt
#print axioms packBytes_digit
#print axioms decodeLane_packBytes
#print axioms decodeBlock_packBytes
#print axioms masksKernel_satisfies
#print axioms entryKernel_satisfies
#print axioms escapeKernel_satisfies
#print axioms utf8Scan_append
#print axioms utf8Kernel_satisfies
#print axioms masksOutputContract
#print axioms entryOutputContract
#print axioms escapeOutputContract
#print axioms utf8OutputContract
#print axioms stage1_masks_pre
#print axioms stage1_masks_post
#print axioms stage1_entry_pre
#print axioms stage1_entry_post
#print axioms stage1_escapes_pre
#print axioms stage1_escapes_post
#print axioms stage1_utf8_pre
#print axioms stage1_utf8_post
#print axioms masksPre_satisfiable
#print axioms masksOut_zeros
#print axioms masksOut_quote
#print axioms masksKernel_zeros
#print axioms masksPost_discriminates
#print axioms entryPositions_delims
#print axioms entryKernel_delims
#print axioms escapePositions_quote
#print axioms escapeKernel_escape
#print axioms utf8Verdict_ascii
#print axioms utf8Verdict_euro
#print axioms utf8Verdict_lone
#print axioms utf8Verdict_overlong
#print axioms utf8Verdict_surrogate
#print axioms utf8Verdict_max
#print axioms utf8Kernel_euro
#print axioms utf8Kernel_lone

end Sealean.Json.Stage1
