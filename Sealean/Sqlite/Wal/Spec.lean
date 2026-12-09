/-
The independent byte-level WAL checksum and frame specification.

`docs/planning/sealean-sqlite-wal-handoff.md` section B states the model this
module implements: a left fold over successive eight-byte groups, the two-word
state update modulo 2³², the fields the published file format defines, the
acceptance predicate `saltMatches && pageNumber != 0 && pageSize != 0 &&
candidate == stored`, and the exit observation of one decision — its verdict,
the computed candidate pair whenever the magic selects an order, and the page
number and database size on acceptance.
Nothing here reads the C AST: the recurrence, the field order and the two
magic-selected checksum orders are the format's, and the decoder's guards are
recorded as such.

The WAL header is 32 bytes: its first 24 bytes carry the six metadata fields
this model decodes and are the extent the header's own checksum covers; the
stored pair at bytes 24..31 belongs to that checksum and is not read here. A
frame's checksum contribution is the first eight bytes of the 24-byte frame
header, followed by the page. A checksum match means agreement with this
recurrence and carries no authenticity guarantee.
-/

import Sealean.Core.Basic

namespace Sealean.Sqlite.Wal

/-! ## Bytes, words and orders -/

/-- The byte carrier this specification is stated over. -/
abbrev Bytes := List UInt8

/-- The byte at position `i` of a run, zero past its end. -/
def byteAt : Bytes → Nat → Nat
  | [], _ => 0
  | b :: _, 0 => b.toNat
  | _ :: rest, i + 1 => byteAt rest i

/-- The 32-bit word four bytes denote, low byte first. -/
def leWord (bs : Bytes) : Nat :=
  byteAt bs 0 + 256 * byteAt bs 1 + 65536 * byteAt bs 2 + 16777216 * byteAt bs 3

/-- The 32-bit word four bytes denote, high byte first. -/
def beWord (bs : Bytes) : Nat :=
  16777216 * byteAt bs 0 + 65536 * byteAt bs 1 + 256 * byteAt bs 2 + byteAt bs 3

/-- The 32-bit big-endian word at byte offset `o` of a run, zero past its end. -/
def beWordAt (bs : Bytes) (o : Nat) : Nat := beWord (bs.drop o)

/-- The checksum input order a WAL header's magic selects. -/
inductive ByteOrder where
  | little
  | big
deriving BEq, DecidableEq, Repr

/-- The order a magic selects: `0x377f0682` little-endian input,
`0x377f0683` big-endian input, and nothing else. -/
def orderOfMagic (magic : Nat) : Option ByteOrder :=
  if magic = 0x377f0682 then some .little
  else if magic = 0x377f0683 then some .big
  else none

/-- The two words of one eight-byte group, in the selected order. -/
def groupWords (order : ByteOrder) (g : Bytes) : Nat × Nat :=
  match order with
  | .little => (leWord g, leWord (g.drop 4))
  | .big => (beWord g, beWord (g.drop 4))

/-! ## The rolling state -/

/-- The rolling checksum state: two 32-bit words. -/
structure Checksum where
  a : Nat
  b : Nat
deriving BEq, DecidableEq, Repr

/-- One eight-byte step: `a' = a + x + b`, then `b' = b + y + a'`, both modulo
2³². -/
def step (order : ByteOrder) (s : Checksum) (g : Bytes) : Checksum :=
  let w := groupWords order g
  let a' := (s.a + w.1 + s.b) % 2 ^ 32
  let b' := (s.b + w.2 + a') % 2 ^ 32
  ⟨a', b'⟩

/-- The C helper's admission: eight to 65,536 bytes in whole eight-byte
groups. The fold below is total and also accepts the empty input; this
predicate records the caller's premise without narrowing the specification. -/
def HelperLength (n : Nat) : Prop := 8 ≤ n ∧ n ≤ 65536 ∧ n % 8 = 0

/-- The `Decidable` instance the length guards elaborate against. The name is
private; instance resolution still selects it for importers. -/
private instance (n : Nat) : Decidable (HelperLength n) :=
  inferInstanceAs (Decidable (8 ≤ n ∧ n ≤ 65536 ∧ n % 8 = 0))

/-- The rolling checksum as a left fold over successive eight-byte groups. A
final group shorter than eight bytes reads its missing bytes as zero; every
header and page the format defines is a whole number of groups, so that case
is outside the modelled inputs. -/
def extend (order : ByteOrder) (seed : Checksum) : Bytes → Checksum
  | [] => seed
  | [b0] => step order seed [b0]
  | [b0, b1] => step order seed [b0, b1]
  | [b0, b1, b2] => step order seed [b0, b1, b2]
  | [b0, b1, b2, b3] => step order seed [b0, b1, b2, b3]
  | [b0, b1, b2, b3, b4] => step order seed [b0, b1, b2, b3, b4]
  | [b0, b1, b2, b3, b4, b5] => step order seed [b0, b1, b2, b3, b4, b5]
  | [b0, b1, b2, b3, b4, b5, b6] => step order seed [b0, b1, b2, b3, b4, b5, b6]
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      extend order (step order seed [b0, b1, b2, b3, b4, b5, b6, b7]) rest

/-! ## The WAL header and the frame header -/

/-- The six metadata fields the 32-byte WAL header carries, all big-endian:
bytes 0..23. The stored checksum pair at bytes 24..31 is the header's own
checksum and is not decoded here. -/
structure WalHeader where
  magic : Nat
  version : Nat
  pageSize : Nat
  checkpointSeq : Nat
  salt1 : Nat
  salt2 : Nat
deriving BEq, DecidableEq, Repr

/-- Decode the WAL header's first six fields: magic, file format version,
database page size, checkpoint sequence, and the two salts. Bytes 24..31 are
not read. -/
def decodeWalHeader (bs : Bytes) : WalHeader :=
  { magic := beWordAt bs 0
    version := beWordAt bs 4
    pageSize := beWordAt bs 8
    checkpointSeq := beWordAt bs 12
    salt1 := beWordAt bs 16
    salt2 := beWordAt bs 20 }

/-- The 24-byte frame header's fields: the page number, the database size after
the commit this frame completes (zero for a non-commit frame), the two salts
copied from the WAL header, and the stored checksum pair. -/
structure FrameHeader where
  pageNo : Nat
  dbSize : Nat
  salt1 : Nat
  salt2 : Nat
  checksum : Checksum
deriving BEq, DecidableEq, Repr

/-- Decode the 24-byte frame header, all words big-endian. The database size is
not a guard: zero denotes a non-commit frame. -/
def decodeFrameHeader (bs : Bytes) : FrameHeader :=
  { pageNo := beWordAt bs 0
    dbSize := beWordAt bs 4
    salt1 := beWordAt bs 8
    salt2 := beWordAt bs 12
    checksum := ⟨beWordAt bs 16, beWordAt bs 20⟩ }

/-! ## Acceptance and its exit observation -/

/-- A frame offered for acceptance: the WAL header it follows (this predicate
reads its first 24 bytes only), its own 24-byte frame header, and its page
body. -/
structure Frame where
  wal : Bytes
  hdr : Bytes
  page : Bytes
deriving Repr

/-- The eight salt bytes the WAL header carries. -/
def walSaltBytes (f : Frame) : Bytes := (f.wal.drop 16).take 8

/-- The eight salt bytes the frame header carries. -/
def frameSaltBytes (f : Frame) : Bytes := (f.hdr.drop 8).take 8

/-- The candidate checksum: the format's recurrence over the first eight bytes
of the frame header — the page number and the database size — followed by the
page, seeded with the running pair. The WAL header contributes only that seed;
its own first 24 bytes are folded there, not per frame. The eight-byte
frame-header contribution is the executed extent; the implementation's nearby
comment mentioning sixteen is not. -/
def candidate (order : ByteOrder) (previous : Checksum) (f : Frame) : Checksum :=
  extend order previous (f.hdr.take 8 ++ f.page)

/-- The format's guards: the eight salt bytes agree and the page number is
nonzero. -/
def formatGuards (f : Frame) : Bool :=
  (walSaltBytes f == frameSaltBytes f)
    && ((decodeFrameHeader f.hdr).pageNo != 0)

/-- The C implementation's guard: the page size the decoder is handed is
nonzero. This model reads that value from the WAL header's page-size field. -/
def contextPageSizeGuard (f : Frame) : Bool :=
  (decodeWalHeader f.wal).pageSize != 0

/-- The guards of the acceptance conjunction: the format's salt and page-number
checks, then the implementation's page-size guard. -/
def guardsHold (f : Frame) : Bool :=
  formatGuards f && contextPageSizeGuard f

/-- Acceptance for a selected order: the guards hold and the candidate equals
the stored pair. -/
def acceptedBy (order : ByteOrder) (previous : Checksum) (f : Frame) : Bool :=
  guardsHold f && (candidate order previous f == (decodeFrameHeader f.hdr).checksum)

/-- Frame acceptance: the magic selects an order, the guards hold, and the
candidate equals the stored pair. A magic outside the two values selects no
order and accepts nothing. -/
def accepts (previous : Checksum) (f : Frame) : Bool :=
  match orderOfMagic (decodeWalHeader f.wal).magic with
  | none => false
  | some order => acceptedBy order previous f

/-- The exit observation of one decision: the verdict; the computed candidate
pair whenever the magic selects an order, accepted or refused; and, only on
acceptance, the page number and the database size. A magic outside the two
values selects no order and reports no pair; what a concrete decoder leaves in
its context is outside this specification. -/
structure Observation where
  accepted : Bool
  pageNo : Option Nat
  dbSize : Option Nat
  checksum : Option Checksum
deriving BEq, DecidableEq, Repr

/-- The exit observation: a magic outside the two values accepts nothing and
reports no pair; a frame whose magic selects an order reports the candidate
pair, accepted or refused; an accepted frame also reports its big-endian page
number and database size. -/
def observe (previous : Checksum) (f : Frame) : Observation :=
  match orderOfMagic (decodeWalHeader f.wal).magic with
  | none =>
      { accepted := false, pageNo := none, dbSize := none, checksum := none }
  | some order =>
      let fh := decodeFrameHeader f.hdr
      if acceptedBy order previous f then
        { accepted := true, pageNo := some fh.pageNo, dbSize := some fh.dbSize,
          checksum := some (candidate order previous f) }
      else
        { accepted := false, pageNo := none, dbSize := none,
          checksum := some (candidate order previous f) }

/-! ## The laws -/

theorem step_a_lt (order : ByteOrder) (s : Checksum) (g : Bytes) :
    (step order s g).a < 2 ^ 32 := by
  unfold step
  exact Nat.mod_lt _ (by decide)

theorem step_b_lt (order : ByteOrder) (s : Checksum) (g : Bytes) :
    (step order s g).b < 2 ^ 32 := by
  unfold step
  exact Nat.mod_lt _ (by decide)

theorem extend_nil (order : ByteOrder) (seed : Checksum) :
    extend order seed [] = seed := rfl

theorem extend_eq_step (order : ByteOrder) (seed : Checksum) {bs : Bytes}
    (h : 8 ≤ bs.length) :
    extend order seed bs =
      extend order (step order seed (bs.take 8)) (bs.drop 8) := by
  revert h
  match bs with
  | [] => intro h; simp at h
  | [_] => intro h; simp at h
  | [_, _] => intro h; simp at h
  | [_, _, _] => intro h; simp at h
  | [_, _, _, _] => intro h; simp at h
  | [_, _, _, _, _] => intro h; simp at h
  | [_, _, _, _, _, _] => intro h; simp at h
  | [_, _, _, _, _, _, _] => intro h; simp at h
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
      intro _
      simp [extend]

theorem extend_append (order : ByteOrder) (seed : Checksum) (xs ys : Bytes)
    (hxs : xs.length % 8 = 0) :
    extend order seed (xs ++ ys) =
      extend order (extend order seed xs) ys := by
  have aux : ∀ (n : Nat) (seed : Checksum) (xs ys : Bytes),
      xs.length = n → xs.length % 8 = 0 →
      extend order seed (xs ++ ys) =
        extend order (extend order seed xs) ys := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro seed xs ys hlen hmod
        revert hlen hmod
        match xs with
        | [] =>
            intro _ _
            simp [extend]
        | [_] =>
            intro _ hmod
            simp at hmod
        | [_, _] =>
            intro _ hmod
            simp at hmod
        | [_, _, _] =>
            intro _ hmod
            simp at hmod
        | [_, _, _, _] =>
            intro _ hmod
            simp at hmod
        | [_, _, _, _, _] =>
            intro _ hmod
            simp at hmod
        | [_, _, _, _, _, _] =>
            intro _ hmod
            simp at hmod
        | [_, _, _, _, _, _, _] =>
            intro _ hmod
            simp at hmod
        | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
            intro hlen hmod
            have h8 : 8 ≤ (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest).length := by
              simp
            have h8' :
                8 ≤ ((b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) ++ ys).length := by
              simp only [List.length_append, List.length_cons]
              omega
            rw [extend_eq_step order seed h8']
            rw [extend_eq_step order seed h8]
            rw [List.take_append_of_le_length
              (l₁ := b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) (l₂ := ys) h8]
            rw [List.drop_append_of_le_length
              (l₁ := b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest) (l₂ := ys) h8]
            simp
            have hlt : rest.length < n := by
              simp only [List.length_cons] at hlen
              omega
            have hmod' : rest.length % 8 = 0 := by
              simp only [List.length_cons] at hmod
              omega
            exact ih rest.length hlt (step order seed [b0, b1, b2, b3, b4, b5, b6, b7])
              rest ys rfl hmod'
  exact aux xs.length seed xs ys rfl hxs

theorem observe_accepted (previous : Checksum) (f : Frame) :
    (observe previous f).accepted = accepts previous f := by
  unfold observe accepts
  cases h : orderOfMagic (decodeWalHeader f.wal).magic with
  | none => rfl
  | some order =>
      cases hacc : acceptedBy order previous f <;> simp [hacc]

theorem observe_checksum_of_order (previous : Checksum) (f : Frame)
    {order : ByteOrder}
    (hmagic : orderOfMagic (decodeWalHeader f.wal).magic = some order) :
    (observe previous f).checksum = some (candidate order previous f) := by
  unfold observe
  rw [hmagic]
  cases hacc : acceptedBy order previous f <;> simp [hacc]

theorem observe_outputs_of_accept (previous : Checksum) (f : Frame)
    (h : accepts previous f = true) :
    (observe previous f).pageNo = some (decodeFrameHeader f.hdr).pageNo ∧
    (observe previous f).dbSize = some (decodeFrameHeader f.hdr).dbSize := by
  cases hmagic : orderOfMagic (decodeWalHeader f.wal).magic with
  | none =>
      simp [accepts, hmagic] at h
  | some order =>
      simp [accepts, hmagic] at h
      simp [observe, hmagic, h]

/-! ## Construction helpers for the vectors -/

/-- The four big-endian bytes of a 32-bit word. -/
def beBytes (w : Nat) : Bytes :=
  (List.range 4).map fun i => UInt8.ofNat (w / 256 ^ (3 - i) % 256)

/-- The eight-byte group `00 01 02 03 04 05 06 07` repeated to `n` bytes. -/
def cycling (n : Nat) : Bytes :=
  (List.range n).map fun i => UInt8.ofNat (i % 8)

/-- `n` copies of a byte value. -/
def filled (n b : Nat) : Bytes := List.replicate n (UInt8.ofNat b)

/-- The first 24 bytes of the 32-byte WAL header, every field big-endian: the
extent the header's own checksum covers and the six fields `decodeWalHeader`
reads. A complete file header appends its stored checksum pair at bytes 24..31. -/
def walHeaderPrefix (magic version pageSize checkpointSeq salt1 salt2 : Nat) : Bytes :=
  beBytes magic ++ beBytes version ++ beBytes pageSize ++ beBytes checkpointSeq
    ++ beBytes salt1 ++ beBytes salt2

/-- A 24-byte frame header, every field big-endian. -/
def frameHeader (pageNo dbSize salt1 salt2 : Nat) (cksum : Checksum) : Bytes :=
  beBytes pageNo ++ beBytes dbSize ++ beBytes salt1 ++ beBytes salt2
    ++ beBytes cksum.a ++ beBytes cksum.b

/-! ## Hand-checked vectors -/

#guard extend .little ⟨0, 0⟩ (cycling 8) == ⟨0x03020100, 0x0a080604⟩
#guard extend .big ⟨0, 0⟩ (cycling 8) == ⟨0x00010203, 0x0406080a⟩
#guard extend .little ⟨0xffffffff, 0xffffffff⟩ (cycling 8) == ⟨0x030200fe, 0x0a080601⟩
#guard extend .little ⟨0xffffffff, 0⟩ (cycling 24) == ⟨0x34281c0b, 0x5c483418⟩
#guard extend .big ⟨0, 0xffffffff⟩ (cycling 56) == ⟨0xa6096b4a, 0xedcba710⟩
#guard extend .little ⟨0xffffffff, 0xffffffff⟩ (filled 64 0xff) == ⟨0xfffff387, 0xffffebd1⟩
#guard extend .little ⟨0xdeadbeef, 0x12345678⟩ (cycling 72) == ⟨0x07ea4123, 0xfc0266a0⟩
#guard extend .little ⟨0, 0⟩ (cycling 65536) == ⟨0xa2f4bb84, 0xff300bec⟩
#guard extend .big ⟨0x9e3779b9, 0x7f4a7c15⟩ (cycling 65536) == ⟨0x5bef0101, 0x7e128ff5⟩

#guard extend .little ⟨5, 7⟩ [] == ⟨5, 7⟩
#guard decide (HelperLength 8)
#guard decide (HelperLength 65536)
#guard decide (HelperLength 0) == false
#guard decide (HelperLength 65537) == false

/-! ## Acceptance and rejection witnesses -/

/-- The first 24 bytes of a little-endian WAL header: page size 512, salts
`11223344` / `55667788`. -/
def witnessWal : Bytes := walHeaderPrefix 0x377f0682 3007000 512 0 0x11223344 0x55667788

/-- The first 24 bytes of a big-endian WAL header with the same page size and
salts. -/
def witnessWalBig : Bytes := walHeaderPrefix 0x377f0683 3007000 512 0 0x11223344 0x55667788

/-- A 512-byte page of `5a`. -/
def witnessPage : Bytes := filled 512 0x5a

/-- The candidate of a frame header's first eight bytes (page number 1,
database size 0) followed by `witnessPage`, in the little-endian order. -/
def witnessChecksum : Checksum := ⟨0xf4d26d1a, 0xf492b85c⟩

/-- The same candidate in the big-endian order. -/
def witnessChecksumBig : Checksum := ⟨0x5d7e37fc, 0x471dae03⟩

/-- The candidate of the all-zero frame-header prefix (page number 0, database
size 0) followed by `witnessPage`; the page-number guard refuses this frame, and
this pins the pair the refusal reports. -/
def witnessChecksumPageZero : Checksum := ⟨0x12d26d1a, 0x4d92b85c⟩

/-- A frame that must be accepted: matching salts, page number 1, page size 512,
the stored pair equal to the candidate, and a zero database size (a non-commit
frame). -/
def witnessFrame : Frame :=
  ⟨witnessWal, frameHeader 1 0 0x11223344 0x55667788 witnessChecksum, witnessPage⟩

/-- The same frame in the big-endian order. -/
def witnessFrameBig : Frame :=
  ⟨witnessWalBig, frameHeader 1 0 0x11223344 0x55667788 witnessChecksumBig, witnessPage⟩

/-- The same frame with the second salt word different. -/
def witnessFrameBadSalt : Frame :=
  ⟨witnessWal, frameHeader 1 0 0x11223344 0x55667789 witnessChecksum, witnessPage⟩

/-- The same frame with page number zero. -/
def witnessFramePageZero : Frame :=
  ⟨witnessWal, frameHeader 0 0 0x11223344 0x55667788 witnessChecksum, witnessPage⟩

/-- The same frame under a WAL header whose page size is zero. -/
def witnessFrameNoPageSize : Frame :=
  ⟨walHeaderPrefix 0x377f0682 3007000 0 0 0x11223344 0x55667788,
    frameHeader 1 0 0x11223344 0x55667788 witnessChecksum, witnessPage⟩

/-- The same frame with its first stored checksum word different. -/
def witnessFrameBadA : Frame :=
  ⟨witnessWal,
    frameHeader 1 0 0x11223344 0x55667788
      ⟨witnessChecksum.a + 1, witnessChecksum.b⟩, witnessPage⟩

/-- The same frame with its second stored checksum word different. -/
def witnessFrameBadB : Frame :=
  ⟨witnessWal,
    frameHeader 1 0 0x11223344 0x55667788
      ⟨witnessChecksum.a, witnessChecksum.b + 1⟩, witnessPage⟩

/-- The same frame under a magic that selects no checksum order. -/
def witnessFrameBadMagic : Frame :=
  ⟨walHeaderPrefix 0x377f0684 3007000 512 0 0x11223344 0x55667788,
    frameHeader 1 0 0x11223344 0x55667788 witnessChecksum, witnessPage⟩

#guard accepts ⟨0, 0⟩ witnessFrame
#guard accepts ⟨0, 0⟩ witnessFrameBig
#guard (observe ⟨0, 0⟩ witnessFrame).accepted
#guard (observe ⟨0, 0⟩ witnessFrame).pageNo == some 1
#guard (observe ⟨0, 0⟩ witnessFrame).dbSize == some 0
#guard (observe ⟨0, 0⟩ witnessFrame).checksum == some witnessChecksum
#guard (observe ⟨0, 0⟩ witnessFrameBig).checksum == some witnessChecksumBig
#guard accepts ⟨0, 0⟩ witnessFrameBadSalt == false
#guard accepts ⟨0, 0⟩ witnessFramePageZero == false
#guard accepts ⟨0, 0⟩ witnessFrameNoPageSize == false
#guard accepts ⟨0, 0⟩ witnessFrameBadA == false
#guard accepts ⟨0, 0⟩ witnessFrameBadB == false
#guard accepts ⟨0, 0⟩ witnessFrameBadMagic == false
#guard (observe ⟨0, 0⟩ witnessFrameBadSalt).accepted == false
#guard (observe ⟨0, 0⟩ witnessFrameBadSalt).pageNo == none
#guard (observe ⟨0, 0⟩ witnessFrameBadSalt).dbSize == none
#guard (observe ⟨0, 0⟩ witnessFrameBadSalt).checksum == some witnessChecksum
#guard (observe ⟨0, 0⟩ witnessFramePageZero).checksum == some witnessChecksumPageZero
#guard (observe ⟨0, 0⟩ witnessFrameNoPageSize).checksum == some witnessChecksum
#guard (observe ⟨0, 0⟩ witnessFrameBadA).checksum == some witnessChecksum
#guard (observe ⟨0, 0⟩ witnessFrameBadB).checksum == some witnessChecksum
#guard (observe ⟨0, 0⟩ witnessFrameBadMagic).checksum == none

/-! ## Non-vacuity witnesses -/

example : extend .big ⟨3, 9⟩ [] = ⟨3, 9⟩ := extend_nil .big ⟨3, 9⟩

example :
    extend .little ⟨0, 0⟩ (cycling 16) =
      extend .little (step .little ⟨0, 0⟩ ((cycling 16).take 8)) ((cycling 16).drop 8) :=
  extend_eq_step .little ⟨0, 0⟩ (by decide)

example :
    extend .little ⟨0xdeadbeef, 0x12345678⟩ (cycling 8 ++ cycling 8) =
      extend .little
        (extend .little ⟨0xdeadbeef, 0x12345678⟩ (cycling 8)) (cycling 8) :=
  extend_append .little ⟨0xdeadbeef, 0x12345678⟩ (cycling 8) (cycling 8) (by decide)

example : (step .little ⟨0, 0⟩ (cycling 8)).a < 2 ^ 32 :=
  step_a_lt .little ⟨0, 0⟩ (cycling 8)

example : (step .little ⟨0, 0⟩ (cycling 8)).b < 2 ^ 32 :=
  step_b_lt .little ⟨0, 0⟩ (cycling 8)

example : (observe ⟨0, 0⟩ witnessFrame).accepted = accepts ⟨0, 0⟩ witnessFrame :=
  observe_accepted ⟨0, 0⟩ witnessFrame

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
example : (observe ⟨0, 0⟩ witnessFrameBadA).checksum = some witnessChecksum :=
  observe_checksum_of_order ⟨0, 0⟩ witnessFrameBadA (order := .little) (by decide)

set_option maxRecDepth 10000 in
example : orderOfMagic (decodeWalHeader witnessWal).magic = some .little := by decide

/-! ## Axiom report -/

#print axioms step_a_lt
#print axioms step_b_lt
#print axioms extend_nil
#print axioms extend_eq_step
#print axioms extend_append
#print axioms observe_accepted
#print axioms observe_checksum_of_order
#print axioms observe_outputs_of_accept

end Sealean.Sqlite.Wal
