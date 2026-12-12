# newuidmap mapping serializer

This page is the normative record of the `uid_map` text that `newuidmap` formats before
it writes the mapping request, as stated and proved in
`Sealean/Newuidmap/Serialize.lean` (namespace `Sealean.Newuidmap`): an encoder for the
three-field row format, an independent decoder, the exact encode/decode round trip, the
buffer extent and byte count, and the formatting loop that carries the emitted bytes.
The twenty-three definitions and forty-one theorems below are the module's public
surface; `ulongDigits` and its value theorem `ulongDigits_eq` are imported from
`Sealean/Newuidmap/Alloc.lean` rather than defined here. The axiom footprint in
section 8 is the one the kernel reported for these bytes.

The handoff `docs/planning/sealean-newuidmap-theory-handoff.md` splits the work into
three layers — policy, C source and representation, environment. This page belongs to the
C-representation layer: it states the text function and its length arithmetic, and it
consumes `CMapRange` from `Sealean/Newuidmap/Policy.lean` unchanged. The ordering of the
layers and the dependencies between them are in `docs/planning/ROADMAP.newuidmap.md`.

## 1. Scope and boundary

The module is a theory of a byte list and a row list. It makes no claim about the pinned
shadow-utils text: it names no pointer, array, `char *`, syscall or compiler, and the C
spans it cites are locating windows, not refinement evidence.

- **Interface to the write request (N10).** The formatting loop's successful run from
  position `0` at the allocation's capacity yields both the byte count and the bytes:
  `loopEncode 0 (bufsize rows.length) rows = some ((encode rows).length, encode rows)`.
  A position-free law states the same bytes without the capacity hypothesis: any
  successful run emits `encode rows`. Those two facts, with `encode` and `decode` for the
  row-level reading, are what the write-request work needs from this page.
- **No buffer contents.** `buf` is an allocation owned by the allocation contracts (N3).
  This module states the text function and the loop's emitted bytes, positions and
  counts. The identity "the bytes in the initialized prefix of `buf` are the bytes the
  loop emitted" is a memory statement that belongs with the allocation region and the
  `write_full` boundary (N10). No consumer has to assume it: the loop's result carries the
  bytes themselves.
- **No syscall claim.** `write_full`'s partial-write, error and kernel acceptance
  behaviour is outside. The byte count here is the count the model produces, not a count
  that reached a file.
- **Excluded.** No `int`/`size_t` overflow argument for `bufsize = (ULONG_DIGITS + 1) * 3
  * ranges + 1`; the model defines `bufsize` over `Nat`, and that the C expression is
  representable before the call is an allocation obligation (N3). No `xmalloc_T` failure
  (`pos == NULL`) — allocation (N3). No `geteuid`/`capset`/`prctl`/`open`/`close`/`free`
  behaviour — extern contracts (N5) and allocation. No reachability argument that
  `ranges ≥ 1`; the model is total on `List CMapRange`, including `[]`.
- **No decoder canonicality theorem.** The decoder accepts a strict superset of the
  encoder's image (leading zeros, section 2). The theorems state the image direction and
  the column observability it supports; the accepted language is prose, not a
  completeness result.
- **Module shape.** One file, importing exactly `Sealean.Newuidmap.Alloc`,
  `Sealean.Newuidmap.Policy`, `Init.Data.Nat.ToString`, `Init.Data.Nat.Lemmas`,
  `Init.Data.Char.Lemmas`, `Init.Data.UInt.Lemmas`, `Init.Data.List.Lemmas` and
  `Init.Omega`: no Mathlib, no Lake dependency, no added axiom. The two `Prop`-valued
  definitions `ULongBounded` and `RowsBounded` carry `attribute [reducible]`, following
  the policy module's convention
  for its `Prop`-valued definitions, whose decisions need the annotation because
  instance search does not unfold a plain `def` in Lean 4.35.0. No proof in this module
  depends on either predicate being reducible; the annotation changes no declaration,
  binder, hypothesis or conclusion.

## 2. The format

A row is three decimal fields separated by one space, terminated by one newline; the text
is zero or more rows:

```
field := digit+                          digit := 0x30 … 0x39
row   := field 0x20 field 0x20 field 0x0A
text  := row*
```

`encodeRow` writes `"%lu %lu %lu\n"` of `upper`, `lower`, `count`, in that argument order,
which is the C loop's `mapping->upper, mapping->lower, mapping->count`
(`lib/idmapping.c:197-207`). The `%lu` semantics relied on are the canonical unsigned
decimal: no sign, no leading zeros, `0` for zero, most significant digit first.

The decoder is an independent byte-level run parser. Its `digitsRun`, `parseField`,
`parseRowBytes` and `decodeRowsAux` mention no formatting function, so the round trip is not
circular: the decoder's meaning comes from the grammar alone. The decisions taken are:

- **No whitespace tolerance.** Exactly one `0x20` between fields, exactly one `0x0A`
  after the third field, nothing before the first digit, nothing after the last newline.
- **Fuel equals the byte count.** `decode bs = decodeRowsAux bs.length bs`. One row
  consumes at least one byte, so a decodable input never exhausts the fuel; the
  generalized round-trip lemma carries a slack `k` so a consuming caller can budget.
- **Empty text is the empty row list.** `decode [] = some []`, forced by the round trip
  at the empty row list. A zero-row request formats zero bytes. The "empty input"
  negative is therefore realized as **no complete row**: a lone newline is rejected.
- **Leading zeros are accepted.** `parseField` reads `007` as `7`, so the decoder accepts
  a strict superset of the encoder's image. Only the image direction is proved; a strict
  decoder would carry a canonicality side condition into every consumer for no gain.
- **Input field width is unbounded.** `digitsRun` accumulates in `Nat`, so an
  arbitrarily long digit run parses to a large `Nat` rather than failing. This is a
  decoder-side permissiveness only; the encoder's `unsigned long` field bound is proved
  separately in section 3.

## 3. The buffer arithmetic

```lean
def bufsize (ranges : Nat) : Nat := (ulongDigits + 1) * 3 * ranges + 1
```

`ulongDigits` is C's `ULONG_DIGITS` for `((WIDTHOF(unsigned long) + 9) / 10) * 3`
(`lib/idmapping.c:85-93`). `WIDTHOF(x)` is `sizeof(x) * CHAR_BIT`; the pinned LP64
profile fixes `WIDTHOF(unsigned long) = 64`, and the literal `64` is that profile
decision, not a computed width. The kernel settles `ulongDigits = 21` and
`bufsize ranges = 66 * ranges + 1`.

The per-field digit bound comes from the value bound: `2 ^ 64 ≤ 10 ^ 20`, so an
`unsigned long` value has at most twenty decimal digits, and at most `21` when the field
is budgeted. The per-row budget is `(ULONG_DIGITS + 1) * 3 = 66`; a row with three
maximal twenty-digit fields needs `20 + 1 + 20 + 1 + 20 + 1 = 63` bytes, and the module
proves the stated bound `≤ 66`. The `+ 1` is the NUL slot, which the loop never writes:
`(encode rows).length + 1 ≤ bufsize rows.length` under `RowsBounded`, so the byte at
index `(encode rows).length` is inside the allocation and untouched.

The bounds predicate is

```lean
def ULongBounded (r : CMapRange) : Prop := r.upper < 2 ^ 64 ∧ r.lower < 2 ^ 64 ∧ r.count < 2 ^ 64
def RowsBounded (rows : List CMapRange) : Prop := ∀ r ∈ rows, ULongBounded r
```

Only the extent and byte-count family takes `RowsBounded`, because `digitCount n ≤ 21` is
false in general (`digitCount (10 ^ 30) = 31`). The round trip, injectivity and column
observability are unconditional: they hold for arbitrary `Nat` fields.

## 4. The `seprintf` model and the formatting loop

`seprintf`/`vseprintf` (`lib/string/sprintf/seprintf.h:50-63`) compute `size = end - dst`,
call `vstprintf`, return `NULL` when the result is `-1`, otherwise `dst + len`.
`vstprintf` (`lib/string/sprintf/stprintf.h:52-67`) returns `-1` when `vsnprintf` fails or
when `len >= size` (the truncation case), and aborts when `size == 0`. The model is

```lean
def seprintfStep (pos limit : Nat) (r : CMapRange) : Option Nat :=
  if pos + (encodeRow r).length < limit then some (pos + (encodeRow r).length) else none
```

`limit` is C's `end`, `pos` is C's `dst`, and the C condition `len >= size` is
`¬ (pos + len < limit)`. Success is `pos + len < limit`, and the new position is
`pos + len` — the C's `dst + len`. Success implies `size > 0`, so the terminating NUL at
`pos + len` stays inside the buffer exactly when the fit condition holds.

Two collapses are recorded. The `size == 0` abort is folded into `none`: it is
unreachable on the success path, and under `RowsBounded` every step fits, so no admitted
run reaches it; outside `RowsBounded`, `none` is the model's failure outcome while the C
abort is a distinct, unmodelled outcome. The C loop keeps calling `seprintf` after a
failure (each later call returns `NULL`) and exits after the loop at `pos == NULL`; the
model returns `none` at the first failure, the same single failure exit with the
intermediate stutters unobservable.

The loop is structural on the row list and carries both the position and the emitted
bytes:

```lean
def loopEncode (pos limit : Nat) : List CMapRange → Option (Nat × List UInt8)
  | [] => some (pos, [])
  | r :: rs =>
      match seprintfStep pos limit r with
      | none => none
      | some pos' =>
          match loopEncode pos' limit rs with
          | none => none
          | some (q, bs) => some (q, encodeRow r ++ bs)
```

The pair is the point. The C loop appends each row into the buffer and, after the loop,
hands `buf` and `pos - buf` to `write_full` (`lib/idmapping.c:216-222`). A loop model
returning only the position would relate the loop to `encode` through lengths alone,
which cannot state that the loop emits `encode rows`. The pair accumulates the text
exactly as the C accumulates it in `buf`, so the emitted bytes are an observable of the
loop itself rather than something re-derived from the row list by the consumer.

The post-loop C check `pos == end || pos == NULL` is not modelled as a branch: the
model's `none` already covers failure, and the equality case cannot arise for a fit. The
extent theorem and the positioned-run law show the check never fires on an admitted run.

## 5. Definitions

The definitions in source order; the theorems follow in section 6.

```lean
namespace Sealean.Newuidmap

-- `ulongDigits` and `ulongDigits_eq` are imported from `Sealean.Newuidmap.Alloc`.

/-- C `bufsize = (ULONG_DIGITS + 1) * 3 * ranges + 1`. -/
def bufsize (ranges : Nat) : Nat := (ulongDigits + 1) * 3 * ranges + 1

/-- One decimal digit character as the byte the pinned profile writes for it (ASCII `0x30`-`0x39`). -/
def digitByte (c : Char) : UInt8 := UInt8.ofNat c.toNat

/-- The canonical unsigned decimal bytes of `n`, most significant first (`%lu`). -/
def digitBytes (n : Nat) : List UInt8 := (Nat.toDigits 10 n).map digitByte

/-- The number of decimal digits `%lu` writes for `n`. -/
def digitCount (n : Nat) : Nat := (Nat.toDigits 10 n).length

/-- One request row exactly as the loop appends it: `"%lu %lu %lu\n"` of `upper`, `lower`, `count`. -/
def encodeRow (r : CMapRange) : List UInt8 :=
  digitBytes r.upper ++ [32] ++ digitBytes r.lower ++ [32] ++ digitBytes r.count ++ [10]

/-- The byte length of one row. -/
def encodeRowLen (r : CMapRange) : Nat :=
  digitCount r.upper + 1 + digitCount r.lower + 1 + digitCount r.count + 1

/-- The whole text: the rows in list order. -/
def encode : List CMapRange → List UInt8
  | [] => []
  | r :: rs => encodeRow r ++ encode rs

/-- Byte class test for a decimal digit. -/
def isDigitByte (b : UInt8) : Bool := decide (48 ≤ b.toNat ∧ b.toNat < 58)

/-- Place value of a digit byte; only meaningful where `isDigitByte` holds. -/
def digitValue (b : UInt8) : Nat := b.toNat - 48

/-- Numeric value of a digit byte list (proof device for the decoder's own lemmas). -/
def bytesValue : List UInt8 → Nat
  | [] => 0
  | b :: bs => (b.toNat - 48) * 10 ^ bs.length + bytesValue bs

/-- Consume a digit run; stop at the first non-digit and return it as the remainder. -/
def digitsRun : List UInt8 → Nat → Nat × List UInt8
  | [], acc => (acc, [])
  | b :: bs, acc =>
      if isDigitByte b then digitsRun bs (10 * acc + digitValue b) else (acc, b :: bs)

/-- One decimal field: a nonempty digit run. -/
def parseField : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: bs => if isDigitByte b then some (digitsRun (b :: bs) 0) else none

/-- Consume exactly the byte `b`. -/
def expectByte (b : UInt8) : List UInt8 → Option (List UInt8)
  | [] => none
  | b' :: bs' => if b' = b then some bs' else none

/-- One row: `upper` space `lower` space `count` newline. -/
def parseRowBytes (bs : List UInt8) : Option (CMapRange × List UInt8) :=
  match parseField bs with
  | none => none
  | some (u, r1) =>
    match expectByte 32 r1 with
    | none => none
    | some r1' =>
      match parseField r1' with
      | none => none
      | some (l, r2) =>
        match expectByte 32 r2 with
        | none => none
        | some r2' =>
          match parseField r2' with
          | none => none
          | some (c, r3) =>
            match expectByte 10 r3 with
            | none => none
            | some r3' => some (⟨u, l, c⟩, r3')

/-- One row per fuel unit; fuel is the remaining byte count. -/
def decodeRowsAux : Nat → List UInt8 → Option (List CMapRange)
  | 0, [] => some []
  | 0, _ :: _ => none
  | _ + 1, [] => some []
  | n + 1, b :: bs =>
      match parseRowBytes (b :: bs) with
      | none => none
      | some (r, rest) => (decodeRowsAux n rest).map (fun rs => r :: rs)

/-- The decoder, independent of the encoder. -/
def decode (bs : List UInt8) : Option (List CMapRange) := decodeRowsAux bs.length bs

/-- One `seprintf` step: succeeds exactly when the row plus its NUL fits before `limit`. -/
def seprintfStep (pos limit : Nat) (r : CMapRange) : Option Nat :=
  if pos + (encodeRow r).length < limit then some (pos + (encodeRow r).length) else none

/-- The formatting loop: one `seprintf` step per row, accumulating position and emitted bytes. -/
def loopEncode (pos limit : Nat) : List CMapRange → Option (Nat × List UInt8)
  | [] => some (pos, [])
  | r :: rs =>
      match seprintfStep pos limit r with
      | none => none
      | some pos' =>
          match loopEncode pos' limit rs with
          | none => none
          | some (q, bs) => some (q, encodeRow r ++ bs)

/-- The `unsigned long` value bound of the pinned LP64 profile. -/
def ULongBounded (r : CMapRange) : Prop := r.upper < 2 ^ 64 ∧ r.lower < 2 ^ 64 ∧ r.count < 2 ^ 64
attribute [reducible] ULongBounded

/-- Every row of the request is an `unsigned long` triple. -/
def RowsBounded (rows : List CMapRange) : Prop := ∀ r ∈ rows, ULongBounded r
attribute [reducible] RowsBounded

/-- Exchange the two decimal columns of a row (`upper` and `lower`). -/
def CMapRange.swap (r : CMapRange) : CMapRange := ⟨r.lower, r.upper, r.count⟩

/-- Two rows with pairwise distinct fields, the second using the LP64 maximum. -/
def sampleRows : List CMapRange :=
  [ { upper := 0, lower := 1000, count := 1 },
    { upper := 2 ^ 32, lower := 2 ^ 64 - 1, count := 65536 } ]

/-- The exact bytes the loop appends for `sampleRows` (`"0 1000 1\n4294967296 18446744073709551615 65536\n"`). -/
def sampleBytes : List UInt8 :=
  [48, 32, 49, 48, 48, 48, 32, 49, 10,
   52, 50, 57, 52, 57, 54, 55, 50, 57, 54, 32,
   49, 56, 52, 52, 54, 55, 52, 52, 48, 55, 51, 55, 48, 57, 53, 53, 49, 54, 49, 53, 32,
   54, 53, 53, 51, 54, 10]
```

`sampleBytes` is the 47-byte string `0 1000 1\n4294967296 18446744073709551615 65536\n`.
The two sample rows have pairwise distinct fields, and the second uses the LP64 maximum in
its `lower` column.

## 6. Theorems

### 6.1 The digit bridge

Three lemmas connect `Nat.toDigits` output to bytes for a digit character, plus the image
and length facts:

```lean
theorem digitByte_toNat {c : Char} (h : c.isDigit) : (digitByte c).toNat = c.toNat

theorem isDigitByte_digitByte {c : Char} (h : c.isDigit) : isDigitByte (digitByte c) = true

theorem digitValue_digitByte {c : Char} (h : c.isDigit) : digitValue (digitByte c) = c.toNat - 48

theorem digitBytes_all_digits (n : Nat) : ∀ b ∈ digitBytes n, isDigitByte b = true

theorem digitCount_pos (n : Nat) : 0 < digitCount n
```

The `Char.isDigit` hypotheses confine the ASCII assumption to these three lemmas: on the
pinned profile the execution character set is ASCII, so a decimal digit's scalar value
fits one byte and its value is its scalar value.

### 6.2 Digit count and the `unsigned long` bound

```lean
theorem two_pow_64_le_ten_pow_20 : 2 ^ 64 ≤ 10 ^ 20

theorem digitCount_le_twenty {n : Nat} (h : n < 2 ^ 64) : digitCount n ≤ 20

theorem digitCount_le_ulongDigits {n : Nat} (h : n < 2 ^ 64) : digitCount n ≤ ulongDigits
```

`two_pow_64_le_ten_pow_20` is settled by the kernel's own reduction of the numerals. The
two bounds turn it into the field budget: twenty digits of value, twenty-one of budget,
because `ULONG_DIGITS` is `((64 + 9) / 10) * 3`.

### 6.3 Row and text length

```lean
-- `ulongDigits_eq : ulongDigits = 21` is imported from `Sealean.Newuidmap.Alloc`.

theorem bufsize_eq (ranges : Nat) : bufsize ranges = 66 * ranges + 1

theorem encodeRow_length (r : CMapRange) : (encodeRow r).length = encodeRowLen r

theorem encodeRow_length_pos (r : CMapRange) : 0 < (encodeRow r).length

theorem encode_length (rows : List CMapRange) : (encode rows).length = (rows.map encodeRowLen).sum

theorem encodeRow_length_le {r : CMapRange} (h : ULongBounded r) : (encodeRow r).length ≤ 66

theorem encode_length_le {rows : List CMapRange} (h : RowsBounded rows) :
    (encode rows).length ≤ 66 * rows.length

theorem encode_length_add_one_le_bufsize {rows : List CMapRange} (h : RowsBounded rows) :
    (encode rows).length + 1 ≤ bufsize rows.length

theorem encode_length_lt_bufsize {rows : List CMapRange} (h : RowsBounded rows) :
    (encode rows).length < bufsize rows.length
```

`encodeRow_length_pos` is what the decoder's fuel argument needs: one row consumes at
least one byte. `encodeRow_length_le` is the per-row budget, and the two `bufsize` laws
are its whole-text lift: the text plus its NUL fits the allocation, and the final byte is
untouched.

### 6.4 The decoder's own arithmetic

```lean
theorem bytesValue_map_digitByte {l : List Char} (h : ∀ c ∈ l, c.isDigit) :
    bytesValue (l.map digitByte) = Nat.ofDigitChars 10 l 0

theorem bytesValue_digitBytes (n : Nat) : bytesValue (digitBytes n) = n

theorem digitsRun_digits {l : List UInt8} {acc : Nat} (h : ∀ b ∈ l, isDigitByte b = true) :
    digitsRun l acc = (10 ^ l.length * acc + bytesValue l, [])

theorem digitsRun_append_sep {l rest : List UInt8} {s : UInt8} {acc : Nat}
    (hl : ∀ b ∈ l, isDigitByte b = true) (hs : isDigitByte s = false) :
    digitsRun (l ++ s :: rest) acc = (10 ^ l.length * acc + bytesValue l, s :: rest)

theorem digitsRun_digitBytes {n : Nat} {s : UInt8} {rest : List UInt8}
    (hs : isDigitByte s = false) :
    digitsRun (digitBytes n ++ s :: rest) 0 = (n, s :: rest)

theorem parseField_digitBytes {n : Nat} {s : UInt8} {rest : List UInt8}
    (hs : isDigitByte s = false) :
    parseField (digitBytes n ++ s :: rest) = some (n, s :: rest)
```

These are the decoder's Horner arithmetic: a digit run consumes its bytes and returns
their value with the first non-digit as the remainder, and a field spelled by the encoder
parses back to its value.

### 6.5 The round trip, injectivity and column observability

```lean
theorem parseRow_encodeRow (r : CMapRange) (rest : List UInt8) :
    parseRowBytes (encodeRow r ++ rest) = some (r, rest)

theorem decodeRowsAux_encode (rows : List CMapRange) (k : Nat) :
    decodeRowsAux ((encode rows).length + k) (encode rows) = some rows

theorem decode_encode (rows : List CMapRange) : decode (encode rows) = some rows

theorem encode_injective {rows rows' : List CMapRange} (h : encode rows = encode rows') :
    rows = rows'

theorem eq_of_map_swap_eq_self {l : List CMapRange} {r : CMapRange}
    (h : l.map CMapRange.swap = l) (hr : r ∈ l) : r.swap = r

theorem encode_swap_ne {rows : List CMapRange} {r : CMapRange} (hr : r ∈ rows)
    (h : r.upper ≠ r.lower) : encode (rows.map CMapRange.swap) ≠ encode rows
```

`decode_encode` is the requested round trip and its content is non-vacuous because the
decoder is defined by the grammar alone. `encode_injective` follows from it, so the text is
a faithful record of the row list. `encode_swap_ne` is the observability result the
differential harness's mutation control rests on: exchanging the two decimal columns of
any row whose columns differ changes the bytes, for every request containing such a row.
Together with injectivity it also says a decoder that swapped two fields would fail the
round trip.

### 6.6 The `seprintf` step and the loop

```lean
theorem seprintfStep_fit (pos limit : Nat) (r : CMapRange)
    (h : pos + (encodeRow r).length < limit) :
    seprintfStep pos limit r = some (pos + (encodeRow r).length)

theorem seprintfStep_advance {pos limit q : Nat} {r : CMapRange}
    (h : seprintfStep pos limit r = some q) : pos < q

theorem loopEncode_fit (pos limit : Nat) (rows : List CMapRange)
    (h : pos + (encode rows).length < limit) :
    loopEncode pos limit rows = some (pos + (encode rows).length, encode rows)

theorem loopEncode_from_zero {rows : List CMapRange} (h : RowsBounded rows) :
    loopEncode 0 (bufsize rows.length) rows = some ((encode rows).length, encode rows)

theorem loopEncode_emits {pos limit q : Nat} {rows : List CMapRange} {bs : List UInt8}
    (h : loopEncode pos limit rows = some (q, bs)) : bs = encode rows
```

`seprintfStep_fit` and `seprintfStep_advance` are the step: a fit succeeds at the
advanced position, and every success strictly advances. `loopEncode_fit` is the positioned
run under capacity, `loopEncode_from_zero` starts at `0` and gives the write request its
byte count and bytes together, and `loopEncode_emits` states the emitted text with no
capacity hypothesis. The byte count `(encode rows).length` is exactly the `pos - buf`
that `write_full` receives.

### 6.7 Fixtures and rejection witnesses

```lean
theorem decode_nil : decode [] = some []

theorem decode_rejects_blank_row : decode [10] = none

theorem decode_rejects_missing_newline : decode [49, 32, 50, 32, 51] = none

theorem decode_rejects_missing_field : decode [49, 32, 50, 10] = none

theorem decode_rejects_non_digit : decode [49, 32, 50, 32, 51, 120, 10] = none

theorem encode_sampleRows : encode sampleRows = sampleBytes

theorem decode_sampleBytes : decode sampleBytes = some sampleRows

theorem encode_sampleRows_swap_ne :
    encode (sampleRows.map CMapRange.swap) ≠ encode sampleRows
```

The four rejection theorems are kernel-checked negative witnesses, one per grammar
failure: a blank row, a missing newline, a missing field, and a non-digit byte. The
positive encode and decode fixtures use the same `sampleRows`, and the swap theorem is the
sample instantiation of `encode_swap_ne` (`2 ^ 32 ≠ 2 ^ 64 - 1`).

## 7. Witnesses

| class | bytes / rows | judgement |
| --- | --- | --- |
| positive, encoder | `sampleRows` (2 rows, distinct fields, `2 ^ 64 - 1`) | `encode sampleRows = sampleBytes` |
| positive, decoder | `sampleBytes` = `"0 1000 1\n4294967296 18446744073709551615 65536\n"` (47 bytes) | `decode sampleBytes = some sampleRows` |
| positive, degenerate | `[]` | `decode [] = some []` |
| negative, no row | `"\n"` | `none` |
| negative, missing newline | `"1 2 3"` | `none` |
| negative, missing field | `"1 2\n"` | `none` |
| negative, non-digit | `"1 2 3x\n"` | `none` |
| observability | `sampleRows` vs `sampleRows.map CMapRange.swap` | bytes differ |
| extent | `sampleRows`, 2 rows | `47 + 1 = 48 ≤ 133`, `47 < 133` |
| byte count and bytes | `sampleRows` from `pos = 0`, `limit = 133` | `some (47, sampleBytes)`; any successful run emits `encode rows` |
| length, per row | row `(2 ^ 64 - 1, 2 ^ 32, 65536)` | `20 + 1 + 10 + 1 + 5 + 1 = 38 ≤ 66` |
| field bound at the boundary | `n = 2 ^ 64 - 1` | `digitCount n = 20 ≤ 21` |

The positive witnesses are kernel-checked theorems, not sampled runs.
`tests/newuidmap/serialize/run.sh`, elaborating `Check.lean`, adds executable
observations of the same facts (`#guard` on the round trip, the sample bytes, the loop
run from `0` at `bufsize 2 = 133`, the 47-byte length and the 133-byte allocation);
those observations are not the contract.

## 8. Axiom footprint

Every theorem above was reported by `#print axioms`. The census carries forty-two reports
— this module's forty-one theorems and the imported `ulongDigits_eq` — and they partition
as follows, as the kernel reported them for these definitions:

| footprint | count | theorems |
| --- | ---: | --- |
| no axioms | 10 | `ulongDigits_eq`, `bufsize_eq`, `two_pow_64_le_ten_pow_20`, `decode_nil`, `decode_rejects_blank_row`, `decode_rejects_missing_newline`, `decode_rejects_missing_field`, `decode_rejects_non_digit`, `encode_sampleRows`, `decode_sampleBytes` |
| `[propext]` | 6 | `digitCount_pos`, `digitsRun_digits`, `digitsRun_append_sep`, `eq_of_map_swap_eq_self`, `seprintfStep_fit`, `loopEncode_emits` |
| `[propext, Quot.sound]` | 8 | `digitByte_toNat`, `digitValue_digitByte`, `encodeRow_length`, `encodeRow_length_pos`, `encode_length`, `bytesValue_map_digitByte`, `seprintfStep_advance`, `loopEncode_fit` |
| `[propext, Classical.choice, Quot.sound]` | 18 | `isDigitByte_digitByte`, `digitBytes_all_digits`, `digitCount_le_twenty`, `digitCount_le_ulongDigits`, `encodeRow_length_le`, `encode_length_le`, `encode_length_add_one_le_bufsize`, `encode_length_lt_bufsize`, `bytesValue_digitBytes`, `digitsRun_digitBytes`, `parseField_digitBytes`, `parseRow_encodeRow`, `decodeRowsAux_encode`, `decode_encode`, `encode_injective`, `encode_swap_ne`, `loopEncode_from_zero`, `encode_sampleRows_swap_ne` |

`Classical.choice` is present on eighteen theorems, and this page records it as observed
rather than claiming its absence: the module text contains no `Classical.` call and no
`by_contra`, so the dependency is inherited from library lemmas the proofs use, not
introduced by a classical case split in the serializer. It is inside the repository's
allowed axiom set (`propext`, `Classical.choice`, `Quot.sound`), which is the set every
report names; no report names `sorryAx` or any other axiom.

## 9. What this does not claim

- **No refinement.** This page does not claim that the pinned C `write_mapping` produces
  these bytes. That source-execution claim belongs to the pilot composition (N11), built on
  the write-request boundary (N10), which consumes the loop's pair result and the
  emitted-text law.
- **No buffer contents.** That the allocation's initialized prefix holds the emitted
  bytes is a memory statement for the allocation contracts (N3) and the `write_full`
  boundary (N10), not a claim here.
- **No allocation failure.** `xmalloc_T` returning `NULL` and the C `pos == NULL` exit are
  outside; the model's `none` is the formatting failure outcome only.
- **No syscall behaviour.** Partial writes, errors and kernel acceptance of the mapping
  request are outside.
- **No decoder completeness.** The accepted language is a strict superset of the
  encoder's image, and only the image direction is proved. There is no theorem that a
  decodable text is canonical or that `encode (decode bs) = bs`.
