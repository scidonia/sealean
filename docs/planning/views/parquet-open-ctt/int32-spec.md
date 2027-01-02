# Backend-independent Parquet INT32 decoder specification and domain

`experiments/parquet/ParquetSpec/Int32Spec.lean` (module
`ParquetSpec.Int32Spec`, namespace `ParquetSpec.Int32`) defines the
backend-independent abstract Parquet INT32 PLAIN input, its decidable
admissible domain, concrete little-endian byte representations and the public
`ParquetSpec.Int32.decodeInt32s` decoder with its observation, rejection and
buffer-application vocabulary. The module proves kernel-checked domain
coverage, totality and existence, rejection coverage, uniqueness of decoded
observations, exact ordered signed values, output tags, consumed-byte count,
untouched input suffix, zero count, both signed extremes, trailing bytes,
rejection without output or `consumed` mutation, and reachable success and
rejection witnesses. `experiments/parquet/ParquetSpec/Int32Examples.lean`
further checks the frozen 13-row public test domain against the decoder.

This page records the exact module, import and namespace surface, the public
API definitions, the delivered theorem inventory and stated facts, the frozen
public test-domain table, the frozen C `decode_plain_values` `TYPE_INT32`
differential expectations for downstream source-binding and client checks, the
reproducible build commands, and the observed `#print axioms` census and source
digests.

## 1. Purpose, scope and trust boundaries

### Purpose

The specification fixes once, in the shared `experiments/parquet` package, the
abstract target for Parquet PLAIN INT32 decoding used by downstream
source-binding, Open CTT, Iris-Lean and client work. Its decoder is bounded:
the requested count is an `Int` that must lie in `[0, maxCount]`, the input must
contain at least `4 * count` bytes, values are read as little-endian 32-bit
words and interpreted as signed 32-bit integers in input byte order, and the
decoder reports the ordered tagged values, the consumed byte count and the
untouched suffix. Inputs outside the admissible domain are rejected, including
negative counts, counts above `maxCount` and inputs whose byte length is below
`4 * count`.

### Scope

The deliverables in scope are:

- `experiments/parquet/ParquetSpec/Int32Spec.lean` — the definitions and
  kernel-checked theorems of namespace `ParquetSpec.Int32`;
- `experiments/parquet/ParquetSpec/Int32Examples.lean` — the frozen test-domain
  type and table and its three decidable checks, in the same namespace;
- this page — the frozen public test-domain table, the C differential
  expectations and the recorded evidence.

The existing `ParquetSpec.Core` and `ParquetSpec.Decode` modules are reused
unchanged. The existing `ParquetSpec.decodeInt32s` in `ParquetSpec.Decode` is
not renamed, edited or aliased; the new decoder is fully qualified
`ParquetSpec.Int32.decodeInt32s`.

### Trust boundaries

- `ParquetSpec.Int32Spec` imports only `ParquetSpec.Decode`, which imports
  `ParquetSpec.Core`. No new Lake package dependency, toolchain change, package
  file edit or additional module import is introduced.
- The module reuses the shared vocabulary `Byte := UInt8`, `Bytes := List
  Byte`, `listGet?`, `readU32LE` and `signed32` from `ParquetSpec`. The signed
  interpretation of a little-endian word is `signed32 (u32LEAt data (4 * i))`.
- `ParquetSpec.Int32.decodeInt32s` and `ParquetSpec.Int32.applyDecode` are pure
  Lean functions over abstract `Input`, `Bytes`, `Observation`, `Buffer` and
  `DecodeResult` values. No new executable semantics beyond these definitions is
  introduced.
- The allowed axiom set is `{propext, Classical.choice, Quot.sound}` and
  `sorryAx` is forbidden. Every declaration in the observed census lies within
  that ceiling, with no `sorryAx`.
- The specification makes no compiler, ABI, lowering or machine-correspondence
  claim and no claim about C execution. The C reader anchors in
  `experiments/parquet/c/parquet_read.c` — `PARQUET_MAX_VALUES`,
  `read_u32_le`, `signed_from_u32`, the `TYPE_INT32` path of
  `decode_plain_values`, `PARQUET_TAG_INT32` and its `*consumed = need` update —
  shape the abstraction, while the C expectations in section 5 are frozen
  differential test expectations only. No source-binding theorem is proved
  here; such a binding is separate downstream work.

## 2. Module, imports, namespace and public API

### Module and import record

| Module | Source path | Imports | Namespace |
| --- | --- | --- | --- |
| `ParquetSpec.Int32Spec` | `experiments/parquet/ParquetSpec/Int32Spec.lean` | `ParquetSpec.Decode` | `ParquetSpec.Int32` |
| `ParquetSpec.Int32Examples` | `experiments/parquet/ParquetSpec/Int32Examples.lean` | `ParquetSpec.Int32Spec` | `ParquetSpec.Int32` |

`Int32Spec.lean` begins with `import ParquetSpec.Decode`, declares
`namespace ParquetSpec.Int32`, and opens `ParquetSpec` for the shared
`Byte`, `Bytes`, `listGet?`, `readU32LE` and `signed32` vocabulary.
`Int32Examples.lean` begins with `import ParquetSpec.Int32Spec` and declares the
same namespace. `Int32Spec` imports `ParquetSpec.Decode`, which imports
`ParquetSpec.Core`, and `Int32Examples` imports `ParquetSpec.Int32Spec`; no new
Lake package dependency is introduced.

### Count bound, abstract input and admissible domain

```lean
def maxCount : Int := 4194304

structure Input where
  count : Int
  data : Bytes
deriving Repr, DecidableEq

def Admissible (input : Input) : Prop :=
  0 ≤ input.count ∧ input.count ≤ maxCount ∧
    4 * input.count.toNat ≤ input.data.length

instance admissibleDecidable (input : Input) : Decidable (Admissible input) := by
  unfold Admissible
  infer_instance
```

`maxCount` is `4194304` (`4 * 1024 * 1024`), matching the C
`PARQUET_MAX_VALUES` bound. The count is an `Int` so negative counts remain
representable and are rejected explicitly.
`Admissible input` is the conjunction of the count lower bound, the count upper
bound and sufficient bytes for `4 * input.count.toNat`; `admissibleDecidable`
provides a kernel-reducible `Decidable` instance.

### Concrete little-endian byte representation

```lean
def byteAt (data : Bytes) (i : Nat) : Byte :=
  (listGet? data i).getD 0

def wordBytes (raw : UInt32) : Bytes :=
  [UInt8.ofNat (raw.toNat % 256),
   UInt8.ofNat ((raw.toNat / 256) % 256),
   UInt8.ofNat ((raw.toNat / 65536) % 256),
   UInt8.ofNat ((raw.toNat / 16777216) % 256)]

def u32LEAt (data : Bytes) (off : Nat) : UInt32 :=
  UInt32.ofNat ((byteAt data off).toNat +
    256 * (byteAt data (off + 1)).toNat +
    65536 * (byteAt data (off + 2)).toNat +
    16777216 * (byteAt data (off + 3)).toNat)
```

`byteAt` is the total byte lookup with `0` for out-of-range indices.
`wordBytes` encodes a 32-bit word as four little-endian bytes, and `u32LEAt`
reads the little-endian 32-bit word at a byte offset using `byteAt`. The value
at ordered index `i` is `signed32 (u32LEAt data (4 * i))`, matching the
per-value byte extraction pattern used by the C reader.

### Output types, decoder, relations and buffer application

```lean
inductive OutputTag where
  | int32
deriving Repr, DecidableEq, BEq

structure OutputValue where
  tag : OutputTag
  value : Int
deriving Repr, DecidableEq

structure Observation where
  values : List OutputValue
  consumed : Nat
  rest : Bytes
deriving Repr, DecidableEq

inductive DecodeResult where
  | ok (obs : Observation)
  | reject
deriving Repr, DecidableEq

structure Buffer where
  output : List OutputValue
  consumed : Nat
deriving Repr, DecidableEq

def decodeInt32s (input : Input) : DecodeResult :=
  if input.count < 0 ∨ maxCount < input.count then
    .reject
  else
    let n := input.count.toNat
    let need := 4 * n
    if input.data.length < need then
      .reject
    else
      .ok
        { values := (List.range n).map (fun i =>
            { tag := OutputTag.int32,
              value := signed32 (u32LEAt input.data (4 * i)) }),
          consumed := need,
          rest := input.data.drop need }

def Observes (input : Input) (obs : Observation) : Prop :=
  decodeInt32s input = .ok obs

def Rejects (input : Input) : Prop :=
  decodeInt32s input = .reject

def applyDecode (input : Input) (buffer : Buffer) : Bool × Buffer :=
  match decodeInt32s input with
  | .ok obs => (true, { output := obs.values, consumed := obs.consumed })
  | .reject => (false, buffer)
```

`decodeInt32s` first rejects a negative count or a count above `maxCount`
without computing a byte requirement, then rejects when
`input.data.length < 4 * input.count.toNat`, and otherwise returns an
observation whose ordered values are tagged `OutputTag.int32`, whose `consumed`
is `4 * input.count.toNat`, and whose `rest` is
`input.data.drop (4 * input.count.toNat)`. `Observes input obs` is definitional
equality `decodeInt32s input = .ok obs`, and `Rejects input` is definitional
equality `decodeInt32s input = .reject`. `applyDecode` returns
`(true, { output := obs.values, consumed := obs.consumed })` on an observation
and returns `(false, buffer)` unchanged on rejection.

## 3. Theorem inventory and stated facts

All declarations below are in namespace `ParquetSpec.Int32`. The statements are
quoted from the delivered `experiments/parquet/ParquetSpec/Int32Spec.lean`.

### Concrete byte bridge

```lean
theorem wordBytes_length (raw : UInt32) : (wordBytes raw).length = 4

theorem readU32LE_wordBytes (raw : UInt32) (rest : Bytes) :
    readU32LE (wordBytes raw ++ rest) = some (raw, rest)

theorem u32LEAt_eq_readU32LE {data : Bytes} {off : Nat}
    (h : off + 4 ≤ data.length) :
    readU32LE (data.drop off) =
      some (u32LEAt data off, data.drop (off + 4))
```

`wordBytes` emits exactly four bytes. Reading back from `wordBytes raw ++ rest`
with the existing `readU32LE` returns `raw` and the suffix. When four bytes are
available at `off`, `readU32LE (data.drop off)` returns the word
`u32LEAt data off` and the remainder `data.drop (off + 4)`.

### Closed form and domain coverage

```lean
theorem decodeInt32s_of_admissible {input : Input} (h : Admissible input) :
    decodeInt32s input =
      .ok { values := (List.range input.count.toNat).map (fun i =>
              { tag := OutputTag.int32,
                value := signed32 (u32LEAt input.data (4 * i)) }),
            consumed := 4 * input.count.toNat,
            rest := input.data.drop (4 * input.count.toNat) }

theorem admissible_iff_observes (input : Input) :
    Admissible input ↔ ∃ obs : Observation, Observes input obs

theorem admissible_of_observes {input : Input} {obs : Observation}
    (h : Observes input obs) : Admissible input

theorem decode_total {input : Input} (h : Admissible input) :
    ∃ obs : Observation, Observes input obs
```

For every admissible input, `decodeInt32s_of_admissible` gives the exact
closed-form observation. `admissible_iff_observes` is the exact domain coverage
equivalence between admissible inputs and the existence of a successful
observation; `admissible_of_observes` is the converse consequence from an
observation to admissibility (`Observes input obs → Admissible input`), and
`decode_total` states totality/existence of a successful observation from
admissible domain membership.

### Rejection coverage and whole-input totality

```lean
theorem admissible_iff_not_rejects (input : Input) :
    Admissible input ↔ ¬ Rejects input

theorem observes_or_rejects (input : Input) :
    (∃ obs : Observation, Observes input obs) ∨ Rejects input
```

Rejection coverage is the exact equivalence: an input is admissible exactly
when the public decoder does not reject it. Whole-input totality states that
every input either has a successful observation or is rejected; this is the
whole-input dichotomy over the two `DecodeResult` constructors.

### Zero count

```lean
theorem decode_zero (data : Bytes) :
    decodeInt32s ⟨0, data⟩ =
      .ok { values := [], consumed := 0, rest := data }
```

For count `0`, decoding succeeds with no values, `consumed = 0` and the input
bytes returned unchanged as the suffix, for every `data`.

### Uniqueness of observations

```lean
theorem observes_unique {input : Input} {obs₁ obs₂ : Observation}
    (h₁ : Observes input obs₁) (h₂ : Observes input obs₂) : obs₁ = obs₂
```

Any two successful observations of the same input are equal.

### Exact ordered signed values, output length and tags

```lean
theorem observes_output_exact {input : Input} {obs : Observation}
    (h : Observes input obs) :
    obs.values =
      (List.range input.count.toNat).map (fun i =>
        { tag := OutputTag.int32,
          value := signed32 (u32LEAt input.data (4 * i)) })

theorem observes_length {input : Input} {obs : Observation}
    (h : Observes input obs) :
    obs.values.length = input.count.toNat

theorem observes_tags {input : Input} {obs : Observation}
    (h : Observes input obs) :
    ∀ v ∈ obs.values, v.tag = OutputTag.int32
```

Every successful observation has exactly `input.count.toNat` ordered values,
the value at index `i` is the signed interpretation of the little-endian word
at byte offset `4 * i`, and every emitted value carries tag `OutputTag.int32`.

### Consumed bytes and untouched suffix

```lean
theorem observes_consumed {input : Input} {obs : Observation}
    (h : Observes input obs) :
    obs.consumed = 4 * input.count.toNat

theorem observes_suffix {input : Input} {obs : Observation}
    (h : Observes input obs) :
    obs.rest = input.data.drop (4 * input.count.toNat) ∧
    input.data.take obs.consumed ++ obs.rest = input.data
```

Every successful observation consumes exactly `4 * input.count.toNat` bytes;
its `rest` is the input suffix after those bytes, and the consumed prefix
concatenated with `rest` reconstructs the input bytes.

### Trailing bytes

```lean
theorem decode_trailing_bytes (input : Input) (suffix : Bytes)
    (h : Admissible input) :
    ∃ obs obs' : Observation,
      Observes input obs ∧
      Observes { input with data := input.data ++ suffix } obs' ∧
      obs'.values = obs.values ∧
      obs'.consumed = obs.consumed ∧
      obs'.rest = obs.rest ++ suffix
```

Appending trailing bytes to an admissible input leaves the ordered values and
consumed byte count unchanged and appends those bytes to the untouched suffix.

### Signed extremes

```lean
theorem decode_min_int32 :
    decodeInt32s ⟨1, [0, 0, 0, 128]⟩ =
      .ok { values := [{ tag := OutputTag.int32, value := -2147483648 }],
            consumed := 4, rest := [] }

theorem decode_max_int32 :
    decodeInt32s ⟨1, [255, 255, 255, 127]⟩ =
      .ok { values := [{ tag := OutputTag.int32, value := 2147483647 }],
            consumed := 4, rest := [] }
```

Bytes `[0, 0, 0, 128]` decode to the minimum signed INT32 value `-2147483648`,
and bytes `[255, 255, 255, 127]` decode to the maximum signed INT32 value
`2147483647`.

### Rejections without buffer or consumed mutation

```lean
theorem reject_negative_count (input : Input) (h : input.count < 0) :
    Rejects input ∧
    ∀ buffer : Buffer, applyDecode input buffer = (false, buffer)

theorem reject_excessive_count (input : Input) (h : maxCount < input.count) :
    Rejects input ∧
    ∀ buffer : Buffer, applyDecode input buffer = (false, buffer)

theorem reject_truncated (input : Input) (h0 : 0 ≤ input.count)
    (hmax : input.count ≤ maxCount)
    (hlen : input.data.length < 4 * input.count.toNat) :
    Rejects input ∧
    ∀ buffer : Buffer, applyDecode input buffer = (false, buffer)
```

Negative counts, counts above `maxCount`, and valid-count inputs with fewer
than `4 * input.count.toNat` bytes are all rejected. In every such case,
`applyDecode` returns `(false, buffer)` for every initial buffer, leaving
`output` and `consumed` unchanged.

### Buffer application on success and reachable witnesses

```lean
theorem applyDecode_observes {input : Input} {obs : Observation}
    (h : Observes input obs) (buffer : Buffer) :
    applyDecode input buffer =
      (true, { output := obs.values, consumed := obs.consumed })

theorem reachable_success :
    Admissible (⟨1, [1, 0, 0, 0]⟩ : Input) ∧
    Observes ⟨1, [1, 0, 0, 0]⟩
      { values := [{ tag := OutputTag.int32, value := 1 }],
        consumed := 4, rest := [] }

theorem reachable_rejection : Rejects ⟨-1, []⟩
```

On a successful observation, `applyDecode` overwrites the buffer's `output` and
`consumed` with the observation fields and returns `true`. The concrete input
`⟨1, [1, 0, 0, 0]⟩` is admissible and observes the single tagged value `1` with
`consumed = 4` and empty suffix; the input `⟨-1, []⟩` is a reachable rejection
state.

### Proof-level helper lemmas

The module also contains the following proof-level helper declarations used by
the concrete-byte, suffix and domain arguments; they are not part of the frozen
downstream decoder interface.

```lean
theorem low32_decomp (r : Nat) (h : r < 2 ^ 32) :
    r % 256 + 256 * ((r / 256) % 256) + 65536 * ((r / 65536) % 256) +
        16777216 * ((r / 16777216) % 256) = r

theorem listGet?_drop (data : Bytes) (off k : Nat) :
    listGet? (data.drop off) k = listGet? data (off + k)

theorem drop4_eq {l : Bytes} (h : 4 ≤ l.length) :
    l = (listGet? l 0).getD 0 :: (listGet? l 1).getD 0 ::
        (listGet? l 2).getD 0 :: (listGet? l 3).getD 0 :: l.drop 4

theorem listGet?_append_left (a b : Bytes) (i : Nat) (h : i < a.length) :
    listGet? (a ++ b) i = listGet? a i

theorem byteAt_append_left (data suffix : Bytes) (i : Nat) (h : i < data.length) :
    byteAt (data ++ suffix) i = byteAt data i

theorem u32LEAt_append_left (data suffix : Bytes) (off : Nat)
    (h : off + 4 ≤ data.length) :
    u32LEAt (data ++ suffix) off = u32LEAt data off

theorem drop_append_of_le {a b : Bytes} {n : Nat} (h : n ≤ a.length) :
    (a ++ b).drop n = a.drop n ++ b
```

### Examples module checks

`experiments/parquet/ParquetSpec/Int32Examples.lean` also defines `TestRow`,
`exampleBuffer` and the 13-row `frozenTestDomain`, and proves:

```lean
theorem frozenTestDomain_checks :
    frozenTestDomain.all (fun row =>
      decide (decodeInt32s row.input = row.expected)) = true

theorem frozenTestDomain_rejections_leave_buffer :
    frozenTestDomain.all (fun row =>
      match row.expected with
      | .reject => decide (applyDecode row.input exampleBuffer = (false, exampleBuffer))
      | .ok _ => true) = true

theorem frozenTestDomain_has_success_and_rejection :
    frozenTestDomain.any (fun row =>
      match row.expected with | .ok _ => true | .reject => false) = true ∧
    frozenTestDomain.any (fun row =>
      match row.expected with | .ok _ => false | .reject => true) = true
```

Together these kernel-check that every row of the frozen table matches
`decodeInt32s`, that every rejection row leaves the sentinel `exampleBuffer`
(`{ output := [{ tag := OutputTag.int32, value := 77 }], consumed := 41 }`)
unchanged under `applyDecode`, and that both success and rejection rows occur
in the frozen domain.

## 4. Frozen public test domain

The public test domain is frozen in
`experiments/parquet/ParquetSpec/Int32Examples.lean` as
`ParquetSpec.Int32.frozenTestDomain : List TestRow`, using

```lean
structure TestRow where
  name : String
  input : Input
  expected : DecodeResult
deriving Repr, DecidableEq
```

The table below is the exact 13-row expansion of `frozenTestDomain`: row names,
`Input` counts and decimal byte lists, and expected `decodeInt32s` results
agree row for row. The eight success rows are `zero-empty` through
`trailing-bytes`; the five rejection rows are `negative-count` through
`truncated-partial`. Rejection rows carry expected result `.reject`, and
`frozenTestDomain_rejections_leave_buffer` checks that all of them leave
`exampleBuffer` unchanged.

| Row name | `count` | `data` bytes | Expected `decodeInt32s` result |
| --- | ---: | --- | --- |
| `zero-empty` | 0 | `[]` | `.ok { values := [], consumed := 0, rest := [] }` |
| `zero-trailing` | 0 | `[1, 2, 3]` | `.ok { values := [], consumed := 0, rest := [1, 2, 3] }` |
| `one-positive` | 1 | `[1, 0, 0, 0]` | `.ok { values := [{ tag := OutputTag.int32, value := 1 }], consumed := 4, rest := [] }` |
| `one-negative` | 1 | `[255, 255, 255, 255]` | `.ok { values := [{ tag := OutputTag.int32, value := -1 }], consumed := 4, rest := [] }` |
| `min-int32` | 1 | `[0, 0, 0, 128]` | `.ok { values := [{ tag := OutputTag.int32, value := -2147483648 }], consumed := 4, rest := [] }` |
| `max-int32` | 1 | `[255, 255, 255, 127]` | `.ok { values := [{ tag := OutputTag.int32, value := 2147483647 }], consumed := 4, rest := [] }` |
| `ordered-mixed` | 2 | `[1, 0, 0, 0, 255, 255, 255, 255]` | `.ok { values := [{ tag := OutputTag.int32, value := 1 }, { tag := OutputTag.int32, value := -1 }], consumed := 8, rest := [] }` |
| `trailing-bytes` | 2 | `[1, 0, 0, 0, 2, 0, 0, 0, 9, 8, 7]` | `.ok { values := [{ tag := OutputTag.int32, value := 1 }, { tag := OutputTag.int32, value := 2 }], consumed := 8, rest := [9, 8, 7] }` |
| `negative-count` | -1 | `[1, 0, 0, 0]` | `.reject` |
| `excessive-count` | 4194305 | `[]` | `.reject` |
| `at-max-truncated` | 4194304 | `[]` | `.reject` |
| `truncated-one` | 1 | `[1, 0, 0]` | `.reject` |
| `truncated-partial` | 2 | `[1, 0, 0, 0, 2, 0, 0]` | `.reject` |

The boundary rows use `maxCount = 4194304`: `excessive-count` is
`maxCount + 1` and rejects on the count branch, while `at-max-truncated` has the
maximum admissible count with empty data and rejects on the byte-length branch.
The `negative-count` row has count `-1` with four bytes and rejects on the
count branch before any length comparison.

## 5. Frozen C `decode_plain_values` `TYPE_INT32` differential expectations

These expectations are frozen for downstream source-binding and client checks
against the existing C reader. They refer to
`decode_plain_values(data, available, physical_type, type_length, count, out,
consumed)` in `experiments/parquet/c/parquet_read.c` with
`physical_type = TYPE_INT32`, `type_length = 0`, `available =
row.input.data.length`, `count` equal to the row's `Input.count`, and the frozen
`row.input.data` bytes. They are differential expectations only; this
specification proves no theorem about C execution, ABI, layout or
machine-correspondence, and no source-binding claim is made here.

For every success row of the frozen domain — `zero-empty`, `zero-trailing`,
`one-positive`, `one-negative`, `min-int32`, `max-int32`, `ordered-mixed` and
`trailing-bytes` — the expected C behaviour is:

- the call returns `1`;
- it writes exactly `count` entries of `out`, with `out[i].tag ==
  PARQUET_TAG_INT32` and `out[i].int_value` equal to the exact ordered signed
  value at index `i` in the frozen table;
- it sets `*consumed = 4 * count`;
- entries of `out` at indices `≥ count` and bytes of `data` at offsets `≥
  *consumed` are left untouched, and the input bytes are not modified.

The exact ordered signed values and consumed counts for the success rows are:

| Row name | `count` | Ordered signed values | `*consumed` |
| --- | ---: | --- | ---: |
| `zero-empty` | 0 | `[]` | 0 |
| `zero-trailing` | 0 | `[]` | 0 |
| `one-positive` | 1 | `[1]` | 4 |
| `one-negative` | 1 | `[-1]` | 4 |
| `min-int32` | 1 | `[-2147483648]` | 4 |
| `max-int32` | 1 | `[2147483647]` | 4 |
| `ordered-mixed` | 2 | `[1, -1]` | 8 |
| `trailing-bytes` | 2 | `[1, 2]` | 8 |

For `trailing-bytes`, bytes at offsets `8, 9, 10` (`[9, 8, 7]`) are beyond
`*consumed = 8` and must remain untouched. For `zero-empty` and `zero-trailing`,
`*consumed = 0` and no `out` entry is written.

For every rejection row — `negative-count`, `excessive-count`,
`at-max-truncated`, `truncated-one` and `truncated-partial` — the expected C
behaviour is:

- the call returns `0`;
- it leaves `out` entries and `*consumed` unchanged, whatever their initial
  sentinel values, and leaves the input bytes unchanged.

## 6. Reproducible build and evidence commands

All Lean and Lake evaluation for these modules runs under the repository's
pinned Lean 4.35.0 flake dev shell. From the repository root, the single-target
build for the specification module is:

```sh
nix develop "path:$PWD" -c bash -c 'cd experiments/parquet && lake build ParquetSpec.Int32Spec'
```

The examples module build is:

```sh
nix develop "path:$PWD" -c bash -c 'cd experiments/parquet && lake build ParquetSpec.Int32Examples'
```

Both targets can also be built in one invocation:

```sh
nix develop "path:$PWD" -c bash -c 'cd experiments/parquet && lake build ParquetSpec.Int32Spec ParquetSpec.Int32Examples'
```

Each command is invoked through the flake's `path:$PWD` source so the
evaluation reads the checked-out tree. The build logs and proof receipts record
`Build completed successfully (5 jobs).` when `ParquetSpec.Int32Spec` and
`ParquetSpec.Int32Examples` are built together with their `ParquetSpec.Core`
and `ParquetSpec.Decode` dependencies. The examples module's three
decidable checks elaborate during the same build, so a successful
`ParquetSpec.Int32Examples` build includes a kernel check of all 13 frozen rows,
their rejection buffer preservation and the presence of both outcome kinds.

The observed `#print axioms` census was taken over the declarations listed in
section 7 in the same pinned environment, against the built modules.

## 7. Allowed axioms, source digests and observed `#print axioms` census

### Axiom policy and source digests

The allowed axiom set is `{propext, Classical.choice, Quot.sound}` and `sorryAx`
is forbidden. Every declaration in the observed census lies within that set,
and no `sorryAx` appears.

The delivered Lean source bytes have the following digests, matching the
recorded proof receipts:

| Module | Bytes | SHA-256 |
| --- | ---: | --- |
| `experiments/parquet/ParquetSpec/Int32Spec.lean` | 15068 | `ab1075542abe323bf22e659aa591515da47264942a9aefc4010bf2a963ae8790` |
| `experiments/parquet/ParquetSpec/Int32Examples.lean` | 3114 | `7ca57b08c280eb4ebf9163cf9a3b3c10d2164b10b1c8b70bd164bb1e06fbfc57` |

### Observed `#print axioms` census

The 31 declarations in the census are grouped by their observed axiom
footprint. The three definitions are included and depend on no axioms.

**No axioms** (14 declarations): `ParquetSpec.Int32.decodeInt32s`,
`ParquetSpec.Int32.applyDecode`, `ParquetSpec.Int32.frozenTestDomain`,
`ParquetSpec.Int32.admissibleDecidable`, `ParquetSpec.Int32.observes_unique`,
`ParquetSpec.Int32.decode_min_int32`, `ParquetSpec.Int32.decode_max_int32`,
`ParquetSpec.Int32.applyDecode_observes`, `ParquetSpec.Int32.reachable_success`,
`ParquetSpec.Int32.reachable_rejection`,
`ParquetSpec.Int32.observes_or_rejects`,
`ParquetSpec.Int32.frozenTestDomain_checks`,
`ParquetSpec.Int32.frozenTestDomain_rejections_leave_buffer`,
`ParquetSpec.Int32.frozenTestDomain_has_success_and_rejection`.

**Axioms `[propext]`** (1 declaration):
`ParquetSpec.Int32.wordBytes_length`.

**Axioms `[propext, Quot.sound]`** (15 declarations):
`ParquetSpec.Int32.u32LEAt_eq_readU32LE`, `ParquetSpec.Int32.decode_zero`,
`ParquetSpec.Int32.decodeInt32s_of_admissible`,
`ParquetSpec.Int32.admissible_iff_observes`, `ParquetSpec.Int32.decode_total`,
`ParquetSpec.Int32.observes_output_exact`, `ParquetSpec.Int32.observes_tags`,
`ParquetSpec.Int32.observes_consumed`, `ParquetSpec.Int32.observes_suffix`,
`ParquetSpec.Int32.decode_trailing_bytes`,
`ParquetSpec.Int32.reject_negative_count`,
`ParquetSpec.Int32.reject_excessive_count`,
`ParquetSpec.Int32.reject_truncated`,
`ParquetSpec.Int32.admissible_iff_not_rejects`,
`ParquetSpec.Int32.observes_length`.

**Axioms `[propext, Classical.choice, Quot.sound]`** (1 declaration):
`ParquetSpec.Int32.readU32LE_wordBytes`.

The helper lemmas of section 3 and `admissible_of_observes` are not part of
this 31-declaration census; the census covers the frozen decoder, observation,
rejection, reachable-witness and examples declarations listed above. No
declaration reports any axiom outside the allowed set.
