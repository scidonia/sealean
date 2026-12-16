# newuidmap checked conversion

This page is the normative record of the pinned unsigned conversion behind
`newuidmap`'s three `a2i` calls, as modelled and proved in
`Sealean/Newuidmap/Conversion.lean` (namespace `Sealean.Newuidmap`): the status and
error vocabulary, the numeric bounds, the base-0 numeral scanner, the executable
reference, the accepted language with its soundness and completeness theorems, the
row parser's three calls and the bounds they imply, the checked fixtures, the
reference-vs-C differential, and the axiom footprint of the twenty-five theorems.

The theory handoff `docs/planning/sealean-newuidmap-theory-handoff.md` splits the work
into policy, C source and representation, and environment layers. This page belongs to
the C-source layer: it reads the selected conversion helper before fixing the accepted
syntax, and every statement below is stated against the pinned text named in section 2.
The policy layer is `docs/planning/newuidmap-policy.md`; the ordering of the layers is
in `docs/planning/ROADMAP.newuidmap.md`.

## 1. Scope and boundary

The module gives one C function chain an executable Lean reference and a proved
contract over it. It models exactly the observable results of the chain — the `int`
return of `a2i`, the `errno` it installs, and the value written through its output
pointer — for the three call sites in the parser.

- **Interface.** `parseRef`, `Accepts` and `parseRow`'s bounds are what the
  verifier-composition layer consumes: it must turn a parsed field into a row premise
  through `Accepts`, and it may cite the endpoint bounds rather than re-derive them.
  The bounds are `convU32Max` and `convU64Max`; the policy module already declares an
  unrelated `u64Max`, so this module does not redeclare it.
- **Excluded.** No claim is made about a compiler, a binary, a kernel-applied mapping,
  `/etc/subuid` text, NSS, allocation, serialization, or verifier composition. The
  differential of section 9 samples the pinned helpers; it is not a refinement proof.
- **Out-of-model branches.** The `EINVAL` guard for a nonzero base outside `2..36`
  cannot fire at base 0, and the `endp` out-parameter is `NULL` at all three calls, so
  neither is modelled.
- **Module shape.** One file, importing exactly `Init.Omega` and
  `Init.Data.List.Lemmas`: no Mathlib, no Lake dependency, no added axiom. Two
  `Prop`-valued definitions (`AllDigits`, `AllSpace`) carry `attribute [reducible]`,
  because instance search does not unfold a plain `def` in Lean 4.35.0 and `decide`
  would not synthesize a `Decidable` instance for them. The annotation changes no
  declaration, binder, hypothesis or conclusion.

## 2. The pinned chain

`a2i(unsigned long, &v, s, NULL, 0, lo, hi)` dispatches on the type to
`strtou_noneg`, which first asks a signed probe whether the numeral is negative and
otherwise delegates to the unsigned parser. Both parsers classify the same way. The
anchors below are the pinned shadow-utils text the model follows.

| fact | anchor |
| --- | --- |
| `a2i` selects `strtou_noneg` for `unsigned long`, defaults `min`/`max` with `DEFARG(minof/maxof)`, passes `&status` | `lib/atoi/a2i.h:21-44` (dispatch `:30-39`), `lib/macro.h:13-14`, `lib/typetraits.h:14-24`, `lib/sizeof.h:23` |
| `a2i` sets `errno = status` when nonzero and returns `-!!status` (0 or −1) | `lib/atoi/a2i.h:41-43` |
| `strtou_noneg` first calls `strtoi_(s, endp, base, 0, 1, status)`; if that returns `0` and status is `ERANGE` it returns `min` | `lib/atoi/strtoi/strtou_noneg.h:33-34` |
| otherwise `strtou_noneg` calls `strtou_(s, endp, base, min, max, status)` | `lib/atoi/strtoi/strtou_noneg.h:36` |
| `strtoi_` parses with `strtoimax(s, endp, base)` (base 0), classifies `ECANCELED` / `ERANGE` / `ENOTSUP` / 0 in that order, returns `MAX(min, MIN(max, n))` | `lib/atoi/strtoi/strtoi.h:47`, `:49-56`, `:60` |
| `strtou_` parses with `strtoumax(s, endp, base)`, the same classification order, the same clamp result | `lib/atoi/strtoi/strtou.h:47`, `:49-56`, `:60` |
| the parser makes three `a2i(unsigned long, …)` calls, bounds `[0, UINT_MAX-1]`, `[0, UINT_MAX-1]`, `[1, UINT_MAX - MAX(lower, upper)]`, and fails on `-1`, logging "subuid overflow" iff `errno == ERANGE` | `lib/idmapping.c:59`, `:66`, `:73`; tests `:60-62`, `:67-69`, `:74-76`; loop `:58`, return `:81` |
| the three fields are `unsigned long`; `ranges*3 != argc` is checked before the loop | `lib/idmapping.h:12-16`, `lib/idmapping.c:44` |
| LP64 profile: `unsigned long` and `uintmax_t` are 64-bit, `UINT_MAX` is 2^32−1 | `docs/planning/newuidmap-source-pin.md` §2-3 |
| the helper translation units supply the external definitions (the headers use `extern inline`), so the differential harness links all three `.c` files | `lib/atoi/strtoi/strtoi.c:12-13`, `strtou.c:12-13`, `strtou_noneg.c:12-13` |

Two facts decide the model. Both are derived from the pinned text, not assumed.

- **The early return fires exactly on a syntactically negative nonzero numeral.** With
  `min=0, max=1`, the probe returns `MAX(0, MIN(1, n))`, which is `0` iff the signed
  result `n ≤ 0`, and its status is `ERANGE` whenever the parsed value is negative,
  negative-overflows, or positive-overflows. A value above the probe's ceiling returns
  `1` with `ERANGE`, so the early return cannot fire on it: that branch needs both a
  zero return and `ERANGE`. With no trailing text, `n ∈ {0,1}` returns `n` with status
  `0`, and a numeral with no digits returns `0` with `ECANCELED`; trailing text after
  an in-range numeral gives `ENOTSUP` (so `"0x"` and `"1x"` are `ENOTSUP`, not
  success). So the probe stores `0` with `ERANGE` **iff the exact numeral value is
  negative**; `-0`, `+0`, `0` and positive overflow all fall through.
  Trailing text does not matter: the probe tests `n < min` before the end pointer, so
  `-5x` also takes the early return.
- **The unsigned stage never sees a negative value**, because every negative numeral
  is intercepted. The modular negation of a minus sign that `strtoumax` would perform
  is therefore unreachable, and the stored value is the exact nonnegative numeral
  value, with `-0` giving `0`. That is why `parseRef` needs no 2^64 wrap arithmetic.

Classification order, shared by both parsers: no digits gives `ECANCELED`; a parse
error, `n < min` or `n > max` gives `ERANGE`; trailing text gives `ENOTSUP`; otherwise
success. A numeral above 2^64−1, or below `lo`, or above `hi`, is therefore a range
error **even when trailing text is present**.

## 3. Status, error and stored value

```lean
inductive ConvStatus where
  | ok | canceled | range | notsup

structure ConvResult where
  status : ConvStatus
  value : Nat

inductive ConvErr where
  | canceled | range | notsup

def ConvStatus.toErr : ConvStatus → Option ConvErr

def convU32Max : Nat := 2 ^ 32 - 1
def convU64Max : Nat := 2 ^ 64 - 1
```

`ConvStatus` models the four observable outcomes of the chain, `ConvErr` the `errno`
projection, and `ConvStatus.toErr` is total with `ok ↦ none`. No numeric `errno`
values are invented: the model keeps the symbolic codes, and the differential observes
the host's `ERANGE`/`ECANCELED`/`ENOTSUP`.

`ConvResult` is the (status, stored value) pair. The C macro computes
`MAX(min, MIN(max, n))` and stores it **before** testing the status, so the value is
observable on failure even though the parser discards it. `parseRef` returns the exact
clamped value in every branch:

```lean
def clamp (lo hi n : Nat) : Nat := Nat.max lo (Nat.min hi n)
```

- canceled: `clamp lo hi 0`;
- negative numeral: `lo` (the early return's stored `min` argument);
- overflow above 2^64−1: `clamp lo hi convU64Max` (the unsigned parser saturates);
- below `lo` or above `hi`: `clamp lo hi v`;
- trailing text: the numeral `v`;
- accepted: `v`.

`a2iRef` models the `int` return (0 or −1) and `a2iErrno` the `errno` the macro
installs. The parser's overflow-logging test is the conjunction of `a2iRef = -1` and
`a2iErrno = some .range`; `a2iErrno_eq_range_iff` proves the second is exactly the
`range` status.

## 4. The accepted language

```lean
def AllDigits (p : Char → Bool) (cs : List Char) : Prop := cs.all p = true
def AllSpace  (cs : List Char) : Prop := cs.all isSpace = true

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

def Denotes (s : List Char) (v : Nat) : Prop
def Accepts (s : List Char) (lo hi v : Nat) : Prop :=
  Denotes s v ∧ lo ≤ v ∧ v ≤ hi
```

`DenotesBody` is the base-0 grammar, and its three constructors are disjoint:

| shape | body | value |
| --- | --- | --- |
| hex | `'0'` then `x`/`X` then a nonempty run of hex digits | `hexVal` of the run |
| octal | `'0'` then a run of octal digits (possibly empty) | `octVal` of the run |
| decimal | a digit `'1'..'9'` then a run of decimal digits | `decVal` of the body |

These are exactly the three shapes the base-0 longest-prefix scan can produce.
`"08"` is not a denotation (the octal run stops at `8`), `"0b101"` is not one (base 0
has no binary form), and neither is `"0x"` (a hex prefix needs a digit). `Denotes`
prefixes the body with a run of C-locale whitespace and one optional sign;
`SignAllows .minus v` is `v = 0`, so a minus sign is accepted only on a zero
denotation (`-0`, `-0x0`, `-00`).

The whitespace set is not core `Char.isWhitespace`: C's `isspace` in the "C" locale
is space, tab, newline, vertical tab, form feed and carriage return (codes 32, 9,
10, 11, 12, 13), while the core predicate omits vertical tab and form feed. `isSpace`
lists all six, and the fixtures include vertical tab and form feed.

Character classification is written on `c.toNat` with `Nat` comparisons rather than
`Char` literal equality, so kernel reduction of a guard or witness never depends on
`Char.decEq`'s instance unfolding.

## 5. The executable reference

`scanBody` is the base-0 `strtoumax` scan; it returns the value and the unconsumed
remainder. Its branches mirror the standard:

| input prefix | consumed | value |
| --- | --- | --- |
| `'0'` then `x`/`X` then a nonempty hex run | the hex run | `hexVal` of the run |
| `'0'` then an octal digit | the octal run | `octVal` of the run |
| a digit `'1'..'9'` | the decimal run | `decVal` of the run |
| `'0'` then anything else (including nothing) | just `'0'` | 0 |

The last row is why `"0x"`, `"08"`, `"0b101"` and `"00x10"` are not unsupported
prefixes but numerals with trailing text.

`scanSignedNum` drops leading whitespace, strips one sign, and scans the body, returning the
sign, value and remainder. `parseRef` classifies in exactly the pinned order:

1. `scanSignedNum = none` gives `canceled`, stored value `clamp lo hi 0`;
2. minus sign with `0 < v` gives `range`, stored value `lo`;
3. `convU64Max < v` gives `range`, stored value `clamp lo hi convU64Max`;
4. `v < lo` or `hi < v` gives `range`, stored value `clamp lo hi v`;
5. a nonempty remainder gives `notsup`, stored value `v`;
6. otherwise `ok`, stored value `v`.

All definitions are total and executable: no `partial def`, no well-founded
recursion, no `unsafe`.

## 6. The parser's three calls

```lean
def rowUpperMax : Nat := convU32Max - 1

structure RowInputs where
  upper : List Char
  lower : List Char
  count : List Char

structure ParsedRow where
  upper : Nat
  lower : Nat
  count : Nat

def okValue (r : ConvResult) : Option Nat
def parseRow (i : RowInputs) : Option ParsedRow
def parseRows : List RowInputs → Option (List ParsedRow)
def RowsAccept : List RowInputs → List ParsedRow → Prop
```

`parseRow` performs the three calls in order through `okValue`, a projection that
yields the stored value only after a successful call, and fails the row at the first
unsuccessful one:

- `parseRef i.upper 0 rowUpperMax` with `rowUpperMax = UINT_MAX - 1`;
- `parseRef i.lower 0 rowUpperMax`;
- `parseRef i.count 1 (convU32Max - Nat.max l u)` for the stored `l`, `u`.

The bounds are the pinned `UINT_MAX - 1`, `UINT_MAX - 1` and `UINT_MAX - MAX(lower,
upper)`. The `Nat` subtraction in the third bound is exact on the reachable domain:
the first two calls already bound `l, u ≤ UINT_MAX - 1`, so `Nat.max l u ≤ UINT_MAX`
and the C expression cannot wrap. `parseRows` is the list fold; `RowsAccept` is the
input/row correspondence that completeness uses.

A consequence, stated once: `1 ≤ count` and `count + max(lower, upper) ≤ UINT_MAX`
give `lower + count ≤ UINT_MAX` and `upper + count ≤ UINT_MAX`. Both endpoints
therefore stay representable under the parser's own bounds; theorem `parseRow_sound`
states the five conjuncts.

## 7. Theorems

Twenty-five theorems, all kernel-checked and `sorry`-free. The scanner and the grammar
agree in both directions:

| theorem | statement |
| --- | --- |
| `scanBody_denotes_body` | `scanBody u = some (v, rest) → ∃ body, u = body ++ rest ∧ DenotesBody body v` |
| `scanBody_of_denotes_body` | `DenotesBody body v → scanBody body = some (v, [])` |
| `scan_some_denotes` | `scanSignedNum s = some ⟨sg, v, rest⟩ → ∃ pre body, s = pre ++ Sign.toChars sg ++ body ++ rest ∧ AllSpace pre ∧ DenotesBody body v` |

The reference and the accepted language are equivalent inside the 64-bit domain:

| theorem | statement |
| --- | --- |
| `parseRef_sound` | `status = ok → Accepts s lo hi value` |
| `parseRef_complete` | `hi ≤ convU64Max → Accepts s lo hi v → status = ok ∧ value = v` |
| `parseRef_ok_iff` | `hi ≤ convU64Max → (status = ok ∧ value = v ↔ Accepts s lo hi v)` |

Each failure status is named by the condition that produces it:

| theorem | condition |
| --- | --- |
| `parseRef_range_of_negative` | minus sign and `0 < v` → `range` |
| `parseRef_range_of_overflow` | `convU64Max < v` → `range` |
| `parseRef_range_of_lt_lo` | `v < lo` → `range` |
| `parseRef_range_of_gt_hi` | `hi < v` → `range` |
| `parseRef_canceled_iff` | `status = canceled ↔ scanSignedNum s = none` |
| `parseRef_notsup_iff` | `status = notsup ↔` a scanned nonnegative in-window numeral with a nonempty remainder |

The `a2i` observables and the row parser:

| theorem | statement |
| --- | --- |
| `a2iRef_eq_zero_iff` | `a2iRef s lo hi = 0 ↔ status = ok` |
| `a2iRef_eq_neg_one_iff` | `a2iRef s lo hi = -1 ↔ status ≠ ok` |
| `a2iErrno_eq_range_iff` | `a2iErrno s lo hi = some .range ↔ status = range` |
| `okValue_eq_some` | `okValue r = some v ↔ r.status = ok ∧ r.value = v` |
| `parseRow_spec` | a successful row carries the three exact `Accepts` conjuncts at the call bounds |
| `parseRow_sound` | a successful row has both starts `≤ UINT_MAX - 1`, `1 ≤ count`, and both endpoint sums `≤ UINT_MAX` |
| `parseRow_complete` | three `Accepts` conjuncts at the call bounds give `parseRow i = some ⟨u, l, c⟩` |
| `parseRow_none_of_upper` | an unsuccessful upper field gives `none` |
| `parseRow_none_of_lower` | an unsuccessful lower field, after a successful upper, gives `none` |
| `parseRow_none_of_count` | an unsuccessful count field, after successful upper and lower values, gives `none` |
| `parseRows_spec` | a successful fold satisfies `RowsAccept` |
| `parseRows_sound` | every row of a successful fold satisfies the five bounds |
| `parseRows_complete` | `RowsAccept is rs → parseRows is = some rs` |

Every theorem has a kernel-checked non-triviality witness: an `example` in the
module's checked-witness section instantiates its hypotheses on a concrete case, so
no statement is proved only vacuously. Most of those cases also appear in the
fixture table of section 8.

## 8. Checked fixtures

This page records `guard rows: 37`; `tests/newuidmap/conversion/Check.lean` carries
that many `#guard` rows, each a `List Char` literal. `#guard` elaborates its term at
type `Bool` and evaluates it with the
elaborator's evaluator, so these rows are executed checks rather than kernel
evidence; the kernel-checked witnesses are the `example`s in the module's
checked-witness section. The guards are grouped as follows.

| group | rows |
| --- | --- |
| accepted numerals | `"0x10"→ok 16`, `"0X1F"→ok 31`, `"010"→ok 8`, `"0"→ok 0` at `lo=hi=0`, `"+0"`, `"-0"`, `"-0x0"` all `ok 0`, `"42"→ok 42` |
| whitespace | `"\t42"`, `"\x0b42"`, `"\x0c42"`, `"\r\n42"` all `ok 42` |
| boundary | `"4294967294"→ok 4294967294` at `hi = UINT_MAX-1` |
| trailing text and bare prefixes | `"  +42 "→notsup 42`, `"08"→notsup 0`, `"078"→notsup 7`, `"0x"→notsup 0`, `"0b101"→notsup 0`, `"1x"→notsup 1` |
| negative numerals | `"-1"→range 0`, `"-5x"→range 0`, `"-9223372036854775808"→range 0`, `"-18446744073709551616"→range 0` |
| no numeral | `""`, `"   "`, `"-"` all `canceled 0` |
| bounds and overflow | `"4294967295"→range 4294967294` at `hi = UINT_MAX-1`; `"0"→range 1` at `lo=1`; `"1"→range 0` at `lo=hi=0`; `"18446744073709551615"→ok 18446744073709551615` at `hi = UINT_MAX64`; `"18446744073709551616"→range 18446744073709551615`; `"18446744073709551615"→range 18446744073709551614` at `hi = UINT_MAX64-1` |
| the three calls | `⟨"1000","2000","5"⟩→some ⟨1000,2000,5⟩`; `⟨"1000","2000","0"⟩→none`; a two-row fold; the endpoint boundary `⟨"4294967294","4294967294","1"⟩→some` with `lower+count = UINT_MAX`; and `⟨"4294967294","4294967294","2"⟩→none` |

`tests/newuidmap/conversion/run.sh` builds the module, elaborates the evidence file,
and requires exactly one axiom report per listed theorem, every reported axiom within
the repository's allowed set, and no `sorryAx`. It reads the single `guard rows: <n>`
line of this page and requires `Check.lean` to carry exactly that many, so a deleted
fixture row or a stale documented count fails the gate. `--only name,…` restricts
the axiom census to the named theorems; the no-flag invocation is the gate.

## 8a. Witness rows

Each theorem's checked witness is an `example` in the module's checked-witness
section, carrying the concrete values below.

| theorem | witness case |
| --- | --- |
| `scanBody_denotes_body` | `scanBody ['0','x','1','0'] = some (16, [])`, body `['0','x','1','0']` |
| `scanBody_of_denotes_body` | `DenotesBody ['0','x','1','0'] 16`, hence `scanBody … = some (16, [])` |
| `scan_some_denotes` | `[' ','+','4','2']`, pre `[' ']`, body `['4','2']`, value `42` |
| `parseRef_sound` | `parseRef ['0','x','1','0'] 0 99 = ⟨ok, 16⟩`, hence `Accepts … 16` |
| `parseRef_complete` | `Accepts ['+','4','2'] 0 99 42`, hence `ok` with value `42` |
| `parseRef_ok_iff` | the equivalence at `['0','x','1','0']`, `[0,99]`, `16` |
| `parseRef_range_of_negative` | `parseRef ['-','1'] 0 99 = ⟨range, 0⟩` |
| `parseRef_range_of_overflow` | `"18446744073709551616"` at `[0, UINT_MAX64]`, value `2^64` |
| `parseRef_range_of_lt_lo` | `parseRef ['0'] 1 99 = ⟨range, 1⟩` |
| `parseRef_range_of_gt_hi` | `"4294967295"` at `[0, UINT_MAX-1]`, value `4294967295` |
| `parseRef_canceled_iff` | `parseRef [] 0 99 = ⟨canceled, 0⟩` |
| `parseRef_notsup_iff` | `parseRef ['1','x'] 0 99 = ⟨notsup, 1⟩` |
| `a2iRef_eq_zero_iff` | `a2iRef ['0','x','1','0'] 0 99 = 0` |
| `a2iRef_eq_neg_one_iff` | `a2iRef ['-','1'] 0 99 = -1` |
| `a2iErrno_eq_range_iff` | `a2iErrno ['-','1'] 0 99 = some .range` |
| `okValue_eq_some` | `okValue ⟨ok, 16⟩ = some 16`; `okValue ⟨range, 0⟩ = none` |
| `parseRow_spec` | row `⟨"1000","2000","5"⟩`, the three `Accepts` conjuncts |
| `parseRow_sound` | the same row: both starts `≤ UINT_MAX-1`, `1 ≤ 5`, sums `2005` and `1005` |
| `parseRow_complete` | the same row, rebuilt through the three `Accepts` hypotheses |
| `parseRow_none_of_upper` | `⟨['x'],['0'],['1']⟩ = none` |
| `parseRow_none_of_lower` | `⟨['0'],['x'],['1']⟩ = none` |
| `parseRow_none_of_count` | `⟨"4294967294","4294967294","2"⟩ = none` |
| `parseRows_spec` | two `⟨"1000","2000","5"⟩` rows satisfy `RowsAccept` |
| `parseRows_sound` | the same two rows satisfy the five bounds |
| `parseRows_complete` | the same `RowsAccept` yields the two-row fold |

## 9. Reference-vs-C differential

The differential compares the Lean reference with the pinned C helpers over one shared
row table, with nothing normalized between the two sides.

- `tests/newuidmap/conversion/rows.tsv` is the single input table: tab-separated hex
  bytes, `lo`, `hi`, with `#` comments. It carries 41 rows covering the accepted,
  sign, prefix, whitespace (including vertical tab and form feed), overflow, and
  `lo > hi` families.
- `tests/newuidmap/conversion/harness.c` builds each string from the bytes, resets
  `errno`, calls `a2i(unsigned long, &v, s, NULL, 0, lo, hi)`, and prints
  `hex<TAB>value<TAB>status` with `status ∈ {ok,canceled,range,notsup}`. An errno
  outside those three codes prints `harness: unmapped errno <n>` to stderr and exits
  2 without emitting the row, so an unmapped outcome cannot look like agreement.
- `tests/newuidmap/conversion/Rows.lean` reads the same table and prints the same
  shape from `parseRef`, without depending on any proof.
- `tests/newuidmap/conversion/differential.sh` verifies the four pinned helper-header
  digests against `c/newuidmap/pins.tsv`, writes an empty generated `config.h`,
  compiles the harness together with the pinned `strtoi.c`, `strtou.c` and
  `strtou_noneg.c`, runs both sides, and diffs the outputs.

The harness runs in the default "C" locale and never calls `setlocale`, which is what
makes the six-character whitespace set observable. `--self-check` additionally
compiles a variant with the `strtou_noneg` negative intercept bypassed and requires it
to disagree with the reference harness on at least one row, so the differential's
discriminating power is observed rather than assumed.

Observed on the pinned tree, with the pinned helper headers verified against
`c/newuidmap/pins.tsv` first: `41 rows compared, 0 mismatches`. The self-check
control reports `5 row(s) differ`, so the comparison is sensitive to the
negative intercept it is meant to observe. The rows below are the exact output of
the C harness, which is byte-identical to the Lean driver's output (`diff -u`
reports no difference); the first column is the printed encoding of the input
bytes.

```text
<hex bytes>	value	status
-	0	canceled
202020	0	canceled
3432	42	ok
2b3432	42	ok
2d30	0	ok
2d31	0	range
202d31	0	range
30783130	16	ok
30583166	31	ok
303130	8	ok
30	0	ok
3038	0	notsup
3078	0	notsup
343278	42	notsup
343220	42	notsup
20202b3432	42	ok
2b2031	0	canceled
3138343436373434303733373039353531363135	18446744073709551615	ok
3138343436373434303733373039353531363136	18446744073709551615	range
30783130303030303030303030303030303030	18446744073709551615	range
34323934393637323935	4294967294	range
34323934393637323934	4294967294	ok
30	1	range
31	1	ok
2d307830	0	ok
2d307831	0	range
3062313031	0	notsup
3030	0	ok
3039	0	notsup
090a3432	42	ok
0b3432	42	ok
0c3432	42	ok
393939393939393939393939393939393939393939393939393939393939	18446744073709551615	range
2d39323233333732303336383534373735383038	0	range
2d3138343436373434303733373039353531363136	0	range
307838303030303030303030303030303030	9223372036854775808	ok
307846464646464646464646464646464646	18446744073709551615	ok
302078	0	notsup
20202d30	0	ok
2b3138343436373434303733373039353531363135	18446744073709551615	ok
3432	5	range
```

The discriminating families are all present: the negative numerals at
`-9223372036854775808` and `-18446744073709551616` (both `range` with stored `0`,
the early return), the two's-complement boundary `0x8000000000000000` (accepted as
`9223372036854775808`, which the unsigned stage never sees as negative), the
2^64 boundary in both directions, `-0x0` and `-0x1` (accepted and range
respectively, the sign-then-zero numeral), the bare prefixes `0x` and `0b101`, and
a `lo > hi` row (`42` with `lo=5`, `hi=4`, which is `range`).

The comparison samples the pinned helpers. It is not a refinement theorem, and it
claims nothing about a compiler or a binary.

## 10. Axiom footprint

The census below is the `#print axioms` output for the twenty-five theorems, and
is the assumption report the kernel receipt binds.

| footprint | theorems |
| --- | --- |
| `propext` only | `parseRef_range_of_negative`, `parseRef_range_of_overflow`, `parseRef_range_of_lt_lo`, `parseRef_range_of_gt_hi`, `parseRef_canceled_iff`, `a2iErrno_eq_range_iff`, `okValue_eq_some`, `parseRow_none_of_upper`, `parseRow_none_of_lower`, `parseRow_none_of_count` |
| `propext`, `Quot.sound` | `scanBody_denotes_body`, `scanBody_of_denotes_body`, `scan_some_denotes`, `parseRef_sound`, `parseRef_complete`, `parseRef_ok_iff`, `parseRef_notsup_iff`, `a2iRef_eq_zero_iff`, `a2iRef_eq_neg_one_iff`, `parseRow_spec`, `parseRow_sound`, `parseRow_complete`, `parseRows_spec`, `parseRows_sound`, `parseRows_complete` |

Counted by class: ten theorems depend on `propext` alone, fifteen on `propext`
and `Quot.sound`, and none on `Classical.choice`. No theorem reports an axiom
outside the repository's allowed set, and none reports `sorryAx`.

The kernel receipt for the module fixes the toolchain and the artifacts:
toolchain `leanprover/lean4:v4.35.0`, target `Sealean`, source sha256
`6d606cf4062c8adb7a45cab2bca97278dd3257738578fe2893d7966714728826`, OLean sha256
`9ca37b312d8783b7923ac1a1bf97302201000f2e1418d99b56e315d86f8b575a`, 653 import
records, 654 bound OLean parts, and 25 assumption rows. The receipt file's
sha256 is `679b1091fe563f0114c95d4d427258c68405214c2eac9666e7ad900a4bbcd88e`,
and `omp-proof axioms` reports no excess axiom on any theorem.

Every reported axiom is one of `propext`, `Classical.choice` and `Quot.sound`;
`sorryAx` appears on none of the twenty-five theorems. The repository gate
`bash tests/checks/axioms.sh` is unchanged by this module and still re-elaborates
`Sealean/Checks.lean`; the conversion census is the separate `run.sh` step described
in section 8.

## 11. Limits

- No compiler, binary, syscall or kernel-applied-mapping correspondence is claimed.
- The differential samples the pinned helpers over a fixed row table; it cannot prove
  absence of a disagreement outside that table.
- The model keeps symbolic `errno` codes and observes the host's numeric codes only
  through the C harness; it does not model `errno` as a thread-local variable.
- The `EINVAL` base guard and the `endp` out-parameter are outside the model, as
  stated in section 1.
- The bounds theorems are about the parser's own three calls; they make no claim about
  a caller that supplies different bounds.
- The two differential drivers accept a different bound syntax. `harness.c` caps a
  bound field at 20 characters and rejects a decimal bound above `ULONG_MAX`, while
  `Rows.lean` parses bounds into arbitrary-precision `Nat`. A row whose bound exceeds
  either C limit therefore aborts the differential through `set -e` instead of being
  compared silently. The shipped table never exceeds either limit, and its default
  `hi` fields reach the 20-character cap and `ULONG_MAX` exactly, so the boundary is
  exercised rather than avoided.

## 12. Reproduction

The toolchain is the pinned Lean 4.35.0 of `lean-toolchain`, run from the repository
root:

```bash
lake build Sealean.Newuidmap.Conversion
bash tests/newuidmap/conversion/run.sh
bash tests/newuidmap/conversion/differential.sh --source DIR --work DIR
bash tests/newuidmap/conversion/differential.sh --source DIR --work DIR --self-check
```

When the pinned toolchain's `lake` is not the default one on `PATH`, name it through
the same `LAKE` hook the other scripts use:

```bash
LAKE=path/to/lake bash tests/newuidmap/conversion/run.sh
```

`differential.sh` needs a pinned shadow-utils tree containing `lib/atoi`. It takes
`--source`, else `SHADOW_SRC`, else a default location, and refuses with a diagnostic
when none contains `lib/atoi`; it checks the four helper headers against the pin table
before compiling. `lake build` compiles the module through the `Sealean`
library globs of `lakefile.toml`, so no build-file change is needed. The census and
the differential are explicit steps, not part of `lake build`.
