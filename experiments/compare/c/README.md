# Comparison C fixtures

These fixtures are the admitted-fragment C translation units bound into
`Compare.Shared.SourceBinding` through `Sealean.C.Source.Candidate.candidateProgram`.
Each complete unit is declared with `typedef unsigned int uint32_t;` at the
top of its implementation source because `candidateProgram` supplies no
prelude types. No fixture uses `#include`, macros, structs, storage classes
(`static` in particular), `declCell`, `declArray`, `externCall`, or pointer
indirection `*p`; every pointer read and write uses indexing (`word[0]`,
`a[0]`, `b[0]`, `out[0]`, `tmp[0]`, `slots[i]`, `ctrl[0]`, `ctrl[1]`).

The fixtures and their bindings are part of the frozen shared comparison
foundation recorded in
[the shared statements page](../../../docs/planning/views/statements.md), the
[comparison roadmap](../../../docs/planning/ROADMAP.md), and the
[Iris and sequential ReLoC theory contract](../../../docs/planning/views/iris-reloc-contract.md).
The four complete units are bound as `Compare.w0Prog`, `Compare.w1Prog`,
`Compare.w2ShiftProg` and `Compare.w2RingProg` in
`Compare/Shared/SourceBinding.lean`, with emitted `_check`/`_typed` theorems
and the five admission witnesses `Compare.w0_admission`,
`Compare.w1_admission`, `Compare.w1_two_admission`,
`Compare.w2Shift_admission` and `Compare.w2Ring_admission`.

## Files and digests

All fixture files end with a newline. The pinned bytes have these SHA-256
digests (byte counts include the final newline):

| File | Bytes | SHA-256 |
| --- | --- | --- |
| `experiments/compare/c/w0/w0.c` | 169 | `4ccc0ab89b5aa4e1c78a428cac86a6eb54fb25349dc2d4f3820a48d6f59d3586` |
| `experiments/compare/c/w1/w1.c` | 447 | `b2c4d54a3b7211d44672f4c7ce2c934d49cc6b8c756206d0aa2334a630db13ba` |
| `experiments/compare/c/w2/shift_impl.c` | 1376 | `34f69bcd68c9e6fd149b4b9e91d9f1f33d985dda51be6936f56d9b1b149b99da` |
| `experiments/compare/c/w2/ring_impl.c` | 1402 | `fc1f67505a1906719ba886e8c1cf489363fd1be3167758894839dfb052087093` |
| `experiments/compare/c/w2/client.c` | 564 | `45eac8b40d0c8348345aeafa9118a31f775980bc7de94e7f7eefa91047adfa2f` |
| `experiments/compare/c/w2/w2_shift.c` | 1940 | `791053c87994bc3e60d9c6498d1fddb530ae6c2e64358828b0d739071c9c8736` |
| `experiments/compare/c/w2/w2_ring.c` | 1966 | `f482713d8ba6a11b83d997e96de496dbafcdafa7f41a7a7518cf8c50f4ddb1cd` |

The same byte counts and SHA-256 values are recorded in
`docs/planning/views/statements.md`. The bytes are frozen: any edit changes
these digests and the emitted source bindings.

## Complete units and assembly rule

`experiments/compare/c/w0/w0.c` and `experiments/compare/c/w1/w1.c` are
complete single-file units. The two W2 multi-function units are exact byte
concatenations:

```sh
cat experiments/compare/c/w2/shift_impl.c experiments/compare/c/w2/client.c > experiments/compare/c/w2/w2_shift.c
cat experiments/compare/c/w2/ring_impl.c experiments/compare/c/w2/client.c > experiments/compare/c/w2/w2_ring.c
```

`experiments/compare/c/w2/client.c` contains only `fifo_transfer` and has no
typedef; it is appended verbatim as the last 564 bytes of both
`experiments/compare/c/w2/w2_shift.c` and
`experiments/compare/c/w2/w2_ring.c`, after the implementation's typedef,
layout helpers and public wrappers. The two implementation files differ only
in their `shift_fifo_*`/`ring_fifo_*` layout helpers and forwarding calls; the
public wrapper names, signatures and the client suffix are identical.

Emitted function order for each complete unit:

```
Shift: shift_fifo_init, shift_fifo_size, shift_fifo_push, shift_fifo_pop,
       fifo_init, fifo_size, fifo_push, fifo_pop, fifo_transfer
Ring:  ring_fifo_init, ring_fifo_size, ring_fifo_push, ring_fifo_pop,
       fifo_init, fifo_size, fifo_push, fifo_pop, fifo_transfer
```

## Function signatures

Entry and public signatures (types in the source syntax `STy`):

| Name | Parameters | Return |
| --- | --- | --- |
| `w0` | `ptr u32`, `ptr u32`, `u32` | `u32` |
| `transfer_one` | `ptr u32`, `ptr u32`, `u32` | `void` |
| `transfer_two` | `ptr u32`, `ptr u32`, `u32` | `void` |
| `fifo_init` | `ptr u32`, `ptr u32`, `u32` | `u32` |
| `fifo_size` | `ptr u32` | `u32` |
| `fifo_push` | `ptr u32`, `ptr u32`, `u32`, `u32` | `u32` |
| `fifo_pop` | `ptr u32`, `ptr u32`, `u32`, `ptr u32` | `u32` |
| `fifo_transfer` | `ptr u32`, `ptr u32`, `u32`, `ptr u32`, `ptr u32`, `u32`, `ptr u32`, `u32` | `u32` |
| `shift_fifo_init`, `ring_fifo_init` | `ptr u32`, `u32` | `u32` |
| `shift_fifo_size`, `ring_fifo_size` | `ptr u32` | `u32` |
| `shift_fifo_push`, `ring_fifo_push` | `ptr u32`, `ptr u32`, `u32`, `u32` | `u32` |
| `shift_fifo_pop`, `ring_fifo_pop` | `ptr u32`, `ptr u32`, `u32`, `ptr u32` | `u32` |

The `SourceBinding` declarations pin the entry function of each program:
`w0Prog` on `w0`, `w1Prog` on `transfer_one` (with `transfer_two` also
checked by the W1 admission witness), and `w2ShiftProg`/`w2RingProg` on
`fifo_transfer`. Each public W2 wrapper declares a local `r = 0`, calls its
layout helper as a statement with destination `r`, and returns `r`; all
source calls are statement calls with a destination local. The signature
pins are `Compare.w0_lookup_sig`, `Compare.w1_one_lookup_sig` and
`Compare.w1_two_lookup_sig`; `Compare.w1_names`, `Compare.w2Shift_names` and
`Compare.w2Ring_names` pin the emitted function order above.

## Layouts and status conventions

Storage placements are byte regions `(block, offset, length)` described by
`Compare.W0Placement`, `Compare.W1Placement` and `Compare.W2Placement` in
`Compare/Shared/Workloads.lean`, with `WellFormed` and `toPlacement`
definitions:

- W0: `word` (4 bytes, 4-byte aligned) and `sentinel` (4 bytes), disjoint.
  `w0` reads `word[0]`, stores `word[0] = x + n` modulo 2^32, returns the
  stored word, and never writes `sentinel`. The shared contract is
  `Compare.w0Contract`, with footprint `D.word.footprint`.
- W1: `a` and `b` (4 bytes each, 4-byte aligned, disjoint). `transfer_one`
  moves one unit per iteration from `a` to `b`; `transfer_two` moves two units
  per iteration with an odd-cleanup branch, and moves `n` units for both even
  and odd `n`. The shared contract is `Compare.w1Contract`, with footprint
  `D.a.footprint.union D.b.footprint`; each iteration writes `a` then `b`.
- W2: `slots` (`4 * cap` bytes, 4-byte aligned), `ctrl` (8 bytes, two 32-bit
  words: `ctrl[0]` head, `ctrl[1]` count), and `tmp` (4-byte scratch word),
  pairwise disjoint, with `0 < cap < 2^31` so `head + count` cannot wrap
  `uint32_t`. Shift keeps FIFO order by shifting slots down on pop
  (`Compare.FifoLayout.slotIndex .shift head j cap = j`); Ring computes slot
  indices modulo `cap` from `ctrl[0]` and `ctrl[1]`
  (`Compare.FifoLayout.slotIndex .ring head j cap = (head + j) % cap`).

W2 status codes are frozen by `Compare.FifoStatus`: `ok = 0`, `full = 1`,
`empty = 2`, `badCapacity = 3`, with the codec
`Compare.FifoStatus.code`/`Compare.FifoStatus.ofCode`.
`fifo_init` rejects `cap == 0` with `badCapacity` and otherwise writes both
control words. `fifo_push` rejects `cap == 0` (`badCapacity`) and
`count >= cap` (`full`) without writing, otherwise stores `slots[index] = v`
and increments `ctrl[1]`. `fifo_pop` rejects `cap == 0` (`badCapacity`) and
`count == 0` (`empty`) without writing `out[0]`, otherwise writes the popped
word to `out[0]` and decrements `ctrl[1]` (and advances `ctrl[0]` modulo `cap`
in Ring). `fifo_transfer` returns the number of transferred units and uses
`tmp[0]` as scratch; it checks `fifo_size(dst_ctrl) >= dst_cap` before popping
so a full destination stops without losing an element.

## Emitted shapes, lookups and client AST identity

`Compare/Shared/Workloads.lean` pins the emitted bodies against the literal
golden `SStmt` terms `Compare.w0ExpectedBody`, `Compare.w1OneExpectedBody`,
`Compare.w1TwoExpectedBody` and `Compare.w2ClientExpectedBody`:

- `Compare.w0_body`, `Compare.w1_one_body` and `Compare.w1_two_body` equate
  the emitted `bodyOf` bodies of `w0Prog`, `w1Prog` on `transfer_one` and
  `w1Prog` on `transfer_two` with their golden bodies.
- `Compare.w2_client_body_shift` and `Compare.w2_client_body_ring` equate the
  emitted `fifo_transfer` body of `w2ShiftProg` and `w2RingProg` with
  `Compare.w2ClientExpectedBody`, and `Compare.w2_client_ast_identical` is the
  kernel theorem
  `bodyOf w2ShiftProg "fifo_transfer" = bodyOf w2RingProg "fifo_transfer"`.
- `Compare.w2Shift_census` and `Compare.w2Ring_census` pin the client call
  sites `[("fifo_size", 1), ("fifo_pop", 4), ("fifo_push", 4)]` and each
  public wrapper's call to its layout helper with exact arities (2 for `init`,
  1 for `size`, 4 for `push` and 4 for `pop`), together with layout-specific
  loop and modulo-by-`cap` shape facts.
- `Compare.w2_helper_names_distinct` pins that `lookupSig? w2ShiftProg
  "ring_fifo_push" = none` and `lookupSig? w2RingProg "shift_fifo_push"`
  `= none`, while each program defines its own layout helper names.
- `Compare.w0_census` and `Compare.w1_census` pin the absence of calls,
  loop/conditional shape, and the indexed assignments to `word`, `a` and `b`
  (`sentinel` is not assigned in `w0`).

The placement/FIFO non-vacuity witnesses are `Compare.w0Placement_witness`,
`Compare.w1Placement_witness`, `Compare.w2Placement_witness` and
`Compare.fifoPush_witness`. The full declarations, theorem types and abstract
FIFO laws are recorded in [the shared statements
page](../../../docs/planning/views/statements.md).

## Editing rule

The fixture bytes are pinned: any edit changes the SHA-256 digests above and
requires updating the digests and re-elaborating the source bindings, since
the bound programs and their shape pins are computed from these exact bytes
at elaboration time. After a real C body change, delete the shared module
build artifacts under `experiments/compare/.lake/build/lib/lean/Compare/` and
rebuild so the reader is elaborated fresh; the pinned shape theorem
`Compare.w0_body` or `Compare.w0_census` fails on a changed W0 body, and a
signature change is refused by `candidateProgram`. A parser-source-only
mutation is not behavioral evidence. The exact re-elaboration procedure and
the build commands pinned for these frozen bytes are in the
[shared statements page](../../../docs/planning/views/statements.md).
