# Comparison C fixtures

These fixtures are the admitted-fragment C translation units bound into
`Compare.Shared.SourceBinding` through `Sealean.C.Source.Candidate.candidateProgram`.
Each complete unit is declared with `typedef unsigned int uint32_t;` at the
top of its implementation source because `candidateProgram` supplies no
prelude types. No fixture uses `#include`, macros, structs, storage classes
(`static` in particular), `declCell`, `declArray`, `externCall`, or pointer
indirection `*p`; every pointer read and write uses indexing (`word[0]`,
`a[0]`, `b[0]`, `out[0]`, `tmp[0]`, `slots[i]`, `ctrl[0]`, `ctrl[1]`).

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
source calls are statement calls with a destination local.

## Layouts and status conventions

Storage placements are byte regions `(block, offset, length)`:

- W0: `word` (4 bytes, 4-byte aligned) and `sentinel` (4 bytes), disjoint.
  `w0` reads `word[0]`, stores `word[0] = x + n` modulo 2^32, returns the
  stored word, and never writes `sentinel`.
- W1: `a` and `b` (4 bytes each, 4-byte aligned, disjoint). `transfer_one`
  moves one unit per iteration from `a` to `b`; `transfer_two` moves two units
  per iteration with an odd-cleanup branch, and moves `n` units for both even
  and odd `n`.
- W2: `slots` (`4 * cap` bytes, 4-byte aligned), `ctrl` (8 bytes, two 32-bit
  words: `ctrl[0]` head, `ctrl[1]` count), and `tmp` (4-byte scratch word),
  pairwise disjoint, with `0 < cap < 2^31` so `head + count` cannot wrap
  `uint32_t`. Shift keeps FIFO order by shifting slots down on pop; Ring
  computes slot indices modulo `cap` from `ctrl[0]` and `ctrl[1]`.

W2 status codes: `ok = 0`, `full = 1`, `empty = 2`, `badCapacity = 3`.
`fifo_init` rejects `cap == 0` with `badCapacity` and otherwise writes both
control words. `fifo_push` rejects `cap == 0` (`badCapacity`) and
`count >= cap` (`full`) without writing, otherwise stores `slots[index] = v`
and increments `ctrl[1]`. `fifo_pop` rejects `cap == 0` (`badCapacity`) and
`count == 0` (`empty`) without writing `out[0]`, otherwise writes the popped
word to `out[0]` and decrements `ctrl[1]` (and advances `ctrl[0]` modulo `cap`
in Ring). `fifo_transfer` returns the number of transferred units and uses
`tmp[0]` as scratch; it checks `fifo_size(dst_ctrl) >= dst_cap` before popping
so a full destination stops without losing an element.

## Editing rule

The fixture bytes are pinned: any edit changes the SHA-256 digests above and
requires updating the digests and re-elaborating the source bindings, since
the bound programs and their shape pins are computed from these exact bytes
at elaboration time.
