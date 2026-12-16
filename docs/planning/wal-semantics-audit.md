# SQLite WAL source-semantics audit

**Pins.** The C side is SQLite 3.55.0 at
[`65ceee7c97b1ec3db2c2e76a78f3c254abc1d473`](https://github.com/sqlite/sqlite/tree/65ceee7c97b1ec3db2c2e76a78f3c254abc1d473):
[`src/wal.c`](https://github.com/sqlite/sqlite/blob/65ceee7c97b1ec3db2c2e76a78f3c254abc1d473/src/wal.c)
lines 888–944 (`walChecksumBytes`) and 1032–1085 (`walDecodeFrame`), and
[`src/util.c`](https://github.com/sqlite/sqlite/blob/65ceee7c97b1ec3db2c2e76a78f3c254abc1d473/src/util.c)
lines 1766–1784 (`sqlite3Get4byte`). `src/wal.c` hashes to
`baff5a6c5a312412b9efe0895c12fe5e9d4cb3be38cd0bb33ae0e9fc4e250db3`; the
fetched copy was re-checked with `sha256sum` on the fetched `src/wal.c`,
which printed the same digest.
The SeaLean source is the reviewed baseline `276d028`, which the roadmap base
`ee4e54c` carries unchanged; every Lean anchor below names a file and line in
that source. The target profile is the one pinned
by the source-pin work: x86-64, little-endian, LP64, WAL enabled, non-debug
(`NDEBUG=1`), `SQLITE_BYTEORDER=1234`, `SQLITE_BIGENDIAN=0`.

**First-iteration verdict (short form).** One genuine native `*aData++` pair is
not expressible in the current source subset, but it is expressible after a
small, statement-level extension without changing the purity of expression
evaluation. The recommended form is hoisted temporaries, not a
side-effecting post-increment expression; the exact rewrite and its scope are
in [§5](#5-first-iteration-verdict-one-native-adatapair). The current subset's
gaps are inventoried in [§3](#3-construct-audit) and ordered for the two
implementation slices in [§6](#6-extension-inventory-for-d-and-e).

## 1. Scope and method

This audit compares the two C bodies and the `sqlite3Get4byte` helper with the
two semantic layers that exist in the repository:

- `Sealean/C/Source/{Syntax,Typing,Exec,Program,Theorem}.lean`, the admitted
  source subset the JSON parser was elaborated in; and
- `Sealean/Core/{Ty,Val,Mem,Expr,Stmt}.lean` plus `Sealean/Semantics/{Eval,Step}.lean`,
  the core model that the source layer reuses for values, memory and faults.

The distinction matters. The core layer already contains several forms the
source layer lacks: pointer dereference, address-of, field lvalues, casts,
bitwise operators and shifts. The source layer is deliberately narrower and is
specialised to `c/json_parser.c`. The WAL claim is stated over the source
layer, so every construct needed by the two bodies must be present in
`Sealean/C/Source`, either directly or by a lowering that the reader performs
before typing and execution.

Each construct is classified with one of the brief's categories:

- **present** — already in the source syntax, typing and execution;
- **expressible by documented desugaring** — the reader can lower it to
  existing forms with no semantic change;
- **needs a parser rule** — the concrete syntax is rejected today;
- **needs a typed desugaring** — the syntax can be read, but a typing or
  canonicalisation rule is needed to preserve C's meaning;
- **needs a memory rule** — the value/memory layer lacks the operation;
- **needs a target assumption** — only a profile or ABI fact is missing.

Language constructs are extension work. The only items left as assumptions are
the target profile, object layout and alignment evidence, the
byte-load-as-`u32` reading of the caller's storage, and the residual
libc/builtin correspondence; those are collected in
[§7](#7-trust-ledger). No source file is changed by this audit.

**Non-goals.** The audit states no Lean theorem and no build result; it makes
no compiler, machine-code or ABI-correspondence claim; it makes no filesystem,
crash-recovery, checkpointing or synchronization claim; and it changes no check
or module. The recovery call site `src/wal.c:1455`–`1552` is named only as
outside the two-body scope. D, E and the later proof items carry the claims
this audit prepares. To that extent it answers the handoff's three maintainer
questions:

- **Which C bytes were checked?** The pinned commit, the two function spans,
  the helper span and the `src/wal.c` digest in the header of this document.
- **Which complete frames can be accepted?** Not decided here. B specifies the
  acceptance predicate and P2/P3 prove it; this audit inventories the source
  constructs those proofs need.
- **What memory changes when validation fails?** Not decided here. P2's exit
  table and H's proof state it; this audit records the in-place
  `aFrameCksum` extension as the source fact those rows rest on.

## 2. What the two layers already provide

### 2.1 Source syntax, typing and execution

The source layer's whole grammar is four inductive types:

| Form | Declaration | What exists |
| --- | --- | --- |
| Types | `Sealean/C/Source/Syntax.lean:52` (`STy.target`), `:92` (`numTy`), `:107` (`usualArith`) | `void`, `u8`, `u64`, `int`, `long`, `ptr`; one pointer level; decimal literals typed `int`/`long` |
| Expressions | `Sealean/C/Source/Syntax.lean:159` | `num`, `var`, `index`, unary `!`/`-`, `+ - * / %`, six comparisons, `&&`, logical-or, conditional |
| Lvalues | `Sealean/C/Source/Syntax.lean:189` | local variable and indexed pointer element |
| Statements | `Sealean/C/Source/Syntax.lean:210` | `skip`, `seq`, `decl` (with initializer), `assign`, `ite`, `while` (`loop`), `return`, call (statement, optional destination) |

The typing judgment is `ExprTyping`/`LValueTyping`/`StmtTyping`
(`Sealean/C/Source/Typing.lean:145`, `:185`, `:208`); the decision procedure is
`checkStmt` (`:294`) and the annotation algorithm is `inferStmt` (`:636`).
Execution is `evalExpr`/`evalAddr`/`storeLValue`
(`Sealean/C/Source/Exec.lean:80`, `:185`, `:230`) and the relational
`SStep` (`:287`). The reader is the JSON-specific parser in
`Sealean/C/Source/Program.lean`: tokenizer at `:63`–`:145`, type parser at
`:370`, expression parser at `:511`–`:573`, declaration at `:575`, statement at
`:589`, assignment/call discrimination at `:626`.

### 2.2 Core forms that can be lifted

The core model already defines the semantic content of several missing source
forms, which reduces the extension to a syntax/typing lift:

| Form | Core declaration | Notes |
| --- | --- | --- |
| Pointer dereference, lvalue | `Sealean/Core/Expr.lean:23`, `:33` | `LValue.deref`, `Expr.deref`; `Semantics/Eval.lean:26`, `:96` |
| `&` address-of | `Sealean/Core/Expr.lean:34` | `Expr.addrOf`; `Semantics/Eval.lean:36`; a register local faults `addressOfLocal` |
| Field lvalue with a front-end offset | `Sealean/Core/Expr.lean:25` | `LValue.field (base) (off) (t)`; `Semantics/Eval.lean:121`, `:175` |
| Casts | `Sealean/Core/Expr.lean:40` | `Expr.cast`; `Val.cast` (`Core/Val.lean:177`) |
| Bitwise and shift operators | `Sealean/Core/Val.lean:87`, `:100` | `band`, `bor`, `bxor`, `shl`, `shr`; `Val.arith` implements them |
| `u32`, `u16`, arrays, structs | `Sealean/Core/Ty.lean:13`, `:19`, `:20` | `u32` exists; `array t n`; `struct name size align` (no field table) |

What the core does not have: `do`/`while`, compound assignment,
post-increment, a call inside an expression, an assignment expression, a
`memcpy`/`memcmp` primitive, `__builtin_bswap32`, an `assert` statement, and
addressable locals. Those are the genuinely new parts of the extension.

### 2.3 The pure-expression boundary

`evalExpr` is a total function `Env → Mem → SExpr → Except Fault Val`
(`Sealean/C/Source/Exec.lean:80`). It reads memory but cannot change the
environment or the heap. The same discipline holds in the core
(`Sealean/Semantics/Eval.lean:20`). Every effect in the language is therefore a
statement: assignment, declaration, call, return. This fact decides the shape
of the `*aData++` and expression-call extensions in §5 and §3.8: adding a
side-effecting expression node would change `evalExpr`'s type and every rule
and proof that consumes it (`Sealean/C/Source/Exec.lean:287` onward,
`Compose.lean`, `HelperRuns.lean`), whereas lowering the effect into adjacent
statements leaves expression evaluation unchanged.

## 3. Construct audit

Anchor note: `wal.c:N` and `util.c:N` are lines at the pinned commit above;
`Syntax.lean:N`, `Typing.lean:N`, `Exec.lean:N`, `Program.lean:N`,
`Mem.lean:N`, `Val.lean:N` and `Ty.lean:N` are anchors in the current SeaLean
tree.

### 3.1 Types, typedefs and literals

`u32` is not an `STy`. The checksum body declares `u32 s1, s2`, `u32 *aData`,
`u32 *aEnd`, and the decoder declares `u32 *aCksum`, `u32 pgno`; cast targets
are `u32 *`. The decoder reads `pWal->hdr.bigEndCksum` (`u8`),
`pWal->hdr.aFrameCksum` and `pWal->hdr.aSalt` (`u32[2]` each), and
`pWal->szPage` (`u32`); it reads no `u16` or `int` field. (`WalIndexHdr.szPage`
is a `u16`, but these bodies do not read it.) `STy` has no `u32` and no struct
or array type, so the `u32` locals, the pointer-element fields and the field
lvalues cannot be written; `u8` and `int` themselves are present. Layout evidence:
`Wal.hdr` at offset 72 and `Wal.szPage` at 56; within `Wal.hdr`,
`aFrameCksum` is at 96 in `Wal` coordinates (24 within the header) and `aSalt`
at 104 (32 within the header).

C's unsuffixed literal typing is also missing. `STy.numTy`
(`Sealean/C/Source/Syntax.lean:92`) chooses `int` below 2³¹ and `long` below
2⁶³, and the tokenizer reads decimal digits only (`Program.lean:83`). The
`BYTESWAP32` expansion needs `0x000000FF`, `0x0000FF00`, `0x00FF0000`,
`0xFF000000`; C types these as `int`, `int`, `int`, `unsigned int`
respectively. `0xFF000000` as `long` would turn the `&` and `<<` in the macro
into 64-bit arithmetic, which is not the SQLite checksum.

**Extension.** Add `STy.u32` with `target := .u32`, the rank and signedness
entries, and literal typing; add `STy.u16` only if a complete typed field table
is modeled, which these two bodies do not require;
add hexadecimal literals to the tokenizer and the C constant-type order
(`int`, `unsigned int`, `long`, `unsigned long`) to `numTy`; extend the type
spellings in `parseCType` (`Program.lean:370`) to the qualifiers and typedef
names the projection retains (`const` is already dropped, `volatile` is not
handled). Rule locations: `Syntax.lean:52`, `:63`, `:72`, `:77`, `:92`,
`:107`; `Program.lean:370`; `Typing.lean:147`.

### 3.2 Declarations and assignment forms

The bodies use three declaration shapes the source subset rejects:

- `u32 s1, s2;` (`wal.c:895`) — multiple declarators and no initializer;
- `int nativeCksum;`, `u32 pgno;` (`wal.c:1039`, `:1041`; also `u32 x;` at
  `util.c:1768`) — no initializer;
- `s1 = s2 = 0;` (`wal.c:903`) — an assignment expression whose value is used.

`SStmt.decl` carries an initializer (`Syntax.lean:213`), `StmtTyping.decl`
requires one (`Typing.lean:215`), `checkStmt`'s declaration arm requires one
(`Typing.lean:300`–`:301`), and `parseDecl` demands `=` (`Program.lean:575`). The
reader also admits a declaration only at the function body's top level
(`parseStmt`'s `top` flag, `Program.lean:589`), which is a separate restriction
discussed in §5.

**Extension.** Add an uninitialised declaration form (either `init : Option
SExpr` on `SStmt.decl` or a new `declUninit`) with its typing and execution
rules; execution binds the local to `Val.undef`, so a read before a write
yields an undefined value and an operation that needs a concrete value faults
`undefinedValue` rather than silently reading an old value. Desugar
multiple declarators to one declaration per name in the reader. Desugar the
chained assignment to its value-preserving sequence (`s2 = 0; s1 = s2;`), which
is exact for register locals. Rule locations: `Syntax.lean:213`;
`Typing.lean:215`, `:294`, `:300`–`:301`; `Exec.lean:300`; `Program.lean:575`,
`:589`, `:626`.

### 3.3 `do`/`while`

All three checksum loops are `do { … } while( aData < aEnd );`
(`wal.c:910`–`914`, `:916`–`:933`, `:935`–`:938`). The do/while form is
absent from both layers. The source has only
`SStmt.loop` with `while` semantics (`Syntax.lean:216`), typed at
`Typing.lean:226` and executed by `SStep.loopEnter` (`Exec.lean:367`) with the
`SCont.loop` continuation (`Exec.lean:261`). The core likewise has only
`while` (`Core/Stmt.lean:67`). The difference is observable: the body runs
before the first test, which is what makes the zero-iteration case impossible
for the admitted lengths.

**Extension.** Add `doWhile (body) (c)` to `SStmt`/`UStmt` and to `Stmt` if the
core surface is kept aligned, with a typing rule that types the body in `Γ`
and the condition in `Γ` and requires a scalar condition, a checker/inference
arm, and execution rules that enter the body first and test on resumption.
Concretely: a `SCont.doWhile c body k` continuation and `SResume.doWhile`
rules (`true` runs the body again, `false` resumes `k`), plus a
`SStep.doWhileEnter` rule; the analogous core `Cont`/`Resume`/`Step` rules in
`Sealean/Semantics/Step.lean`. Parser: `do` and the trailing `while (e);` in
`parseStmt` (`Program.lean:589`). Rule locations: `Syntax.lean:210`,
`:216`; `Typing.lean:62`, `:226`, `:294`, `:662`; `Exec.lean:255`, `:261`,
`:367`, `:456`; `Core/Stmt.lean:62`.

### 3.4 Post-increment, dereference and compound assignment

The native checksum loops are built from

```c
s1 += *aData++ + s2;
s2 += *aData++ + s1;
```

(`wal.c:917`–`:918`, repeated through `:932`; two-word form at `:936`–`:937`).
The swapped loop uses `s1 += BYTESWAP32(aData[0]) + s2;`,
`s2 += BYTESWAP32(aData[1]) + s1;` and `aData += 2;` (`wal.c:911`–`:913`).

Three source gaps meet here:

- **`*p` as a load/lvalue.** `SExpr` has only `index` (`Syntax.lean:159`);
  `SLValue` has only `var` and `index` (`Syntax.lean:189`). C defines `*p` as
  `*(p + 0)`; the model's `SExpr.index` with a literal `0` evaluates
  `ptrAdd p (0 * sizeof τ)` and loads a chunk (`Exec.lean:86`–`:103`), and the
  lvalue form is `evalAddr`'s index arm (`Exec.lean:185`–`:205`). So a deref
  load or store is expressible by a documented desugaring `*p ↦ p[0]`, with the
  pointee type from the pointer. For structural fidelity a direct `deref`
  form mirroring `Core.Expr.deref` is preferable, but it is not required by the
  semantics.
- **`++` on a pointer, used as a value.** The source parser rejects `++`
  outright (`Program.lean:101`–`:105`, `:139`), and there is no post-increment
  node. This is the first-iteration question and is treated in §5.
- **compound assignment.** `+=` is likewise rejected
  (`Program.lean:101`–`:105`), and `SStmt.assign` expresses only `=`
  (`Syntax.lean:214`). `s1 += e` is `s1 = s1 + e` at `u32`; `aData += 2` is a
  pointer increment. For register locals the lvalue has no side effects, so a
  single-evaluation rewrite is exact. For `aData += 2` the rewrite should use
  address-of an indexed lvalue, `aData = &aData[2]`, which reuses the model's
  scaled index addition (`Exec.lean:185`–`:205`) and avoids a separate
  pointer-arithmetic value rule; the alternative `aData = aData + 2` needs the
  pointer-arithmetic extension in §3.11.

**Extension.** Parser rules for postfix `++`/`--` and the compound operators;
a typed desugaring in the reader that preserves C's evaluation order. For the
native loop, the desugaring in §5 uses one hoisted `u32` temporary. For the
swapped loop, `aData += 2` lowers to `aData = &aData[2]` and the two indexed
loads are already present. Rule locations: `Program.lean:92`–`:105`, `:139`,
`:511`–`:573`, `:626`; `Syntax.lean:159`, `:189`, `:214`; `Typing.lean:218`;
`Exec.lean:230`, `:336`.

### 3.5 Index loads and stores

Indexed access is already present and is the model's typed load/store path:

- `aIn[0]`, `aIn[1]` (`wal.c:900`–`:901`), `aData[0]`, `aData[1]`
  (`:911`–`:912`), `aCksum[0]`, `aCksum[1]` (`:1072`–`:1073`) are index loads:
  `SExpr.index` (`Syntax.lean:162`), `ExprTyping.index` (`Typing.lean:152`),
  `evalExpr`'s index arm (`Exec.lean:86`).
- `aOut[0] = s1; aOut[1] = s2;` (`wal.c:942`–`:943`) are index stores:
  `SLValue.index` (`Syntax.lean:191`), `LValueTyping.index`
  (`Typing.lean:190`), `evalAddr` (`Exec.lean:185`) and `storeLValue`
  (`Exec.lean:230`), stepped by `SStep.assignHeap` (`Exec.lean:336`).
- `aFrame[k]` appears only as the operand of `&` (`:1047`, `:1053`,
  `:1072`–`:1073`, `:1083`), so it needs address-of (§3.7), not a load.

The element type is the only prerequisite: `aData`/`aOut`/`aIn` must be
`u32 *`, so the index arm selects `Chunk.u32` through `Chunk.ofTy?`
(`Mem.lean:67`) and scales by `Ty.sizeOf .u32 = 4` (`Ty.lean:26`). With
`STy.u32` added, index loads and stores are **present**.

### 3.6 Struct and array lvalues

`walDecodeFrame` reads `pWal->hdr`, `pWal->hdr.aFrameCksum`,
`pWal->hdr.aSalt`, `pWal->hdr.bigEndCksum` and `pWal->szPage`
(`wal.c:1040`, `:1047`, `:1060`, `:1069`). `aFrameCksum` and `aSalt` are
arrays (`u32[2]`) and are used both as arrays and, by decay, as `u32 *`
(`aCksum = pWal->hdr.aFrameCksum`; `&pWal->hdr.aSalt`).

The source has no struct or array type (`STy` ends at `ptr`) and no field
lvalue. The core has `Ty.struct name size align` (`Ty.lean:20`),
`Ty.array t n` (`:19`), and `LValue.field base off t` (`Core/Expr.lean:25`),
whose evaluator adds the offset to the base address
(`Semantics/Eval.lean:121`, `:175`). The field offsets and sizes are front-end
facts supplied by the layout evidence; `Core` deliberately carries no layout
function.

**Extension.** Add a struct type to `STy` with a field table (name → `STy` and
offset) and an array type with a length; add field/arrow lvalues
(`SLValue.field`) and field expressions, typing them by table lookup and
addressing them as base + offset. `p->f` lowers to `(*p).f`; `.` and `->` are
parser rules. Array-typed fields need an explicit array-to-pointer decay node
(or a typing rule that inserts it at the use sites), because
`aFrameCksum`/`aSalt` are passed as pointers and assigned to `u32 *`. Keep the
decay explicit in the reader rather than an implicit conversion: it makes the
pointer value and its element size visible to the typing and to the proof.
Rule locations: `Syntax.lean:40`–`:47` (types), `:159`, `:189`, `:210`;
`Typing.lean:145`, `:185`; `Exec.lean:80`, `:185`; `Program.lean:370`,
`:511`–`:573`; and the core forms above.

### 3.7 Address-of

`&` is used on heap lvalues throughout: `&a[nByte]` (`wal.c:897`),
`&aFrame[8]`, `&aFrame[0]`, `&aFrame[16]`, `&aFrame[20]`, `&aFrame[4]`
(`:1047`, `:1053`, `:1072`–`:1073`, `:1083`), and `&pWal->hdr.aSalt`
(`:1047`). `sqlite3Get4byte` additionally takes `&x` of a local
(`util.c:1769`, `:1773`).

The source has neither the syntax nor the expression. `Program.lean`'s unary
parser starts at `parseUnary` (`:511`) and has no `&`; `SExpr` has no
address-of. The core has `Expr.addrOf lv` (`Core/Expr.lean:34`) and its
evaluator (`Semantics/Eval.lean:36`), with the model restriction that a
register local has no address (`evalAddr`'s `.local` arm faults
`addressOfLocal`, `Semantics/Eval.lean:95`; the source's `evalAddr` does the
same at `Exec.lean:186`).

**Extension.** Add `SExpr.addrOf (lv : SLValue)` with the typing rule
"`LValueTyping Γ lv t` implies `ExprTyping Γ (addrOf lv) (.ptr t)`" and the
execution "`evalAddr` then wrap in `.ptr`". This covers all heap uses. The
local use in `sqlite3Get4byte` needs the separate memory-rule extension in
§3.13: address-taken locals must have cells. Rule locations:
`Syntax.lean:159`; `Typing.lean:145`; `Exec.lean:80`, `:185`;
`Program.lean:511`; core `Core/Expr.lean:34`, `Semantics/Eval.lean:36`,
`:97`.

### 3.8 Calls: statement, expression and cross-unit

`walDecodeFrame` contains both call shapes:

- statement calls: `walChecksumBytes(nativeCksum, aFrame, 8, aCksum, aCksum);`
  and the page-data call (`wal.c:1070`–`:1071`);
- statement calls with a destination: `pgno = sqlite3Get4byte(&aFrame[0]);`
  (`:1053`);
- expression calls: `memcmp(&pWal->hdr.aSalt, &aFrame[8], 8) != 0` inside an
  `if` (`:1047`), `aCksum[0] != sqlite3Get4byte(&aFrame[16])` and
  `aCksum[1] != sqlite3Get4byte(&aFrame[20])` inside a `||` (`:1072`–`:1073`),
  and `*pnTruncate = sqlite3Get4byte(&aFrame[4]);` (`:1083`).

`SStmt.call` already models the statement shapes, with or without a
destination (`Syntax.lean:218`; `StmtTyping.callNone`/`callSome`,
`Typing.lean:235`, `:239`; `SStep.call`, `Exec.lean:394`). The destination
must be a local; the reader's call discrimination at `Program.lean:626`–`:645`
produces exactly `dest = f(args);`.

Two things are missing. First, a call in an expression: `SExpr` has no call
node and `parsePrimary` cannot parse `f(...)` (`Program.lean:556`). Second, the
callee: `sqlite3Get4byte` is defined in `util.c`, and `Program.lookup`
(`Syntax.lean:277`) resolves names only inside one `Program`, so the decoder's
program must either include `util.c`'s definition or bind the helper as an
external contract.

**Extension.** For the expression calls, the smaller change is a reader
lowering that hoists each call into a preceding call statement with a fresh
temporary destination, preserving evaluation order and short-circuit
semantics: `if (memcmp(a,b,8) != 0)` becomes a call binding an `int` temporary
followed by a test of the temporary; `A || B` where `B` contains a call becomes
a conditional that evaluates `B`'s call only on the false branch, or a
statement-level encoding of `||`. A direct `SExpr.call` node is the alternative
but requires effectful expression evaluation (§2.3), so it is the larger
change. For the callee, include the reachable `util.c` definition in the
admitted `Program` (with the helper body's own extensions from §3.13) or model
it as a `VerifiedKernel`/extern statement (`Core/Stmt.lean:73`,
`docs/c-semantics.md` §6). `memcmp` and `memcpy` need the same extern or
primitive treatment. Rule locations: `Syntax.lean:159`, `:218`;
`Typing.lean:145`, `:235`, `:239`; `Exec.lean:80`, `:394`;
`Program.lean:556`, `:626`.

### 3.9 Unsigned-32 arithmetic and bit operations

The checksum state is two `u32` words. `s1 += … + s2` and `s2 += … + s1` are
addition modulo 2³²; `Val.arith` at `.u32` implements unsigned addition by
wrapping through `Val.ofSigned` (`Core/Val.lean:100`–`:129`), and the existing
`SArithOp.add` path already targets the expression's type (`Exec.lean:114`).
Once `STy.u32` exists, ordinary add is present.

The swapped loop needs the `BYTESWAP32` macro expansion
(`wal.c:874`–`:877`, used at `:911`–`:912`):

```c
(((x)&0x000000FF)<<24) + (((x)&0x0000FF00)<<8)
+ (((x)&0x00FF0000)>>8) + (((x)&0xFF000000)>>24)
```

That needs `&`, `<<` and `>>`. `SArithOp` has only `add`, `sub`, `mul`, `div`,
`mod` (`Syntax.lean:138`); `SUnOp` has only `not`, `neg` (`:132`). The core's
`Val.ArithOp` has `band`, `bor`, `bxor`, `shl`, `shr` and `Val.arith` defines
them (`Core/Val.lean:87`, `:100`), and the core `arith` expression node carries them
(`Core/Expr.lean:36`).

**Extension.** Add `band`, `bor`, `bxor`, `shl`, `shr` to `SArithOp` and the
corresponding mapping in `arithOpToVal` (`Exec.lean:55`). Typing needs care for
shifts: C's shift result type is the promoted left operand, and the right
operand is promoted but not converted to the left type. The ordinary `arith`
rule uses `usualArith` (`Typing.lean:162`, `Syntax.lean:107`), which would
wrongly unify the operands. Add a `shift` typing rule (left integral, right
integral, result `left.promote`) and an execution arm that passes the shift
count without converting it to the result type; `Val.arith` already faults
`invalidShift` when the count is at least the width (`y.toNat ≥ w`,
`Core/Val.lean:119`); a negative count is coerced by `Int.toNat` to zero and is
not separately rejected. Bitwise
`& | ^` can use the ordinary conversion, since C applies the usual arithmetic
conversions there. Rule locations: `Syntax.lean:132`, `:138`, `:107`;
`Typing.lean:159`, `:162`; `Exec.lean:55`, `:114`; core `Val.lean:87`,
`:100`.

### 3.10 Casts

`(u32 *)a` and `(u32 *)&a[nByte]` (`wal.c:896`–`:897`) reinterpret a `u8 *`
as a `u32 *`. The source has no cast expression and `parsePrimary` has no
`(type)` disambiguation (`Program.lean:556`). The core has `Expr.cast`
(`Core/Expr.lean:40`) and `Val.cast` (`Core/Val.lean:177`), and the source
already carries the conversion helper `castVal` (`Exec.lean:76`), which calls
`Val.cast`. Pointer-to-pointer casts are the identity on the block and offset;
integer-to-integer casts normalise to the target width; integer/pointer mixing
faults `invalidCast`.

**Extension.** Parser rule for a cast expression, `SExpr.cast` (or an explicit
`cast` node in `UExpr`), and a typing rule admitting integer-to-integer and
identical/pointer-to-pointer conversions. Execution reuses `castVal`. A cast
does not check alignment: C's requirement that the resulting pointer be
suitably aligned is a precondition on the later load, which the model checks
(`Mem.load`'s `o % 4 = 0`, `Mem.lean:266`). Rule locations:
`Syntax.lean:159`; `Typing.lean:145`; `Exec.lean:76`, `:80`;
`Program.lean:511`–`:573`; core `Core/Expr.lean:40`, `Core/Val.lean:177`.

### 3.11 Pointer arithmetic and comparison

The loops advance and terminate with pointer operations:

- `aData<aEnd` (`wal.c:914`, `:933`, `:938`) and `aData==aEnd` (`:940`);
- `aData += 2` (`:913`);
- the post-increments of §3.4.

Equality is already defined for two pointers (`Val.compare`'s pointer arm
handles `eq`/`ne`, `Core/Val.lean:167`–`:171`; the source comparison path
converts the operands and calls it, `Exec.lean:125`–`:138`). Pointer
comparison is the second missing piece, and relational comparison is the part
that is absent: `Val.compare` faults `undefinedValue` for
`lt/le/gt/ge` (`Core/Val.lean:171`). Pointer arithmetic as a value is also
absent: `STy.usualArith` requires integral operands (`Syntax.lean:107`), and
the only pointer addition in the model is the scaled index inside `evalExpr`
and `evalAddr` (`Exec.lean:95`, `:197`).

C defines relational comparison for pointers into the same array object,
including one-past, and leaves pointers to different objects unordered. The
model's blocks give the same structure: a block plus an offset, with
`Mem.ptrAdd` allowing offsets up to the block size (`Mem.lean:275`–`:285`).

**Extension.** (a) Pointer arithmetic: add a pointer-plus-integer expression
rule or, for the bodies, lower increments to address-of an indexed lvalue
(`aData = &aData[1]`, `aData = &aData[2]`, `aData = &p[1]`). The latter reuses
`evalAddr`'s scaled addition, including its one-past rule, and is the smaller
change. (b) Pointer ordering: extend the comparison rule/`Val.compare` so two
pointers in the same live block compare by offset, and a comparison across
different blocks is the model's named fault (C's result is unspecified there).
The theorem's admission puts `aData` and `aEnd` in one block, so the decoder
and checksum never take the fault. Rule locations: `Syntax.lean:107`, `:124`,
`:147`; `Typing.lean:166`; `Exec.lean:125`; core `Core/Val.lean:153`–`:175`;
`Mem.lean:275`.

### 3.12 Short-circuit evaluation

`if( !nativeCksum )`, `if( pgno==0 )`, `if( !pWal->szPage )`, and the
`aCksum[0] != … || aCksum[1] != …` test (`wal.c:909`, `:1054`, `:1060`,
`:1072`–`:1073`) rely on C's short-circuit `||`, plus `!` and comparisons.
These are present: `SExpr.land`/`lor` (`Syntax.lean:166`–`:167`), their typing
rules (`Typing.lean:170`, `:174`), and the evaluator evaluates the right
operand only when the left does not decide (`Exec.lean:139`–`:166`); unary
`!` is `SUnOp.not` (`:132`). The `&&` in the checksum assertion
(`wal.c:907`) would use the same rule, but that assertion is compiled out in
the pinned build (§3.14).

The extension affects this rule only through expression calls. If a call is
hoisted out of a `||` operand, the lowering must keep it inside the branch
that the short-circuit selects; otherwise the second `sqlite3Get4byte` would
run when the first comparison already failed. This is a proof obligation on
the lowering, not a new semantic rule.

### 3.13 `memcpy`, `__builtin_bswap32`, `memcmp`

The selected `sqlite3Get4byte` branch is the GCC little-endian one
(`util.c:1771`–`:1774`):

```c
u32 x;
memcpy(&x,p,4);
return __builtin_bswap32(x);
```

The decoder's `memcmp` (`wal.c:1047`) is the eight-byte salt comparison.

None of the three has a model operation today. `Mem` has `load`, `store`,
`alloc`, `free` and `ptrAdd` (`Mem.lean:246`, `:261`, `:275`); there is no
range copy and no byte-string comparison. `Val.ArithOp` has no byte swap.
The source has no extern statement; the core has `Stmt.extern` and
`VerifiedKernel` (`Core/Stmt.lean:62`, `:73`), and the contract layer has
verified kernels (`docs/c-semantics.md` §6).

**Extension.**

- **`memcpy`.** Add a `Mem.copy` primitive with the precondition "source range
  live, in bounds and initialized; destination range live, in bounds and
  writable" and the postcondition "the destination range now holds the source
  bytes and every other cell is unchanged", then expose it through an extern
  statement/kernel (`Core/Stmt.lean:73`) or a source-level call binding. The
  callers use disjoint ranges, so the C library's overlap restriction is
  satisfied. `sqlite3Get4byte`'s `memcpy(&x,p,4)` needs the addressable-local
  extension below, because `&x` is a local.
- **`__builtin_bswap32`.** Add a pure `Val.bswap32` (byte reversal of the
  canonical 32-bit word) with its defining equation, and bind the builtin call
  to it in the helper's program. This is a definition, not an assumption; the
  residual trust is only that the selected compiler's builtin computes this
  function.
- **`memcmp`.** Add a `Mem` byte-comparison primitive whose zero test is
  "the two ranges have equal bytes". The decoder only compares the result to
  zero, so the exact negative/positive convention is not needed; record the
  unused sign convention in the trust ledger. Expose it through the same extern
  mechanism.
- **Addressable locals.** `memcpy(&x,p,4)` takes the address of a local
  (`util.c:1773`, the selected branch). The model's locals are registers and `&local` faults
  (`Exec.lean:186`; `docs/c-semantics.md` §6, §8). Add address-taken locals as
  allocated cells: promote an address-taken local to a stack block at function
  entry, make `evalAddr` return that block, and route reads/writes of it
  through `Mem.load`/`Mem.store`; or, if the helper is instead bound as an
  external kernel with a stated result, keep the C body out of the admitted
  program. The first option is the faithful one and is needed to execute the
  selected `sqlite3Get4byte` body; the second is a contract shortcut that does
  not model `&x`. The two audited bodies declare no local array; the local
  objects whose addresses matter are the helper's `u32 x` and, at the decoder's
  caller, the scalar outputs `pgno` and `nTruncate`. The caller's cells are
  outside the two-body claim but are needed for the call composition in P2 and
  P3.

Rule locations: `Mem.lean:246`, `:261`; `Core/Stmt.lean:62`, `:73`;
`Exec.lean:185`; `Core/Val.lean:87`; `docs/c-semantics.md` §4, §6.

### 3.14 `assert`

The bodies contain three assertions: `assert( nByte>=8 && (nByte&7)==0 &&
nByte<=65536 );` (`wal.c:907`), `assert( aData==aEnd );` (`:940`) and
`assert( WAL_FRAME_HDRSIZE==24 );` (`:1042`). `assert` is a macro, not a C
language form. In the pinned non-debug build it is defined to
`(__ASSERT_VOID_CAST (0))` (`NDEBUG=1` in the selected configuration), so the
deterministic projection removes it and no source statement is needed. The
`&&` and `&` in the first assertion therefore do not reach the parser in this
build. If a build with assertions enabled is selected, the extension is an
`assert` statement with a scalar-condition typing rule and a step that faults
on a false condition (the model would need a named fault, e.g. an assertion
failure, since C calls `abort`); that is a statement rule, not a target
assumption. Record the pinned define as part of the projection evidence.

### 3.15 Consolidated gap table

Classification: `supported` is the brief's **present**; `typed desugaring`
covers the brief's **expressible by documented/typed desugaring**; the
remaining labels are `parser rule`, `memory rule` and `target assumption`.
Each row names one category, while the rule column lists every rule the row
needs. `Consumer` names the roadmap item that lands the extension (D or E).

| # | Construct, exact form | Anchor | State | Class | Consumer | Rule to add |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | `u32` locals, pointers, fields | `wal.c:895`, `:1040` | absent from `STy` | typed desugaring | D | `STy.u32` (`Syntax.lean:40`), rank/sign (`:63`, `:72`), `target` (`:52`) |
| 2 | hex literals, C constant types | `wal.c:874`–`:877` | decimal only | parser rule | D | tokenizer (`Program.lean:83`), `numTy` (`Syntax.lean:92`) |
| 3 | `unsigned`/typedef spellings, `volatile` | headers, projection | partial (`const` only) | parser rule | D | `parseCType` (`Program.lean:370`) |
| 4 | `u32 s1, s2;` multiple, uninitialised | `wal.c:895` | rejected | parser rule | D | `parseDecl` (`Program.lean:575`), `SStmt.decl` (`Syntax.lean:213`), `StmtTyping.decl` (`Typing.lean:215`), `SStep.declOk` (`Exec.lean:300`) |
| 5 | `int nativeCksum;`, `u32 pgno;` | `wal.c:1039`, `:1041` | rejected | parser rule | D | same as #4 |
| 6 | `s1 = s2 = 0;` | `wal.c:903` | no assignment expression | typed desugaring | D | reader lowering at `Program.lean:626` |
| 7 | `do { } while(e);` | `wal.c:910`, `:916`, `:935` | only `while` | typed desugaring | D | `SStmt.doWhile` (`Syntax.lean:216`), typing (`Typing.lean:226`), `SCont`/`SStep` (`Exec.lean:255`, `:367`), `Core/Stmt.lean:62` |
| 8 | `s1 += …`, `s2 += …` | `wal.c:911`–`:912` | no compound assignment | typed desugaring | D | parser (`Program.lean:101`), lowering to `assign` (`Syntax.lean:214`) |
| 9 | `aData += 2` (pointer) | `wal.c:913` | absent | typed desugaring | D | lower to `aData = &aData[2]`; §3.11 |
| 10 | `*aData++` post-increment-deref | `wal.c:917`–`:937` | absent | typed desugaring | D | §5: `t = aData[0]; aData = &aData[1];` |
| 11 | `*piPage = pgno` deref store | `wal.c:1082` | absent | typed desugaring | E | `*p ↦ p[0]` (`Exec.lean:185`); or `SLValue.deref` |
| 12 | `*pnTruncate = …` deref store | `wal.c:1083` | absent | typed desugaring | E | same as #11 |
| 13 | `*aData` deref load | `wal.c:917` | absent | typed desugaring | D | `*p ↦ p[0]` (`Exec.lean:86`); or `SExpr.deref` |
| 14 | `aIn[k]`, `aData[k]`, `aCksum[k]` loads | `wal.c:900`, `:911`, `:1072` | present, needs `u32` | supported | D | #1 |
| 15 | `aOut[k] =` index store | `wal.c:942`–`:943` | present, needs `u32` | supported | D | #1 |
| 16 | `&a[nByte]`, `&aFrame[k]` | `wal.c:897`, `:1047` | absent | typed desugaring | D | `SExpr.addrOf` (`Syntax.lean:159`, `Typing.lean:145`, `Exec.lean:185`) |
| 17 | `pWal->hdr`, `.field`, `->` | `wal.c:1040`, `:1069` | absent | typed desugaring | E | `STy.struct`/array; `SLValue.field` (`Syntax.lean:189`) |
| 18 | array fields `aFrameCksum`, `aSalt`, decay | `wal.c:1040`, `:1047` | absent | typed desugaring | E | `Ty.array` (`Ty.lean:19`); explicit decay |
| 19 | `&pWal->hdr.aSalt` field address | `wal.c:1047` | absent | typed desugaring | E | #16 + #17 |
| 20 | `memcmp(...) != 0` expression call | `wal.c:1047` | statement calls only | typed desugaring | E | hoist to temp (`Program.lean:626`); `Mem` compare primitive (#30) |
| 21 | `sqlite3Get4byte(...)` in a logical-or test | `wal.c:1072`–`:1073` | statement calls only | typed desugaring | E | hoist with short-circuit; helper binding |
| 22 | `*pnTruncate = sqlite3Get4byte(...)` deref-destination call | `wal.c:1083` | statement calls only | typed desugaring | E | hoist the call to a temp, then the deref store (#12) (`Program.lean:626`, `Exec.lean:185`) |
| 23 | `pgno = sqlite3Get4byte(...)` | `wal.c:1053` | present shape | supported | E | callee must be in the program |
| 24 | `band`, `shl`, `shr` for `BYTESWAP32` | `wal.c:874`–`:877` | absent | typed desugaring | D | `SArithOp` (`Syntax.lean:138`), shift typing (`Typing.lean:162`), `arithOpToVal` (`Exec.lean:55`) |
| 25 | `(u32 *)`, `(u8 *)` pointer casts | `wal.c:896`–`:897` | absent | parser rule | D | cast expression (`Syntax.lean:159`), `castVal` (`Exec.lean:76`) |
| 26 | pointer comparison `<`; one-past | `wal.c:914`, `:933`, `:938` | equality only | memory rule | D | comparison rule (`Val.lean:153`, `Exec.lean:125`); same-block offsets |
| 27 | `aData++` pointer increment | `wal.c:917`–`:918`, `:936`–`:937` | absent | typed desugaring | D | `aData = &aData[1]`; §5 |
| 28 | `memcpy(&x,p,4)` | `util.c:1769`, `:1773` | absent | memory rule | E | `Mem.copy` + extern (`Core/Stmt.lean:73`) |
| 29 | `__builtin_bswap32(x)` | `util.c:1774` | absent | memory rule | E | `Val.bswap32` (`Core/Val.lean:87`), call binding |
| 30 | `memcmp` zero test | `wal.c:1047` | absent | memory rule | E | `Mem` byte compare + extern |
| 31 | `&x` of a local | `util.c:1769`, `:1773` | faults `addressOfLocal` | memory rule | E | addressable locals (`Exec.lean:186`, `Core/Val.lean:200`, `Mem.lean:246`) |
| 32 | `assert(...)` | `wal.c:907`, `:940`, `:1042` | macro | target assumption | D | compiled out under `NDEBUG=1`; add an `assert` statement only for a debug build (the decoder's assertion uses the same macro and is E's to land) |
| 33 | `short-circuit` logical-or, `!` | `wal.c:1072` | present | supported | E | none |
| 34 | `if`/`else`, `return`, calls, params | throughout | present | supported | D | none |

## 4. Admitted-profile interpretation of reading bytes as aligned `u32`

### 4.1 What the model gives

A source index expression `aData[i]` with `aData : u32 *` evaluates as
follows (`Exec.lean:86`–`:103`):

1. evaluate `aData` to `.ptr b o` and `i` to `.int k`;
2. `Mem.ptrAdd (.ptr b o) (Ty.interpret .i32 k * 4)`, which keeps the block,
   rejects a negative or beyond-one-past offset, and accepts the one-past
   offset (`Mem.lean:275`–`:285`);
3. `Chunk.ofTy? .u32 = some .u32` (`Mem.lean:67`), so `Mem.load .u32 b' o'`;
4. `Mem.load` faults on a dead block, `o' + 4 > size`, `o' % 4 ≠ 0`, or any
   `undef` cell in the four-byte range (`Mem.lean:261`–`:270`). `Chunk.u32`
   has size 4 and alignment 4 (`Mem.lean:41`, `:48`);
5. a successful load decodes little-endian: `b0 + 256·b1 + 65536·b2 +
   16777216·b3`, then `Chunk.interpret .u32` normalises to `[0, 2³²)`
   (`Mem.lean:80`, `:85`–`:119`; `Core/Val.lean:45`, `:56`).

The store side is symmetric (`Mem.lean:246`–`:256`), with the additional
writability check. There is no effective-type or strict-aliasing state in the
model: cells are `undef`, a byte, or a pointer fragment (`Mem.lean:24`–`:28`),
so a `u32` load over bytes written individually, or by another typed store, or
by a byte copy, is defined whenever the four cells are concrete bytes. A load
whose cells are pointer fragments is not an integer decode: `Chunk.decode`
returns `Val.undef`, and an operation that needs a concrete value faults
`undefinedValue`; the load itself faults only on an `undef` cell, a dead
block, an out-of-bounds range or misalignment. The
existing byte-store/byte-load proof (`stored_load`, `Mem.lean:309`–`:316`) is
the small instance of the same fact. Exact aliasing of the seed and output
(`aIn == aOut`) is therefore not special: the function reads `aIn[0]`,
`aIn[1]` before any store to `aOut`, and the heap is a byte map, so the initial
heap is what is read.

### 4.2 Bounds and one-past

The admitted input has `nByte` a multiple of 8 with `8 ≤ nByte ≤ 65536`, and
`aData = (u32 *)a`, `aEnd = (u32 *)&a[nByte]`. `&a[nByte]` is a one-past
pointer value: `evalAddr`'s scaled addition calls `ptrAdd` with the byte count,
which accepts exactly `offset ≤ size`; it is not dereferenceable, and a load
at it faults `outOfBounds`. The proof obligations are:

- every load's offset satisfies `o + 4 ≤ size`, derived from the loop
  invariant relating `aData` and `aEnd`; `aData < aEnd` is the guard that
  excludes the one-past load;
- the two-word body advances 8 bytes per iteration and the invariant gives a
  remaining multiple of 8 and at least 8 at entry;
- the 64-byte body advances 64 bytes per iteration; its invariant needs
  `nByte % 64 = 0`, so the remaining difference is a multiple of 64 and at
  least 64 at entry, which justifies all sixteen loads before the next test;
- `aData == aEnd` at the end is the pointer equality of the final offsets.

These are proof obligations, not assumptions. They fail with a named fault
(`outOfBounds`) if the admission is violated, so the model does not silently
read outside the block.

### 4.3 Alignment

The load checks `o % 4 = 0`. The cast `(u32 *)a` does not change the offset,
so the obligation is that the byte pointer passed to `walChecksumBytes` is
4-byte aligned at the base and that the byte count is a multiple of 4 (it is a
multiple of 8). `aEnd = a + nByte` is then also 4-aligned. The caller side is
a profile fact: the page data and frame buffers must be suitably aligned for
`u32`, and the 24-byte frame header keeps a frame's payload at the same
4-byte phase as the frame start. The layout evidence for `Wal` and
`WalIndexHdr` fixes the offsets used by field access: `Wal.hdr` at 72
(8-aligned), `Wal.hdr.aFrameCksum` at 96 in `Wal` coordinates (24 within the
header, 4-aligned), `Wal.hdr.aSalt` at 104 (32 within the header), and the
`u8` field `bigEndCksum` at 13 within the header. Those facts
belong to the layout evidence the source-pin work records; the offsets are
restated here so this audit does not depend on a path that is not yet in the
tree. The model checks each access rather than trusting the offset.

### 4.4 Aliasing and effective type

The model's answer is exact and byte-level: `((u32 *)a)[i]` is the little-
endian reassembly of `a[4i], a[4i+1], a[4i+2], a[4i+3]`; storing through it
writes those four bytes. A `u8` store followed by a `u32` load is defined if
all four cells are concrete bytes; there is no "declared type" to violate.
This is a deliberate model choice, and it is what makes the `memcpy`-based
reader in `sqlite3Get4byte` expressible without a type-punning rule.

`storeLValue` converts the assigned value to the element type
(`castVal src lv.ty v`) before it evaluates the lvalue address
(`Exec.lean:230`–`:240`). The conversion is pure, so a store through an
aliased buffer writes the value computed from the pre-store heap; for the
audited calls the conversion is the identity and the address is the same
block and offset as the pointer argument.

The C standard's effective-type rule is outside the model. Reading an object
declared as a `u8` array through a `u32 *` is not generally allowed in C; the
pinned profile states the storage is a `u32`-typed region (or was written
through compatible typed accesses / `memcpy`), and that reading is the
byte-load-as-`u32` interpretation recorded in [§7](#7-trust-ledger). The model
does not prove that premise; it proves the load, alignment and bounds given
the premise. The same applies to the exact-alias case: the model's byte map
makes it well-defined, while C's `restrict`/aliasing analysis would need a
separate argument if `aIn` and `aOut` were declared `restrict` (they are not).

### 4.5 What remains trusted

Only these facts are inputs to the word-load claim, not consequences of it:
the little-endian byte order and 32-bit width (profile); the alignment of the
caller's buffers and the struct field offsets (layout evidence); the
effective-type reading of the cast (profile interpretation); and the
libc/builtin contracts for `memcpy`, `memcmp` and `__builtin_bswap32` (their
residual correspondence to the target). The load/store/pointer semantics,
bounds, alignment checks, one-past behaviour and the byte reassembly itself are
model definitions and are not trusted.

## 5. First-iteration verdict: one native `aData++` pair

**Current subset: not expressible.** The pair

```c
s1 += *aData++ + s2;
s2 += *aData++ + s1;
```

(`wal.c:917`–`:918`) cannot be written in `SExpr`/`SStmt` today: there is no
dereference expression, no post-increment, no compound assignment, and the
surrounding loop is `do`/`while`. `aData++` also has no pointer-increment
expression.

**After the minimal extension: expressible, with the original pointer
effects and typed loads.** Lower the pair to

```c
u32 tmp = 0;              /* hoisted to the function's top-level declarations */
...
tmp = aData[0];           /* typed u32 load from the old address */
aData = &aData[1];        /* one-element pointer increment, one-past allowed */
s1 = s1 + (tmp + s2);       /* updated word, u32 wrap */
tmp = aData[0];           /* second load, new address */
aData = &aData[1];
s2 = s2 + (tmp + s1);       /* reads the updated s1 */
```

`tmp` is a register local; `aData[0]` is the existing typed index load at
`u32`; `&aData[1]` is the existing scaled index address plus one u32 element,
with the model's one-past rule; the two assignments to `s1` and `s2` are the
original updates. The read address, the cursor increment and the updated word
are all preserved. C's sequencing permits this order because the value
computation of `*aData++` uses the old pointer and the side effect updates the
pointer variable; the load and the pointer store do not alias, since `aData` is
a register local. The load-before-increment order is therefore one valid C
order, and the model's statements fix exactly it.

**Recommended minimal extension: hoisted temporaries, not a
post-increment-deref expression.** Hoisted temporaries are the smaller
change, for two reasons.

1. *Purity.* `evalExpr` is pure (`Exec.lean:80`). A `postIncDeref` expression
   would have to update the environment (and, for `*p++` in general, possibly
   memory), so `evalExpr` would return a value *and* a new environment/heap;
   every rule and proof that consumes `evalExpr` would change, including the
   source runner and the existing JSON proofs. The statement lowering confines
   the effect to `SStep` and leaves `evalExpr` untouched.
2. *Scope of the declaration change.* A lowering that places `u32 tmp` inside
   the loop body hits the inner-declaration restriction: `parseStmt`'s `top`
   flag (`Program.lean:589`), `innerDeclNames` (`Syntax.lean:249`),
   `wellFormedFunc` (`Syntax.lean:298`), the `Γ' = Γ` checks in `inferStmt`
   (`Typing.lean:658`, `:660`, `:666`) and the `StmtTyping.ite`/`loop` rules
   (`Typing.lean:222`, `:226`) all exclude it. Hoisting the one temporary to
   the function's top level avoids that relaxation entirely; the temporary is
   assigned before each use, so one name suffices for both loops. Relaxing
   inner declarations is the larger change and is not needed for this pair.

A **post-increment-deref expression** remains the more faithful printed form
and can be added later as a surface that desugars to the same statements. It
is not the first-iteration minimum. D's first implementation step is this
lowering together with the first-slice scope below; the remaining extension
items follow once the pair runs through the source semantics.

**First-slice scope.** The first slice that carries this pair end-to-end needs:
`STy.u32` and hex/constant typing; the cast expression (`(u32 *)a`,
`(u32 *)&a[nByte]`); address-of an indexed lvalue; `do`/`while`; `+=`
lowering; the post-increment lowering above; pointer `<` on a single block; and
the uninitialised declaration form for `s1`, `s2`, `aData`, `aEnd`. It does
not need the struct/array forms, the swapped loop's bitwise operators, calls,
`memcpy`, `memcmp` or `bswap32`; those belong to the decoder/helper slice.

## 6. Extension inventory for D and E

Ordered by the first slice that needs each item. Rule locations are the
anchors named in §3.

**D — checksum body (first milestone P1).**

1. `STy.u32` (with `u16` only if a complete typed field table is modeled;
   no read here needs it), with `target`, rank, signedness, promotion and
   literal typing; hexadecimal literals and C's
   unsuffixed constant-type order. (`Syntax.lean:52`, `:63`, `:72`, `:77`,
   `:92`, `:107`; `Program.lean:83`, `:370`.)
2. Uninitialised and multiple declarations; chained-assignment lowering.
   (`Syntax.lean:213`; `Typing.lean:215`, `:294`; `Exec.lean:300`;
   `Program.lean:575`, `:589`.)
3. Cast expression, integer-to-integer and pointer-to-pointer. (`Syntax.lean:159`;
   `Typing.lean:145`; `Exec.lean:76`; `Program.lean:511`–`:573`.)
4. `do`/`while` in the source (and core, for the normative surface).
   (`Syntax.lean:210`, `:216`; `Typing.lean:226`; `Exec.lean:255`, `:367`;
   `Core/Stmt.lean:62`.)
5. Compound assignment for `+=` on integral and pointer lvalues, lowered to
   `assign` with `&p[k]` for pointers. (`Program.lean:101`, `:626`;
   `Syntax.lean:214`.)
6. Post-increment/deref lowering to hoisted temporaries (§5).
7. Pointer relational comparison in one block; equality already present.
   (`Core/Val.lean:153`; `Exec.lean:125`.)
8. Bitwise `&`, `<<`, `>>` and the shift typing rule for the swapped loop.
   (`Syntax.lean:138`; `Typing.lean:162`; `Exec.lean:55`.)

**E — decoder and helpers.**

9. Struct and array types, field/arrow lvalues with layout offsets, and
   explicit array-to-pointer decay. (`Syntax.lean:40`–`:47`, `:189`;
   `Core/Expr.lean:25`; `Semantics/Eval.lean:121`.)
10. Address-of an indexed or field lvalue; `*p` load/store (or the `p[0]`
    lowering). (`Syntax.lean:159`, `:189`; `Typing.lean:145`, `:185`;
    `Exec.lean:80`, `:185`.)
11. Expression-call lowering that preserves order and short-circuit, plus
    statement calls with a destination for `pgno = …`. (`Syntax.lean:218`;
    `Typing.lean:235`, `:239`; `Exec.lean:394`; `Program.lean:556`, `:626`.)
12. Helper composition: include the reachable `util.c` body or bind it as an
    extern/kernel; bind the selected branch of `sqlite3Get4byte`.
13. `Mem.copy`, `Mem` byte comparison, and `Val.bswap32`; extern-statement
    surface for `memcpy`, `memcmp`, `__builtin_bswap32`. (`Mem.lean:246`,
    `:261`; `Core/Stmt.lean:62`, `:73`; `Core/Val.lean:87`.)
14. Addressable locals for `&x` in `sqlite3Get4byte`, or the documented
    decision to bind the helper as an external kernel instead.
    (`Exec.lean:185`; `Core/Val.lean:200`; `Mem.lean:246`.)
15. `assert` statement only if a debug build is selected; the pinned
    non-debug build removes the assertions in the projection.

**Normative prose impact.** Every semantic extension above updates
`docs/c-semantics.md` in the same change, per its role as the normative prose.
The affected places are:

- §3 (types and values): `u32`/`u16`, struct/array types and their field
  tables, literal typing and the C constant-type order.
- §4 (memory): `Mem.copy`, byte comparison, `bswap32`, addressable locals and
  the alignment/effective-type paragraph.
- §5 (expressions): dereference, address-of, casts, bitwise/shift operators,
  pointer arithmetic and pointer ordering.
- §6 (statements and calls): `do`/`while`, compound assignment and
  post-increment lowering, the expression-call lowering, and the extern/kernel
  surface for the library calls.
- §8 (deliberate differences): the pointer-ordering row, the locals row and
  the struct/array row.
- §10 (open items): the call rule, the struct layout function, the general
  front end and the library contracts the extensions close.

The extending item lands the prose with the semantics; this audit edits no path
outside `docs/planning/wal-semantics-audit.md`. No extension removes a construct
from the admitted subset.

## 7. Trust ledger

These are the only inputs that the model does not prove; each is a profile,
ABI, library or claim-premise fact, not a missing language rule (items 5–7 are
premises on the claim rather than target facts).

1. **Target profile.** x86-64, LP64, little-endian; `u8`/`u16`/`u32`/`u64` are
   1/2/4/8 bytes, `int` 4, `long` 8, pointers 8; `SQLITE_BYTEORDER=1234` and
   `SQLITE_BIGENDIAN=0`; the selected non-debug build has `NDEBUG=1` and
   expands `assert(x)` to `(void)0`. The selected `sqlite3Get4byte` branch is
   the GCC little-endian branch (`memcpy` + `__builtin_bswap32`).
2. **Layout and alignment.** The `Wal`/`WalIndexHdr` sizes, field offsets and
   alignments recorded with the source pin (`Wal` size 144 align 8, `hdr` at
   72; `WalIndexHdr` size 48 align 4, `aFrameCksum` at 24 within the header,
   `aSalt` at 32, `bigEndCksum` at 13, `szPage` at 14); the 4-byte alignment
   of the buffers passed as `a`, `aFrame`, `aIn`, `aOut`; the 24-byte frame
   header preserving the page data's 4-byte phase.
3. **Byte-load-as-`u32`.** The effective-type reading that permits
   `(u32 *)a` over the caller's storage: the storage is a `u32`-typed region,
   or was written through compatible typed accesses / `memcpy`. The model
   defines the load; this premise says the C program is allowed to make it.
4. **libc and builtin.** `memcpy` copies the source bytes to the destination
   on disjoint ranges; `memcmp` returns zero exactly when the byte ranges are
   equal (its sign convention is unused); `__builtin_bswap32` byte-reverses
   its 32-bit argument; the selected compiler maps each to the stated
   operation.
5. **Source projection.** The preprocessing that expands macros
   (`BYTESWAP32`, `WAL_FRAME_HDRSIZE`, `SQLITE_BIGENDIAN`), resolves typedefs
   (`u8`, `u16`, `u32`, `u64`) and drops `assert` is the binding from the
   pinned bytes to the audited text. The audit reads the projected bodies; it
   does not re-derive the projection.
6. **Concurrency.** The claim is single-threaded; `volatile` qualifiers are
   erased and accesses are ordinary loads/stores, with no atomicity or
   ordering claim.
7. **Theorem admissions.** Live, suitably aligned, sufficiently initialized
   blocks; the `aIn == aOut` exact-alias case or disjoint input/output; the
   outputs' initial cells may be uninitialised; the caller supplies the frame
   and page buffers. These are contract preconditions, not target facts.

## 8. Residual risks and unverified points

- The line anchors for the C bodies are at the pinned commit and are stable;
  the macro and typedef expansion is the projection's, so a projection that
  keeps `u32` or `BYTESWAP32` unexpanded adds reader work not counted above.
- The exact constant type of `0xFF000000` and the shift typing in the
  `BYTESWAP32` expansion should be checked against the projection before the
  swapped loop is admitted.
- The helper's selected branch is reachable only if the decoder's program
  includes `util.c` or binds it; otherwise the decoder's two calls need an
  external contract that states the same big-endian word.
- Addressable locals are the largest item and only `sqlite3Get4byte` requires
  them; a contract-only binding of that helper avoids the memory extension but
  does not model `&x`.
- The assertion status depends on the selected build; a debug build adds the
  `assert` statement and the `&` in the first assertion.
- This audit is a source-semantics comparison. It runs no Lean build or check
  and edits no source file; the construct classification is a reading of the
  named anchors.

## 9. Anchor index

**Pinned C (commit `65ceee7c…`).** `src/wal.c`: `walChecksumBytes` 888–944,
loops 910–938, outputs 942–943, `walDecodeFrame` 1032–1085, salt test 1047,
page word 1053, page-size guard 1060, checksum calls 1070–1071, checksum test
1072–1073, outputs 1082–1083. `src/util.c`: `sqlite3Get4byte` 1766–1784,
selected branch 1771–1774.

**SeaLean source.** `Sealean/C/Source/Syntax.lean:52`, `:92`, `:107`,
`:132`, `:138`, `:147`, `:159`, `:189`, `:210`, `:249`, `:298`.
`Sealean/C/Source/Typing.lean:145`, `:152`, `:162`, `:166`, `:170`, `:185`,
`:190`, `:208`, `:215`, `:218`, `:222`, `:226`, `:235`, `:239`, `:294`,
`:300`–`:301`, `:470`, `:636`, `:658`, `:666`.
`Sealean/C/Source/Exec.lean:55`, `:76`, `:80`, `:86`, `:114`, `:125`,
`:139`, `:153`, `:185`, `:230`, `:255`, `:261`, `:287`, `:300`, `:336`,
`:367`, `:394`.
`Sealean/C/Source/Program.lean:83`, `:92`, `:101`, `:139`, `:370`, `:511`,
`:525`, `:556`, `:575`, `:589`, `:626`.

**SeaLean core.** `Sealean/Core/Ty.lean:13`, `:19`, `:20`, `:26`, `:38`.
`Sealean/Core/Val.lean:87`, `:100`, `:153`, `:177`, `:200`.
`Sealean/Core/Mem.lean:31`, `:41`, `:48`, `:67`, `:85`, `:109`, `:246`, `:261`,
`:275`, `:309`.
`Sealean/Core/Expr.lean:21`, `:23`, `:25`, `:30`, `:34`, `:40`.
`Sealean/Core/Stmt.lean:62`, `:67`, `:73`.
`Sealean/Semantics/Eval.lean:26`, `:36`, `:96`, `:121`, `:175`.
`Sealean/Semantics/Step.lean:145`.

**Normative prose.** `docs/c-semantics.md` §3 (types and values), §4 (memory),
§5 (expressions), §6 (statements and calls), §8 (deliberate differences).
