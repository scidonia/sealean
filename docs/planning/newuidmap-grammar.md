# The newuidmap grammar admission

The checked check-and-format path of the pinned shadow-utils tree is
`verify_range` (`src/newuidmap.c:31-46`) and the formatting loop of
`write_mapping` (`lib/idmapping.c:197-207`). This page records the C syntax and
the source-typing vocabulary the front end admits so that those two functions
can be parsed, translated and checked, and it records the refusal twins that
keep the boundary exact. The shapes are the ones the source pin's inventory
names (`docs/planning/newuidmap-source-pin.md`); nothing else is admitted.

The driver is `tests/newuidmap/grammar/check.sh`, which builds the front-end
modules and runs `tests/newuidmap/grammar/GrammarRun.lean` over
`tests/newuidmap/grammar/units/` and
`tests/newuidmap/grammar/refusal/`.

## The admitted slice

`units/check.c.i` is `verify_range`'s shape: a `_Bool` return type, a
`struct passwd *` and a `struct map_range *` parameter, three `if` statements,
arrow member loads of `range->count`, `range->lower`, `pw->pw_name` and
`pw->pw_uid`, one discarded `have_sub_uids` statement, one `if` whose whole
condition is a `have_sub_uids` call, and `return 0;`/`return 1;`.

`units/format.c.i` is the formatting loop's shape: `unsigned char *` and
`unsigned long` parameters, a `struct map_range *` parameter, two local
declarations, `mapping = mappings;`, a `for` header with a comma-separated
post-increment update, and `pos = seprintf(pos, end, "%lu %lu %lu\n",
mapping->upper, mapping->lower, mapping->count);`.

Both units are compared as whole emitted `Program` values, and both are
required to pass `checkProgram`. The `write_mapping` `void` body falls off its
end and is emitted with the normalized terminal `.ret none`: its expected
`Program` body is `.seq (chain [...]) (.ret none)`.

## Parser

`_Bool` is admitted as a type specifier (`basicTypeOf`) and is no longer a
parser refusal. It is an ordinary declaration-specifier keyword, so the
type-name/declarator disambiguation treats it like the other type specifiers,
and `unsigned _Bool` parses and is refused by the adapter at the `unsigned`
specifier (`TSpec_unsigned`).

Everything else in the parser's refused boundary is unchanged; the parser
differential (`tools/parser_differential.sh --refusals`) carries 42 rows after
the `_Bool` row's removal.

## Adapter

The adapter is type-blind: it lowers syntax, and the source typing resolves
types. The admissions are:

- `_Bool` maps to `STy.u8`, one byte with `int` promotion. Its C store
  normalization to 0/1 is not modelled, and no consumer may assume it. `_Bool`
  is admitted only alone: `_Bool` with another type specifier is refused at the
  first conflicting specifier, with `_Bool` itself as the fallback position.
  `TSpec_unsigned` is the conflict `_Bool unsigned x;` names.
- `CabsEmemberofptr` (`base->f`) lowers to the name-only `fieldLoad`; inference
  resolves the registry offset and the field type. `&p->f` in an admitted
  expression position lowers to `.addrOfField`, and a field store lowers to
  `.field base idName`. `CabsEmemberof` (`base.f`) stays refused with the
  stable detail `dot member access is outside the admitted source subset`
  (including a dot call destination such as `x.y = g()`); a standalone
  expression statement `&p->pw_name;` is refused as `CabsAddress` because an
  expression statement must be an assignment, call or inc/dec shape. Array-field
  decay and any field of a struct outside the registry (`TSpec_struct` for the
  tag reference) stay refused.
- A call whose callee is a `libSig` name is a library call: the statement is
  `externCall`, with the destination variable name supplied by the adapter and
  the destination type by the source typing. Any other identifier keeps the
  program call (`call`). A string-literal argument of any call (program,
  library, extern-registry, call destination, hoisted condition call or direct
  return call) is lowered to a fresh local byte array plus `&arr[0]`; source
  typing admits it only when the parameter is an assignable pointer/varargs
  position and refuses an integer parameter as `typeError` (`inferProgram`) at
  the caller's definition. A string literal in any other position stays
  `CabsEstring`. A call that is the whole condition of an `if` and returns a
  scalar is hoisted to a fresh local; a call in any other expression position
  (an operand of `&&` or `||`, a `?:` arm, a loop condition, a call argument
  other than the direct return form) stays `CabsEcall`.
- A direct `return f(args);` to a defined function, a `libSig` call or a
  registered extern call is lowered to existing `UStmt` forms: a fresh
  `@ret:<callee>:<line>:<col>` temporary with `.declUninit`, the
  `.call`/`.externCall` storing into it and `.ret` for a non-void result, or
  call + `.ret none` for a void result, with argument hoists wrapped in
  `.block`. An undefined or prototype-only program callee, a non-identifier
  callee, a nested non-direct call and non-empty call attributes stay
  `CabsEcall`/`Attrs` refusals.
- A comma-separated `for` update whose operands are post-increments lowers to a
  sequence of post-increment statements (`CabsEcomma`); a non-post-increment
  operand, and every other update form, stays the `CabsSfor` refusal. A
  `for`-initializer assignment admits value-position post-increment in its
  right-hand side or lvalue index/base (hoisted into the initializer before the
  loop condition), while a post-increment in a loop condition is refused
  `CabsEpostincr` with the loop-condition detail.
- A `void` function body whose right spine does not already end in `.ret none`
  is normalized to `.ret none` (empty/`.skip`) or `.seq body (.ret none)`;
  explicit `return;` bodies and non-void bodies are unchanged. In C source,
  append `return;` or accept the adapter's implicit `.ret none`. The execution
  relation still faults `fellOffEnd` at a body boundary without such a return.

Synthesized locals carry the callee (or `str`) and a source position with a
leading `@`, a character no translated C identifier can contain: a hoisted
condition call's temp carries the call expression's line and column (the
call's `(`), a string argument's temp carries the literal's, a return-call
temp is `@ret:<callee>:<line>:<col>`, and a value-position post-increment temp
is `@post:<line>:<col>`.

## The layout registry

`structInfo` carries two entries for this slice, both at the LP64 data model:

| tag | size | align | accessed fields |
| --- | --- | --- | --- |
| `struct passwd` | 48 | 8 | `pw_name` at 0 (`.ptr .u8`), `pw_uid` at 16 (`.u32`) |
| `struct map_range` | 24 | 8 | `upper` at 0 (`.u64`), `lower` at 8 (`.u64`), `count` at 16 (`.u64`) |

`struct map_range` is the pinned declaration `lib/idmapping.h:14-18`. `struct
passwd` is the host C library's record (`/usr/include/pwd.h`), whose accessed
projection is the name and the uid; the offsets are that record's LP64 layout.
`layoutOK` checks both entries.

## The library signatures

`libSig` names the two consumed functions:

| name | parameter kinds | result |
| --- | --- | --- |
| `have_sub_uids` | `objPtr`, `size`, `size` | `.u8` |
| `seprintf` | `objPtr`, `objPtr`, `objPtr`, `varargs` | `.ptr .u8` |

`varargs` is the trailing `LibParam.varargs` position: any number of further
arguments, each typed at its own type and subject to no declared-parameter
conversion. `size` accepts any integral type. The two entries are the interface
the extern contracts bind to; this page admits the syntax and the typing only.
Until those contracts land, an executed `externCall` of either name faults
`undefinedValue`.

## Refusal twins

`tests/newuidmap/grammar/refusal/manifest.tsv` carries one row per refused
form, with the exact kind, construct and position, and a twin that parses,
translates, passes `checkProgram` and defines its named function. The 13 rows
are:

| row | kind | construct | refused form |
| --- | --- | --- | --- |
| `bool-mixed` | `unsupportedConstruct` | `TSpec_unsigned` | `_Bool unsigned x;` |
| `dotted-field` | `unsupportedConstruct` | `CabsEmemberof` | `p.x` |
| `unknown-field` | `typeError` | `inferProgram` | `p->nonesuch` |
| `unregistered-struct` | `unsupportedConstruct` | `TSpec_struct` | `struct nosuch *p;` |
| `field-address` | `unsupportedConstruct` | `CabsAddress` | `&p->x` |
| `string-position` | `unsupportedConstruct` | `CabsEstring` | `"a";` |
| `call-in-land` | `unsupportedConstruct` | `CabsEcall` | a call operand of `&&` |
| `call-in-cond` | `unsupportedConstruct` | `CabsEcall` | a call in a `?:` arm |
| `call-in-loop` | `unsupportedConstruct` | `CabsEcall` | a call as a loop condition |
| `call-in-arg` | `unsupportedConstruct` | `CabsEcall` | a call as another call's argument |
| `lib-arg-type` | `typeError` | `inferProgram` | a library argument not assignable to its kind |
| `lib-arg-count` | `typeError` | `inferProgram` | a library argument count disagreement |
| `for-update-comma-nonincr` | `unsupportedConstruct` | `CabsSfor` | a non-post-increment comma operand |

The twin pool is `twin/index.c.i`, `twin/decl.c.i`, `twin/call.c.i`,
`twin/loop.c.i` and `twin/assign.c.i`; a row's twin is checked in the same
`PASS` line as its refusal, so a refusal that fires for the wrong reason cannot
pass beside a twin that does not translate.

## Boundary

The parse path itself is not part of this admission: `get_map_ranges` and
`a2i`, and the `calloc_T`/`xmalloc_T` macro expansions (statement expressions,
`_Generic`, `typeof`, the elvis operator,
`__builtin_types_compatible_p`), stay outside. Struct definitions, dotted
member access, array-field decay, `offsetof` on the new tags, and a `_Bool`
lvalue store are outside too; the subset-wide structural exclusions keep the
stable named diagnostics and mechanical normalization rules recorded in
[`c-frontend.md`](c-frontend.md) §5.4 (named/anonymous struct definitions as
`TSpec_struct`, `_Atomic` as parser `Q_Atomic`/`TSpec_Atomic`, pointer depth
two as `PDecl` `pointer depth two or more`, dot member access as
`CabsEmemberof`). Plain `char` and `signed char` are refused as `TSpec_char`,
which is why the format unit spells its two byte pointers `unsigned char *`.
The two extern functions are admitted as signatures; their transitions belong
to the extern contracts, not here.

## Checks

```sh
bash tests/newuidmap/grammar/check.sh            # 20 rows over the four groups
bash tests/newuidmap/grammar/check.sh --admit    # the four program/type rows
bash tests/newuidmap/grammar/check.sh --refusals # the 13 manifest rows and twins
bash tests/newuidmap/grammar/check.sh --exec     # varargs evaluation
bash tests/newuidmap/grammar/check.sh --docs     # this page's two token rows
bash tests/newuidmap/grammar/check.sh --axioms   # the typing theorems' axioms
```
