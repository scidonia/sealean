### F8 — string arguments to program calls

A string literal in call-argument position is lowered for program calls as
well as library calls: the translation hoists the literal into a local byte
array holding its characters and a terminating NUL and passes the address of
its first element. A string literal outside call-argument position stays
refused, and a string argument to a callee whose parameter cannot accept the
address pointer stays a source-typing refusal.

**Actor.** A developer running the scenario harness from the repository root.

**External boundary.** The process boundary of `bash
tests/frontend/subset/check.sh`. The observable is the script's exit status
(0 every row passed, 1 row failure, 2 usage or setup error), its `PASS <row>`
and `FAIL <row>: <detail>` lines, and the final `N passed, M failed` line.
The script builds `Sealean.C.Frontend.Parser`,
`Sealean.C.Frontend.Translate` and `Sealean.C.Source.Program` through `lake`
and runs `lake env lean --run tests/frontend/subset/SubsetStringArgRun.lean`;
the driver reads checked-in `.c.i` fixture bytes and calls only the public
`Parser.parseUnit`, `Translate.translateUnit` and `Source.checkProgram`.

**Inputs.**

| path | role |
| --- | --- |
| `tests/frontend/subset/check.sh` | the harness: builds the three modules and runs the driver |
| `tests/frontend/subset/SubsetStringArgRun.lean` | the driver and its four rows |
| `tests/frontend/subset/string-arg.c.i` | the admitted fixture: `# 1 "subset/string-arg.c"`, `void log_msg(unsigned char *msg) { }`, `void notify(void) { log_msg("hi"); }` |
| `tests/frontend/subset/string-arg-unsound.c.i` | the unsound-parameter fixture: `# 1 "subset/string-arg-unsound.c"`, `void takes(unsigned long n) { }`, `void notify(void) { takes("hi"); }` |
| `tests/frontend/subset/string-arg-undefined.c.i` | the undefined-callee fixture: `# 1 "subset/string-arg-undefined.c"`, `void notify(void) { missing("hi"); }` |
| `tests/frontend/refusal/string-literal.c.i` | the preservation control: `# 1 "refusal/string-literal.c"`, `void f(void) { "a"; }` |
| `Sealean/C/Frontend/Translate.lean` | the subject under test |
| `Sealean/C/Frontend/Parser.lean` | read-only input; fixes the parsed Cabs forms and their positions |

**Observable outcome.** The command exits 0, stdout carries `PASS
subset-string-arg`, `PASS subset-string-arg-unsound`, `PASS
subset-string-arg-undefined` and `PASS string-literal-nonarg`, and the total
line is `4 passed, 0 failed`. The driver's assertions are:

1. **`subset-string-arg`** — `parseUnit "subset/string-arg.c"` returns `ok tu`;
   `translateUnit tu` returns `ok p`; `checkProgram p` is true; and `p` equals
   the expected program with two functions in order:
   - `log_msg : void → [(msg, .ptr .u8)]` with body `.ret none`;
   - `notify : void → []` with body `.seq (.block (.seq (.declArray
     "@str:2:29" .u8 3 (some [.num 104 .int, .num 105 .int, .num 0 .int]))
     (.call "log_msg" [.addrOfIndex (.var "@str:2:29" (.array .u8 3)) (.num 0
     .int) (.ptr .u8)] none))) (.ret none)`.

   A `void` body whose right spine is not already `.ret none` is normalized by
   the adapter: an empty/`.skip` body is emitted as `.ret none`, and a
   non-empty body as `.seq body (.ret none)`. Thus `log_msg`'s empty body is
   `.ret none` and `notify`'s `.block` body is wrapped in `.seq ... (.ret
   none)`.

   The declared parameter `msg` is the pointer that receives the call
   argument; the hoisted byte array holds the bytes of `"hi"` followed by the
   NUL terminator; and the call is the program call `.call`, not `.externCall`,
   because `log_msg` is defined by the unit and is not a library function. The
   `@str:2:29` name follows the string-argument naming rule
   `@str:<line>:<col>` at the literal's position.
2. **`subset-string-arg-unsound`** — `parseUnit "subset/string-arg-unsound.c"`
   returns `ok tu`; `translateUnit tu` returns an error whose kind is
   `.typeError`, construct is `inferProgram`, file is
   `subset/string-arg-unsound.c`, line is 2, column is 1 (the `notify`
   definition), and detail is non-empty. The callee's parameter is
   `unsigned long`, so the hoisted pointer argument is not assignable and
   source typing refuses it at the caller's definition.
3. **`subset-string-arg-undefined`** — `parseUnit
   "subset/string-arg-undefined.c"` returns `ok tu`; `translateUnit tu` returns
   an error whose kind is `.typeError`, construct is `inferProgram`, file is
   `subset/string-arg-undefined.c`, line is 1, column is 1 (the `notify`
   definition), and detail is non-empty. A string argument never admits a
   callee outside the library signatures, the extern registry and the unit's
   function definitions.
4. **`string-literal-nonarg`** — `parseUnit "refusal/string-literal.c"` returns
   `ok tu`; `translateUnit tu` returns an error whose kind is
   `.unsupportedConstruct`, construct is `CabsEstring`, file is
   `refusal/string-literal.c`, line is 1, column is 16 (the string expression
   statement), and detail is non-empty. A string literal outside call-argument
   position stays refused.

A failed row prints `FAIL <row>: <detail>` and the harness exits 1; a returned
program where a refusal is expected prints `snippet translated instead of
refusing`; a kind, construct or position difference prints both sides as
`<kind> <construct> at <file>:<line>:<col>`, prefixed by `kind:`, `construct:`
or `position:`; an empty detail prints `refusal detail is empty`; a failed
checker prints `checkProgram is false`; a mismatched program prints the
translated program; an unreadable fixture or build failure exits 2.

**Expected failure before the change.** At revision
`1911cded8f08aab0905d32b3422741bd67854bee` program-call string arguments are
refused by translation as `unsupportedConstruct CabsEstring` at the literal's
position. The rows then fail their own assertions: `subset-string-arg` prints
`FAIL subset-string-arg: translate unsupportedConstruct construct=CabsEstring
at subset/string-arg.c:2:29 <detail>`; the two negative rows observe
`unsupportedConstruct CabsEstring` at the string position rather than
`typeError inferProgram` at the caller's definition; and `string-literal-nonarg`
passes. The total is `1 passed, 3 failed` with exit status 1.

**Focused command** (from the repository root):

```sh
bash tests/frontend/subset/check.sh
```

It needs Lean and the built library only; no gcc, runtime, oracle, network or
model is involved.

**Mock shape.** None. The inputs are checked-in `.c.i` fixture bytes and the
built library; the only boundaries are `check.sh` invoking `lake` and the
driver reading the fixtures. There is no clock, network, model, service or
mutable global to fake.

**Preservation controls.** Non-argument string literals remain refused as
`unsupportedConstruct CabsEstring` at `refusal/string-literal.c:1:16`, pinned
by row `string-literal-nonarg`, the existing
`tests/frontend/refusal/manifest.tsv` `string-literal` row and its
`tests/frontend/refusal/string-literal.c.i` fixture, and the
`tests/newuidmap/grammar/refusal/string-position.c.i` row and manifest. Library
and extern-registry string argument lowering is unchanged: the grammar admit
row for `write_mapping` keeps the `@str:6:30` declaration and the `seprintf`
`.externCall`. Existing translation behavior outside the void fall-off
normalization for units without program-call string arguments is unchanged,
including the frontend harness rows `--admit`, `--unit`, `--refusals`,
`--controls`, `--docs` and `--directives`: no new Cabs, expression or statement
constructor, no change to the hoisted string declaration's shape, and no
change to refusal kind, construct or position conventions.

**Scope of this section.** It binds the string-argument scenario harness, its
four rows and the fixtures they read. This file is documentation and gates
nothing: `check.sh` never reads it.
