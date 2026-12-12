# newuidmap differential harness

This page records `tools/newuidmap_differential.sh`, the local check that
compares the pinned shadow-utils conversion and formatting code with
independently written fixture rows, and the end-to-end group that compares the
bytes the pinned C slice hands to `write_full` with the bytes the Lean model's
`requestBytes` produces. It states the scope, the command line, the row
grammar, the fixture schema and corpus, the observation protocol, the three
expected-side mutation controls, the adapter build, the end-to-end corpus and
trace, the trace and C drivers, the three subject-side mutation controls, the
limits of each claim and the commands that reproduce a run.

The harness is an ordinary unprivileged shell script with two compiled C
observation drivers, `tests/newuidmap/differential/adapter.c` for the
conversion and formatting rows and `tests/newuidmap/differential/e2e.c` for
the end-to-end rows. It does not fetch a tree or use the network, needs no
privilege, never writes to procfs, does not build Lean and does not start a nix
shell. It compiles against a shadow-utils source tree supplied by the caller;
`--e2e-fixtures` alone reads only tracked files. No shadow-utils tree,
tarball or generated header is committed: the manifest in
`c/newuidmap/pins.tsv` is the recorded identity of the source, and
`tools/newuidmap_source_pin.sh` verifies a supplied tree against it. The model
side of the end-to-end comparison is the tracked trace; the shell harness never
builds or runs Lean, and section 13 documents the separate trace route.

## 1. Scope

Sections 1–10 cover two observable sides of the `newuidmap` mapping step:

- conversion of three argv tokens (`upper`, `lower`, `count`) through the
  pinned `a2i` helpers, including which field is rejected first;
- formatting of already-converted triples through the pinned `seprintf`
  writer, including the exact bytes and the buffer extent.

The tracked corpus fixes the expected observations. The adapter and an optional
reference executable produce observed rows, and the harness compares the two
without needing privilege or a mapping write. This is a check of the source
tree supplied at run time, not a proof of C or Lean correctness; section 9
states the limits.

Section 11 adds a third comparison at the parser and formatter boundary: the
bytes the compiled C slice hands to `write_full` against the bytes the model's
`requestBytes` produces for the same case. Sections 11–16 state its corpus,
trace, drivers, controls, provenance limits and reproduction commands.

## 2. First run

Section 10 creates the pinned tree and names it `$SHADOW_SRC`. From the
repository root, four single-mode runs are:

```sh
bash tools/newuidmap_differential.sh --fixtures
bash tools/newuidmap_differential.sh --source "$SHADOW_SRC" --rows
bash tools/newuidmap_differential.sh --source "$SHADOW_SRC" --controls
bash tools/newuidmap_differential.sh --docs
```

Each prints one row per checked unit and one summary line. The first validates
the tracked corpus, the second and third exercise the supplied tree, and the
fourth checks that this page still records the harness's commands, fixture
files and control case ids. The two end-to-end modes have their own commands,
listed in section 16.

## 3. Fixture files

All four files are UTF-8, tab-separated and unquoted. Fields are taken
verbatim: nothing is trimmed, an empty field is the empty token, and a quoted
field is not unquoted. The two cases files reject a field carrying a quote
character, and the byte check rejects a field that begins or ends with a
space. Every file is LF-only, ends with exactly one newline, and contains no
blank line.

`conversion.cases.tsv` has four fields and the header

```text
case	upper	lower	count
```

`case` matches `^conv-[a-z0-9-]+$`. The other three fields are the argv tokens
the conversion path receives.

`conversion.expected.tsv` has six fields and the header

```text
case	status	upper	lower	count	field
```

`status` is `ok` or `err`. An `ok` row carries three decimal values, with no
sign and no leading zero except the single digit `0`, and `field` is `-`. An
`err` row carries three `-` and `field` is one of `upper`, `lower` or `count`,
naming the first call the pinned order rejects: upper, then lower, then count.
`errno` is deliberately not a compared column: the pinned helper distinguishes
overflow from a syntax failure, but this comparison names acceptance, the first
rejecting field and the accepted values, not the error code. The case ids of
this file and of `conversion.cases.tsv` are equal and unique, and both files
are in strict ascending case-id order.

`formatting.cases.tsv` has four fields and the header

```text
case	upper	lower	count
```

Consecutive rows that share a `case` are one map list, in file order. Each case
appears exactly once, its rows are contiguous, and the groups appear in
ascending case-id order.

`formatting.expected.tsv` has three fields and the header

```text
case	bytes	bufsize
```

`bytes` is the lowercase hexadecimal of the exact bytes handed to the writer,
`pos - buf`, including the final newline, and has even length. `bufsize` is the
decimal extent derived in section 5. Its case ids are unique and in strict
ascending order, and their groups follow the ascending order of the cases file.

The corpus check re-serialises each parsed file and requires the resulting
bytes to equal the tracked file, so a splitter that drops, reorders or rewrites
a field is caught.

The fixtures group validates all four tracked files before it prints its first
row: a tracked file that is missing or unreadable there is a setup error, not a
failed row, and the harness prints its diagnostic on stderr and exits 2 with no
row and no summary.

## 4. Mutation controls

A control mutates only the expected side in a temporary copy. The C side and
the tracked fixtures are never modified. The three controls are:

| Control | File | Case | Mutation | Required failure set |
| --- | --- | --- | --- | --- |
| `control/swap-columns` | `formatting.expected.tsv` | `fmt-distinct` | replace the bytes with those of `678 12345 9` and a newline | exactly `fmt/fmt-distinct` |
| `control/weakened-count` | `conversion.expected.tsv` | `conv-count-zero` | rewrite the row as `ok 1000 0 0 -` | exactly `conv/conv-count-zero` |
| `control/altered-bound` | `conversion.expected.tsv` | `conv-upper-max` | rewrite the row as `ok 4294967295 0 1 -` | exactly `conv/conv-upper-max` |

### control/swap-columns

The tracked row in `formatting.expected.tsv` is

```text
fmt-distinct	31323334352036373820390a	67
```

and the mutation writes the bytes of `678 12345 9` followed by a newline:

```text
fmt-distinct	36373820313233343520390a	67
```

The comparator must reject exactly `fmt/fmt-distinct`.

### control/weakened-count

The tracked row in `conversion.expected.tsv` is

```text
conv-count-zero	err	-	-	-	count
```

and the mutation weakens the count minimum to zero:

```text
conv-count-zero	ok	1000	0	0	-
```

The comparator must reject exactly `conv/conv-count-zero`.

### control/altered-bound

The tracked row in `conversion.expected.tsv` is

```text
conv-upper-max	err	-	-	-	upper
```

and the mutation widens the upper bound to `UINT_MAX`:

```text
conv-upper-max	ok	4294967295	0	1	-
```

The comparator must reject exactly `conv/conv-upper-max`.

Every control first copies both expected files into a temporary directory and
requires the unmutated copy to compare green across every row. The mutation
must rewrite exactly one line, leave the line count unchanged, remove the
original literal and introduce the mutated literal exactly once. The
comparison over the mutated copy must exit 1 and report exactly the required
failure set, with no other row failing. A control passes only when all of those
conditions hold. The two tracked expected files are hashed before and after a
control run; a change is a setup error with exit 2, and no run modifies a
tracked file.

## 5. Corpus and boundaries

The conversion corpus has these 17 cases, shown as `upper lower count`:

- `conv-zero-triple` (`0 0 1`), `conv-upper-just-under` (`4294967294 0 1`),
  `conv-upper-max` (`4294967295 0 1`), `conv-lower-max` (`0 4294967295 1`),
  `conv-lower-just-under` (`0 4294967294 1`), `conv-count-one` (`1000 0 1`),
  `conv-count-zero` (`1000 0 0`), `conv-count-max` (`0 0 4294967295`),
  `conv-count-overflow` (`0 0 4294967296`), `conv-count-bound-lower`
  (`0 4294967294 4294967295`), `conv-count-bound-lower-one` (`0 4294967294 1`),
  `conv-syntax-plus` (`+7 0 1`), `conv-syntax-octal` (`010 0 1`),
  `conv-syntax-hex` (`0x10 0 1`), `conv-syntax-trailing` (`12x 0 1`),
  `conv-syntax-empty` (empty token, `0`, `1`), `conv-syntax-negative`
  (`-1 0 1`).

The formatting corpus has these six cases:

- `fmt-single-zero` (`0 0 1`), `fmt-single-one` (`1000 0 1`), `fmt-distinct`
  (`12345 678 9`), `fmt-count-max` (`0 0 4294967295`), `fmt-single-max`
  (`4294967294 4294967293 1`), and `fmt-two-rows` (`1 2 3` then
  `4000 5 6`).

The required conversion boundary ids are `conv-zero-triple`,
`conv-upper-just-under`, `conv-upper-max`, `conv-lower-max`, `conv-count-zero`,
`conv-count-max`, `conv-count-overflow` and `conv-count-bound-lower`. The
required formatting boundary ids are `fmt-single-zero`, `fmt-single-one`,
`fmt-single-max`, `fmt-count-max`, `fmt-distinct` and `fmt-two-rows`.

### bufsize

`bufsize` is `(ULONG_DIGITS + 1) * 3 * ranges + 1`, where

```text
ULONG_DIGITS = ((WIDTHOF(unsigned long) + 9) / 10) * 3
```

At the declared 64-bit profile `ULONG_DIGITS` is 21, so the extent is
`(21 + 1) * 3 * ranges + 1 = 66 * ranges + 1`: 67 for one row and 133 for two.
The adapter derives it from `WIDTHOF`, so another profile changes the literal;
the profile gate refuses such a run instead of comparing it.

### Formatter domain

Every formatting case is inside the image of the conversion step:

```text
1 <= count <= UINT_MAX - MAX(upper, lower)
upper <= UINT_MAX - 1
lower <= UINT_MAX - 1
```

`fmt-single-max` therefore carries the widest endpoint literals with a count of
1, and `fmt-count-max` carries the count maximum with zero endpoints. The
formatter's overflow branch is unreachable for fixture values and is not
exercised.

## 6. Command line

```text
usage: newuidmap_differential.sh --help
       newuidmap_differential.sh [--source DIR] [--reference EXE] [--cc CMD] [--work DIR]
       newuidmap_differential.sh --fixtures [--work DIR]
       newuidmap_differential.sh --rows --source DIR [--reference EXE] [--cc CMD] [--work DIR]
       newuidmap_differential.sh --rows --reference EXE [--work DIR]
       newuidmap_differential.sh --controls --source DIR [--cc CMD] [--work DIR]
       newuidmap_differential.sh --docs [--work DIR]
       newuidmap_differential.sh --e2e-fixtures [--work DIR]
       newuidmap_differential.sh --e2e --source DIR [--trace EXE] [--cc CMD] [--work DIR]
```

| Mode | Inputs | What runs |
| --- | --- | --- |
| `--fixtures` | none | the corpus checks of section 3 |
| `--rows` | `--source` or `--reference` | the adapter build and/or the reference comparison |
| `--controls` | `--source` | the three mutation controls |
| `--docs` | none | the token check of this page |
| `--e2e-fixtures` | none | the end-to-end corpus and trace checks of section 12 |
| `--e2e` | `--source` | the end-to-end corpus and trace checks of section 12, the rows and failure rows of section 14, the controls of section 15, and the `--trace` comparison |
| no mode | none required | the fixtures, rows, controls and docs groups, never the end-to-end groups |

| Option | Meaning |
| --- | --- |
| `--source DIR` | supplied shadow-utils tree at the pinned commit; valid with `--rows`, `--controls`, `--e2e` and no mode, invalid with `--fixtures`, `--docs` and `--e2e-fixtures` |
| `--reference EXE` | executable that prints the observation protocol; valid with `--rows` and no mode, invalid with `--controls`, `--docs`, `--e2e` and `--e2e-fixtures` |
| `--cc CMD` | compiler command for the adapter and the end-to-end driver (default `cc`); requires `--source`, invalid with `--fixtures`, `--docs` and `--e2e-fixtures` |
| `--trace EXE` | executable that prints the live trace of section 13; valid only with `--e2e` |
| `--work DIR` | existing writable work directory; without it a fresh temporary directory is created and removed on exit |
| `--help` | print the usage block and exit 0 |

With no mode, the harness runs `--fixtures` always, `--rows` when `--source` or
`--reference` is given, `--controls` only when `--source` is given, and
`--docs` always, after the other groups. `--reference` alone therefore runs the
fixtures, rows and docs groups and leaves the controls to their own mode. The
two end-to-end groups run only in their own modes, so even `--source` in a
no-mode invocation prints no `e2e/` row. A no-mode invocation never fails
merely because an optional input is absent.

These are usage errors: an unknown option or argument, a duplicate mode,
`--rows` without `--source` or `--reference`, `--controls` without `--source`,
`--cc` without `--source`, `--e2e` without `--source`, `--fixtures` with
`--source`, `--reference` or `--cc`, `--docs` with `--source`, `--reference`
or `--cc`, `--e2e-fixtures` with `--source`, `--reference`, `--cc` or
`--trace`, `--e2e` with `--reference`, `--reference` with `--controls`,
`--trace` without `--e2e`, and `--work` naming a missing or unwritable
directory. A usage error exits 2 with no row and no summary.

Each checked unit prints one of:

```text
PASS <id>
FAIL <id>: <detail>
SKIP <id>: <detail>
```

and the run ends with one summary line:

```text
<passed> passed, <failed> failed, <skipped> skipped
```

Row ids are `fixtures/<check>`, `adapter/sites`, `profile/ulong-64`,
`conv/<case>`, `fmt/<case>`, `ref/conv/<case>`, `ref/fmt/<case>`,
`control/<name>`, `docs/tokens`, `e2e/cases-schema`, `e2e/cases-ids`,
`e2e/trace-schema`, `e2e/trace-coverage`, `e2e/trace-bytes`,
`e2e/trace-extent`, `e2e/trace-failures`, `e2e/profile`, `e2e/sites`,
`e2e/<case>`, `e2e/alloc`, `e2e/writeerr`, `e2e/control/<name>` and
`e2e/trace`. Rows are deterministic: fixtures by id and cases in file order.
The three summary numbers are the counts of the printed `PASS`, `FAIL` and
`SKIP` rows.

Exit 0 means every selected row passed; skipped rows are allowed and counted.
Exit 1 means a row failed. Exit 2 means a usage error or a setup error: a
missing or unusable named input, a pin-check failure, a missing compiler, an
adapter or end-to-end driver compile failure, an unsupported `unsigned long`
width, malformed reference or end-to-end observation output, an end-to-end
case id the tracked trace does not carry, a `--trace` command that is not
executable, a tracked fixture file that cannot be read, or a tracked fixture
changed during the run. A setup error detected before its group prints
its first row prints the diagnostic on stderr and exits 2 with no row and no
summary; one detected after some rows have printed leaves those rows on stdout
and exits 2 without a summary. Where the expected files are read depends on
the invocation. With `--rows --source` the rows group prints `adapter/sites`
and `profile/ulong-64` before it reads them, so a missing or unreadable
expected file exits 2 after those two rows. With `--rows --reference` alone
the expected files are read before any row, so that failure exits 2 with no
row. In no mode the fixtures group validates all four tracked files, the two
expected files among them, before its first row, so a missing or unreadable
expected file exits 2 with no row. In every case the diagnostic is
`newuidmap_differential.sh: cannot read fixture file: <root-relative path>`. A
failure is never reported as a skip, and a skip is never counted as a pass.

The pinned-tree check is a precondition, not a row. With `--source` the harness
runs `bash tools/newuidmap_source_pin.sh --check --source DIR` before any
comparison, prints that check's output on stderr and exits 2 if it fails. A
successful check is visible as the absence of that exit and as the rows that
follow it.

## 7. Observation and reference protocol

The adapter is invoked as `adapter profile`, `adapter conv FILE` and
`adapter fmt FILE`. With `profile` it prints the width of `unsigned long`:

```text
profile	64
```

With `conv` it prints one line per case:

```text
conv	<case>	<status>	<upper>	<lower>	<count>	<field>
```

With `fmt` it prints one line per case:

```text
fmt	<case>	<hex>	<bufsize>
```

A reference executable is invoked as `EXE conv FILE` and `EXE fmt FILE`. It
must print exactly those lines for the cases in the file and exit 0. Case order
in the output is irrelevant, and stderr is ignored. A consumer skips a first
line whose first field is `case`, so a tracked cases file can be passed to the
reference verbatim.

The comparison classifies a disagreement as follows:

- a missing case id is a failed row,
  `FAIL ref/<class>/<case>: reference reported no row`;
- an extra id, a duplicate id, or a line that does not parse is a setup error:
  exit 2 with a diagnostic naming the defect, for example
  `unexpected conv case id in observation: conv-bogus` or
  `duplicate conv case id in observation: conv-zero-triple`;
- a differing field is a failed row naming the first differing field, for
  example `expected status err, observed ok`.

When `--reference` is absent, the rows group prints exactly two skip rows:

```text
SKIP ref/conv: no --reference supplied
SKIP ref/fmt: no --reference supplied
```

They are counted as skipped, never as passed.

The tracked `tests/newuidmap/differential/reference_wrong.sh` is a protocol
double. It replays the tracked expected rows with `conv-count-zero` reported as
`ok`, so the comparison fails exactly at `ref/conv/conv-count-zero`. It is a
fixture for the reference route only and is never evidence about the conversion
or formatting code.

## 8. Adapter build

`tests/newuidmap/differential/adapter.c` is the only tracked C file. With
`--source DIR` the harness compiles it with five supplied-tree units and no
others:

- `lib/atoi/strtoi/strtoi.c`
- `lib/atoi/strtoi/strtou.c`
- `lib/atoi/strtoi/strtou_noneg.c`
- `lib/string/sprintf/seprintf.c`
- `lib/string/sprintf/stprintf.c`

The compile flags are `-std=gnu2x -O2 -Wall -Wextra`; `-Werror` is not used,
because the pinned `const char end[0]` parameter of `seprintf` produces
expected warnings. Include paths are the work directory, the supplied tree's
`lib` and the supplied tree root. The binary is written to the work directory
as `adapter`.

The work directory holds a generated `config.h` with exactly one comment line:

```c
/* generated for the differential adapter: no configuration macros */
```

No configuration macro is defined, and the generated header is not pinned.

The adapter reports its `unsigned long` width; the `profile/ulong-64` row
passes only for 64 bits. Any other width is a setup error with exit 2 and no
profile row.

The adapter reproduces the pinned conversion calls and formatter extent, and
the harness checks the transcription literals at run time against the supplied
`lib/idmapping.c`: each of the three `a2i` calls, the `"%lu %lu %lu\n"` format
and the `(ULONG_DIGITS + 1) * 3 * ranges + 1` extent must occur exactly once.
The recorded anchors are:

| Anchor | What it marks |
| --- | --- |
| `lib/idmapping.c:56-80` | the upper, lower and count `a2i` calls and their bounds |
| `lib/idmapping.c:85-93` | the `ULONG_DIGITS` derivation |
| `lib/idmapping.c:192-207` | the `bufsize` extent and the `seprintf` loop |
| `lib/idmapping.c:216-222` | the length handed to `write_full`, `pos - buf` |

Provenance limit: the two formatter implementation units,
`lib/string/sprintf/seprintf.c` and `stprintf.c`, are not rows in the pin
manifest; only their headers are. The pin check therefore verifies the
conversion units and the headers, while the `fmt/` rows describe the supplied
tree's `seprintf` behaviour rather than a digest-pinned implementation. A
different supplied tree at another commit can change those rows. Adding the
two `.c` files to the closure is a change to the pin authority, not to this
harness.

## 9. Limits

1. **The two formatter implementation units rest on the supplied tree.** The
   pin manifest carries their headers, not their `.c` files. The pinned commit
   is assumed for those two units, and the pin check cannot detect a change to
   them.
2. **The generated `config.h` is not pinned.** It is written at run time with
   one comment line and no macro. The profile it selects is the declared
   comment-only configuration, not a generated configure result.
3. **The formatter overflow branch is unreachable for fixture values.** Every
   case satisfies the domain of section 5, so the adapter never feeds the
   formatter a triple the conversion step would reject. That branch is not
   exercised.
4. **`errno` is not compared.** Two rejections of the same field are the same
   observation even when the pinned helper would report different error codes.
5. **The widths are observed, not proved.** The 64-bit `unsigned long` profile
   is read from the compiled adapter and gated; a different target is refused
   by the profile gate with exit 2 before any comparison.
6. **The anchors are documentation.** An upstream edit shifts lines, and a
   digest catches file drift; the `adapter/sites` check counts the five
   literals in `lib/idmapping.c` and does not verify the recorded line spans
   (the pin check separately verifies the source map's own anchors).
7. **No claim about Lean or C correctness.** There is no theorem, no
   refinement statement and no correspondence to compiler output or machine
   code. There is no claim about `newuidmap` runtime behaviour, capability
   handling, mapping correctness or privilege.
8. **The check is local.** It does not fetch, does not use the network, needs
   no privilege, never writes to procfs, does not build Lean and does not start
   a nix shell.

## 10. Reproducing a run

The block below creates the pinned tree with `mktemp -d`, clones the upstream
repository and checks out the pinned commit. The clone is the only step that
needs the network; every harness run is local.

```sh
SHADOW_SRC=$(mktemp -d)/shadow
git clone --quiet https://github.com/shadow-maint/shadow "$SHADOW_SRC"
git -C "$SHADOW_SRC" checkout --quiet --detach 038dee1daf6f100f1c5f290d70c0f2aff79c6b37

bash tools/newuidmap_source_pin.sh --check --source "$SHADOW_SRC"
bash tools/newuidmap_differential.sh --help
bash tools/newuidmap_differential.sh --fixtures
bash tools/newuidmap_differential.sh --source "$SHADOW_SRC" --rows
bash tools/newuidmap_differential.sh --source "$SHADOW_SRC" --controls
bash tools/newuidmap_differential.sh --docs
bash tools/newuidmap_differential.sh
bash tools/newuidmap_differential.sh --source "$SHADOW_SRC"
```

To drive the adapter as a reference, use one work directory for the build and
the second run:

```sh
WORK=$(mktemp -d)
bash tools/newuidmap_differential.sh --source "$SHADOW_SRC" --rows --work "$WORK"
bash tools/newuidmap_differential.sh --source "$SHADOW_SRC" --rows \
  --work "$WORK" --reference "$WORK/adapter"
```

To see the reference route reject a disagreement, point it at the tracked
protocol double:

```sh
bash tools/newuidmap_differential.sh --source "$SHADOW_SRC" \
  --reference tests/newuidmap/differential/reference_wrong.sh
```

Expected results: `--fixtures` ends `12 passed, 0 failed, 0 skipped`;
`--rows` with `--source` ends `25 passed, 0 failed, 2 skipped`; `--controls`
ends `3 passed, 0 failed, 0 skipped`; `--docs` prints `PASS docs/tokens` and
ends `1 passed, 0 failed, 0 skipped`; the composite with `--source` ends
`41 passed, 0 failed, 2 skipped`; the bare composite ends
`13 passed, 0 failed, 0 skipped`; and the run naming `reference_wrong.sh` exits
1 with its single failure at `ref/conv/conv-count-zero`.

## 11. End-to-end scope

The end-to-end group compares two byte lists at one boundary: the bytes the C
driver hands to `write_full`, and the bytes the Lean model's `requestBytes`
produces for the same case. It is a comparison of the parser and formatter
boundary, not of authorization, capability handling, procfs, the kernel or
compiler output.

For each accepted case the compiled driver calls the supplied tree's pinned
`get_map_ranges` with the case's argv triples, computes the pinned extent
`(ULONG_DIGITS + 1) * 3 * ranges + 1`, allocates it with `xmalloc_T`, formats
each row with the pinned `"%lu %lu %lu\n"` literal through `seprintf`, and
passes the result to the pinned `write_full`. The request action delivers those
bytes through a pipe and reads the recipient to EOF, so the hex the harness
compares is the bytes that crossed `write_full`, not a copy of the formatting
buffer. A rejected case is reported as `rejected` and carries no bytes and no
extent.

The model side decides acceptance with `parseRows`. For an accepted case,
`requestBytes rows` is `encode (RowsToC rows)`, the expected byte list, and
`bufSize (RowsToC rows).length` is the expected extent. `write_mapping` itself
is never called: it needs privilege and procfs, and the comparison deliberately
stops before them.

## 12. End-to-end corpus and trace

### Cases

`tests/newuidmap/differential/e2e.cases.tsv` has four tab-separated fields and
the header

```text
case	upper	lower	count
```

The file has eight cases, one line per row. Consecutive rows with the same
`case` are one map list, in file order. Case ids match `^e2e-[a-z0-9-]+$`, each
case's rows are contiguous, and the groups appear in strict ascending case-id
order. The file is LF-only, ends with exactly one newline, has no blank line, no
quote character and no leading or trailing space in a field.

| Case | Rows (`upper lower count`) | Model | Bytes crossing `write_full` | Extent |
| --- | --- | --- | --- | --- |
| `e2e-count-zero` | `1000 0 0` | rejected | — | — |
| `e2e-distinct` | `12345 678 9` | accepted | `12345 678 9\n` (12 bytes) | 67 |
| `e2e-hex` | `0x10 0 1` | accepted (`16 0 1`) | `16 0 1\n` (7 bytes) | 67 |
| `e2e-max` | `4294967293 4294967294 1` | accepted | 24 bytes | 67 |
| `e2e-single` | `1000 1000 1` | accepted | `1000 1000 1\n` (12 bytes) | 67 |
| `e2e-syntax` | `12x 0 1` | rejected | — | — |
| `e2e-two-rows` | `1 2 3`; `4000 5 6` | accepted | 15 bytes | 133 |
| `e2e-upper-edge` | `4294967294 0 1` | accepted | 15 bytes | 67 |

The extent literals are `66 * ranges + 1` at the 64-bit profile. The corpus
covers one swap-invariant accepted case (`e2e-single`), five distinct-column
accepted cases, one base-0 numeral, one multi-row case, one accepted case at
the altered-bound boundary (`e2e-max`, `UINT_MAX - 2`), one count-minimum
rejection and one syntax rejection.

### Trace

`tests/newuidmap/differential/e2e.trace.tsv` has seven tab-separated fields and
the header

```text
record	case	outcome	bytes	length	bufsize	fd
```

`record` is `request`, `alloc` or `write`, and `outcome` is `ok`, `rejected`,
`allocFailure`, `writeError` or `boundary-mismatch`. The same byte and line
rules as the cases file apply.

The trace has exactly one `request` record per case id, in the cases file's
ascending order, then exactly one `alloc` record and one `write` record, each
naming an accepted case. `fd` is `-` except on the write record, where it is the
non-negative descriptor at which the model's precondition and postcondition
were evaluated. An `ok` request record carries lowercase even-length hex and a
decimal length equal to half the hex length; a rejected request record carries
`-` in bytes, length, extent and descriptor. The alloc record names the
allocation-failure outcome and carries only an extent. The write record carries
the bytes of its case's request record, a length, an extent and a descriptor.

```text
request	e2e-count-zero	rejected	-	-	-	-
request	e2e-distinct	ok	31323334352036373820390a	12	67	-
request	e2e-hex	ok	3136203020310a	7	67	-
request	e2e-max	ok	34323934393637323933203432393439363732393420310a	24	67	-
request	e2e-single	ok	31303030203130303020310a	12	67	-
request	e2e-syntax	rejected	-	-	-	-
request	e2e-two-rows	ok	31203220330a34303030203520360a	15	133	-
request	e2e-upper-edge	ok	34323934393637323934203020310a	15	67	-
alloc	e2e-single	allocFailure	-	-	67	-
write	e2e-distinct	writeError	31323334352036373820390a	12	67	3
```

The hex values are the model's `requestBytes`, not retyped from the C side.
`boundary-mismatch` is the driver's distinct report that the model boundary
check failed; it is never agreement, and it fails both the trace row and the
write-error row.

The fixtures group prints seven rows: `e2e/cases-schema`, `e2e/cases-ids`,
`e2e/trace-schema`, `e2e/trace-coverage`, `e2e/trace-bytes`,
`e2e/trace-extent` and `e2e/trace-failures`. Schema and id defects, missing or
duplicate records, byte and length disagreements, extent disagreements, and
outcome-pairing defects are separate rows. A tracked file that is missing or
unreadable is a setup error with no row.

## 13. Model trace driver

`tests/newuidmap/differential/trace/Trace.lean` produces the tracked trace by
executing the model's definitions. It reads the cases file, builds one
`RowInputs` per row and, in file order, prints each case's `request` record from
`parseRows`, `requestBytes` and `bufSize (RowsToC rows).length`. For the alloc
case it also reduces `Mem.nextFresh occupiedHeap`, `writeMapping occupiedHeap
rows = none`, `verifyInputs emptyVerifier inputs = some rows` and
`newuidmapWrite emptyVerifier inputs occupiedHeap = .allocFailure`; a reduction
that contradicts the required record exits 2 instead of printing it.

For the write case it obtains the buffer and heap from `writeMapping
Mem.empty rows`, sets the length to `(requestBytes rows).length`, chooses the
descriptor `3`, and reduces `writeFullKernel buf 0 len (-1)`'s `pre`, `exec`
and `post` at that heap. The post is a `Prop` whose heap equality has no
`DecidableEq Mem` instance, so the driver proves a local lemma that the post at
the same heap is `v = .int res ∧ (res = 0 ∨ res = -1)` by unfolding the kernel
definition, and evaluates its decidable right-hand side. It prints `writeError`
only when the precondition holds, the transition returns `-1`, and the post
holds; otherwise it prints `boundary-mismatch`.

`tests/newuidmap/differential/trace/run.sh` locates the repository root from
its own path, builds `Sealean.Newuidmap.Write` with the pinned `lake`, and runs
the driver with `lake env lean --run`. It supports `--print`, `--check` and
`--write`: the first prints the driver's output, the second compares it with
the tracked trace and exits 1 on a difference, and the third replaces the
tracked trace. `LAKE` may name the executable. The shell harness never builds
or runs Lean; the tracked trace is its default model side.

`--print` can share stdout between the Lake build log and the driver, so
`tests/newuidmap/differential/trace/live.sh` runs it, filters stdout to the
header and the seven-field records, and passes `run.sh`'s exit status through.
The harness invokes a `--trace` executable as
`EXE CASES ALLOC-CASE WRITE-CASE`, passing the tracked cases path and the alloc
and write case ids the tracked trace names, and ignores its stderr. A value
that is not executable is a setup error with exit 2; a non-zero exit is a
failed `e2e/trace` row reading `trace executable exited non-zero`; otherwise
its stdout is compared byte for byte with the tracked trace, and a difference
fails the row reading
`trace output differs from tests/newuidmap/differential/e2e.trace.tsv`.

The tracked trace was produced and checked with Lean `4.35.0` (commit
`eb6cafb`), with the check command

```sh
bash tests/newuidmap/differential/trace/run.sh --check
```

which printed `trace/run.sh: matches
tests/newuidmap/differential/e2e.trace.tsv` and exited 0. The committed
`tests/newuidmap/differential/e2e.trace.tsv` has sha256
`5ec7018101cbde1fe47f80311f6f06ea367a0467c355abab7adc0597703efdab`.

## 14. C driver and build

`tests/newuidmap/differential/e2e.c` is the compiled observation driver. Its
actions are `profile`, `request FILE`, `alloc FILE CASE` and `write FILE CASE`.
`profile` prints the width of `unsigned long`. `request` prints one observation
per case:

```text
e2e	request	<case>	ok	<hex>	<length>	<extent>
e2e	request	<case>	rejected	-	-	-
```

The `alloc` and `write` actions print one line for the case they name:

```text
e2e	alloc	<case>	<extent>
e2e	alloc	<case>	rejected
e2e	write	<case>	<res>	<hex>	<length>	<extent>	<fd>
e2e	write	<case>	rejected	-	-	-	-
```

The accepted request bytes are read back from the pipe recipient after
`write_full` and hex-encoded, so the observation describes what crossed the
write boundary.
An observed case that the tracked trace does not carry is a setup error — after
the fixtures rows, `e2e/profile` and `e2e/sites` the run exits 2 with
`unexpected e2e case id in observation: <id>`, printing no per-case row and no
summary, because the trace defines the per-case expectation and an untraced case
has no failed row to produce, with the fixtures group's `e2e/trace-coverage`
FAIL as the diagnosis — while a trace record naming a case the driver does not
emit is a failed `e2e/<id>` row reading `driver reported no row`, with exit 1.
`alloc` prints the extent, flushes, raises its injection flag and calls
`xmalloc_T`; `write` prints the formatted buffer, the value `write_full`
returned and the descriptor it used.

The driver calls the supplied tree's `get_map_ranges`, `xmalloc_T`, `seprintf`
and `write_full`. It is compiled with the supplied `lib/idmapping.c`,
`lib/write_full.c`, `lib/io/fprintf.c`, the three `lib/atoi/strtoi/` units and
the two `lib/string/sprintf/` units. The flags are `-std=gnu2x -O2 -Wall
-Wextra` with `-Wl,--wrap=reallocarray`, `-D_PROTOTYPES_H`, a force-included
work-directory `proto.h`, and include paths for the work directory and the
supplied tree's `lib` and root. The generated `config.h` has one comment line
and no configuration macro; the generated `proto.h` defines `_(String)
(String)` and declares `write_full`. Neither generated header is pinned.

The allocation-failure observation links with `-Wl,--wrap=reallocarray`. The
wrapper returns `NULL` while the alloc action's flag is set, the pinned
`exit_if_null_` writes its line to stderr and exits 13, and the extent printed
and flushed before the call is the only stdout observation. Every other action
leaves the flag clear.

The write-error observation opens `/dev/null` with `O_RDONLY` and hands that
non-negative, never-writable descriptor to `write_full`, whose `write(2)` fails
and which returns `-1`; the descriptor is reported so the observation names the
call. The model constrains the descriptor only by `0 ≤ fd`, and the trace
evaluates its precondition and post at a non-negative descriptor with result
`-1`. A negative descriptor is not used, because it would falsify the
precondition and observe a different call. A failed open is a setup error with
exit 2.

Provenance limits:

- `lib/write_full.c` is not a row in the pin manifest. The `-1`/`0` behaviour
  the write observation relies on is the supplied tree's, at the pinned commit
  by assumption rather than by digest.
- `lib/io/fprintf.c` is not pinned. Its stderr text is outside the protocol and
  only exit 13 is observed.
- `seprintf.c` and `stprintf.c` are not pinned; only their headers are. The
  byte rows inherit this limit.
- The generated `config.h` and `proto.h` are written at run time and are not
  pinned.
- The driver's `log_get_progname`, `log_get_logfd` and `samedev_openat` are
  link stubs. The first returns `e2e` and the second returns stderr, because
  `get_map_ranges`' `ERANGE` diagnostic and `exit_if_null_`'s line before exit
  13 reach them; stderr is not compared. `samedev_openat` aborts and is never
  reached, because `write_mapping` is not called.
- The driver does not call `write_mapping`, and the model does not model
  `errno`: only the return value and the descriptor are observed.

## 15. Subject-side mutation controls

The three controls mutate the C side and require the unchanged tracked trace to
reject each mutant. Every control first requires the unmutated driver to
compare green, then builds the mutant, observes it, and requires the failure set
to be exactly the named set with no extra and no missing row. The tracked cases
and trace are byte-identical before and after, and the supplied tree's
`lib/idmapping.c` sha256 is checked unchanged.

### `e2e/control/swap-columns`

The driver's format switch `E2E_MUT_SWAP_COLUMNS` passes `lower, upper, count`
instead of `upper, lower, count`; the format literal and the extent expression
are untouched. The mutant fails exactly `e2e/e2e-distinct`, `e2e/e2e-hex`,
`e2e/e2e-two-rows`, `e2e/e2e-max`, `e2e/e2e-upper-edge` and `e2e/writeerr`, each
on bytes. `e2e-single` has equal columns, so swapping them is the identity; both
rejected cases emit no bytes and compare only the outcome; `e2e/alloc` compares
only the extent, which does not depend on field order; the trace row compares a
live trace with the tracked one, neither of which is the mutant.

### `e2e/control/weakened-predicate`

The harness copies the supplied `lib/idmapping.c` into its work directory and
rewrites exactly the count line: `NULL, 0, 1,` becomes `NULL, 0, 0,` on the line
carrying the `&m->count` anchor. The copy is verified line by line: exactly one
line carries the anchor, the original literal occurs once on it, the mutated
full line occurs zero times before the rewrite and once after, the original
full line occurs once before and zero times after, the line count is unchanged,
and exactly one line differs from the pinned file. The mutant fails exactly
`e2e/e2e-count-zero`, with `expected outcome rejected, observed ok`. Every
accepted case already has `count ≥ 1`, so lowering the minimum changes none of
them; `e2e-syntax` fails at the upper token before any count call; the alloc and
write observations use legal counts; the trace row is not the mutant.

### `e2e/control/altered-bound`

The harness copies `lib/idmapping.c` again and rewrites exactly the `&m->upper`
line, changing `UINT_MAX - 1` to `UINT_MAX - 2` and leaving the `&m->lower` and
count lines intact. In addition to the line-count and single-difference checks,
the mutated literal `UINT_MAX - 2` must occur zero times in the copy before the
rewrite, which is meaningful because it does not pre-exist. The mutant fails
exactly `e2e/e2e-upper-edge`, with `expected outcome ok, observed rejected`.
`e2e-max` carries `upper = 4294967293 = UINT_MAX - 2`, which the inclusive
mutant bound still accepts; every other accepted upper is below it; the
rejected cases fail for reasons the upper bound does not change; the alloc and
write cases are inside both bounds; the trace row is not the mutant.

The two copied units are work-directory copies, never tracked and never written
back. Each copy differs from the pinned file by exactly the one line the
rewrite names.

## 16. Reproducing the end-to-end run

From the repository root with the pinned tree of section 10:

```sh
bash tools/newuidmap_differential.sh --e2e-fixtures
bash tools/newuidmap_differential.sh --e2e --source "$SHADOW_SRC"
bash tools/newuidmap_differential.sh --e2e --source "$SHADOW_SRC" --trace tests/newuidmap/differential/trace/live.sh
bash tests/newuidmap/differential/trace/run.sh --check
```

`--e2e-fixtures` needs no source tree and ends `7 passed, 0 failed, 0
skipped`. `--e2e` prints the seven fixtures rows, `e2e/profile`, `e2e/sites`,
the eight case rows, `e2e/alloc`, `e2e/writeerr` and the three control rows,
then `SKIP e2e/trace: no --trace supplied`, and ends `22 passed, 0 failed, 1
skipped`. With `--trace` the trace row replaces the skip and the run ends `23
passed, 0 failed, 0 skipped`. The trace check prints `trace/run.sh: matches
tests/newuidmap/differential/e2e.trace.tsv` and exits 0.

The earlier invocations keep their recorded summaries:

```sh
bash tools/newuidmap_differential.sh --fixtures
bash tools/newuidmap_differential.sh --source "$SHADOW_SRC" --rows
bash tools/newuidmap_differential.sh --source "$SHADOW_SRC" --controls
bash tools/newuidmap_differential.sh --docs
bash tools/newuidmap_differential.sh --source "$SHADOW_SRC"
bash tools/newuidmap_differential.sh
```

The six summaries are `12/0/0`, `25/0/2`, `3/0/0`, `1/0/0`, `41/0/2` and
`13/0/0`, and none of them prints an `e2e/` row. The tracked shell checks are
`s1`–`s9`.

```sh
bash tests/newuidmap/differential/scenarios/s1-fixtures.sh
bash tests/newuidmap/differential/scenarios/s2-rows.sh
bash tests/newuidmap/differential/scenarios/s3-controls.sh
bash tests/newuidmap/differential/scenarios/s4-composite.sh
bash tests/newuidmap/differential/scenarios/s5-docs.sh
bash tests/newuidmap/differential/scenarios/s6-e2e-fixtures.sh
bash tests/newuidmap/differential/scenarios/s7-e2e-rows.sh
bash tests/newuidmap/differential/scenarios/s8-e2e-failures.sh
bash tests/newuidmap/differential/scenarios/s9-e2e-controls.sh
```

`tests/newuidmap/differential/scenarios/s8-e2e-failures.sh` cuts the
allocation-failure linkage in a harness copy by dropping
`-Wl,--wrap=reallocarray` and replacing
`return __real_reallocarray(ptr, nmemb, size);` with
`return reallocarray(ptr, nmemb, size);` in the driver copy, because the flag
alone fails to link: `__real_reallocarray` is supplied only by the wrap. It cuts
the write descriptor by opening a writable target for the write row in a second
copy. The first must fail exactly `e2e/alloc` with `expected
exit 13, observed 0 with extent 67`; the second must fail exactly
`e2e/writeerr` with `expected outcome writeError (res -1), observed res 0`.
Each cut leaves the other failure row and the three control rows green, and
ends `21 passed, 1 failed, 1 skipped`.

Their summaries are `6/0`, `6/0`, `4/0`, `5/0`, `4/0`, `6/0`, `6/0`, `4/0` and
`6/0`, each with exit 0.

Limits: the shell harness does not build or run Lean and needs no Lean
toolchain; the trace check does. The end-to-end group needs no privilege, does
not write procfs and does not use the network. It makes no claim about C
correctness, compiler correspondence or machine code, and the byte comparison
stops at the parser and formatter boundary described in section 11.
