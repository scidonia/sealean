# newuidmap differential harness

This page records `tools/newuidmap_differential.sh`, the local check that
compares the pinned shadow-utils conversion and formatting code with
independently written fixture rows. It states the scope, the command line, the
row grammar, the fixture schema and corpus, the observation protocol, the three
mutation controls, the adapter build, the limits of the claim and the commands
that reproduce a run.

The harness is an ordinary unprivileged shell script and a small C adapter. It
does not fetch a tree or use the network, needs no privilege, never writes to
procfs, does not build Lean and does not start a nix shell. It compiles against
a shadow-utils source tree supplied by the caller. No shadow-utils tree,
tarball or generated header is committed: the manifest in
`c/newuidmap/pins.tsv` is the recorded identity of the source, and
`tools/newuidmap_source_pin.sh` verifies a supplied tree against it.

## 1. Scope

The check covers two observable sides of the `newuidmap` mapping step:

- conversion of three argv tokens (`upper`, `lower`, `count`) through the
  pinned `a2i` helpers, including which field is rejected first;
- formatting of already-converted triples through the pinned `seprintf`
  writer, including the exact bytes and the buffer extent.

The tracked corpus fixes the expected observations. The adapter and an optional
reference executable produce observed rows, and the harness compares the two
without needing privilege or a mapping write. This is a check of the source
tree supplied at run time, not a proof of C or Lean correctness; section 9
states the limits.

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
files and control case ids.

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
```

| Mode | Inputs | What runs |
| --- | --- | --- |
| `--fixtures` | none | the corpus checks of section 3 |
| `--rows` | `--source` or `--reference` | the adapter build and/or the reference comparison |
| `--controls` | `--source` | the three mutation controls |
| `--docs` | none | the token check of this page |
| no mode | none required | every group whose inputs are available |

| Option | Meaning |
| --- | --- |
| `--source DIR` | supplied shadow-utils tree at the pinned commit; valid with `--rows`, `--controls` and no mode, invalid with `--fixtures` and `--docs` |
| `--reference EXE` | executable that prints the observation protocol; valid with `--rows` and no mode, invalid with `--controls` and `--docs` |
| `--cc CMD` | compiler command for the adapter (default `cc`); requires `--source`, invalid with `--fixtures` and `--docs` |
| `--work DIR` | existing writable work directory; without it a fresh temporary directory is created and removed on exit |
| `--help` | print the usage block and exit 0 |

With no mode, the harness runs `--fixtures` always, `--rows` when `--source` or
`--reference` is given, `--controls` only when `--source` is given, and
`--docs` always, after the other groups. `--reference` alone therefore runs the
fixtures, rows and docs groups and leaves the controls to their own mode. A
no-mode invocation never fails merely because an optional input is absent.

These are usage errors: an unknown option or argument, a duplicate mode,
`--rows` without `--source` or `--reference`, `--controls` without `--source`,
`--cc` without `--source`, `--fixtures` with `--source`, `--reference` or
`--cc`, `--docs` with `--source`, `--reference` or `--cc`, `--reference` with
`--controls`, and `--work` naming a missing or unwritable directory. A usage
error exits 2 with no row and no summary.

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
`control/<name>` and `docs/tokens`. Rows are deterministic: fixtures by id and
cases in file order. The three summary numbers are the counts of the printed
`PASS`, `FAIL` and `SKIP` rows.

Exit 0 means every selected row passed; skipped rows are allowed and counted.
Exit 1 means a row failed. Exit 2 means a usage error or a setup error: a
missing or unusable named input, a pin-check failure, a missing compiler, an
adapter compile failure, an unsupported `unsigned long` width, malformed
reference output, a tracked fixture file that cannot be read, or a tracked
fixture changed during the run. A setup error detected before its group prints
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
