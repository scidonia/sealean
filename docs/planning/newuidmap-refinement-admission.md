# newuidmap whole-program admission study

This page records what it takes to admit the whole `newuidmap` link closure as
C source under SeaLean's semantics: the configured build of the declared
profile, the actual link closure, a Clang AST inventory of that closure, the
SeaLean syntax, typing and execution gaps against it, the importer
architecture, the explicit unsupported and off-profile surface, and a frozen
admission target for the whole-program item.

Sections 1-13 are a study: they admit nothing, state no Lean theorem, and
change no Lean module. Section 14 records the admission itself. The study's
inventories and the unsupported list are derived from the pinned source and
the built closure by `c/newuidmap/admission/build.sh`,
`inventory.sh` and `contract.sh`; the page's factual tables are those
committed files, and the digests below are asserted by `contract.sh`.

The model-level theory this programme refines is [newuidmap.md](../newuidmap.md);
the scope decision is in [ROADMAP.md](ROADMAP.md); the programme is
[ROADMAP.newuidmap-refinement.md](ROADMAP.newuidmap-refinement.md); the source
pin is [newuidmap-source-pin.md](newuidmap-source-pin.md).

## 1. Scope and status

- **Input.** The pinned shadow-utils source, commit
  `038dee1daf6f100f1c5f290d70c0f2aff79c6b37` (`newuidmap-source-pin.md` §1).
- **Profile.** The declared configuration of `newuidmap-source-pin.md` §3,
  now realised as a configured build. SELinux, audit, TCB, PAM, NLS, NSCD,
  SSSD, btrfs, ACL, libbsd, skey, lastlog and logind are off; SUBIDS,
  SHADOWGRP and SYSLOG are on; the `typeof` and `[[gnu::malloc]]` compiler
  branches are the selected ones. Btrfs, ACL, libbsd and skey are not among
  the eleven rows the pin declares; this build forces them off as well so the
  closure does not vary with the host's libraries.
- **Closure.** The translation units the `newuidmap` link actually pulls from
  `libshadow.a`, plus `src/newuidmap.c` — eighteen units, not the pin's
  six-unit include closure.
- **Status.** The link closure is built, inventoried and reconciled. Every
  construct the closure uses has a SeaLean disposition (admitted today,
  blocked by a named gap, or explicitly off-profile). The R4 target is frozen
  in §11.

Nothing here claims correctness, compilation, ABI or machine-code
correspondence; §13 lists the exclusions.

## 2. Pinned inputs and toolchain

The source is the pinned commit above, supplied by the caller and never
modified: `build.sh` bootstraps a copy. The recorded toolchain is

| Tool | Version |
|---|---|
| gcc | gcc (GCC) 15.3.0 |
| clang | clang version 21.1.8 |
| ld | GNU ld (GNU Binutils) 2.46 |
| autoconf | autoconf (GNU Autoconf) 2.73 |
| automake | automake (GNU automake) 1.18.1 |
| libtool | libtool (GNU libtool) 2.5.4 |
| gettext | autopoint (GNU gettext-tools) 1.0 |
| C library | glibc 2.42-103, via `nixpkgs#gcc` |
| libxcrypt | 4.5.2, because this glibc has no `crypt()` |

The C library and libxcrypt versions are observed from the build's `nixpkgs`
and the libxcrypt prefix; they are not individual asserted rows.
`profile.tsv` records the libxcrypt use as the `crypt-prefix` tool row and the
`config.h` digest covers the headers it supplied.

A different gcc changes the compiler branches `lib/typetraits.h:14-24` and
`lib/attr.h:43-47` select; a different clang changes the AST text and layout
dump the inventory parses. `profile.tsv` records both, and the contract
asserts the inventory only under the recorded clang.

`profile.tsv` (committed):

<!-- generated: profile.tsv sha256=177c5770bf6e112f0a43ccbb7ca68e4206e570866a68285406e91e2047a277e0 rows=46 -->

## 3. Configured profile

The build realises the declared profile with an explicit line rather than
configure's probes, so `config.h`'s project rows do not vary with the host:

```sh
cd ${build} &&
  ac_cv_lib_econf_econf_readDirs=no source-copy/configure \
    --prefix=/usr \
    --without-audit --without-libpam --without-selinux --without-tcb \
    --without-btrfs --without-acl --without-libbsd --without-skey \
    --without-bcrypt --without-yescrypt --without-nscd --without-sssd \
    --disable-nls --disable-lastlog --disable-man --disable-logind \
    --enable-subordinate-ids --enable-shadowgrp --enable-syslog
make -C lib libshadow.la
make -C src newuidmap
```

`libeconf` is forced off because `USE_ECONF` changes `lib/getdef.c` paths and
therefore the objects the link pulls. The asserted project rows of the built
`config.h` are:

| Define | Built value | Anchor |
|---|---|---|
| `ENABLE_SUBIDS` | 1 | `configure.ac:295` |
| `SHADOWGRP` | 1 | `configure.ac:265` |
| `USE_SYSLOG` | 1 | `configure.ac:211` |
| `ENABLE_NLS` | undefined | `configure.ac:581` |
| `ENABLE_LASTLOG` | undefined | `configure.ac:315` |
| `ENABLE_LOGIND` | undefined | `configure.ac:324` |
| `USE_NSCD` | undefined | `configure.ac:225` |
| `USE_SSSD` | undefined | `configure.ac:231` |
| `WITH_SELINUX` | undefined | `configure.ac:456` |
| `WITH_AUDIT` | undefined | `configure.ac:407` |
| `WITH_TCB` | undefined | `configure.ac:481` |
| `USE_PAM` | undefined | `configure.ac:537` |
| `WITH_BTRFS` | undefined | `configure.ac:425` |
| `WITH_ACL` | undefined | `configure.ac:375` |
| `WITH_LIBBSD` | 0 | `configure.ac:355` |
| `WITH_SU` | 1 | `configure.ac:235` |
| `SKEY`, `USE_BCRYPT`, `USE_YESCRYPT` | undefined | `configure.ac:567`, `:215`, `:220` |
| `HAVE_SEPRINTF`, `HAVE_STPECPY` | undefined | `configure.ac:44-50` |
| `HAVE_VENDORDIR` | undefined | `configure.ac:260` |
| `SU_ACCESS` | 1 | `configure.ac:543` |
| `GROUP_NAME_MAX_LENGTH` | 32 | `configure.ac:207` |
| `SHELL` | `"/bin/sh"` | `configure.ac:578` |
| `PASSWD_PROGRAM` | `"/bin/passwd"` | `configure.ac:100` |
| `FAILLOG_FILE` | `"/var/log/faillog"` | `configure.ac:97` |
| `MAIL_SPOOL_DIR`, `MAIL_SPOOL_FILE` | undefined | `configure.ac:76`, `:87` |

The compiler branches selected by the recorded gcc's `__GNUC__` (gcc 15.3):

- `lib/typetraits.h:14-24`: `__GNUC__` is 15, so the `typeof`-based
  `maxof`/`minof` definitions are selected, not the `__typeof__`-free ones.
- `lib/attr.h:43-47`: `__GNUC__ >= 11`, so `ATTR_MALLOC` is
  `[[gnu::malloc(deallocator)]]`.

The remaining `#define` lines of `config.h` are configure's incidental probes
(`HAVE_*`, `PACKAGE_*`, `SIZEOF_UID_T`, ...). They are covered by the `digest`
row of `profile.tsv` for `config.h`
(`c777337edf57a995bc636b034c7d33ae3204749c4aa2fb8cc43bd8dc9103600c`), not by
separate incidental rows, and the contract asserts that digest only with
`--recorded-host`.

## 4. Link closure and pin reconciliation

`newuidmap` is linked from one program object and a static `libshadow.a`:

```sh
gcc -g -O2 -o newuidmap newuidmap.o ../lib/.libs/libshadow.a -ldl
```

The linker pulls the program object and seventeen archive members, which is
the closure:

| Unit | Source |
|---|---|
| newuidmap | `src/newuidmap.c` |
| get_pid | `lib/get_pid.c` |
| getdef | `lib/getdef.c` |
| idmapping | `lib/idmapping.c` |
| fprintf | `lib/io/fprintf.c` |
| myname | `lib/myname.c` |
| pwmem | `lib/pwmem.c` |
| shadowlog | `lib/shadowlog.c` |
| seprintf | `lib/string/sprintf/seprintf.c` |
| stprintf | `lib/string/sprintf/stprintf.c` |
| subordinateio | `lib/subordinateio.c` |
| write_full | `lib/write_full.c` |
| xgetpwnam | `lib/xgetpwnam.c` |
| xgetpwuid | `lib/xgetpwuid.c` |
| commonio | `lib/commonio.c` |
| open | `lib/fs/open/open.c` |
| nss | `lib/nss.c` |
| aprintf | `lib/string/sprintf/aprintf.c` |

The runtime libraries are `libc.so.6` and `libdl.so.2` (`DT_NEEDED`), plus the
ELF interpreter. The archive also compiles units the profile keeps out of the
closure or out of the archive: `tcbfuncs.c` (TCB off), `btrfs.c` (btrfs off),
`log.c` (lastlog off), `logind.c` (logind off; `utmp.c` is selected instead),
and the compiled-but-unpulled `selinux.c`, `semanage.c`, `audit_help.c`,
`pam_pass.c`, `pam_pass_non_interactive.c`, `freezero.c`,
`readpassphrase.c`, `nscd.c`, `sssd.c` and `utmp.c`. `closure.tsv` records
each with its flag; `nscd.c` and `sssd.c` are empty units under `USE_NSCD`
and `USE_SSSD` off.

`closure.tsv` (committed):

<!-- generated: closure.tsv sha256=a6ed29252e6f7781af3a3fa1a66ca2ba5e6b1894a2a0f12483b6846696e3485d rows=37 -->

### The pin's include closure is not the link closure

`reconcile.tsv` gives every one of the pin's 57 paths a state against the real
link: 5 linked translation units, 42 included headers, 8 not linked, 1
generated-header template, 1 build input. The differences run both ways.

- **In the pin, not linked.** `libsubid/api.c` is in the pin's include closure
  but `src/Makefile.am:92` links only `libshadow.la` and `-ldl`, so none of its
  entry points is in `newuidmap`. The seven helper units (`calloc.c`,
  `malloc.c`, `reallocf.c`, `a2i.c`, `strtoi.c`, `strtou.c`, `strtou_noneg.c`)
  are pinned but no archive member is pulled for them; their headers' `inline`
  functions are instantiated in the units that call them.
- **Linked, not in the pin's six-unit walk.** Thirteen units the pin does not
  treat as translation units are pulled: `get_pid.c`, `getdef.c`,
  `io/fprintf.c`, `myname.c`, `pwmem.c`, `shadowlog.c`, `seprintf.c`,
  `stprintf.c`, `write_full.c`, `xgetpwnam.c`, `xgetpwuid.c`,
  `fs/open/open.c`, `aprintf.c`.
- **The pin's four extern obligations are definitions in the link.**
  `newuidmap-source-pin.md` §1 lists `getdef_ulong`, `log_get_progname`,
  `log_get_logfd` and `samedev_openat` as defined outside the pinned include
  closure. All four are defined in linked units: `getdef_ulong`
  (`lib/getdef.c:347`), `log_get_progname` (`lib/shadowlog.c:11`),
  `log_get_logfd` (`lib/shadowlog.c:24`), `samedev_openat`
  (`lib/fs/open/open.c:31`). For the refinement they are closure code, not
  extern obligations.

`reconcile.tsv` (committed):

<!-- generated: reconcile.tsv sha256=e11fbe41def1f6448b65d5d8e4e1c3de47f7f4c0eaee3e54953b3b1e8946b4d0 rows=57 -->

## 5. Construct and type inventory

The inventory preprocesses each unit with the same include and define flags
the build uses, through the build's own gcc (so the profile's `typeof` and
`[[gnu::malloc]]` branches are the built ones), and lets Clang parse the
preprocessed text as C23. It reconstructs those flags from the recorded
include roots rather than reading a per-unit `V=1` line. Two shims are part of the method and
are recorded here: gcc's `_FloatN`/`_FloatNx` spellings in the glibc headers
are rewritten to their C equivalents before Clang sees them (no project type
uses them), and the C23 mode matches the gcc default that selected the
preprocessed text.

The construct counts over the whole closure (a construct appears once per unit
that includes its header, so `units` is the count of units it was seen in; the
bitfield rows are appended from the layout dump and therefore carry `units=1`):

| Kind | Rows | Occurrences | Notes |
|---|---:|---:|---|
| restrict-qualified parameters | 65 | 296 | dropped by the model; admitted |
| member access through `->` | 62 | 436 | struct member access |
| GNU statement expression | 49 | 59 | `a2i`, `calloc_T`, `malloc_T`, `reallocf_T` |
| string literal | 47 | 280 | messages, database names, formats |
| goto | 41 | 41 | `commonio_open`, `commonio_close`, `nss_init`, `getdef` |
| compound literal | 34 | 51 | `a2i`, `_Generic` dispatch, `memset_T` |
| `_Generic` selection | 22 | 47 | `a2i`, `typetraits`, `sizeof`, `memdup` |
| attribute | 22 | 181 | `alloc_size`, `format`, `nothrow`, `restrict`, `unused` |
| `typeof` declaration | 18 | 25 | `size_t`, `maxof`, `minof` |
| label | 18 | 19 | goto targets |
| continue | 18 | 18 | in `commonio`, `subordinateio`, `nss` |
| break | 18 | 18 | in `commonio`, `subordinateio`, `nss` |
| variadic function | 17 | 69 | `aprintf`, `fprintec`, `seprintf`, `stprintf` |
| member access through `.` | 11 | 35 | struct value access |
| implicit conversion | 10 | 5697 | Clang's own `ImplicitCastExpr` |
| bitfield | 6 | 6 | `commonio_db.changed..setname`, `commonio_entry.changed` |
| enum constant | 6 | 72 | `ID_TYPE_UID`..`SUBID_STATUS_ERROR`, from `libsubid/subid.h` |
| enum declaration | 2 | 24 | `enum subid_type`, `enum subid_status` |
| struct definition | 9 | 87 | the closure's own records and the two in `libsubid/subid.h` |
| function pointer | 16 | 160 | `commonio_ops`, `subid_nss_ops` fields and their declarators |
| inline definition | 68 | 220 | inline `FunctionDecl`s in the headers and units the closure includes (`aprintf`, `fprintec`, `get_gid`, ...) |
| compound assignment | 5 | 5 | `+=` in the serializers |
| switch | 4 | 4 | `subordinateio` range lookup, make and release |
| static assertion | 1 | 1 | `lib/subordinateio.c:354` |
| initializer list | 1 | 152 | aggregate initializers, mostly in macros |
| C-style cast | 1 | 613 | explicit conversions |
| atomic expression | 1 | 1 | `lib/nss.c:61` |

There is no project union, no inline assembly and no designated initializer in
the profile: the union search over `lib`, `src` and the pinned headers finds
only `lib/selinux.c:192`, which the profile excludes, and the designated
initializer search finds only files outside the link closure (as the pin page
already recorded). The two enums and the two records in `libsubid/subid.h` are
generated from the pinned `libsubid/subid.h.in`; their construct anchors name
the build-relative generated path (`generated/libsubid/subid.h:...`), the same
form the call inventory uses for a declaring header, and the pinned template
carries the same lines.

`constructs.tsv` (committed, 572 rows):

<!-- generated: constructs.tsv sha256=569c3602d794d02d7c39f96b814a0c0a18e0da5610e38dfae7dc2744b679b8e3 rows=572 -->

## 6. Layout facts

The closure defines nine records; their LP64 layout is the frozen input for
the ABI and object-model item:

| Record | Size | Align | Defining anchor |
|---|---:|---:|---|
| `commonio_entry` | 40 | 8 | `lib/commonio.h:22` |
| `commonio_db` | 1088 | 8 | `lib/commonio.h:76` |
| `commonio_ops` | 56 | 8 | `lib/commonio.h:33` |
| `subid_nss_ops` | 40 | 8 | `lib/prototypes.h:223` |
| `map_range` | 24 | 8 | `lib/idmapping.h:12` |
| `cleanup_info_mod` | 24 | 8 | `lib/prototypes.h:72` |
| `itemdef` | 16 | 8 | `lib/getdef.c:45` |
| `subid_range` | 16 | 8 | `libsubid/subid.h.in:17` |
| `subordinate_range` | 24 | 8 | `libsubid/subid.h.in:24` |

`commonio_db`'s five bitfields pack into one word at byte offset 1080: `changed`
at bit 0, `isopen` at 1, `locked` at 2, `readonly` at 3, `setname` at 4;
`commonio_entry.changed` is bit 0 of its own word. `subid_range` is two
`unsigned long`s and `subordinate_range` an owner pointer and two
`unsigned long`s, both in the generated `libsubid/subid.h`. The full
field/offset/bit table is `layouts.tsv`.

`layouts.tsv` (committed, 44 rows over the nine records):

<!-- generated: layouts.tsv sha256=dcf1dfb7dd94edaec160724a33af96449f74d8c09f088412b6205e51d386d106 rows=44 -->

## 7. libc and syscall inventory

Every call symbol resolves to a class; a callee defined by the closure is
`internal`, one declared only by a project header is `extern-project`, and one
declared by a system header is `external`. A call through a variable or a
function-pointer member is `indirect`; those four rows name a call site and
carry no declaring header. Roles come from the
committed `roles.tsv` allowlist; `inventory.sh` refuses an external symbol that
is not in it.

| Class | Distinct symbols | Call sites |
|---|---:|---:|
| internal (closure) | 101 | 400 |
| external (libc/system) | 83 | 570 |
| extern-project (builtin) | 2 | 48 |
| indirect (function pointer) | 4 | 27 |

By role, over the non-internal classes:

| Role | Symbols | Call sites |
|---|---:|---:|
| fd/file | 27 | 83 |
| string/format | 23 | 178 |
| process/credential | 14 | 52 |
| passwd/group | 6 | 8 |
| alloc | 5 | 59 |
| dl | 4 | 8 |
| compiler builtin | 2 | 48 |
| indirect call | 4 | 27 |
| errno | 1 | 175 |
| syslog | 1 | 5 |
| assert | 1 | 1 |
| other (`qsort`) | 1 | 1 |
| getopt | 0 | 0 |

`getopt` is declared by the preprocessed text (the closure pulls
`lib/prototypes.h`, which includes the system `<getopt.h>`; the separate
`lib/getopt/getopt.h` is included only by units outside the link) but
`newuidmap` never calls it, so the getopt row is empty. `errno` is the single `__errno_location` symbol, at 175
sites; every `errno` test in the closure reads it that way.

`calls.tsv` (committed, 192 rows):

<!-- generated: calls.tsv sha256=a4b41daa2e2e5aea838504de2825b078fca78fe8cb6b069785d0a2767cb05cbb rows=192 -->

## 8. SeaLean syntax, typing and execution gaps

The inventory was read against `Sealean/C/Frontend` (Cabs, Translate),
`Sealean/C/Source` (Syntax, Typing, Exec) and `Sealean/Core` (Ty, Val, Mem).
`gaps.tsv` has 32 rows: 18 block admission, 10 need an extension, and 4 are
covered. By closing item: 20 in the ABI and object-model item, 4 in the libc
contract item, 3 in the importer item, 1 in the whole-program item, and 4 need
no item.

The blocking surface is larger than the pin's grammar inventory suggested,
because the closure is not the pin's six units. The load-bearing gaps:

- **`char` and `short`.** `Translate` admits `unsigned char` as `u8` and
  refuses plain or signed `char` and `short` (`Translate.lean:432-435`). Every
  path, buffer and message in the closure is `char *`.
- **Enums, records with fields, bitfields.** `STy` has no enum and carries a
  struct only as `(name, size, align)` (`Sealean/C/Source/Syntax.lean:73-84`);
  the layout registry has eight entries, and of the closure's nine records
  only `map_range` is registered (`Sealean/C/Source/Typing.lean:300`);
  `Translate` refuses a struct with fields and an enum specifier
  (`Translate.lean:376-391`). Bitfields have no storage rule at all.
- **Function pointers, variadics, `va_list`.** A function declarator in object
  position is refused (`Translate.lean:552`), so the two operations tables
  have no type; a variadic definition is refused (`:574`), and `va_start`,
  `va_arg` and `va_end` have no term (`:120-123`).
- **Statement forms.** `switch`, `goto`, labels, `break` and `continue` all
  fall through one refusal (`Translate.lean:1464`); the file backend and the
  subid lookup use them, and the cleanup paths are built on `goto`.
- **Expressions.** A prefixed string literal (`:681`) is refused; plain
  string literals are hoisted to a local byte array as arguments of any call
  (`translateStringArg` / `translateCallArgs:984-992`), while a non-call
  string position is refused (`:686`). Compound literals, statement
  expressions and `_Generic` (`:951`), and `typeof` (`:392`) are refused.
  Calls exist as statements, call destinations and direct returns
  (`return f(...)`), but a call in a condition, an argument or another nested
  expression still has no form (`Sealean/C/Source/Syntax.lean:413`).
- **Types and objects.** Pointer depth two or more is refused
  (`Translate.lean:534`) although `argv` and several parameters are `T **`;
  a file-scope object definition is refused (`:1614`), which is how the
  `static struct commonio_ops` table in `subordinateio.c` and the string
  tables are written; aggregate initializers beyond a flat integral array are
  refused (`:1219`, the `if !elem.isIntegral` guard; a mixed or nested scalar
  list is refused at `:1229`, and a struct-typed object declaration at
  `:1238`).
- **Interface.** `Assignable` admits identity, integral conversions, array
  decay and `void *` object-pointer conversions in both directions
  (`Sealean/C/Source/Typing.lean:186-203`). `libSig` resolves `memcpy`,
  `have_sub_uids` and `seprintf` directly and otherwise through the frozen
  `externSigs` table (`Typing.lean:554`). The source layer resolves typed
  library calls through an extensible registry
  (`Sealean/C/Source/ExternContract.lean`) with modeled allocation/release
  and `memcpy`; `externCallExec` still models `memcpy` only
  (`Sealean/C/Source/Exec.lean:681`), and there is no `errno` channel, no
  file state and no passwd/group contract. `Program` is one unit's function
  list (`Translate.lean:1657-1716`), so the eighteen-unit link has no
  composition layer.
- **Covered.** `restrict` and `const` are dropped, `_Bool` is `u8`, a true
  constant `static_assert` is admitted and emits nothing, and the single
  union, the absent assembly and the absent designated initializer are
  outside the profile.

`gaps.tsv` is committed beside this page; each row's anchor is asserted to
contain its literal rule text by `contract.sh`.

## 9. Importer architecture and trusted boundary

**Decision.** The importer takes the preprocessed text of each linked unit and
maps the Clang AST into the vendored Cabs syntax (`Sealean/C/Frontend/Cabs.lean`),
which is what the repository's own parser produces and what `Translate`
consumes. It does not invent a second AST and does not bypass Cabs: one
front-end boundary keeps the Cabs round-trip fixtures and the existing
front-end tests meaningful, and the new constructs are added as Cabs
constructors the vendored grammar already defines (`struct_declarator`'s
`SDecl_bitfield`, `CabsEva_start`, `CabsEgeneric`, ...). `Translate` is then
extended per gap; the typing, layout, execution and kernel stay SeaLean's.

**Mapping conventions.**

| Clang form | Cabs / SeaLean form | Convention |
|---|---|---|
| `ImplicitCastExpr` | none | dropped: C's implicit conversions are re-derived by `Assignable` and the arithmetic rules, never imported as casts |
| array and function decay | explicit `decay` where a struct field decays, otherwise the operand | decay is a typing rule, not a cast; a function-pointer decay needs the function type gap closed first |
| `TypedefType` | `TSpec_name` for a project typedef; canonical type for a system typedef | a system typedef (`size_t`, `uid_t`, `FILE`, `va_list`) is expanded to the type Clang resolved, and the expansion is part of the trusted boundary |
| attributes (`MallocAttr`, `FormatAttr`, `NonNullAttr`, ...) | dropped; recorded in `constructs.tsv` | no attribute is a typing or execution premise in the model |
| `FieldDecl` with a bit width | `SDecl_bitfield` | the width and offset come from Clang's layout only as a checked fact; SeaLean's registry must carry them and the kernel checks them |
| `InitListExpr` | `Init_list` (positional, nested) | designators are preserved when present; nested lists are refused until the ABI item admits them |
| `CompoundLiteralExpr` | `CabsEcompound` | preserved as a temporary object |
| `StmtExpr` | `CabsEgcc_statement` | preserved; the value is the last expression |
| `GenericSelectionExpr` | the selected association | desugared; the selection is Clang's type computation and is part of the trusted boundary |
| `TypeOfExprType` / `TypeOfType` | `TSpec_typeof_expr` / `TSpec_typeof_type` | preserved where the syntax survives; a `sizeof(typeof ...)` is preserved, not folded |
| enum constant | integer constant | enums are compile-time values in C; the constant is the value, not a Clang fold of a non-constant |
| source location | `CerbLocation.Loc` from Clang's presumed file/line/col | the text AST prints presumed locations; offsets are not preserved |

**Trusted-frontend boundary.** The preprocessor is the build's gcc, and Clang
is given its output. Clang is trusted for the *syntactic shape* of the tree it
emits, including the canonical type spelling used only where a system typedef,
`typeof` or `_Generic` is desugared. SeaLean owns typing, layout, constant expressions,
execution and every fault rule; no Clang diagnostic, computed record layout or
folded constant is imported as a fact. The layout values in §6 are read from
Clang as an observation and are checked by the ABI item's laws, not assumed by
the semantics.

**Feasibility probe.** Ten nodes from the pinned units, mapped by hand and
checked against the rule that decides them:

| Pinned node | Cabs target | SeaLean rule | Verdict |
|---|---|---|---|
| `struct commonio_entry` definition (`lib/commonio.h:22`) | `TSpec_struct` with fields | `Translate.lean:376-391` refuses fields | rejected, R2 adds the record |
| `commonio_db.changed` bitfield (`lib/commonio.h:111`) | `SDecl_bitfield` | `Syntax.lean:84` has no bit storage | rejected, R2 |
| `cio_free` function-pointer member (`lib/commonio.h:33-61`) | `DDecl_function` in object position | `Translate.lean:552` refuses it | rejected, R2 |
| `a2i` statement expression (`lib/atoi/a2i.h:22-44`, expanded at `lib/idmapping.c:59`) | `CabsEgcc_statement` | `Translate.lean:951` has no term | rejected, R2 |
| `sizeof (typeof T)` through `malloc_T_` (`lib/alloc/malloc.h:22`, expanded in `lib/subordinateio.c`) | `TSpec_typeof_expr` | `Translate.lean:392` refuses it | rejected, R1 desugars |
| `subordinate_ops` initializer (`lib/subordinateio.c:150`) | file-scope `Init_list` | `Translate.lean:1614` refuses file-scope objects | rejected, R2 |
| `va_start` in `seprintf` (`lib/string/sprintf/seprintf.h:37`) | `CabsEva_start`/`CabsEva_arg` | `Translate.lean:1464` refuses the statement (`:951` in expression position) | rejected, R2 |
| `switch` in `list_owner_ranges` (`lib/subordinateio.c:903`) | `CabsSswitch` | `Translate.lean:1464` refuses statement forms | rejected, R2 |
| `"/etc/subuid"` macro literal (`lib/defines.h:95`) | `CabsEstring` | string arguments are admitted as call arguments (`translateStringArg`); `Translate.lean:951` has no general string expression (a prefixed literal is refused at `:681`) | rejected, R2 |
| call in a `while` condition (`lib/commonio.c:601`) | `CabsEcall` in expression position | `Syntax.lean:413` has no general call expression | rejected, R2 |

Every probe row is rejected today, which is the expected result: the study's
job is to name the rule, not to pass it. The probe did establish that the
Clang text AST is a sufficient source for the mapping — the nodes, their
declared types, their anchors and the layout facts all reproduce
deterministically — and that the location convention works without Clang's
JSON dump, whose main-file nodes omit `file` and `line`.

## 10. Unsupported and off-profile list

`unsupported.tsv` is a first-class artifact with 149 rows: 85 external calls,
15 units, 15 constructs, 12 profile features, 11 types, 10 interfaces and 1
layout. 113 rows are `deferred to a later item` and 36 are `off-profile`. It
records:

- every external or compiler-builtin call in `calls.tsv` without a contract
  yet, closed by the libc contract item (85 rows);
- every profile-excluded or compiled-not-pulled unit in `closure.tsv`
  (15 rows), and every feature the declared profile forces off, with the
  configure flag and the unit it removes (SELinux, audit, TCB, PAM, NLS,
  btrfs, ACL, NSCD, SSSD, libbsd, lastlog, logind);
- every construct, type and layout a *present* inventory row uses but SeaLean
  does not admit today, one row per non-covered gap in `gaps.tsv` (statement
  expressions, compound literals, `_Generic`, `typeof`, bitfields,
  function-pointer types, varargs and `va_list`, switch/goto, `char`/`short`,
  enums, pointer depth, file-scope objects, aggregate initializers, atomics),
  each naming its closing item;
- the excluded interfaces: compiler/binary/ABI/linker/machine-code
  correspondence, kernel application of a mapping, the dynamically loaded NSS
  plugin, `commonio` store equality beyond the write request, and `getopt`
  declared but never called;
- the constructs the profile does not contain: designated initializer,
  assembly, union, and gcc's `_FloatN` keywords.

`unsupported.tsv` and `target.tsv` are committed beside this page; `target.tsv`
is frozen in §11.

## 11. Frozen R4 admission target

`target.tsv` is the interface the whole-program item must honour. It has 227
rows and covers the closure universe exactly once:

- **18 translation units** — every linked unit is `admit`.
- **4 libraries** — `libshadow.a`, `libc.so.6`, `libdl.so.2` and the ELF
  interpreter are `admit` as the trusted runtime boundary.
- **190 call symbols** — 101 closure-defined, 83 external, 2 compiler builtins
  and 4 indirect calls; every one is `admit`, the external ones through the
  libc contract layer. `calls.tsv` has four compiler-builtin rows because the
  two builtins are each declared in two headers.
- **15 units** — the excluded and compiled-not-pulled units are `off-profile`,
  each with the flag or link reason in §4.

The implied admission predicate:

> Every `admit` translation unit parses through the importer, types and
> executes under SeaLean's own typing, layout and execution rules; every
> `admit` external symbol has a named contract in the libc layer; and every
> non-admitted closure member is named in `unsupported.tsv` with its reason.

The target is frozen at this item's boundary. A later item that finds a linked
member unrepresentable reopens it as a scope decision with a fresh entry, not
as an edit to `target.tsv`.

Risks of freezing it now:

1. **One configuration.** The closure is the one this profile builds on the
   recorded host. A different `USE_ECONF` or compiler changes the pulled
   objects, and the target would be incomplete rather than wrong.
2. **Host-dependent incidental defines.** Only the declared rows are asserted
   off the recording host; the `config.h` digest and the incidental probes are
   recording-host facts.
3. **Clang version.** The tables are asserted under clang 21.1.8; a different
   clang's AST text and layout dump are different evidence, not a measurable
   change to the program.
4. **The target may be too small in one direction.** `nss_init` calls through
   `subid_nss_ops`, and the probe maps those calls to the function-pointer
   item; if that item cannot model the table, the target must widen to the
   dynamic plugin, which the scope decision excludes.
5. **`nss.c` does not fully parse under Clang.** Clang 21 rejects gcc's
   `atomic_load`/`atomic_store` on `_Atomic(bool)` at four sites
   (`lib/nss.c:41,63,78,160`) with "address argument to atomic operation must
   be a pointer to a trivially-copyable type". The committed tables carry those
   four anchors as the `__atomic_load`/`__atomic_store` declarations and their
   `typeof` temporaries, and one atomic expression at `lib/nss.c:61`; the
   rejected calls themselves have no expression row. A later item that needs
   them must either use Clang's own preprocessing for that unit or model the
   builtins directly.

## 12. Reproduction

The study is reproduced by the three scripts and the committed tables. The
commands below are the observed ones; `${crypt}` is a libxcrypt prefix when
the host C library has no `crypt()`, and `WORK` and `OUT` are a scratch build
directory and a scratch output directory.

```sh
export CPPFLAGS="-I${crypt}/include" LDFLAGS="-L${crypt}/lib"
bash c/newuidmap/admission/build.sh --source "$SHADOW_SRC" --build WORK --out OUT
bash c/newuidmap/admission/inventory.sh --source "$SHADOW_SRC" --build WORK --out OUT
bash c/newuidmap/admission/contract.sh --source "$SHADOW_SRC" --build WORK \
  --recorded-host --self-test
```

`build.sh` copies the source, bootstraps it, configures with the profile line,
builds `libshadow.la` and `src/newuidmap`, relinks under a linker map, and
writes `profile.tsv` and `closure.tsv`. `inventory.sh` preprocesses the
closure, parses it with Clang, and writes `constructs.tsv`, `layouts.tsv`,
`calls.tsv`, `reconcile.tsv` and `includes.tsv`. `contract.sh` recomputes all
of them, compares them with the committed tables, checks each excluded unit
against its `lib/Makefile.am` line or the link line, the gap anchors and inventory
references, the unsupported list's coverage, the target coverage in both
directions, the page digests and the existing pin contract, and with
`--self-test` runs one mutation control per assertion group (C10 is not
mutated; C2, C5 and C7 each add a second control, so fifteen controls run
under `--recorded-host`).

## 13. What the study does not claim

- No Lean theorem, model change or kernel-checked statement.
- No C admission: §8 names rules, it does not add them.
- No compiler, binary, ABI, linker or machine-code correspondence.
- No kernel application of a mapping, no NSS plugin semantics, no
  `commonio` store equality beyond the write request.
- No portability claim: widths, offsets, tool versions and the `config.h`
  digest are observations of one recording host and one toolchain.
- No `newuidmap` runtime behaviour or mapping correctness.

## 14. Whole-program admission (R4)

R4 admits the whole `newuidmap` closure: every compilation unit of the
privilege-separated program is imported from its recorded dump, typed under
the C source semantics, composed by the link step and executed by the
whole-program executor. This section records which units were admitted, what
the typed surface and the system records are, how the gate reports them, and
what the result does not claim. Sections 1-13 remain the study the admission
was derived from: their inventories, tables and every
`<!-- generated: ... -->` digest line are unchanged, and the page's framing
notes that the admission section now follows them.

### 14.1 The admitted closure

The closure is the 18 units of `c/newuidmap/admission/closure.tsv`, in the
table's order:

`newuidmap`, `get_pid`, `getdef`, `idmapping`, `fprintf`, `myname`, `pwmem`,
`shadowlog`, `seprintf`, `stprintf`, `subordinateio`, `write_full`,
`xgetpwnam`, `xgetpwuid`, `commonio`, `open`, `nss`, `aprintf`.

`nss` is admitted through `tests/newuidmap/refinement/admission/shim-nss.sh`,
which generates `atomic-scope.h` around the committed `atomic-shim.h`,
force-includes it in the preprocessing step and writes the dump the importer
reads; it is the only unit that needs that rewrite. Every unit's dump is
imported, typed and initialised. `TypeRun` prints one row per unit carrying its
function, global, expression and statement counts, and the `--import` mode runs
`TypeRun` twice over the same inputs and compares the two outputs byte for byte.

### 14.2 The typed surface and the system records

The typed surface measured over the recorded dumps is 21 expression, 16
statement and 12 type-specifier constructors
(`Sealean/C/Source/Admission/Check.lean:14-15`).

`system-layouts.tsv` carries eight system records over its 36 data rows:
`passwd`, `stat`, `timespec`, `utimbuf`, `option`, `open_how`,
`__user_cap_header_struct` and `__user_cap_data_struct`. `struct stat`'s
`st_atim@72`, `st_mtim@88` and `st_ctim@104` are each the nested record
`record timespec 16 8`, with `tv_sec@0` and `tv_nsec@8`, because `st_atime`,
`st_mtime` and `st_ctime` expand to `sb.st_atim.tv_sec` and its siblings. The
`commonio` unit reaches `sb.st_atim.tv_sec` through two member accesses, so its
`PASS type commonio` row can only pass when the nested record is laid out as
stated.

### 14.3 Registration and the argument shapes

The 85 frozen signatures of `Sealean.Extern.rows` are transcribed in
`signatures.tsv` and bound by `libSig`, which resolves every one of those
spellings with the C prototype's parameter kinds, declared count and variadic
flag. `memcpy` keeps a direct case in `libSig` with its frozen `.void`
signature, definitionally equal to the registry row, so the legacy
`externCallExec "memcpy"` reduction that the WAL decoder proof depends on is
preserved while the registry still covers all 85 spellings.

The four recorded argument-shape rows in `scope.tsv` are `open`, the two
passwd lookups, `sscanf` and `syscall`. `adaptArgs` is the adapter: `open`'s
two-argument call gains mode `0`; `getpwnam_r` and `getpwuid_r` drop the
caller's `struct passwd *` at index `1`; `sscanf` and `syscall` are passed
unchanged because their pinned calls already match their contracts, their
declarations differing in arity only, and `syscall` has no `adaptArgs` pattern
case at all. The six laws are `adaptArgs_open_short`, `adaptArgs_open_full`,
`adaptArgs_getpwuid_r`, `adaptArgs_getpwnam_r`, `adaptArgs_memcpy` and
`adaptArgs_sscanf`.

### 14.4 The contract-aware extern step

The contract-aware dispatch is `externCallExecC` (the specification) and
`externCallExecO` (its computable counterpart) in
`Sealean/C/Source/ExternStep.lean`, applied to the argument list after
`adaptArgs`. It is not inside `externExec` in `Sealean/C/Source/Exec.lean`,
which keeps only its `memcpy` case and otherwise faults `undefinedValue`, nor
inside `externCallExec`. The whole-program executor repeats the same row
dispatch in its own `externStep` (`Sealean/C/Source/Admission/Exec.lean`),
which reads and writes the `errnoPointer` cell around the call so an oracle's
error number is observable to the caller.

### 14.5 The kernel checks

Every theorem the admission rests on is `sorry`-free and is checked by the
gate's kernel checks. The axiom census is:

```sh
lake env lean tests/newuidmap/refinement/admission/AxiomCheck.lean
```

The census checks exactly one report for each of 26 theorems: 7 for the
signature table, 14 for the projection, the contract dispatch, the computable
step and the argument adapter, and 5 for the pinned closure. Each report names
only `propext`, `Classical.choice` and `Quot.sound`, or no axiom at all;
`sorryAx` is rejected wherever it appears. The gate's own row is `PASS axioms`;
it carries no count.

On every invocation the gate also elaborates
`tests/newuidmap/refinement/admission/ExternStepCheck.lean`, after the module
build and before the census, and fails the invocation if it does not
elaborate, if its output names `sorryAx`, or if any `depends on axioms:` line
names an axiom outside the same allowed set. That module carries 19 reports;
the five `memcpy_post_witness`, `memcpy_registered_post`,
`memcpy_oracle_post`, `jpeg_not_registered` and `unregistered_step` are
outside the census's 26 names, and the exactly-one-report rule is the
census's, not the elaboration's.

### 14.6 The scope record

`scope.tsv` carries 18 `unit` rows, one per admitted unit; 15 `off-profile`
rows, one per unit the declared profile excludes, each keeping its
`target.tsv` reason; and 10 `scope` rows. The gate requires nine of those
scope rows exactly once: `nss-atomics`, `foreign-indirect`, `numeric-name`,
`system-records`, `open`, `sscanf`, `syscall`, `passwd-lookups` and
`__builtin_c23_va_start`. The tenth, `variadic-body`, records that extra
variadic arguments bind in `Frame.variadic` and that the typed IR has no
`va_start` or `va_arg` node.

The `nss` atomic scope rewrites five spellings in the generated
`atomic-scope.h` and `atomic-shim.h`: `atomic_load`, `atomic_store` and
`atomic_flag_test_and_set` become byte accesses, and `atomic_flag` and
`atomic_bool` become `unsigned char`. The rewrite is justified by the
single-threaded world model and is confined to the generated shim headers.
The `foreign-indirect` row records that a foreign call through an indirect
target faults with `invalidPointer`; the numeric-name gap is the environment
layer's (R7), not a per-unit refinement (R5).

### 14.7 The R0 decisions honoured

The admission honours the R0 model decisions. `PredefinedExpr` is a
compile-time string constant emitted as a `CabsEstring` from its
`StringLiteral` child, so it is never evaluated at run time. `RecoveryExpr` is
refused by the importer with `unsupportedNode`. `typeof` is resolved by R2's
typing, so its value is the operand's checked type and never a guessed
spelling. The `nss` atomic scope is the shim rewrite described above, and the
off-profile units are excluded by the declared profile rather than admitted
with a weaker model.

### 14.8 The character-literal delta

`ClangImport.lean` renders the hand parser's canonical body for a
`CharacterLiteral`: named C escapes, other printable ASCII as itself, every
other byte as a two-digit lowercase `\xHH`, and a value above 255 refused.
Consequently `'+'` is admitted and `'\0'` is a NUL. The admitted equivalence
corpus gains the `chars` function covering `'A'`, `'\n'`, `'\0'`, `'\\'`,
`'\''`, `'+'` and `'0'`. This is the only cross-item delta; no other frozen
input moves.

### 14.9 No admitted unit is missing

The Lean closure `closureUnits` equals the 18 `tu` rows of `closure.tsv` in
both directions and is distinct; every unit that `target.tsv` admits is
present. The gate compares the tables both ways and prints `PASS no-missing`,
`PASS closure` and `PASS closure-distinct`, and the observation they carry is
the sentence: no admitted unit is missing.

The link-time initialization runs over the whole closure: the `ExecRun` rows
`init <unit>` and `init program` call `initializeUnit` and
`initializeProgram` over all 18 units and over the composed program. The
program row asserts the program's global and deduplicated-string counts and
prints the bare `PASS init program`; each unit row prints its own
`globals=<n> strings=<m>` counts.

### 14.10 The gate and its observed output

The gate is `tests/newuidmap/refinement/admission/run.sh`. Four invocations
were recorded from the repository root on the recording host; each exits 0
when every selected mode passed. Their blocks below are labelled by provenance.
The D5 final gate reran `--closure --registry --negative --source DIR` and
`--docs`, and ran direct `TypeRun.lean` over the recorded dumps and the NSS
root; that direct run produced the current
`PASS type nss: functions=13 globals=3 expressions=372 statements=194` row. The
D5 final gate did not rerun `--witness` or `--import`: `shim-nss.sh` requires a
configured build directory holding `config.h`, and the configured build tree
and raw `config.h` are unavailable. The first block and the `--docs` block
below are the final-gate observations; the displayed closure/negative block is
the recorded invocation form, and in the D5 final gate `--source` was the
recorded `SOURCE_CHECKOUT` input defined in `docs/newuidmap.md` §19; the
`--witness` invocation is historical. In the `--import` block below, the `nss`
row is the current direct
`TypeRun.lean` observation over the recorded dumps and NSS root; every other
row in that block is the historical configured-build recording.

```sh
bash tests/newuidmap/refinement/admission/run.sh \
  --closure --registry --negative --source "$HOME/shadow-src"
```

```text
PASS axioms
PASS scope-units
PASS scope-off-profile
PASS scope-required
PASS no-missing
PASS closure-distinct
5 passed, 0 failed
PASS closure
PASS closure-distinct
PASS closure-target
PASS link-missing
PASS link-duplicate
PASS link-signature
PASS link-entry
PASS link-extern
PASS link-static
9 passed, 0 failed
PASS mode closure
PASS registry-coverage
PASS registry-arity
PASS registry-arity-exceptions: getpwnam_r declared 5 = arity.min 4 + 1 (drops struct passwd *), getpwuid_r declared 5 = arity.min 4 + 1 (drops struct passwd *)
PASS registry-tsv
PASS registry-legacy
5 passed, 0 failed
PASS mode registry
REJECT drop-unit: scope unit newuidmap is not a closure.tsv tu row
PASS negative-drop-unit
REJECT add-unit: closure.tsv unit synthetic-unit has no scope row
PASS negative-add-unit
REJECT flip-kind: scope unit newuidmap is not a closure.tsv tu row
PASS negative-flip-kind
REJECT drop-target: targetUnits names aprintf, which target.tsv does not admit
PASS negative-drop-target
REJECT drop-scope: scope nss-atomics has 0 rows, expected exactly one
PASS negative-drop-scope
5 passed, 0 failed
PASS mode negative
```

**Historical recording.** The second invocation covers the expression and
statement witnesses:

```sh
bash tests/newuidmap/refinement/admission/run.sh \
  --witness --dumps "$HOME/r0-build2/admission" \
  --source "$HOME/shadow-src" --build "$HOME/r0-build2"
```

It prints `PASS axioms`, then 53 `PASS witness <row>` rows and the
expression driver's own `53 passed, 0 failed`; then the 36 statement rows,
`PASS init program`, the 18 `PASS init <unit>: globals=<n> strings=<m>` rows,
ending with `55 passed, 0 failed`; then `PASS mode witness`.

**The `--import` invocation.** It was not rerun in the D5 final gate. Its
displayed block carries the historical configured-build rows, except the
current `nss` row observed by direct `TypeRun.lean` over the recorded dumps and
NSS root:

```sh
bash tests/newuidmap/refinement/admission/run.sh \
  --import --dumps "$HOME/r0-build2/admission" \
  --source "$HOME/shadow-src" --build "$HOME/r0-build2"
```

```text
PASS axioms
PASS type newuidmap: functions=6 globals=1 expressions=245 statements=99
PASS type get_pid: functions=11 globals=0 expressions=582 statements=156
PASS type getdef: functions=21 globals=4 expressions=1256 statements=340
PASS type idmapping: functions=15 globals=0 expressions=813 statements=288
PASS type fprintf: functions=2 globals=0 expressions=44 statements=21
PASS type myname: functions=1 globals=0 expressions=28 statements=14
PASS type pwmem: functions=7 globals=0 expressions=168 statements=81
PASS type shadowlog: functions=4 globals=2 expressions=23 statements=12
PASS type seprintf: functions=4 globals=0 expressions=70 statements=36
PASS type stprintf: functions=2 globals=0 expressions=34 statements=19
PASS type subordinateio: functions=61 globals=3 expressions=2300 statements=821
PASS type write_full: functions=1 globals=0 expressions=27 statements=15
PASS type xgetpwnam: functions=5 globals=0 expressions=148 statements=77
PASS type xgetpwuid: functions=5 globals=0 expressions=148 statements=77
PASS type commonio: functions=49 globals=2 expressions=2483 statements=958
PASS type open: functions=2 globals=0 expressions=17 statements=5
PASS type nss: functions=13 globals=3 expressions=372 statements=194
PASS type aprintf: functions=5 globals=0 expressions=76 statements=43
PASS refuse-pointer-depth-3
PASS refuse-false-static-assert
PASS refuse-unknown-identifier
PASS refuse-opaque-member
PASS refuse-union
PASS refuse-asm
25 passed, 0 failed
PASS import-deterministic
PASS mode import
```

The historical configured-build run printed the `nss` row with `globals=0`;
D2a's typed-zero tentative-global allocation moved the `nss` file-scope
tentative globals into `typed.globals`, and the current direct `TypeRun.lean`
row is the `globals=3` row displayed above.

The fourth invocation checks this section and was part of the D5 final gate:

```sh
bash tests/newuidmap/refinement/admission/run.sh --docs
```

```text
PASS axioms
PASS docs-page
PASS docs-tokens
2 passed, 0 failed
PASS mode docs
```

The gate prints no combined total: each driver prints its own `N passed, M
failed`, and each selected mode adds one `PASS mode <m>` or `FAIL mode <m>`
line. A check whose expectation does not hold prints `FAIL <row>: <detail>`
and fails its mode; the five negative controls print `REJECT <control>` with
the detail before their `PASS negative-<control>` line.

### 14.11 Limits

This admission does not claim any compiler, binary, ABI, linker or
machine-code correspondence. The executor runs the typed IR and link-time
initialization, not native code. An end-to-end `main` with environment inputs
is R6's pilot flow, and the numeric-name regime recorded in the scope table is
R7's environment layer. There is no
kernel application of a mapping, no NSS plugin semantics, no `commonio` store
equality beyond the write request, and no portability claim: widths, offsets,
tool versions and every digest are observations of one recording host and one
toolchain. No `newuidmap` runtime behaviour or mapping correctness is claimed.
