# The libc and syscall contract layer

## 1. Status and scope

This page records the contract layer over the libc and syscall surface the
pinned `newuidmap` program calls. The layer consists of six modules:

| Module | Contents |
|---|---|
| `Sealean/Semantics/ExternWorld.lean` | the process world, the descriptor table, errno, the effect vocabulary, the contract vocabulary, and the errno family |
| `Sealean/Semantics/ExternFd.lean` | the fd/file, passwd/group and allocation families |
| `Sealean/Semantics/ExternString.lean` | the string and format family |
| `Sealean/Semantics/ExternProcess.lean` | the process, dl, syslog, assert, compiler-builtin and `qsort` families |
| `Sealean/Semantics/ExternInventory.lean` | the 85-row symbol table, its structural theorems, and the emitted table |
| `Sealean/Semantics/ExternBridge.lean` | the world-preserving bridge to the existing extern step |

The layer is a specification, not a proof of libc. Each of the 85 symbols has a
contract: a computable precondition, a post relation, and a declared effect, all
stated over a process world rather than over a library implementation.
`Contract.Realized` (`Sealean/Semantics/ExternWorld.lean:604`) is the interface
predicate a consumer may assume for a returning contract; no theorem in this
layer establishes it, and the fail-stop contracts (`exit`, `abort`,
`__assert_fail`) are excluded from it.

Three boundaries are explicit:

- **No `Step` change.** No constructor or rule is added to the step semantics.
  The world-preserving subset is bridged to the existing `Step.extern`
  constructor; the effectful calls are specifications that the step semantics
  does not yet carry.
- **No library proof.** Every family law is a projection of the contract's own
  post relation. No law proves that a libc implementation computes the stated
  result.
- **No source-layer edit.** The registration of the table in
  `Sealean/C/Source` belongs to the later source-layer item; see section 2a.

The kernel-checked census is 99 theorems. Every one is `sorry`-free and names
only `propext`, `Classical.choice` and `Quot.sound`; four of them depend on no
axiom at all. The harness reported 99 reports, one per listed name, and no
`sorryAx`.

## 2. Inputs and counts

The frozen inputs are the admission tables of
`docs/planning/newuidmap-refinement-admission.md`:

| Input | Content | SHA-256 |
|---|---|---|
| `c/newuidmap/admission/calls.tsv` | 192 call rows: 101 `internal`, 83 `external`, 4 `indirect`, 4 `extern-project` | `a4b41daa2e2e5aea838504de2825b078fca78fe8cb6b069785d0a2767cb05cbb` |
| `c/newuidmap/admission/roles.tsv` | 85 symbol rows plus a header and comments | `19f9a371bc37cc406e041d6c58f0d81b5f5e23f6d92930cf1c42afd0ed5d1cb5` |
| `c/newuidmap/admission/target.tsv` | 227 rows; the four library rows are `libc.so.6`, `libdl.so.2`, `ld-linux-x86-64.so.2`, `libshadow.a` | `634ded1bdb7203e9e657284115fac244d7c7c28e679a711a6143066dbc475549` |
| `c/newuidmap/admission/unsupported.tsv` | 85 extern rows, closed by this layer | `f58252a7ebfe1af90e9030c5838030fef1628ada79bf91981ba0165833ec9e5e` |

The `extern-project` class holds four rows and two symbols:
`__builtin_c23_va_start` and `__builtin_va_end`. Each symbol appears twice
because each is declared by both `lib/io/fprintf.h` and
`lib/string/sprintf/stprintf.h`. Deduplicating the four rows by symbol leaves the two
compiler-builtin symbols. The external rows are 83 distinct symbols, so the
expected symbol set is `83 + 2 = 85`.

The role distribution of the 85 symbols is `roles.tsv`'s:

| Role | Count | Role | Count |
|---|---:|---|---:|
| fd/file | 27 | compiler-builtin | 2 |
| string/format | 23 | errno | 1 |
| process | 14 | syslog | 1 |
| passwd/group | 6 | assert | 1 |
| alloc | 5 | other | 1 |
| dl | 4 | getopt | 0 |
| | | time/random | 0 |

## 2a. The gap rows this layer closes, and the registration that follows

Four gap rows of the admission study belong to this layer:

| Gap row | `calls.tsv` side | Anchor |
|---|---|---|
| libc and syscall interface | 83 `external` rows plus 2 compiler-builtin symbols | `Sealean/C/Source/Typing.lean:473 def libSig` |
| file and descriptor state | the 27 `fd/file` rows | `Sealean/C/Source/Exec.lean:689 def externCallExec` |
| errno channel | the `errno` row (`__errno_location`) | `Sealean/C/Source/Syntax.lean:276 inductive SExpr` |
| passwd and group lookup | the 6 `passwd/group` rows | `Sealean/C/Source/Typing.lean:473 def libSig` |

The layer supplies the semantic contracts and the exported table. It does not
touch `Sealean/C/Source`; the admission registered the table there after R2, and
both parts of the registration below are in place:

- `libSig` (`Sealean/C/Source/Typing.lean:473`,
  `String → Option (List LibParam × STy)`) carries an entry for each of the 85
  spellings `Sym.toString` emits: the symbol's parameter kinds
  (`LibParam.objPtr`, `.size`, `.varargs`) and its result `STy`. The row's
  `role` and `arity` are table fields and do not fit this type.
- `externCallExec` (`Sealean/C/Source/Exec.lean:689`) evaluates the argument
  list against that entry as it does today, then routes a registered name to
  the row's `contract` in place of the uninterpreted `externExec name m vs`
  (`:696`); projecting the contract's world onto the execution's memory is
  R4's to define.

Each row of `rows` (`Sealean/Semantics/ExternInventory.lean:216`) is a
`SymbolSpec` of `sym`, `role`, `arity` and `contract`; the last is the object
the dispatch uses. That registration is not part of this layer and is not
claimed here.

## 3. The trusted interface

The frozen target names four libraries. This layer treats each as a trusted
runtime boundary:

| Library | Disposition | Reason |
|---|---|---|
| `libc.so.6` | trusted; contracts plus `Realized` | the program's ordinary library calls; the contracts state the observable results, not the implementation |
| `libdl.so.2` | trusted boundary | the four `dl*` calls are modeled as handle-table operations; the NSS plugin loaded through `dlopen` is not modeled |
| `ld-linux-x86-64.so.2` | trusted loader | program startup and symbol resolution are outside the model |
| `libshadow.a` | trusted static runtime | the shadow library's own code is part of the trusted closure, and its extern calls are the rows of this table |

The two compiler builtins are trusted to the compiler:

- `__builtin_c23_va_start` writes the caller's `va_list` object;
- `__builtin_va_end` clears it.

Both are modeled as calls with a writable 24-byte object at the named address
(`bufferWrites := [0]`); no value is returned.

The environment assumptions, each stated at the contract that uses it:

- **Filesystem.** `World.files` is a path-to-bytes function; `open`, `stat`,
  `access`, `link`, `unlink`, `rename`, `utime` and the `f*` metadata calls read
  and write through it. Path contents outside the modeled table are the
  environment's.
- **Passwd/group snapshot.** `World.passwd` and `World.group` are immutable
  lists read by the six lookups; NSS resolution is not modeled, and the
  snapshot does not change during a call.
- **Subid backends.** Only the file-backed path is modeled; the NSS branch and
  the plugin behind it are the environment's.
- **Credentials.** `World.creds` holds `uid`, `gid`, `euid`, `egid` and the
  login name; `seteuid` changes the effective id. The `syscall` call is the
  capability-set request, whose capability state is outside the world model.
- **Single thread.** The world has one descriptor table, one errno, one lock
  and one log; no concurrency is modeled.
- **Stable errno cell.** `__errno_location` returns one fixed pointer
  (`errnoPointer`, block `2 ^ 20`); the cell's value is `World.errno`.

### Assumed and observed

| Assumed | Observed |
|---|---|
| The runtime honours each returning contract (`Realized`). | The contract table's structure, the emitted spellings, the frozen role counts, and the equality of the emitted table with `calls.tsv`/`roles.tsv`. |
| NSS resolves the passwd/group snapshot before the call. | The found-row, absent-key and lock transitions, each with a concrete witness. |
| The filesystem supplies the bytes a read returns. | The requested prefix and the next line, the offset advances that follow them, the write splice and growth, and the stat record fields at their declared offsets. |
| The compiler writes the `va_list` object. | The `va_list` write and clear post. |
| One errno cell exists per thread. | The pointer's stability across two calls (`errnoLocation_stable`). The cell's value and the pointer are not tied at the step level; see section 7. |
| No call runs outside its precondition. | The precondition of every witness; a call outside it is assigned no post. |

## 4. The contract vocabulary

The vocabulary is in `Sealean/Semantics/ExternWorld.lean`:

- `World` (`:331`) is the process state: the caller heap `mem`, the descriptor
  table `fds`, the path table `files`, the stat table `stats`, `errno`, the
  passwd and group snapshots, `creds`, `pid`, `dlHandles`, the log stream
  `log`, the passwd `lock`, and `exitHandlers`.
- `FdTable` (`:119`) is `next` plus an entry list keyed by descriptor;
  `FdEntry` (`:108`) holds the path, the offset and the readable, writable,
  append and eof flags. `World.empty` (`:351`) is the default world and
  `World.heapOnly` (`:368`) projects a heap into it.
- `Effect` (`:289`) is the declared effect: `reads` and `writes` footprints,
  `bufferWrites` (argument indices whose pointed-to range the call writes), the
  `fd`, `alloc`, `db`, `creds` and `dl` tags, `fileGrowth`, `errno`, `log` and
  `noReturn`.
- `Contract` (`:590`) is `name`, `role`, `arity`, `pre` (a `Bool` function of
  the world and the argument list), `post` (a relation on the old world, the
  arguments, the new world and the value) and `effect`. `Core` (`:583`) is a
  family core from which `Core.toContract` builds a row's contract.
- `Realized` (`:604`) is the interface predicate a consumer may assume:
  `noReturn = false` and every call meeting the precondition has a value and a
  world satisfying the post. No theorem in this layer establishes it, and
  fail-stop contracts are excluded by the first conjunct.
- `WorldFrame` (`:609`) is the non-heap frame: all twelve non-heap fields are
  unchanged.
- `HeapFrame` (`:619`) is the **fixed-region** frame: `mem.next` is preserved
  and every cell outside `effect.writes` keeps its value. A range reached
  through a pointer argument is deliberately not in `writes`; it is named by
  `bufferWrites` and bounded by the contract's post.

Two consequences follow from that split:

- every row in the table declares `writes := Footprint.empty` in this layer;
  the fixed region is empty here, and all heap writes the table declares are
  argument buffers (`bufferWrites`) or allocation effects;
- `HeapFrame` alone therefore does not frame a caller buffer. The post
  relation states the buffer's bytes, and `bufferWrites` names which argument
  reaches them.

The declared `bufferWrites` values are: `read [1]`, `fstat [1]`, `stat [1]`,
`fgets [0]`, `getline [0,1]`, `getpwuid_r [1,3]`, `getpwnam_r [1,3]`,
`strcpy [0]`, `stpcpy [0]`, `memcpy [0]`, `bzero [0]`, `explicit_bzero [0]`,
`vsnprintf [0]`, `vasprintf [0]`, `sscanf [2]` (the pinned `%d` call site's
destination; the post states the conversion), `strsep [0]`, `qsort [0]`,
`va_start [0]`, `va_end [0]`. The readers declare `[]`.

## 5. The inventory table

The table is `Sealean.Extern.rows` (`ExternInventory.lean:216`): 85 rows, each a
`SymbolSpec` of symbol, role, argument shape and contract. The `#guard` facts in
`tests/newuidmap/refinement/extern/Check.lean` pin the length, the thirteen role
counts, the symbol and spelling distinctness, and the row/contract key
agreement; `rows_length`, `rows_symbols_nodup`, `rows_spellings_nodup`,
`row_spec` and `rows_wellformed` are the kernel theorems behind them.

`arity` is the minimum argument count; `(variadic)` marks the six call sites the
frozen text can pass more arguments to. The declared-effect column abbreviates
`Effect`: `fd=`, `grow`, `errno↑CODE` (failure sets that errno), `alloc=`,
`db=`, `creds=`, `dl=`, `log`, `noReturn`, `buf=[…]` (the `bufferWrites`
indices), `reads=`. A dash means the row declares `Effect.empty`.

| Symbol | Role | Min arity | Family | Declared effect |
|---|---|---|---|---|
| `__assert_fail` | assert | 4 | `ExternProcess` | noReturn |
| `__builtin_c23_va_start` | compiler-builtin | 2 | `ExternProcess` | buf=[0] |
| `__builtin_va_end` | compiler-builtin | 1 | `ExternProcess` | buf=[0] |
| `__errno_location` | errno | 0 | `ExternWorld` | reads=errnoCell |
| `abort` | process | 0 | `ExternProcess` | noReturn |
| `access` | fd/file | 2 | `ExternFd` | errno↑ENOENT |
| `atexit` | process | 1 | `ExternProcess` | — |
| `bzero` | string/format | 2 | `ExternString` | buf=[0] |
| `calloc` | alloc | 2 | `ExternFd` | errno↑ENOMEM; alloc=zeroed |
| `close` | fd/file | 1 | `ExternFd` | fd=closeTarget; errno↑EBADF |
| `dlclose` | dl | 1 | `ExternProcess` | errno↑EINVAL; dl=handle |
| `dlerror` | dl | 0 | `ExternProcess` | dl=error |
| `dlopen` | dl | 2 | `ExternProcess` | errno↑ENOENT; dl=handle |
| `dlsym` | dl | 2 | `ExternProcess` | errno↑ENOENT; dl=symbol |
| `exit` | process | 1 | `ExternProcess` | noReturn |
| `explicit_bzero` | string/format | 2 | `ExternString` | buf=[0] |
| `fchmod` | fd/file | 2 | `ExternFd` | errno↑EBADF |
| `fchown` | fd/file | 3 | `ExternFd` | errno↑EPERM |
| `fclose` | fd/file | 1 | `ExternFd` | fd=closeTarget; errno↑EBADF |
| `fdatasync` | fd/file | 1 | `ExternFd` | errno↑EBADF |
| `fdopen` | fd/file | 2 | `ExternFd` | fd=streamWrap; errno↑EBADF |
| `ferror` | fd/file | 1 | `ExternFd` | — |
| `fflush` | fd/file | 1 | `ExternFd` | errno↑EBADF |
| `fgets` | fd/file | 3 | `ExternFd` | fd=readPrefix; buf=[0] |
| `fileno` | fd/file | 1 | `ExternFd` | errno↑EBADF |
| `fopen` | fd/file | 2 | `ExternFd` | fd=openFresh; errno↑ENOENT |
| `fprintf` | string/format | 2 (variadic) | `ExternString` | grow |
| `fputs` | string/format | 2 | `ExternString` | grow |
| `free` | alloc | 1 | `ExternFd` | alloc=release |
| `fseek` | fd/file | 3 | `ExternFd` | fd=readPrefix; errno↑EINVAL |
| `fstat` | fd/file | 2 | `ExternFd` | fd=statRecord; errno↑EBADF; buf=[1] |
| `fsync` | fd/file | 1 | `ExternFd` | errno↑EBADF |
| `getc` | fd/file | 1 | `ExternFd` | fd=readPrefix |
| `geteuid` | process | 0 | `ExternProcess` | creds=read |
| `getgid` | process | 0 | `ExternProcess` | creds=read |
| `getline` | fd/file | 3 | `ExternFd` | fd=readPrefix; errno↑ENOMEM; alloc=fresh; buf=[0,1] |
| `getlogin` | process | 0 | `ExternProcess` | creds=read |
| `getpid` | process | 0 | `ExternProcess` | — |
| `getpwnam` | passwd/group | 1 | `ExternFd` | errno↑ENOENT; db=static |
| `getpwnam_r` | passwd/group | 4 | `ExternFd` | errno↑ENOENT; db=result; buf=[1,3] |
| `getpwuid` | passwd/group | 1 | `ExternFd` | errno↑ENOENT; db=static |
| `getpwuid_r` | passwd/group | 4 | `ExternFd` | errno↑ENOENT; db=result; buf=[1,3] |
| `getuid` | process | 0 | `ExternProcess` | creds=read |
| `kill` | process | 2 | `ExternProcess` | errno↑EPERM |
| `lckpwdf` | passwd/group | 0 | `ExternFd` | errno↑EAGAIN; db=lock |
| `link` | fd/file | 2 | `ExternFd` | fd=pathChange; errno↑ENOENT |
| `malloc` | alloc | 1 | `ExternFd` | errno↑ENOMEM; alloc=fresh |
| `memcpy` | string/format | 3 | `ExternString` | buf=[0] |
| `mkostemp` | fd/file | 2 | `ExternFd` | fd=openFresh; errno↑EEXIST |
| `open` | fd/file | 3 | `ExternFd` | fd=openFresh; errno↑ENOENT |
| `prctl` | process | 1 (variadic) | `ExternProcess` | errno↑EINVAL |
| `printf` | string/format | 1 (variadic) | `ExternString` | grow |
| `putc` | fd/file | 2 | `ExternFd` | fd=writePrefix; grow; errno↑EBADF |
| `qsort` | other | 4 | `ExternProcess` | buf=[0] |
| `read` | fd/file | 3 | `ExternFd` | fd=readPrefix; errno↑EBADF; buf=[1] |
| `reallocarray` | alloc | 3 | `ExternFd` | errno↑ENOMEM; alloc=prefix |
| `rename` | fd/file | 2 | `ExternFd` | fd=pathChange; errno↑ENOENT |
| `seteuid` | process | 1 | `ExternProcess` | errno↑EPERM; creds=change |
| `sleep` | process | 1 | `ExternProcess` | — |
| `sscanf` | string/format | 3 | `ExternString` | buf=[2] |
| `stat` | fd/file | 2 | `ExternFd` | fd=statRecord; errno↑ENOENT; buf=[1] |
| `stpcpy` | string/format | 2 | `ExternString` | buf=[0] |
| `strcasecmp` | string/format | 2 | `ExternString` | — |
| `strchr` | string/format | 2 | `ExternString` | — |
| `strcmp` | string/format | 2 | `ExternString` | — |
| `strcpy` | string/format | 2 | `ExternString` | buf=[0] |
| `strdup` | alloc | 1 | `ExternFd` | errno↑ENOMEM; alloc=fresh |
| `strerror` | string/format | 1 | `ExternString` | — |
| `strlen` | string/format | 1 | `ExternString` | — |
| `strncasecmp` | string/format | 3 | `ExternString` | — |
| `strncmp` | string/format | 3 | `ExternString` | — |
| `strsep` | string/format | 2 | `ExternString` | buf=[0] |
| `strspn` | string/format | 2 | `ExternString` | — |
| `strtoimax` | string/format | 3 | `ExternString` | errno↑ERANGE |
| `strtoumax` | string/format | 3 | `ExternString` | errno↑ERANGE |
| `syscall` | process | 3 | `ExternProcess` | errno↑EPERM |
| `syslog` | syslog | 2 (variadic) | `ExternProcess` | log |
| `ulckpwdf` | passwd/group | 0 | `ExternFd` | errno↑EPERM; db=lock |
| `unlink` | fd/file | 1 | `ExternFd` | fd=pathChange; errno↑ENOENT |
| `usleep` | process | 1 | `ExternProcess` | — |
| `utime` | fd/file | 2 | `ExternFd` | errno↑ENOENT |
| `vasprintf` | string/format | 3 | `ExternString` | errno↑ENOMEM; alloc=fresh; buf=[0] |
| `vfprintf` | string/format | 3 | `ExternString` | grow |
| `vsnprintf` | string/format | 4 | `ExternString` | buf=[0] |
| `write` | fd/file | 3 | `ExternFd` | fd=writePrefix; grow; errno↑EIO |

## 5a. The contract table interface

The exported surface is three names in `Sealean.Extern`:

- `rows` (`ExternInventory.lean:216`) — the 85-row table;
- `row_spec` (`:326`) — for every row of `rows`, the contract's `name` equals
  the row's `Sym.toString`, and the contract's `role` and `arity` equal the
  row's;
- `emitTable` (`:385`) — the table rendered as one
  `TABLE<TAB>symbol<TAB>role` line per row.

Two consumers depend on them:

- the comparison script `tests/newuidmap/refinement/extern/inventory-check.sh`,
  which reads `emitTable`'s output and compares it with `calls.tsv` and
  `roles.tsv`;
- the source-layer registration that follows, which reads `rows` for the 85
  `libSig` entries (parameter kinds and result type per spelling) and uses each
  row's `contract` as the `externCallExec` dispatch target.

What may not change without updating a consumer: the symbol set (the 85
spellings), each row's `role`, `arity` and `contract`, and the emitted
`TABLE<TAB>symbol<TAB>role` format. A role or arity change is a change to the
row and to `row_spec`; a spelling change is a change to `Sym.toString`, the
role table and the comparator's expected set.

The evidence is a composition, and neither half alone is the equality:

- `rows_length`, `rows_symbols_nodup`, `rows_spellings_nodup`, `role_counts`,
  `row_spec` and `rows_wellformed` are kernel facts about the Lean table;
- `inventory-check.sh` is the executable comparison of the emitted table with
  the frozen `calls.tsv` and `roles.tsv`.

The comparison is not a kernel theorem, and the kernel facts do not by
themselves say that the table matches the frozen files.

## 6. Per-role family contracts

Each family is one module section. The laws named in each section project the
family's post relation (`unfold … ; rcases`), so a law is the contract, not a
libc proof.

### fd/file (27 symbols, `ExternFd`)

- **Precondition.** A well-formed world; a live descriptor for the descriptor
  calls and an existing path for the path calls; caller buffers in bounds and
  writable; offsets within the file; supported flags. `fgets` additionally
  requires `n ≥ 2`, so a non-empty line always fits beside its NUL.
- **Postcondition.** Per operation: a fresh descriptor at offset 0 with the heap
  unchanged (`open`), a fresh descriptor (`fopen`, `mkostemp`), the descriptor
  removed (`close`, `fclose`), the requested prefix stored with the offset
  advanced and eof set at end of file (`read`), the byte at the offset with the
  offset advanced by one and `-1` at end of file with the world unchanged
  (`getc`), the next at most `n - 1`
  bytes written with a NUL, the offset advanced by their length and eof set at
  exhaustion (`fgets`), the next line allocated with its base and size stored
  and the offset advanced by its length (`getline`), the write splice with zero
  fill and growth
  (`write`, `putc`, the stream appends), the stat row's ids at their offsets
  (`fstat`, `stat`), the path table changed (`link`, `unlink`, `rename`,
  `mkostemp`), the stat table updated (`fchmod`'s mode, `fchown`'s ids), a
  success-only metadata result (`access`, `utime`), or the handle wrapped,
  queried, or set to the requested position (`fdopen`, `fileno`, `fflush`,
  `ferror`, `fseek`).
- **Effect.** `fd` tags `openFresh`, `closeTarget`, `readPrefix`,
  `writePrefix`, `statRecord`, `pathChange`, `streamWrap`; `fileGrowth` on the
  writers; `bufferWrites` `read [1]`, `fstat [1]`, `stat [1]`, `fgets [0]`,
  `getline [0,1]`. The single-code `errno` tag names the primary failure
  (`open`: `ENOENT`); where the post names a larger set (`open`: `ENOENT` or
  `EACCES`), the declaration is narrower than the post by design and the post
  is authoritative. For `read`, `write` and `putc` the post names exactly the
  declared code (`EBADF`, `EIO`, `EBADF`). `fgets` declares no errno at all:
  its only failure is end of file, which changes nothing.
- **Failure.** The named errno in the table (`EBADF`, `ENOENT`, `EACCES`,
  `EIO`, `EINVAL`, `EPERM`, `EEXIST`) and `failedFrom`: the heap and every
  non-heap field except `errno` are unchanged (`failedFrom`,
  `ExternWorld.lean:565`). `fgets`'s end-of-file result and `getline`'s
  end-of-file result are the exceptions: each returns its failure value with
  the world unchanged and no errno set. `getline` also has the `ENOMEM`
  alternative beside it.
- **Laws.** `open_laws`, `close_laws`, `read_laws`, `write_laws`,
  `fstat_laws`, `fopen_laws`, `fdopen_laws`, `fileno_laws`, `fclose_laws`,
  `fflush_laws`, `ferror_laws`, `getc_laws`, `putc_laws`, `fgets_laws`,
  `getline_laws`, `fseek_laws`, `stdio_laws`, `access_laws`, `link_laws`,
  `unlink_laws`, `rename_laws`, `utime_laws`, `fchmod_laws`, `fchown_laws`,
  `mkostemp_laws`, `path_laws`.

The stat record is 144 bytes, with `st_uid` at offset 28 and `st_gid` at
offset 32 (`statUidOff`, `statGidOff`, `statSize` in `ExternFd.lean:64-68`).
Those are the offsets the admission study's stat model uses, so the two layers
agree. The `fstat` and `stat` posts add the complement frame inside the record
block (bytes outside the two four-byte fields are unchanged) and across every
other block. `fstat_laws` projects the `fstat` post; `stat`'s post is stated in
the same section and carried by its row, with no separate projection theorem.

The `getline` post is the one allocation in this family. Its core docstring
states the residual gap verbatim:

> the two caller cells are bound at the call site, and every block other than
> the allocated one is not framed by this contract; the frame is a later
> refinement obligation.

The post itself does state the allocated block's effect:
`w'.mem.blocks blk = some (stringBlock line)`, with `blk = w.mem.next`,
`w'.mem.next = blk + 1`, the line's bytes and NUL, and the caller pointer cell
holding `blk`. `bufferWrites` names both caller cells (`[0,1]`), and the post
states their contents (`memPtrAt` for the pointer cell, `memU64At` for the size
cell). The success branch reads the file's next line — the bytes through the
first newline inclusive, or the remainder at end of file — and advances the
offset by that line's length. The post has two failure alternatives: `-1` at
end of file with the world unchanged and no errno set, and `-1` with `ENOMEM`,
the errno the effect declares.

`fgets` is the bounded variant of the same read: its success branch writes the
file's next at most `n - 1` bytes, cutting after the terminating newline when
one occurs within that bound, with a NUL, advances the offset by the line's
length, and sets eof when the file is exhausted. Its precondition requires
`n ≥ 2`, so a call that is not at end of file always has a non-empty line and
therefore a post; at end of file the result is null with the world unchanged.

`fseek` sets the entry's offset to `pos` for `SEEK_SET`, to the entry's current
offset plus `pos` for `SEEK_CUR`, and to the file's length plus `pos` for
  `SEEK_END`; any other whence is the `EINVAL` alternative. The pinned call sites
  in `commonio.c` are `while (getline(&buf, &buflen, db->fp) != -1)` for the entry
  read loop and `fseek(fp, 0, SEEK_SET)` before the copy loop, an absolute seek
  to byte `0`. `fgets`'s pinned site is `lib/getdef.c:559`,
  `while (fgets_a(buf, fp) != NULL)`, where `fgets_a(buf, fp)` is
  `fgets(buf, countof(buf), fp)`, so its size argument is the buffer's own
  extent.

### string/format (23 symbols, `ExternString`)

- **Precondition.** C strings via `CStringAt` (bytes then NUL) or bounded byte
  lists; writable destinations in bounds; a non-null destination buffer, with
  `vsnprintf`'s `size = 0` a no-write case; a format descriptor; the
  `fprintf`/`vfprintf` handle's descriptor live and `vfprintf`'s 24-byte
  `va_list` object readable; base `10` for `strto*`, the literal the
  pinned call sites pass; writable output pointers.
- **Postcondition.** The length (`strlen`), the comparison sign (`strcmp`,
  `strncmp`, `strcasecmp`, `strncasecmp`), the found pointer (`strchr`), the
  span (`strspn`), the split pointer (`strsep`), the destination bytes and NUL
  (`strcpy`, `stpcpy`), the copied bytes (`memcpy`), the zeroed destination
  (`bzero`, `explicit_bzero`), the base-10 decimal value
  with `*endp` and `ERANGE` (`strtoimax`, `strtoumax`), the `%d` destination
  cell and return count of the pinned `sscanf` call site, the returned length
  and the fitting NUL-terminated prefix of one rendering (`vsnprintf`,
  `vasprintf`), the returned length and the one rendering's bytes spliced into
  the stream at the descriptor's offset (`printf`, `fprintf`, `vfprintf`), the
  appended input string and the `0` result (`fputs`), and the stable static
  message pointer with the world unchanged (`strerror`). For the five
  rendering calls the rendering itself is the runtime's, a trusted assumption,
  and no relation between it and the format or the `va_list` is claimed; the
  stream calls state an append of the rendered bytes and no NUL termination;
  `strerror` specifies the pointer and leaves the message text to the runtime.
- **Effect.** `bufferWrites` `strcpy [0]`, `stpcpy [0]`, `memcpy [0]`,
  `bzero [0]`, `explicit_bzero [0]`, `vsnprintf [0]`, `vasprintf [0]`,
  `sscanf [2]`, `strsep [0]`; `fileGrowth` on the stream appends; `alloc=fresh`
  on `vasprintf`; `errno↑ERANGE` on `strto*`, `errno↑ENOMEM` on `vasprintf`.
- **Laws.** `strlen_length`, `strcmp_laws`, `strcpy_laws`,
  `strchr_spn_laws`, `memcpy_laws`, `strto_laws`, `sscanf_laws`,
  `format_laws`.

`vsnprintf`'s precondition requires a non-null buffer — the pinned call sites
always pass one — and admits `size = 0` as the no-write case, so every call
meeting it has a post. Its post states the return value is the length of one
rendering; when
`size > 0` the buffer holds that rendering's NUL-terminated prefix that fits and
nothing beyond `size`. The rendering is unconstrained by the format and the
`va_list`: it is the runtime's, a trusted assumption. `vasprintf` allocates a
fresh block and stores its base in the caller's pointer.

`sscanf`'s contract is the observed `sscanf(owner, "%d", &owner_uid)` call: the
format is exactly `%d`, and the post writes the parsed signed 32-bit value of
the input's optional `-` plus at least one decimal digit to a writable four-byte
cell with result `1`, leaving every other cell and process field unchanged, or
reports `0` with no digit and no write. Another format or argument binding is a
later refinement obligation.

`strtoimax`/`strtoumax` state the base-10 decimal instance of the parse, with
the end pointer at the first unparsed byte; another base or a negative sign is
a per-call-site obligation this contract does not model. `strto_laws` carries
that end pointer: its conclusion binds the arguments and source string and
requires `memPtrAt w'.mem eb eo (.ptr b (o + cnt))`, so `*endp` names the first
unparsed byte.

### process (14 symbols, `ExternProcess`)

- **Precondition.** A well-formed world; a supported operation; a valid signal
  or pid where applicable.
- **Postcondition.** The credential value (`getuid`, `geteuid`, `getgid`,
  `getlogin`, `getpid`), the effective-id change or `EPERM` (`seteuid`), the
  `prctl` and `kill` results, no modeled clock change (`sleep`, `usleep`), the
  pinned capset request's result, the appended exit handler (`atexit`), and
  fail-stop for `exit`, `abort` and `__assert_fail`.
- **Effect.** `creds=read` on the readers, `creds=change` on `seteuid`,
  `noReturn` on the three fail-stop calls, `errno↑` codes as in the table.
- **Laws.** `credential_laws`, `fail_stop_laws`, `atexit_laws`, `time_laws`,
  `syscall_laws`.

The `syscall` contract is the observed call site
`syscall(SYS_capset, hdrp, datap)`, with the number pinned to x86-64
`__NR_capset` (126); the fixture exercises it and the modeled world is
unchanged on success. The capability state is outside the world model: the N5
layer excludes the capability transition, so the effect declares no credential
change.

### passwd/group (6 symbols, `ExternFd`)

- **Precondition.** A well-formed world; an immutable snapshot; a writable
  result cell and record buffer; the lock state for the lock calls. The static
  lookups additionally require the distinguished static record block to be
  live, wholly writable, and large enough for every snapshot row's record;
  `wellFormedB` does not pin that block, so the requirement is a separate
  conjunct (`passwdStaticRoomB`).
- **Postcondition.** The found row in the caller buffer with status `0`; an
  absent key with `ENOENT`; a short buffer with `ERANGE`; the static-record
  variant returns a pointer into a reused block and states the matched row's
  record written into it in the same layout, with the heap's next identity
  kept and every other block framed; the lock acquired or released. The
  snapshot is unchanged in every case. The static lookup writes the record's
  fields into the reused block; every other block is unchanged, and cells of
  the static block outside the record are not framed by the post.
  The record is the `pw_name` pointer at the record's offset `0`, the name
  bytes and NUL at offset 32, and `pw_uid`/`pw_gid` at offsets 16 and 20; the
  `_r` buffer bound covers the record's fixed 32-byte part plus the name and
  its NUL.
- **Effect.** `db=static` on `getpwnam`/`getpwuid`, `db=result` on the `_r`
  variants, `db=lock` on `lckpwdf`/`ulckpwdf`; `bufferWrites [1,3]` on the `_r`
  lookups; `errno↑ENOENT`, `errno↑EAGAIN`, `errno↑EPERM`. The single-code
  `errno` tag names the primary failure (`ENOENT` on the lookups); the `_r`
  posts also name `ERANGE`, so the declaration is narrower than the post by
  design, and the post is authoritative.
- **Laws.** `passwd_lookup_laws`, `passwd_lock_laws`.

### alloc (5 symbols, `ExternFd`)

- **Precondition.** A non-negative size or count within bounds; a live base
  pointer for `free` and `reallocarray`; a fresh next identity.
- **Postcondition.** A fresh block with its extent (`malloc`), the zeroed bytes
  (`calloc`), the copied prefix with the old block released
  (`reallocarray`), the release without heap corruption (`free`), or the copy
  with its NUL (`strdup`); on failure a null result with `ENOMEM` for the
  allocating calls and the old heap unchanged. `free` has no failure
  alternative: its precondition requires a live block, so the contract is the
  release only.
- **Effect.** `alloc=fresh`, `alloc=zeroed`, `alloc=prefix`, `alloc=release`;
  `errno↑ENOMEM`.
- **Laws.** `malloc_laws`, `calloc_laws`, `realloc_laws`, `free_laws`,
  `strdup_laws`.

Allocation contracts do not satisfy `HeapFrame`: the next identity advances.
Each law states its own frame instead.

### dl (4 symbols, `ExternProcess`)

- **Precondition.** A well-formed world; a valid handle for `dlsym` and
  `dlclose`.
- **Postcondition.** A handle appended or removed, a symbol address or null, a
  last-error string cleared by `dlerror`; `errno↑ENOENT` or `errno↑EINVAL`.
- **Effect.** `dl=handle`, `dl=symbol`, `dl=error`.
- **Law.** `dl_laws`.

The NSS plugin the program loads is a trusted environment boundary; no plugin
semantics are modeled.

### compiler-builtin (2 symbols, `ExternProcess`)

- **Precondition.** A writable 24-byte `va_list` object at the named address.
- **Postcondition.** `va_start` initializes the list; `va_end` clears it; no
  value is returned.
- **Effect.** `bufferWrites [0]`.
- **Law.** `builtin_laws`.

### errno (1 symbol, `ExternWorld`)

- **Precondition.** A well-formed world and no arguments.
- **Postcondition.** The stable errno-cell pointer `errnoPointer`; the world is
  unchanged.
- **Effect.** `reads` the errno cell; no write and no errno change.
- **Laws.** `errnoLocation_stable`, plus `World.empty_wellFormed`.

### syslog (1 symbol, `ExternProcess`)

- **Precondition.** A format descriptor and message arguments.
- **Postcondition.** One record appended to `World.log`; no value.
- **Effect.** `log`.
- **Law.** `syslog_laws`.

The log is an append-only list; no daemon or socket semantics are claimed.

### assert (1 symbol, `ExternProcess`)

- **Precondition.** Reached only on a failed assertion.
- **Postcondition.** `post := False`; `noReturn := true`.
- **Law.** `fail_stop_laws`.

### other (`qsort`, 1 symbol, `ExternProcess`)

- **Precondition.** A non-zero array pointer, a non-zero comparator pointer, a
  non-negative element count and element size, and an in-bounds writable array
  of `count * size` bytes.
- **Postcondition.** The bytes in the buffer are a permutation of the input
  bytes (`multisetEqB`) with the same length; orderedness is by the call site's
  comparator, a function pointer outside this layer, and the comparator is not
  constrained by the post. The comparator-determined order is an object-model
  item, deferred.
- **Effect.** `bufferWrites [0]`.
- **Law.** `qsort_laws`.

### getopt (0 symbols) and time/random (0 symbols)

Both families are empty in the frozen inventory. `getopt_empty`,
`time_random_empty` and the two zero role counts state it; `group_calls_empty`
states that the passwd/group role contains no group lookup.

## 7. Failure and errno observations

Every returning contract that fails on a named errno has a failure alternative
with that `Errno`, and its world is `failedFrom w e w'`: the heap and all
non-heap fields except `errno` are unchanged. `fgets`'s end-of-file result and
`getline`'s end-of-file result are returning failures that instead leave the
world unchanged and set no errno. The observed codes:

| Code | Calls |
|---|---|
| `ENOENT` | `open`, `fopen`, `stat`, `access`, `link`, `unlink`, `rename`, `utime`, `dlopen`, `dlsym`, `getpwnam`, `getpwnam_r`, `getpwuid`, `getpwuid_r` |
| `EACCES` | `open` |
| `EBADF` | `close`, `fclose`, `read`, `fstat`, `fflush`, `fdopen`, `fileno`, `fsync`, `fdatasync`, `putc`, `fchmod` |
| `EIO` | `write` |
| `EINVAL` | `fseek`, `dlclose`, `prctl` |
| `EPERM` | `kill`, `seteuid`, `fchown`, `syscall`, `ulckpwdf` |
| `EAGAIN` | `lckpwdf` |
| `EEXIST` | `mkostemp` |
| `ENOMEM` | `malloc`, `calloc`, `reallocarray`, `strdup`, `vasprintf`, `getline` |
| `ERANGE` | `strtoimax`, `strtoumax`, `getpwuid_r`, `getpwnam_r` |

A contract's effect carries one `ErrnoPolicy` code. Where the post admits more
than one errno code (`open`: `ENOENT`/`EACCES`; `getpwuid_r`/`getpwnam_r`:
`ENOENT`/`ERANGE`), the tag names the primary failure, the post names the full
set, and the post is authoritative. For `read`, `write` and `putc` the post
names exactly the code the effect declares. `getline`'s effect names `ENOMEM`
beside its no-errno end-of-file alternative, and `fgets` declares no code.

Three contracts are fail-stop: `exit`, `abort` and `__assert_fail` have
`noReturn := true`, `post := False`, and are excluded from `Realized`. They
model the program's error path and are not modeled as returning calls.

**Out of contract.** A call whose arguments do not meet the precondition has no
post. The layer assigns it no result and no world; the step-level treatment of
such a call is the existing extern rule's, not a contract of this layer.

**The errno cell.** `__errno_location` returns one fixed pointer; the pointer is
stable across calls (`errnoLocation_stable`), and the cell's value is
`World.errno`. The pointer and the cell value are not tied at the step level in
this layer: the contracts read and write `World.errno`, and the pointer identity
is the observable the program stores.

## 8. Consequence laws

Each law is the projection of its family's post relation. The observable each
establishes:

| Law | Observable |
|---|---|
| `open_laws` | the returned descriptor was not live, sits at offset 0, and the file bytes and heap are unchanged; on failure the table, files and heap are unchanged with `ENOENT` or `EACCES` |
| `close_laws` | exactly the named descriptor is removed and the other entries are unchanged |
| `read_laws` | the returned count, the buffer holding the file prefix, the target entry's offset advanced by the count and eof set at end of file, and the unchanged file table; on failure the heap, the descriptor table and the file table are unchanged with `EBADF`; the post additionally states the exact heap write, `w'.mem = memWriteBytes w.mem b o bytes` |
| `write_laws` | the file becomes the old bytes with the written bytes at the offset (zero-filling a gap), the offset advances, and the descriptor entries are unchanged; on failure those tables are unchanged with `EIO` |
| `fstat_laws` | the two ids are at offsets 28 and 32 of a 144-byte record, and the descriptor and file tables are unchanged; the post additionally states the complement frame inside the record block and across the other blocks |
| `stdio_laws` | the `FILE*` handle is a view of a raw descriptor: `fileno` reads it, `fclose` closes it, and `getc`/`putc` advance it |
| `fgets_laws`, `getline_laws`, `fseek_laws` | the next line written with its NUL and the offset advanced by its length; the next line allocated with its base and size stored; the entry set to the position the whence selects |
| `access_laws`, `link_laws`, `unlink_laws`, `rename_laws`, `utime_laws`, `fchmod_laws`, `fchown_laws`, `mkostemp_laws` | each path call's path-table or stat-table change, its success-only metadata result, and its named failure |
| `path_laws` | the `unlink` removal and the `mkostemp` fresh descriptor as one projection of the path family |
| `malloc_laws`, `calloc_laws`, `realloc_laws`, `free_laws`, `strdup_laws` | a fresh block and extent, zeroed bytes, the preserved prefix with the old block released, the release without corruption, the copied string with its NUL |
| `passwd_lookup_laws` | the found row at status 0 — written into the caller buffer for the `_r` forms and into the reused static block for `getpwnam`/`getpwuid`, with the other blocks framed — the absent key at `ENOENT`, the short buffer at `ERANGE`, and the unchanged snapshot |
| `passwd_lock_laws` | the lock acquired or released, with the failure alternative |
| `strlen_length` | the result is the first-NUL index and the memory is unchanged |
| `strcmp_laws`, `strcpy_laws`, `strchr_spn_laws`, `memcpy_laws` | the comparison sign, the copied bytes and NUL, the found pointer, the span, the split pointer, and the destination footprint |
| `strto_laws`, `sscanf_laws` | the arguments and source string, the base-10 parsed value, the end pointer written at `*endp`, `ERANGE`, the `%d` destination and result |
| `format_laws` | `vsnprintf`'s returned length with the file table unchanged, and `printf`'s returned length with the heap unchanged or its `-1` result; the fitting prefix, the allocated `vasprintf` rendering and the stream append are the posts' |
| `credential_laws`, `atexit_laws`, `time_laws`, `syscall_laws` | the credential value, the effective-id change, the appended handler, the unchanged clock, the capset request's result |
| `fail_stop_laws` | the three fail-stop contracts have no returning post |
| `dl_laws`, `syslog_laws`, `qsort_laws`, `builtin_laws` | the handle/address/error results, the appended log record, the permutation with the array's extent, the `va_list` write and clear |
| `World.empty_wellFormed`, `errnoLocation_stable` | the world invariant is inhabited; the errno pointer is stable |
| `rows_*`, `row_spec`, `role_counts`, `getopt_empty`, `time_random_empty`, `group_calls_empty` | the table's structure and the frozen role distribution |

## 9. Non-vacuity witnesses

Every family has at least one concrete world, argument list and result. The
witnesses are theorems, so their posts are checked, and the check file's
`#guard` facts run each precondition:

| Family | Fixture | Call | Result |
|---|---|---|---|
| errno | `World.empty` | `__errno_location()` | `errnoPointer`, world unchanged |
| fd/file open | `openWitnessWorld` (`/etc/subuid` holds `abc`) | `open("/etc/subuid", 0, 0)` | descriptor 3 at offset 0 |
| fd/file close | `fd3World` | `close(3)` | descriptor 3 removed |
| fd/file read | `readWitnessWorld` (`abc`, two-byte buffer) | `read(3, buf, 2)` | `2`, buffer `ab`, offset 2 |
| fd/file write | `writeWitnessWorld` (empty file) | `write(3, "abc", 3)` | `3`, file `abc`, offset 3 |
| fd/file fstat | `fstatWitnessWorld` (`(1000, 1000)`) | `fstat(3, rec)` | `0`, ids at 28 and 32 |
| stdio | `fd3World` | `fileno(handle 3)`; `fclose(handle 3)` | `3`; descriptor 3 removed |
| path | `openWitnessWorld` | `unlink("/etc/subuid")`; `mkostemp(...)` | path emptied; fresh descriptor |
| passwd found | `passwdWitnessWorld` (alice, 1000) | `getpwuid_r(1000, …)` | status `0` and alice's record |
| passwd absent | `passwdAbsentWorld` | `getpwuid_r(42, …)` | `ENOENT`, null result |
| passwd lock | `World.empty` | `lckpwdf()`; `ulckpwdf()` | lock set; lock cleared |
| alloc | `World.heapOnly Mem.empty` | `malloc(4)`; `calloc(2,2)` | block 1 size 4; four zero bytes |
| alloc release | a two-byte block; a four-byte block | `reallocarray(p,3,1)`; `free(p)` | fresh three-byte block with prefix; block 1 released, `next` kept |
| alloc copy | `heapWithString "alice"` | `strdup("alice")` | six-byte block `alice\0` |
| string | `strWorld` (`alice`), `strBufWorld` | `strlen`; `strcmp`; `strcpy` | `5`; `0`; `alice\0` |
| string parse | `strPtrWorld "1000"` | `strtoumax("1000", …, 10)` | `1000`, end pointer at 4 |
| string range | `strPtrWorld` of twenty nines | `strtoumax(…, 10)` | `ERANGE`, saturated value |
| format | `strBufWorld "alice"` | `vsnprintf(buf, 4, "%s", "alice")` | `5`, buffer `ali\0` |
| sscanf | `strScanfWorld "1000" "%d"` | `sscanf` | `1` assignment, `1000` in the cell |
| process | `credWorld` (1000/1000) | `getuid()` | `1000` |
| process fail-stop | `World.empty` | `exit(1)` | `noReturn`, no post state |
| process exit handler | `World.empty` | `atexit(f)` | handler list `[1]`, result `0` |
| time | `World.empty` | `sleep(1)` | `0`, world unchanged |
| dl | `World.empty` | `dlopen(…, 1)` | handle 1 appended |
| syslog | `World.empty` | `syslog(6, fmt, 42)` | one log record, no value |
| qsort | `procWorld [3, 1, 2]` | `qsort(arr, 3, 1, cmp)` | `[1, 2, 3]`, same multiset |
| builtin | `procWorld []` | `__builtin_c23_va_start(obj, …)` | 24 zero bytes written, no value |
| syscall | `World.empty` | `syscall(126, …, …)` | `0`, world unchanged |

The check file's four Lean-side mutation guards show the table detector is not
vacuous: dropping the first row, appending a row that is not in the table,
flipping one row's role, and duplicating a row are each rejected by the same
`checkRows` that accepts `rows`, and `#guard checkRows rows` is the affirmative
control.

## 10. The bridge and the deferred effectful wiring

The bridge is in `Sealean/Semantics/ExternBridge.lean`:

- `strlenKernel` (`:50`) is a bounded scan kernel with a `Bool` precondition
  and a length/memory post; `strlenKernel_satisfies` (`:64`) is the concrete
  `Kernel.Satisfies` proof; `strlenVerified` (`:87`) packages it as a
  `VerifiedKernel`.
- `worldPreserving_step` (`:93`): given evaluated arguments meeting the
  kernel's precondition and a kernel post that implies the contract's post on
  the projected worlds, the call returns the value and heap, the contract post
  holds, and the step is the existing `Step.extern` constructor. No new step
  rule is introduced.
- `worldPreserving_worldFrame` (`:109`): under the `strlen` contract's post,
  every non-heap field is unchanged, so the caller resumes with the same
  descriptor table, files, errno, snapshot, credentials and log.
- `strlen_step` (`:121`) and `strlen_step_alice` (`:142`) exercise the bridge at
  the `alice` fixture (`strlenScan_alice`, `:137`): the call steps and binds
  `5`.

What is deferred:

- The effectful calls (fd/file, alloc, passwd/group, the string writers, errno,
  syslog) are specified over the process world but are not wired into the step
  semantics. There is no `Step` constructor for them, and this page claims no
  execution of those calls.
- The errno cell's value and its pointer are not tied at the step level.
- The source-layer registration (`libSig`, `externCallExec`) is the later
  item's work.

## 11. Evidence

All measurements below were produced with the repository's pinned Lean 4.35.0
(Lean commit `eb6cafb`). No Lean toolchain other than the pinned one was used;
the commands are the repository-relative commands of section 13.

### The item harness

`bash tests/newuidmap/refinement/extern/run.sh` exited 0 and ended:

```text
INVENTORY: OK (85 symbols; 83 external + 2 compiler-builtin)
INVENTORY: missing symbol: __assert_fail
INVENTORY: REJECT drop
INVENTORY: extra symbol: __synthetic_external is not in calls.tsv
INVENTORY: REJECT extra
INVENTORY: role mismatch: __assert_fail (expected assert, table process)
INVENTORY: REJECT role
INVENTORY: duplicate symbol: __assert_fail
INVENTORY: REJECT duplicate
EXTERN-CONTRACTS: OK
```

The captured output contained 85 `TABLE<TAB>symbol<TAB>role` lines, one per
row. The harness counted 43 `#guard` rows in the check file (the literal
`EXPECTED_GUARDS`), and the check file elaborated without error. The contract
corrections were measured on the corrected tree; the harness reproduced this
tail and every condition on it.

### The axiom census

The check file printed 99 `#print axioms` reports, one per listed name. Four
report that no axiom is used:

```text
'Sealean.Extern.passwd_lock_laws' does not depend on any axioms
'Sealean.Extern.passwd_lock_witness' does not depend on any axioms
'Sealean.Extern.fail_stop_laws' does not depend on any axioms
'Sealean.Extern.fail_stop_witness' does not depend on any axioms
```

The other 95 name only the allowed axioms. A sample:

```text
'Sealean.Extern.World.empty_wellFormed' depends on axioms: [propext, Quot.sound]
'Sealean.Extern.open_laws' depends on axioms: [propext]
'Sealean.Extern.strto_laws' depends on axioms: [propext]
'Sealean.Extern.rows_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sealean.Extern.strlen_step_alice' depends on axioms: [propext, Classical.choice, Quot.sound]
```

No report named `sorryAx`. The harness requires exactly one report for each
listed name and fails on any other axiom.

### The existing extern regression

`bash tests/newuidmap/extern/run.sh` exited 0 on the same tree, so the new
modules do not disturb the `newuidmap` extern contracts.

### The build and the repository checks

`lake build` reported `Build completed successfully (93 jobs).` and exited 0.
`bash tests/checks/axioms.sh` exited 0; its last report line was:

```text
'Sealean.Sqlite.Btree.interiorPage_admitted' depends on axioms: [propext, Quot.sound]
```

### The pre-item red reconstruction

The harness contract was pinned after the slice existed, so its expected
failure was reconstructed out of tree. In a copy of the item tree, exactly one
line was filtered out of `emitTable`, leaving `rows` and every structural
theorem intact so the module builds and the check file elaborates:

```lean
def emitTable : List String :=
  (rows.map (fun r => "TABLE\t" ++ r.sym.toString ++ "\t" ++ r.role.toString)).filter
    (fun line => line != "TABLE\tstrlen\tstring/format")
```

The same harness command then exited 1. Its output contained 84 `TABLE` lines
and began the comparison section with:

```text
INVENTORY: missing symbol: strlen
inventory: positive comparison failed
```

The four mutation controls still rejected their mutated sets. On the real tree
the same command printed the positive comparison and `EXTERN-CONTRACTS: OK`
above. The failure is the comparator's missing-symbol assertion, not a build,
elaboration or fixture error; the scratch copy was removed after the
observation.

## 12. What this page does not claim

- No libc or syscall implementation proof. The contracts state observables; no
  law proves that any library function computes them.
- No NSS plugin semantics, and no `dlopen` plugin behavior beyond the handle
  table.
- No compiler, binary, ABI, linker or machine-code correspondence. The
  compiler builtins are trusted; the `struct stat` offsets are a contract
  parameter that the admission study's model shares, not an ABI proof.
- No kernel application and no system-call implementation.
- No C admission decision. The layer specifies; the source-layer item registers
  and consumes.
- No getopt contract and no time/random contract: both families are empty in
  the frozen inventory.
- No per-call-site guarantee beyond the pinned contracts. A call site with a
  different format, flag or buffer binding is a later refinement obligation;
  `sscanf` is stated for the observed `%d` call site, and the `strto*` parses
  are the base-10 instance of those call sites.
- No `Step` wiring for the effectful calls: only the world-preserving `strlen`
  instance steps under the existing extern rule.
- No claim that the kernel tables alone equal the frozen TSVs: that equality is
  the composition of the structural theorems and the comparator, and the
  comparator is not a kernel theorem.
- No kernel theorem states that every argument list admitted by a returning
  contract's precondition has a post. `Contract.Realized`
  (`Sealean/Semantics/ExternWorld.lean:604`) states that obligation and no
  theorem in this layer establishes it; each contract's pre/post argument shape
  is part of its definition, checked by inspection, and the stream contracts'
  agreement and satisfiability are `Sealean/Semantics/ExternString.lean:597-644`
  and `:1140-1156`. A universal statement over `exit`, `abort` and
  `__assert_fail` would be false, because their post is `False` by design.

## 13. Reproduction

The toolchain is the pinned Lean 4.35.0 of `lean-toolchain`, run from the
repository root:

```bash
lake build Sealean.Semantics.ExternInventory Sealean.Semantics.ExternBridge
lake env lean tests/newuidmap/refinement/extern/Check.lean
bash tests/newuidmap/refinement/extern/run.sh
bash tests/newuidmap/extern/run.sh
lake build
bash tests/checks/axioms.sh
```

The first command compiles the two entry modules; the imports pull the four
family modules. The second elaborates the census and runs the `#guard` facts.
The third performs both steps, enforces the census conditions, pins the guard
count, extracts the `TABLE` lines, runs the positive comparison and the four
mutation controls, and prints `EXTERN-CONTRACTS: OK`. The fourth is the
existing extern regression. The last two are the repository build and the
existing checks.

When the pinned `lake` is not the default one on `PATH`, name it through the
script's `LAKE` hook:

```bash
LAKE="$HOME/.elan/bin/lake" bash tests/newuidmap/refinement/extern/run.sh
```

The harness honours `LAKE` when set; otherwise it prefers
`$HOME/lean-bin/lake`, then `$HOME/.elan/bin/lake`, when that file is
executable, and falls back to `lake` from `PATH`. The comparison script is bash
plus awk and adds no dependency. `run.sh` writes the captured `TABLE` lines to a
temporary file and invokes it; the same comparison can be made by hand:

```bash
lake env lean tests/newuidmap/refinement/extern/Check.lean > /tmp/extern-check.log
grep '^TABLE' /tmp/extern-check.log > /tmp/extern-table.txt
bash tests/newuidmap/refinement/extern/inventory-check.sh \
  --table /tmp/extern-table.txt \
  --calls c/newuidmap/admission/calls.tsv \
  --roles c/newuidmap/admission/roles.tsv
```

It requires 83 `external` rows, 4 `extern-project` rows and 85 unique symbols
in `calls.tsv`, and 85 symbol rows in `roles.tsv`; it rejects a malformed row, a
repeated symbol and a symbol outside the expected set, then compares the sorted
`symbol<TAB>role` pairs exactly. `--mutate drop|extra|role|duplicate` applies
one mutation and must end in `INVENTORY: REJECT <mode>` with exit status 1.

The module imports are the boundary:

```lean
-- tests/newuidmap/refinement/extern/Check.lean
import Sealean.Semantics.ExternInventory
import Sealean.Semantics.ExternBridge
```

`ExternWorld` imports `Sealean.Contracts.Footprint` and `Sealean.Core.Mem`.
`ExternFd` imports `ExternWorld` and the existing `Sealean.Semantics.Alloc`;
`ExternString` and `ExternProcess` import `ExternWorld`; `ExternInventory`
imports the four family modules; `ExternBridge` imports `ExternWorld`,
`ExternString` and the existing `Sealean.Semantics.Extern`. The bridge consumes
`Step.extern` unchanged, so the new modules add no edge that could cycle into
the step semantics.
