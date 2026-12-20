# Split Lake build target behavior contract

Normative description of the rows `tests/build/check.sh` prints for the
documented Lake build targets `SealeanCore` and `SealeanAll`: what each row
asserts about Lake target resolution and the scheduled module caption set, and
how it is named. It describes the public build surface's observable outcomes.
The directory is test-only and is not part of `lake build`.

`tests/build/check.sh` prints `PASS B1` or `PASS B2` on stdout when the requested
scenario passed, and `FAIL <scenario>: <detail>` on stderr when it failed. With
no argument it runs both scenarios. It exits `0` when every requested scenario
passed, `1` on a scenario failure, and `2` on a usage or setup error. Each
scenario creates a fresh temporary directory outside the repository containing
byte copies of `lakefile.toml`, `lean-toolchain`, `Sealean.lean`, and `Sealean/`
with `Sealean/` read-only and no `.lake`, and runs Lake there with
`--no-build -v --no-ansi`; the `LAKE` environment variable selects the binary
and otherwise `lake` is resolved from `PATH`. Module captions are the operands
of `Building <Module>` and `Ran <Module>` lines whose operand is a Sealean
module name (`Sealean` or `Sealean.<segment>...`); package and library captions
such as `Sealean:extraDep` and `Sealean/SealeanCore:default` are not module
captions. No module is compiled and no file in the repository is written.

### B1 — `lake build SealeanCore` schedules only the core modules

**Actor.** A developer in the repository invoking the documented core build
target `SealeanCore` through the Lake CLI.

**External boundary.** Lake CLI target resolution and the scheduled job list for
`lake build --no-build -v --no-ansi SealeanCore` in the isolated workspace copy.

**Inputs.**

| path | role |
| --- | --- |
| `lakefile.toml` | build target declarations copied into the isolated workspace |
| `lean-toolchain` | pinned toolchain copied into the isolated workspace |
| `Sealean.lean` | root module copied into the isolated workspace |
| `Sealean/` | module tree copied read-only into the isolated workspace |
| `tests/build/check.sh` | stages the isolated workspace and runs the `B1` scenario |

**Observable outcome.** Lake resolves target `SealeanCore` with no unknown-target
error and exits `3` (out-of-date). Parsing the `Building <Module>` and
`Ran <Module>` captions yields exactly the 50 core modules:

- `Sealean.Core.{Basic,Expr,Mem,OTy,ObjMem,Stmt,Ty,Val}` (8)
- `Sealean.Semantics.{Alloc,Call,Eval,Extern,ExternBridge,ExternFd,ExternInventory,ExternProcess,ExternString,ExternWorld,Run,Step}` (12)
- `Sealean.Proofs.{Facts,Hoare,While}` (3)
- `Sealean.Contracts.{Assertion,Contract,Extern,Footprint,Frame,Safety}` (6)
- `Sealean.External`, `Sealean.External.{Compose,Contract,Inputs}` (4)
- `Sealean.C.Frontend.{Cabs,Lexer,Parser,Translate}` (4)
- `Sealean.C.Source.{Abi,Candidate,Exec,ExternContract,ExternSig,ExternStep,Fragment,PinnedSlice,Program,SourceRun,Syntax,Typeof,Typing}` (13)

The scheduled set is disjoint from parser/JSON, pilot, example and check
modules: it contains none of `Sealean.Json.*`, `Sealean.Examples.*`,
`Sealean.Newuidmap.*`, `Sealean.Sqlite.*`, `Sealean.Pillow.*`, `Sealean.Checks`,
root `Sealean`, top-level `Sealean.C.Frontend`,
`Sealean.C.Frontend.{ClangAst,ClangImport}`,
`Sealean.C.{Digit,GrammarTable,Lex,Literal,SourceSemantics,String}`,
`Sealean.C.Source.{Theorem,CallPath,Compose,HelperRuns,Public,Progress}`, or
`Sealean.C.Source.Admission.*`.
`check.sh B1` prints `PASS B1` and exits `0` when all of this holds, and `FAIL
B1: <detail>` on stderr with a nonzero exit otherwise.

**Focused command** (from the repository root):

```sh
nix develop "path:$PWD" -c bash tests/build/check.sh B1
```

**Mock shape.** None. The scenario reads only the local checkout copy, has no
`.lake`, and invokes no network, clock, model or external service.

### B2 — `lake build SealeanAll` schedules the full module tree

**Actor.** A developer in the repository invoking the documented full build
target `SealeanAll`, or bare `lake build` as its default, through the Lake CLI.

**External boundary.** Lake CLI target resolution and the scheduled job list for
`lake build --no-build -v --no-ansi SealeanAll` and bare `lake build --no-build
-v --no-ansi` in the isolated workspace copy.

**Inputs.** Same as B1; `tests/build/check.sh` derives the expected module set
from the copied fixture tree.

**Observable outcome.** Lake resolves target `SealeanAll` with no unknown-target
error and exits `3` (out-of-date). Parsing the `Building <Module>` and
`Ran <Module>` captions yields exactly all 136 tracked modules derived from the
fixture tree: every `Sealean/**/*.lean` module (135) plus root `Sealean`
(`Sealean.lean`). Bare `lake build --no-build -v --no-ansi` also exits `3` and
yields the identical 136-module caption set. `check.sh B2` prints `PASS B2` and
exits `0` when all of this holds, and `FAIL B2: <detail>` on stderr with a
nonzero exit otherwise.

**Focused command** (from the repository root):

```sh
nix develop "path:$PWD" -c bash tests/build/check.sh B2
```

**Mock shape.** None. Same isolated local copy and Lake job-list boundary as
B1; no network, clock, model or external service.
