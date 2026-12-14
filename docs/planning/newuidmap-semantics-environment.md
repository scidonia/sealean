# Environment bridge: `/etc/subuid` parse, load and owner resolution

This page records the environment half of the newuidmap C-semantics bridge in
`Sealean/Newuidmap/Bridge/Environment.lean`: the observable shared by the C
transcription, the environment layer and the admission executor, the
transcription-side composition with the environment layer, the conditional
executor-side composition, the numeric-login-name disposition at that
observable, and the measured gaps the tree cannot yet discharge. The reference
semantics and the bridge interface are [newuidmap-semantics.md](newuidmap-semantics.md);
the executor refinement and the closure are
[newuidmap-semantics-coverage.md](newuidmap-semantics-coverage.md); the
environment transcription and its statements are
[newuidmap-refinement-env.md](newuidmap-refinement-env.md).

## 1. Scope and status

- **Delivered.** The environment observable `EnvObs` (§2); the all-input rows
  equality `envRows_eq` and the conditional observable equality `envObs_eq`
  with the environment layer (§3); the conditional executor-side composition
  `executor_env_bridge` at the environment-observable interface, under the
  named projection and agreement (§4); the
  two-sided numeric-login-name restatement `envObs_numeric_two_sided` and the
  non-removability theorem `envObs_no_uniform_correspondence` (§5); the three
  kernel-checked facts that pin the measured gaps (§6); the harness, the axiom
  census and the kernel receipt (§7).
- **Not claimed.** No source `Program` term for the environment unit, no
  committed typed unit for `subordinateio`, `xgetpwnam`, `xgetpwuid` or
  `commonio`, no source run of the pinned bodies, and no heap correspondence
  between the executor state and the source `Mem`. None of these is claimed:
  the source program, the typed unit, the body run and the heap relation are
  all not claimed here, and §6 states each absence and the fact that pins it.
- **Owned paths.** `Sealean/Newuidmap/Bridge/Environment.lean`,
  `tests/newuidmap/bridge/environment`, and this page.

The tree fixes four limits that no statement here crosses. The source layer
emits exactly one translation unit, the JSON reader
(`Sealean/C/Source/Program.lean:1051`). The closure's typed units are imported
at gate time from the recorded dumps; no committed Lean term for the
environment bodies exists (`Sealean/C/Source/Admission/Link.lean:350`). The
source relation's extern step is the hardcoded `externExec`
(`Sealean/C/Source/Exec.lean:141`), whose only entry is `memcpy`. The
refinement predicate `ExecutorRefines`
(`Sealean/C/Source/Admission/Refinement.lean:38`) equates only the returned
value; it names no relation between the executor heap and the source `Mem`.

## 2. The observable

`EnvObs` is the three-part environment observable:

```lean
structure EnvObs where
  rows : List Delegation
  owner : Option Principal
  covers : Bool
```

- `rows` is the loaded, owner-resolved delegation store.
- `owner` is the resolution of one stored owner field.
- `covers` is the covering decision for one request.

The transcription's side is `cEnvObs`, built from `cEnvRows` (the transcribed
load, `cLoadRows`, followed by the transcribed owner resolution,
`cResolveName`) and `cEnvOwner`, with `cHaveRange` as the covering decision.
The environment layer's side is `theoryEnvObs`, built from `rowsOf`,
`resolveName` and `(FileBackend.scan (snapOf db u) (rowsOf db ls)).hasRange`.
The split matters: for the load, the resolution and the covering decision the
observable lives in the store and the decision, not in a returned value.

## 3. The transcription composition

- `envRows_eq` is unconditional: for every passwd database and every line list,
  `cEnvRows db ls = rowsOf db ls`. It rests on the transcribed parse and load
  (`cLoadRows_eq`) and owner resolution (`cResolveName_eq`), both all-input in
  R7, and on an induction over the loaded raw rows that maps each resolved raw
  row to the environment layer's filtered delegation.
- `envObs_eq` is conditional: under R7's four premises — a passwd database with
  unique names (`PwNamesUnique db`), no numeric login name
  (`NonNumericNames db`), no numeric stored owner field
  (`NonNumericOwners db ls`), and the caller's name in the snapshot
  (`owner ∈ (snapOf db u).names`) — the full observable equals the environment
  layer's at every field, start and count. The rows and owner components are
  unconditional; only the covering decision needs the premises, through
  `cHaveRange_eq`.

The four premises are R7's, not new ones; R7 records them as exactly the
non-numeric regime under which the transcription and the environment layer
agree.

## 4. The executor-side bridge

The executor-side predicate `EnvExecutorBridge` names the observables the tree
can currently relate. Its index is an environment input `EnvInput` (database,
line list, queried field and caller name, request interval), and
`cEnvObsOf input` is the transcription's observable at that input:

```lean
def EnvExecutorBridge (readEnv : Mem → Option EnvObs) (ctx : ExecCtx)
    (o : Sealean.C.Source.ExternOracle) (entry : String) (fuel : Nat)
    (st : WState) (p : Program) (args : List Val) (input : EnvInput) : Prop :=
  ∃ st' v, runProgram ctx o entry fuel st args = .ok (st', v) ∧
    readEnv st'.obj.mem = some (cEnvObsOf input) ∧
      ∀ r : SourceResult, CReturns p entry args st.obj.mem r →
        AllMaximalSourceRunsReturn p entry args st.obj.mem r →
          r.v = v → readEnv r.mem = readEnv st'.obj.mem
```

`readEnv` is an explicit projection from a heap to the environment observable.
It is a parameter because no block-mapping relation exists between the
executor's heap and the source `Mem`; the projection is where such a relation
would be supplied. The executor-heap field says the heap reads exactly the
transcription's observable at the given input: this is the
environment-observable interface, and it is the measured gap this theorem
names rather than discharges. `SourceEnvRealizes` reads the source outcome's
observable out of the returned heap through `obsEnv`, and requires existence
and terminal uniqueness of the run.

`executor_env_bridge` composes the two: a successful executor run of the entry,
under `ExecutorRefines` (S1's refinement predicate) and an `EnvExecutorBridge`
hypothesis, yields a source run whose observable is the transcription's
`cEnvObsOf input`. The returned-value half is S1's `r.v = v`; the heap half is
the agreement premise named in `EnvExecutorBridge`. The composition is
conditional on both; it is not an unconditional theorem, the interface premise
asserts the executor-side observable, and the executor premise is not
discharged for the environment unit anywhere in this module.

## 5. The numeric disposition

R7 proved the environment layer and the transcription disagree at a numeric
login name, in both directions. That disagreement is restated at the bridge
observable, and the two directions are the two halves of
`envObs_numeric_two_sided`:

- In the first direction the stored bytes `1000` match the caller's name
  byte-for-byte in the transcription's `find_range` first pass, so the
  transcription grants; the environment layer resolves the stored field `1000`
  numerically to no entry, drops the row, and refuses.
- In the second direction the stored field `7` resolves by uid to the
  principal `⟨7, "1000"⟩`, so the environment layer's store holds the row and
  its name lookup grants the snapshot caller `1000`; the transcription's first
  pass fails on the bytes and its second pass resolves `7` to uid 7 while the
  caller `1000` resolves numerically to no entry, so `cSameUser` is false and
  the transcription refuses.

`envObs_no_uniform_correspondence` proves the boundary: no uniform equality of
the covering decision holds over all admitted inputs, even under R7's unique
names and snapshot membership premises. The non-numeric hypotheses of
`envObs_eq` are therefore not removable; the numeric-login-name correspondence
is excluded, not left pending.

## 6. The measured gap

The bridge over the C semantics' execution of the environment bodies is
conditional on the facts rows 1–5 record, which the tree cannot yet supply.
Each is pinned by a kernel-checked statement or a gate-checked census row here;
the ladder records the anchors and what would close each row. Row 6 records the
scope boundary instead: it is not a gap to close.

| gap | anchor | fact carried here | closes in |
| --- | --- | --- | --- |
| 1 | no emitted source term for the environment unit | `Sealean/C/Source/Program.lean:1051`; inventory `:1241` | `shippedProgram_no_env` and `census-source-frontend` | a frontend that emits the unit as a source `Program` |
| 2 | no committed typed unit for `subordinateio`/`xgetpwnam`/`xgetpwuid`/`commonio` | `Sealean/C/Source/Admission/Link.lean:350`; no `unit :=` literal for the four environment units; gate-time import | `closure_env_units` and `census-no-committed-unit` (control: `sevenUnit`) | a committed `TypedUnit` or `ExecCtx` term |
| 3 | no `SStep` transition for `getpwuid`/`getpwnam` | `Sealean/C/Source/Exec.lean:141` (`externExec`, one `memcpy` entry) | `extern_layer_env` | an extern-transition extension of `Exec.lean` |
| 4 | the source frontend refuses the unit's constructs | `c/newuidmap/admission/constructs.tsv` rows at `lib/subordinateio.c:121` and `:123`; `Translate.lean:99,127`; `IR.lean:69,105` | `census-source-frontend` (with `CabsEgeneric`, `CabsEgcc_statement`, `declCell`) | a frontend item |
| 5 | `ExecutorRefines` equates only the returned value; no block mapping | `Sealean/C/Source/Admission/Refinement.lean:38` (no `r.mem`); S1 page §5, §8 | the environment-observable interface (`cEnvObsOf input` on the executor heap), the `readEnv` parameter and the agreement premise of `EnvExecutorBridge`; `census-value-only` | a heap-level observable or a block-mapping relation |
| 6 | the environment observable is not uniform over the numeric regime | R7 `numericName_two_sided`, `numericName_no_uniform_correspondence` | `envObs_numeric_two_sided`, `envObs_no_uniform_correspondence` | not a gap to close: the excluded numeric-login-name correspondence |

Row 3's `externExec` refutation is total over memories and argument lists for
`getpwnam` and `getpwuid`; row 1's absence is measured at the same detector S0
used for the conversion, with the reader's `json_parse` entry as the
affirmative control; row 2's absence is measured with the shared witness unit
as its control. No source `Program` and no source run of the pinned bodies is
claimed in this module or by the composition theorem.

## 7. Checks and kernel receipt

`tests/newuidmap/bridge/environment/run.sh` gates the module. Every invocation
builds `Sealean.Newuidmap.Bridge.Environment`, scans it for `sorry`, elaborates
the fixtures and requires guard rows: 8, elaborates `Check.lean` for one
`#print axioms` report per theorem, checks `source-digest.tsv`, and runs
census rows: 5 — the module's eight theorems and no ninth; no committed
environment unit literal with its control; the value-only refinement observable
with the memory mention as control; the source frontend's emitted program,
construct rows and refusal names; and the page's ladder. The fixtures carry
the transcription's parse, load, owner resolution and closure membership rows,
and the page declares gap rows: 6.

The mode flags are `--docs` (the page's required tokens and declared counts)
and `--negative` (seven controls outside the repository: a committed unit
literal, a stub `lake` failing the axiom census, a page declaring seven guard
rows, a module missing one theorem name, a page without the
environment-observable interface token, a falsified fixture guard, and a
construct census missing a `subordinate_parse` row). `--census` is accepted for
compatibility and selects the `PASS mode census` summary row; it changes no
other row. `--only` narrows the required axiom reports; `Check.lean` is
elaborated in full either way.

The axiom census reports, for the eight public statements:

| theorem | axioms |
| --- | --- |
| `envRows_eq` | `propext`, `Classical.choice`, `Quot.sound` |
| `envObs_eq` | `propext`, `Classical.choice`, `Quot.sound` |
| `executor_env_bridge` | `propext`, `Classical.choice`, `Quot.sound` |
| `envObs_numeric_two_sided` | `propext`, `Classical.choice`, `Quot.sound` |
| `envObs_no_uniform_correspondence` | `propext`, `Classical.choice`, `Quot.sound` |
| `shippedProgram_no_env` | none |
| `extern_layer_env` | `propext`, `Classical.choice`, `Quot.sound` |
| `closure_env_units` | none |

No `sorryAx` appears. The kernel receipt binds the module's source sha256
`48239717c99a45ceeffdba120aaba750e02fc866cd65f701f6756f39fa3b22b7` to a fresh
build, the `Sealean` target, the pinned toolchain and the import closure; the
axiom check reads the eight assumption rows above.

## 8. Trusted and excluded

- **Trusted at the executor layer.** The 85 frozen extern rows and the
  executor's oracle dispatch, as S1 §4 records them. The environment's library
  calls are interpreted there, not by `externExec`.
- **Trusted as inputs.** The R0 dumps and Clang as the parser that produced
  them; R7's trusted base (its assertions A1–A5, recorded on the environment
  page).
- **Excluded.** Any correspondence between the transcription and the compiled
  binary, the kernel's live account database, the dynamic loader's behaviour,
  an NSS plugin's lookups, a live `/etc/subuid` store, and the
  numeric-login-name correspondence.
