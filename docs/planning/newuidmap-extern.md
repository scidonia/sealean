# newuidmap extern contracts

This page is the normative record of the observations `newuidmap` reads from
outside the heap, as stated and proved in `Sealean/Newuidmap/Extern.lean`
(namespace `Sealean.Newuidmap`) together with the call rule of
`Sealean/Semantics/Extern.lean`: the credential, passwd, target, descriptor,
result, subid-backend, configuration and log-stream observations, the named heap
relations they live at, the kernels that expose them, the effectful call rule,
the subid wrapper and its interval theorem, the identity/target guard, the
failure boundary, the interface dispositions, the axiom census and the checked
fixtures.

The handoff `docs/planning/sealean-newuidmap-theory-handoff.md` splits the work
into three layers — policy, C source and representation, environment. This page
is the environment layer: the observations and contracts that supply what the C
layer cannot prove, stated against the authorization vocabulary of
`docs/planning/newuidmap-policy.md` (`InRange`, `Covers`, `Authorized`,
`IdentitySnapshot`, `OwnerResolves`, `Delegation`). The ordering of the layers
and the dependencies between them are in `docs/planning/ROADMAP.newuidmap.md`.

## 1. Scope and boundary

The contracts are relative to named observations. They name no compiler, binary,
syscall layer or kernel application.

- **Observation, not execution.** An observation is a value — `Credentials`,
  `PasswdEntry`, `TargetStat`, a descriptor as a `Nat`, a result as an `Int`, a
  `Bool` answer, a byte count — together with a named relation on the heap where
  the value lives. A `Kernel` is the abstract transition of
  `Sealean/Core/Stmt.lean`: a name, an `exec`, a computable `pre`, and a `post`
  that is a proposition. The instruction stream, the compiler, the binary and the
  operating system are outside the claim.
- **Outside the claim.** Kernel application of a mapping — the content of
  `/proc/<pid>/uid_map` becoming a namespace mapping — the actual
  `openat2`/`fstat`/`write(2)`/`close(2)` outcomes, and the file descriptor table
  are not modelled. The POSIX calls are observations: a result value and an
  unchanged or declared heap effect.
- **The guard is a proposition.** The identity/target check of section 6 is a
  relation over the three observations, not a statement about the C program's
  control flow; `src/newuidmap.c`'s `main` is not executed.
- **Record layouts are interface conditions.** The model declares the field
  offsets it reads (section 2). Agreement with the C declaration the source layer
  admits is an interface condition; if the admitted declaration differs, the
  constants are re-based and the relations keep their meaning.
- **`get_my_pwent`'s allocation is not modelled.** The contract observes a
  `struct passwd` record already materialized at a block. The
  `xgetpwnam`/`xgetpwuid` copy allocation of `lib/xgetXXbyYY.c` and the
  allocator's freshness are outside this layer.
- **The name is a byte list.** Lean 4.35.0's `String.toUTF8` is `@[extern]` and
  not kernel-reducible, so `decide`, `rfl` and `simp` cannot discharge a
  `NameAtB`/`PasswdAtB` fact stated over a `String` name; section 2 states the
  byte relation and the caller obligation that ties it to the backend key.
- **Excluded: the capability transition.** `geteuid`,
  `prctl(PR_SET_KEEPCAPS)`, `seteuid` and `capset` (`lib/idmapping.c:165-190`)
  are outside the write-request boundary (N10); the capability transition is an
  environment component left to the environment follow-up (N13), with the
  kernel application kept separate. No contract here observes or changes a
  capability.
- **Excluded: an exiting outcome.** `exit(EXIT_FAILURE)` is not a step outcome;
  every reachable failure is a result value the caller branches on (section 7).
- **Interfaces, not proofs.** `have_range`'s scan and the NSS plugin's
  `has_range` implementation are stated as interface propositions and consumed,
  not proved here (section 5).

**Module shape.** `Sealean/Newuidmap/Extern.lean` imports exactly
`Sealean.Newuidmap.Policy`, `Sealean.Semantics.Extern` and
`Sealean.Contracts.Footprint`; `Sealean/Semantics/Extern.lean` imports
`Sealean.Contracts.Footprint` and `Sealean.Semantics.Run`. There is no Mathlib
dependency and no `lakefile.toml` change: the `Sealean` library globs cover the
new module.

## 2. Observations and record layouts

| record | fields | reading |
| --- | --- | --- |
| `Credentials` | `uid`, `gid` | the caller's real credentials |
| `PasswdEntry` | `nameBytes`, `uid`, `gid` | a resolved `struct passwd` entry: the owner's name bytes and the two ids this layer reads |
| `TargetStat` | `uid`, `gid` | the target `struct stat` fields this layer reads |
| `NssHandle` | `hasRange`, `permits` | a subid plugin's `has_range` answer and the permission policy its positive answers encode |
| `FileBackend` | `hasRange`, `rows` | the file backend's answer and the delegation rows it scanned |

Two enumerations name the C vocabulary: `SubidIdType` (`uid`, `gid`) and
`SubidStatus` (`success`, `unknownUser`, `errorConn`, `error`), the latter in the
order of the C `enum subid_status`.

The record offsets the contracts read:

| constant | value | field |
| --- | --- | --- |
| `pwNameOff` | `0` | `pw_name` pointer in the passwd record |
| `pwUidOff` | `16` | `pw_uid` |
| `pwGidOff` | `20` | `pw_gid` |
| `statUidOff` | `28` | `st_uid` |
| `statGidOff` | `32` | `st_gid` |
| `statSize` | `144` | the extent of the target stat record |

`statSize` is also the extent of `fstat`'s write footprint: the call writes the
two ids inside `range b 0 statSize` and nothing else (section 4).

The heap relations, one per observed record:

```lean
def NameAt (m : Mem) (b : Block) (o : Offset) (bs : List UInt8) : Prop :=
  (∀ i : Nat, i < bs.length → m.cell? b (o + i) = some (.byte (bs.getD i 0))) ∧
    m.cell? b (o + bs.length) = some (.byte 0)

def PasswdAt (m : Mem) (b : Block) (p : PasswdEntry) : Prop :=
  ∃ nb no, m.load .ptr b pwNameOff = .ok (.ptr nb no) ∧ NameAt m nb no p.nameBytes ∧
    m.load .u32 b pwUidOff = .ok (.int (p.uid : Int)) ∧
    m.load .u32 b pwGidOff = .ok (.int (p.gid : Int))

def StatAt (m : Mem) (b : Block) (st : TargetStat) : Prop :=
  m.load .u32 b statUidOff = .ok (.int (st.uid : Int)) ∧
    m.load .u32 b statGidOff = .ok (.int (st.gid : Int))
```

`NameAt` reads `bs.length` bytes and then requires the terminating zero byte at
`o + bs.length`; the observed name and the stored name are therefore different
lists, and a fixture stores the terminator. `PasswdAt` dereferences the name
pointer at `pwNameOff` and reads the two ids as `u32` chunks at their offsets;
`StatAt` reads the same two chunks from the stat record.

Each relation has a computable form — `NameAtB`, `PasswdAtB`, `StatAtB` — that
decides the same conjunction, so a concrete heap and a literal byte list are
decidable. The module carries a private `DecidableEq (Except Fault Val)`
instance so that the computable forms can compare `load` outcomes structurally.
Three bridges carry a `Bool` witness to the `Prop` the consumers read:

| theorem | statement |
| --- | --- |
| `nameAt_of_nameAtB` | `NameAtB m b o bs = true → NameAt m b o bs` |
| `passwdAt_of_passwdAtB` | `PasswdAtB m b p = true → PasswdAt m b p` |
| `statAt_of_statAtB` | `StatAtB m b st = true → StatAt m b st` |

**The byte-list representation and the caller obligation.** The observed name is
a `List UInt8`, never a `String`. `nameBytes s = s.toUTF8.toList` remains as the
call-site encoder, but it is opaque to the kernel: `String.toUTF8` is `@[extern]`
in Lean 4.35.0, so `"alice".toUTF8.toList` does not reduce under the kernel and
`decide` cannot prove a `NameAtB` fact about it. Consequently `PasswdEntry` carries `nameBytes`,
`NameAt`/`NameAtB` take the bytes, and `haveSubUidsKernel` takes the observed
`ownerBytes : List UInt8` beside the backend key `owner : String`. The tie
between the two — that `ownerBytes` is the encoding of the name `owner` denotes —
is a **caller obligation**, not a theorem: no declaration here asserts
`ownerBytes = nameBytes owner`, and the consumer of the call (the
verifier-composition work, N9) supplies it, because the string's storage and the
copy allocation are outside this layer. A fixture can therefore pin the bytes
directly, which is why the name fixtures store literal `UInt8` lists; the
request buffer's bytes are only read by `#guard`, whose evaluator is native.

**`u32` round trip.** `decode_encode_u32` states, for `0 ≤ x` and
`x < 2 ^ 32`, `Chunk.decode .u32 (Chunk.encode .u32 (.int x)) = .int x`. It is
what lets the `fstat` write be read back at the offsets it wrote, and it has the
statement shape of the existing `Sealean.Examples.decode_encode_u64`.

## 3. The effectful call rule

`Sealean/Semantics/Extern.lean` already had `extern_step_contract`: argument
evaluation, a true precondition, a successful transition, the postcondition, the
result bound into the destination, and the caller's continuation resumed. That
rule exposes no effect. This layer adds one rule, not a family, and the structure
it carries is:

```lean
structure CallEffect where
  writes : Footprint
  result : Val

def CallEffect.Holds (e : CallEffect) (m m' : Mem) : Prop :=
  m'.next = m.next ∧
    (∀ b : Block, (∀ o : Offset, (⟨b, o⟩ : Loc) ∉ e.writes) → m'.blocks b = m.blocks b) ∧
    (∀ l : Loc, l ∉ e.writes → m'.cell? l.block l.off = m.cell? l.block l.off)
```

`Holds` reads three facts off a declared write footprint:

- the next allocation identity is preserved, so a call allocates nothing and
  cannot invalidate a block identity the caller holds;
- a block with no offset in the footprint is the same block, so whole-record
  frames are available, not only per-cell ones;
- a location outside the footprint keeps its cell.

The rule:

```lean
theorem extern_step_effect {kd : VerifiedKernel} {env : Env} {m : Mem}
    {args : List Expr} {dest : Option VarName} {k : Cont} {vs : List Val} {e : CallEffect}
    (hargs : evalExprs env m args = .ok vs)
    (hpre : kd.kernel.pre vs m = true)
    (hpost : ∀ v m', kd.kernel.post vs m v m' → v = e.result ∧ e.Holds m m') :
    ∃ m', kd.kernel.exec vs m = .ok e.result m' ∧ kd.kernel.post vs m e.result m' ∧
      e.Holds m m' ∧
      Step ⟨env, m, .extern kd args dest, k⟩
        (finish (bindDest env dest e.result) m' k)
```

Its hypothesis is the adapter: the kernel's post determines the declared result
and the declared frame, and the conclusion binds `e.result` through the existing
`bindDest` and steps through the existing `Step.extern` constructor. The
destination therefore receives exactly the declared result, and the caller keeps
the frame.

**Read-only calls use `Footprint.empty`, and need no second rule.** A post that
implies `m' = m` satisfies `Holds ⟨Footprint.empty, v⟩ m m'` by computation:
`m'.next = m.next` and every block and cell is unchanged because no location is
in the empty footprint. `getuid`, `getgid`, `get_my_pwent`, `have_sub_uids`,
`getdef_bool`, `getdef_ulong`, `open_pidfd`, `samedev_openat`, the log calls, and
the heap part of `write_full` and `close` are all of this shape. No read-only
duplicate of the rule is added.

**Result binding is not a new rule either.** `bindDest` already binds a result in
`extern_step_contract`, and the effect rule's conclusion keeps that binding
verbatim. What is genuinely new is only the declared footprint.

**Failure is a result, not a fault, in contract.** The `hpost` projection is
where a kernel's two outcomes — success and failure — are separated: a failure
result is still a `result`, and `Holds` still applies. The out-of-contract
constructor `Step.externOutOfContractFault` covers a call whose precondition is
false and whose transition faults; a call that meets its precondition never
faults, because every kernel in section 4 carries a satisfaction theorem.

## 4. Kernels and the effect table

Each C extern is bound to one kernel (or, for the pure helpers, one function),
and each kernel's contract is closed by a satisfaction theorem of the same name
with a `_satisfies` suffix. `N8`, `N9` and `N10` are the file-backend,
verifier-composition and write-request work named in
`docs/planning/ROADMAP.newuidmap.md`.

An anchor is a path and line span in the shadow tree at the pinned revision.
Among the files anchored here, `src/newuidmap.c`, `lib/idmapping.c`,
`lib/subordinateio.c`, `lib/commonio.c` and `lib/nss.c` are pinned in full;
`lib/get_pid.c`, `lib/myname.c`, `lib/write_full.c` and `lib/fs/open/open.c` are
outside the pinned closure, and their functions are declared by pinned headers
(`lib/prototypes.h`, `lib/fs/open/open.h`) and defined in those units, so each
implementation is an extern obligation rather than a pinned definition.

| C extern | C anchor | contract declaration | read effect | write effect | failure result | consumer |
| --- | --- | --- | --- | --- | --- | --- |
| `have_sub_uids` | `lib/subordinateio.c:638-651` | `haveSubUidsKernel`, `haveSubUids` | owner bytes at the pointer; the backend answer | none (`Footprint.empty`) | `0`; an NSS error or a not-found answer is `false` | N9 |
| `have_range` | `lib/subordinateio.c:560-606` | `FileBackend.hasRange`, `.Sound`, `.Zero` | the subuid database rows | none | `false`; `count = 0` gives `false` by `FileBackend.Zero` | N8 realizes, N9 consumes |
| `want_subuid_file` | `lib/subordinateio.c:714-721` | `wantSubuidFile` | the configured NSS handle; `SUB_UID_COUNT` | none | `false` for a configured handle or a zero count | N9 |
| `sub_uid_open` / `commonio_open` | `src/newuidmap.c:134`; `lib/commonio.c:537-665` | `subUidOpenKernel` | `/etc/subuid` | none (the database snapshot is external) | `0`; success is `1` | N9 |
| `getuid` | `src/newuidmap.c:123` | `getuidKernel` | the real uid | none | none | N9 |
| `getgid` | `src/newuidmap.c:126` | `getgidKernel` | the real gid | none | none | N9 |
| `get_my_pwent` | `src/newuidmap.c:105`; `lib/myname.c:25-52` | `getMyPwentKernel` | the passwd record | none | the null pointer | N9 |
| `fstat` | `src/newuidmap.c:114` | `fstatKernel` | the descriptor | `range b 0 statSize` | `-1`, heap unchanged | N9 |
| `open_pidfd` | `src/newuidmap.c:100`; `lib/get_pid.c:21-41` | `openPidfdKernel` | the pid string | none | a negative integer | N9 |
| `samedev_openat` | declared at `lib/fs/open/open.h:13`; defined at `lib/fs/open/open.c:31-41`; call at `lib/idmapping.c:211` | `samedevOpenatKernel` | the path under the target directory | none | a negative integer | N10 |
| `write_full` | `lib/write_full.c:56-77`; call at `lib/idmapping.c:216-221` | `writeFullKernel` | `count` bytes at `buf` | the external `uid_map` content; heap none | `-1`; a partial prefix is possible (section 7) | N10 |
| `close` | `lib/idmapping.c:222-227` | `closeKernel` | — | the external release; heap none | `-1`; `EINTR` is masked by the C caller | N10 |
| `eprintf` / `fprinte` / `SYSLOG` | `lib/io/fprintf.h:19-33`; `lib/io/syslog.h:36-38` | `logStreamKernel`, `syslogKernel` | — | the log stream | none observable | N9 |
| `log_set_progname` / `log_set_logfd` | `src/newuidmap.c:86-87`; `lib/shadowlog.h:35-37` | `logSetPrognameKernel`, `logSetLogfdKernel` | — | the log configuration | none; the result is `.undef` | N9 |
| `getdef_bool` / `getdef_ulong` | `lib/getdef.h:19,22` | `getdefBoolKernel`, `getdefULongKernel` | `/etc/login.defs` | none | none | N9 |

The contract shapes behind the table:

- **Credentials.** `getuidKernel c` and `getgidKernel c` return
  `.int (c.uid : Int)` and `.int (c.gid : Int)` at every argument list with the
  heap unchanged.
- **The passwd entry.** `getMyPwentKernel p b found` requires `PasswdAtB m b p`
  when `found`, returns `.ptr b 0` and establishes `PasswdAt m b p`, and returns
  the null pointer `.ptr 0 0` with `m' = m` when not found. The record is already
  materialized; the allocation is section 1's exclusion.
- **The target stat.** `fstatKernel fd st b ok` requires the descriptor argument
  to be the non-negative `fd`, the pointer argument to be `b` at offset `0`, and
  on `ok` both `m.inBounds b 0 statSize` and `st.uid < 2 ^ 32`,
  `st.gid < 2 ^ 32` — the record stores `u32` chunks. Success writes both ids via
  `statWrite`, returns `.int 0`, and its post is `StatAt m' b st` together with
  `(statEffect b).Holds m m'`, where `statEffect b = ⟨Footprint.range b 0 statSize, .int 0⟩`.
  Failure returns `.int (-1)` with `m' = m`. The private lemmas
  `statWrite_load_uid`, `statWrite_load_gid` and `statEffect_holds` are the
  read-back and the frame: cells from offset `36` on are unchanged, and every
  block other than `b` is the same block.
- **Descriptor results.** `openPidfdKernel res` and `samedevOpenatKernel res`
  take one argument and return `.int res` with the heap unchanged; the result is
  a descriptor or a negative error, and the path walk is not modelled.
- **The mapping-buffer write.** `writeFullKernel buf off count res` requires a
  non-negative fd, the exact buffer, offset and count, and
  `m.inBounds buf off count`. Its post is `v = .int res ∧ m' = m ∧ (res = 0 ∨ res = -1)`,
  so a call whose result is neither value satisfies no post:
  `writeFullKernel_rejects` states that for any `res ≠ 0`, `res ≠ -1` the post at
  `.int res` is unsatisfiable.
- **The descriptor release.** `closeKernel res` requires one non-negative fd and
  allows `0` or `-1`, with the heap unchanged.
- **Logging.** `logStreamKernel res` and `syslogKernel res` take any argument
  list and return `.int res` with the heap unchanged: the byte count or
  syslog result is the observation. `logSetPrognameKernel` and
  `logSetLogfdKernel` take one argument and return `.undef`. Format-string
  semantics and the stream object are outside the claim.
- **Configuration values.** `getdefBoolKernel key val` returns
  `.int (if val then 1 else 0)` and `getdefULongKernel key val` returns
  `.int (val : Int)`; the kernel name carries the key. The `login.defs` file is
  the read effect; `GRANT_AUX_GROUP_SUBIDS` and `SUB_UID_COUNT` are the keys the
  caller reads.
- **The subid queries.** `haveSubUidsKernel owner ownerBytes h file` requires the
  name bytes at the pointer argument and non-negative endpoints, and returns the
  wrapper's answer as `.int 1` or `.int 0`; its post existentially re-states the
  arguments with `Nat` endpoints and the observed `NameAt`, and leaves the heap
  unchanged. `subUidOpenKernel res` allows `0` or `1`.
  `wantSubuidFile h subUidCount` is a function, not a kernel:
  `h.isNone && decide (subUidCount ≠ 0)`, with
  `wantSubuidFile_eq_true : wantSubuidFile h c = true ↔ h = none ∧ c ≠ 0` and
  the two negatives `wantSubuidFile_nss_false`, `wantSubuidFile_zero_false`.
  The C default `65536` for `SUB_UID_COUNT` appears only at the C anchor; the
  model takes the value as a parameter.

Two call targets and one composed witness use the rule:

- `fstatVerified` and `haveSubUidsVerified` are the `VerifiedKernel` pairs, so
  each call's contract travels with its kernel.
- `FstatStep` is the `fstat` call's `Step` together with its post and
  `(statEffect b).Holds m m'`; `HaveSubUidsStep` is the `have_sub_uids` call's
  `Step` together with its post and `subidEffect.Holds m m'`, where
  `subidEffect = ⟨Footprint.empty, .int 1⟩`.
- `effectful_calls_step` composes the two on one heap: from the two argument
  evaluations, the two preconditions and a positive wrapper answer at the
  interval `100/2`, it yields `FstatStep … ∧ HaveSubUidsStep …`. The interval is
  literal there; generality lives in the kernels and in the wrapper theorems of
  section 5, not in the composed witness.

## 5. The subid wrapper and the interval theorem

`haveSubUids` selects the backend:

```lean
def haveSubUids (h : Option NssHandle) (file : FileBackend) (owner : String)
    (start count : Nat) : Bool :=
  match h with
  | some hh => hh.hasRangeUid owner start count
  | none => file.hasRange owner start count
```

`NssHandle.hasRangeUid` keeps a plugin answer only when its status is `success`
and returns the `found` flag; any other status is `false`. This is the
`status == SUBID_STATUS_SUCCESS && found` test of the C wrapper. The wrapper and
`NssHandle.Sound` are stated for the `uid` kind only: `SubidIdType` declares
`gid`, but no contract here quantifies over it, and the wrapper always passes
`.uid`.

The interface propositions — two soundness relations and the zero rule — are the
interval theorem's hypotheses, not axioms:

```lean
def NssHandle.Sound (h : NssHandle) : Prop :=
  ∀ (owner : String) (start count : Nat),
    h.hasRange owner start count .uid = (.success, true) →
      ∀ u, InRange start count u → h.permits owner u

def FileBackend.Sound (b : FileBackend) (snap : IdentitySnapshot) : Prop :=
  ∀ (owner : String) (start count : Nat),
    owner ∈ snap.names → b.hasRange owner start count = true →
      ∀ u, InRange start count u →
        ∃ d ∈ b.rows, OwnerResolves snap d ∧ InRange d.start d.count u

def FileBackend.Zero (b : FileBackend) : Prop :=
  ∀ (owner : String) (start : Nat), b.hasRange owner start 0 = false
```

`FileBackend.Sound` is a relation on a **backend and a snapshot**: it says the
positive answer is backed by rows owned by identities that resolve into *that*
snapshot. It is not a global claim about the backend; the snapshot is a
parameter, and a backend sound for one snapshot may be unsound for another whose
name set is different. `howner : owner ∈ snap.names` is the name half of the tie,
the same membership `OwnerResolves` requires of every row it returns.

The wrapper facts:

| theorem | statement |
| --- | --- |
| `NssHandle.hasRangeUid_eq_true` | `hh.hasRangeUid owner start count = true → hh.hasRange owner start count .uid = (.success, true)` |
| `haveSubUids_nss_true` | `hh.hasRange owner start count .uid = (.success, true) → haveSubUids (some hh) file owner start count = true` |
| `haveSubUids_nss_status_false` | `hh.hasRange owner start count .uid = (st, found)` with `st ≠ .success` gives `haveSubUids (some hh) file owner start count = false`, whatever `found` |
| `haveSubUids_nss_not_found_false` | `hh.hasRange owner start count .uid = (.success, false) → haveSubUids (some hh) file owner start count = false` |
| `haveSubUids_file` | `haveSubUids none file owner start count = file.hasRange owner start count` |
| `haveSubUids_zero` | `file.Zero → haveSubUids none file owner start 0 = false` |

The last two are the file branch; `haveSubUids_zero` is the zero-count negative
and holds only without an NSS handle, because the NSS branch has no zero guard.

**The headline.** `haveSubUids_positive` carries the two interfaces as
hypotheses and concludes a disjunction:

```lean
theorem haveSubUids_positive {h : Option NssHandle} {file : FileBackend}
    {snap : IdentitySnapshot} {owner : String} {start count : Nat}
    (hns : ∀ hh, h = some hh → hh.Sound) (hf : file.Sound snap)
    (howner : owner ∈ snap.names)
    (hpos : haveSubUids h file owner start count = true) :
    (∃ hh, h = some hh ∧ ∀ u, InRange start count u → hh.permits owner u) ∨
      (∀ u, InRange start count u → ∃ d ∈ file.rows, OwnerResolves snap d ∧ InRange d.start d.count u)
```

On the NSS branch a positive answer yields point permission `hh.permits owner u`
for every uid of the interval; on the file branch it yields the pointwise
coverage existential. The consequences give each branch a named form, and the
file branch the policy vocabulary:

| theorem | statement |
| --- | --- |
| `haveSubUids_file_permits` | the file branch: every uid of the interval has a snapshot-owned row covering it |
| `haveSubUids_file_covers` | the same as `Covers file.rows snap ⟨0, start, count⟩` |
| `haveSubUids_nss_permits` | the NSS branch: `hh.permits owner u` for every uid of the interval |
| `haveSubUids_nss_covers` | the NSS branch as `Covers ds snap ⟨0, start, count⟩`, under a snapshot tie `htie : ∀ u, hh.permits owner u → ∃ d ∈ ds, OwnerResolves snap d ∧ InRange d.start d.count u` supplied by the consumer |
| `covers_interval_iff` | `Covers ds snap ⟨0, start, count⟩ ↔ ∀ u, InRange start count u → ∃ d ∈ ds, OwnerResolves snap d ∧ InRange d.start d.count u`: the literal record view and the pointwise view are the same proposition |
| `covers_subinterval` | coverage of an interval covers every admitted subinterval, given `∀ u, InRange start' count' u → InRange start count u` |
| `covers_point` | every uid of a covered interval is covered |
| `authorized_of_positive` | `0 < count` and `Covers ds snap ⟨0, start, count⟩` give `Authorized ds snap ⟨0, start, count⟩` |
| `InRange.zero_false` | `¬ InRange start 0 u`: the empty interval has no members |

In the record view the `inside` field is always `0`; `Covers` reads only
`outside` and `count`, so only the interval matters.

**The zero-count boundary.** The C caller rejects an empty range before any
backend is consulted (`src/newuidmap.c:31-46`), and the policy's `Authorized`
carries `0 < count` separately because `Covers` is vacuously true at `count = 0`.
In this layer the file branch supplies the negative through
`FileBackend.Zero` and `haveSubUids_zero`; the NSS branch is vacuous at
`count = 0` because the interval is empty, so its `true` answer would entail
nothing. That is why the zero rule is a file-backend proposition, not a wrapper
condition.

**Interface dispositions.** The NSS plugin soundness `NssHandle.Sound` is
**pending**: no configured plugin realizes it, and the only instance in the
repository is a test fixture (section 8). `FileBackend.Sound` and
`FileBackend.Zero` are realized by the file-backend work (N8). This module
proves neither: it states and consumes them. No theorem here names a concrete
`NssHandle` or `FileBackend`, so the interval theorem is a conditional statement,
and its file half is conditional on N8's realization. The NSS branch additionally
needs the consumer's snapshot tie; without it the conclusion is a property of the
plugin's permission policy, not of delegation rows.

## 6. The identity/target guard

`GuardOk` is the four-conjunct proposition the C guard tests:

```lean
def GuardOk (c : Credentials) (p : PasswdEntry) (st : TargetStat) (grantAux : Bool) : Prop :=
  c.uid = p.uid ∧ (grantAux = true ∨ c.gid = p.gid) ∧ p.uid = st.uid ∧ c.gid = st.gid
```

| conjunct | C condition (`src/newuidmap.c:123-131`) |
| --- | --- |
| `c.uid = p.uid` | `getuid() != pw->pw_uid` rejects |
| `grantAux = true ∨ c.gid = p.gid` | `!getdef_bool("GRANT_AUX_GROUP_SUBIDS") && (getgid() != pw->pw_gid)` rejects |
| `p.uid = st.uid` | `pw->pw_uid != st.st_uid` rejects |
| `c.gid = st.gid` | `getgid() != st.st_gid` rejects |

The aux-group bypass skips only the passwd gid comparison: with
`GRANT_AUX_GROUP_SUBIDS` true, a `pw_gid` mismatch is accepted, but the real gid
must still equal the target's `st_gid`, and the other three conjuncts are
unchanged (`guard_accepts_aux_gid`). The first conjunct is also where the
wrapper's `pw_uid == getuid()` tie is checked: the passwd contract does not
assume it, so a mismatch is a rejection with a named lemma, not a violated
contract.

| theorem | statement |
| --- | --- |
| `guardOk_iff` | `GuardOk c p st grantAux ↔ ¬ (c.uid ≠ p.uid ∨ (grantAux = false ∧ c.gid ≠ p.gid) ∨ p.uid ≠ st.uid ∨ c.gid ≠ st.gid)` |
| `guard_rejects_uid` | `c.uid ≠ p.uid → ¬ GuardOk c p st grantAux` |
| `guard_rejects_gid` | `c.gid ≠ p.gid → ¬ GuardOk c p st false` |
| `guard_rejects_target_uid` | `p.uid ≠ st.uid → ¬ GuardOk c p st grantAux` |
| `guard_rejects_target_gid` | `c.gid ≠ st.gid → ¬ GuardOk c p st grantAux` |

`guard_rejects_gid` is stated at `grantAux = false` only, because the bypass
removes that conjunct when it is true.

`GuardOk` is a plain `def`, not a reducible one, so instance search does not
synthesize `Decidable (GuardOk …)`; the guard's cases are proof terms against the
theorems above, not `decide` calls.

## 7. Failure and the partial write

**Failures are result values, not step outcomes.** The semantics has `ok` and
`fault` outcomes, and a `Kernel.Satisfies` kernel cannot fault in contract, so
every failure these contracts model is a value the caller branches on, carried as
the call's declared result:

| call | failure result | success result |
| --- | --- | --- |
| `have_sub_uids` | `.int 0` | `.int 1` |
| `want_subuid_file` | `false` | `true` |
| `sub_uid_open` | `.int 0` | `.int 1` |
| `open_pidfd`, `samedev_openat` | a negative integer | `.int res`; the C caller reads a negative value as an error |
| `get_my_pwent` | `.ptr 0 0` (null) | `.ptr b 0` |
| `fstat` | `.int (-1)`, heap unchanged | `.int 0` with the record written |
| `write_full` | `.int (-1)` | `.int 0` |
| `close` | `.int (-1)` for a non-`EINTR` failure | `.int 0` |
| log calls | none observable | the byte count or syslog result |
| `getdef_bool`, `getdef_ulong` | none | the configured value |

**The partial write.** `write_full` documents that on `-1` one or more
`write(2)` calls may already have succeeded, so some bytes may have reached the
mapping file (`lib/write_full.c:45-53`). This is named, not modelled: the buffer
is read, never written, so the heap effect is `Footprint.empty`, and the prefix
is outside `Mem`. A caller that needs the external file's state after a failure
must get it from somewhere other than these contracts.

**`close` masks `EINTR`.** The C caller tests
`close(fd) != 0 && errno != EINTR` (`lib/idmapping.c:222-227`), so an interrupted
close is not a failure and does not reach a failure branch. The kernel allows
`0` or `-1`; the `EINTR` distinction is the caller's rule, not a separate result
value, and `errno` is not observed.

**`sub_uid_open` follows `commonio_open`.** The convention is `1` on success and
`0` on failure (`lib/commonio.c:537-665`), which makes the C test
`!sub_uid_open(O_RDONLY)` correct. `subUidOpenKernel`'s post pins
`res = 0 ∨ res = 1`, so no other result satisfies the post at all.

**The exiting-outcome gap.** The mapping write's failing paths call
`exit(EXIT_FAILURE)` (`lib/idmapping.c:216-228`), and `src/newuidmap.c` returns a
failure status on its own failing paths; neither is a step outcome. An exiting
step would need an exit variant of the kernel outcome, an exit outcome of the
machine, and a `Step` constructor relating them; none exists in the semantics,
and this layer does not add one. The failure table above is therefore the
complete representation of failure here: a call returns a value, the caller
continues, and the terminating C path is named at its anchor rather than
modelled.

## 8. Axiom census and fixtures

The census is `tests/newuidmap/extern/Check.lean`, elaborated by
`tests/newuidmap/extern/run.sh`. It names fifty-three declarations: the rule
`Sealean.extern_step_effect`, the forty-nine theorems of
`Sealean/Newuidmap/Extern.lean`, and the three interface propositions
`NssHandle.Sound`, `FileBackend.Sound` and `FileBackend.Zero`, whose axiom
reports the census also takes. Each name has exactly one `#print axioms` line.
Every reported axiom is one of `propext`, `Classical.choice`, `Quot.sound`, and
no report names `sorryAx`. `run.sh` builds the module, elaborates the census
file, requires exactly one report per name, rejects an axiom outside the allowed
three, and fails on `sorryAx`. The per-theorem footprint is the census's record,
not this page's: `guardOk_iff`'s reverse direction applies
`Classical.byContradiction` at four points, and any other `Classical.choice`
entry comes from the tactic automation of that particular proof.

**Fixtures.** All are kernel-checked definitions and examples in `Check.lean`;
each is a concrete value, not a sampled test.

| fixture | content | what it establishes |
| --- | --- | --- |
| `fixtureNss` | `alice` over `100/2` answers `(.success, true)`; `bob` answers `(.success, false)`; `bad` answers `(.error, true)`; every other query answers `(.unknownUser, false)`; `permits owner u := owner = "alice" ∧ InRange 100 2 u` | `fixtureNss_sound : fixtureNss.Sound`, so the NSS interface is inhabited by a concrete policy |
| `fixtureFile` | answers `true` exactly for `alice` over `100/2`; rows are `⟨⟨1000, "alice"⟩, 100, 1⟩` and `⟨⟨1000, "alice"⟩, 101, 1⟩` | `fixtureFile_sound : fixtureFile.Sound fixtureSnap` and `fixtureFile_zero : fixtureFile.Zero`; the positive answer is true, so the interval theorem's file disjunct is instantiated rather than vacuous |
| `fixtureSnap` | identity snapshot `⟨1000, ["alice"]⟩` | the snapshot the file backend is queried under |
| `fixtureMem` | block `1` the passwd record (name pointer to block `2` at offset `0`, ids at `16` and `20`); block `2` the stored name `[97,108,105,99,101,0]` | `NameAtB fixtureMem 2 0 aliceName` and `PasswdAtB fixtureMem 1 fixturePasswd` by `decide`, and the two bridges |
| `fixtureStatMem` | block `3` a 144-byte stat record with the ids at `28` and `32` | `StatAtB fixtureStatMem 3 fixtureStat` by `decide` and `statAt_of_statAtB` |
| `fixtureCallMem` | block `3` a 144-byte block holding the owner name at `0` and the stat ids at `28`/`32` | one heap meets both the `have_sub_uids` and the `fstat` preconditions, so `effectful_calls_step` is instantiated once |
| `fixtureRequestMem` | block `4` a 12-byte buffer holding `"1000 1000 1"` | the `write_full` request bytes and the precondition at count `11`, not `12` |

`fixturePasswd` is `⟨aliceName, 1000, 1000⟩`; `fixtureStat` and `fixtureCreds`
are `⟨1000, 1000⟩`; `aliceName` is `[97,108,105,99,101]`.

**What the witnesses check.**

- The record relations decide by computation at the fixtures, and the three
  bridges carry the `Bool` facts to the `Prop` facts.
- `#guard` evaluates the wrapper and the selector: `haveSubUids (some
  fixtureNss)` true for `alice` at `100/2`, false for `bad` (found under an error
  status) and for `bob` (success, not found), true for `fixtureFile` at `alice`
  `100/2`, and false at `alice` `100/0`; `wantSubuidFile` true for `none/65536`,
  false for `none/0` and for `some fixtureNss/65536`.
- The file branch is instantiated pointwise and as `Covers`:
  `fixtureFile_covers` via `haveSubUids_file_covers`; `haveSubUids_positive` at
  `h = none` yields the file disjunct; `covers_interval_iff` at `100/2`;
  `covers_point` at `100` and `101`; `covers_subinterval` at the admitted
  subinterval `101/1`; `authorized_of_positive` at `100/2`.
- The NSS branch's wrapper answer is checked by the `#guard` above.
  `fixtureCall_post` derives the actual `.int 1` post from
  `haveSubUidsKernel_satisfies` on the combined heap, so
  `haveSubUidsKernel_true` and `haveSubUidsKernel_positive` are applied to a
  closed post, with the fixture's `fixtureNss_sound` supplied as the interface.
- The guard's cases are proof terms: accepted at `grantAux = false`, accepted
  through the aux-group bypass at `grantAux = true` with a `pw_gid` mismatch, and
  the four rejections (`guard_rejects_uid`, `guard_rejects_gid`,
  `guard_rejects_target_uid`, `guard_rejects_target_gid`); `guardOk_iff` at the
  fixture values.
- The calls: the `write_full` request bytes and precondition; `get_my_pwent`'s
  success and failure transitions and the success post; the `fstat` success
  transition (`= .ok (.int 0) (statWrite …)`) and post, and the failure `-1` with
  an unchanged heap; and `effectful_calls_step` once on `fixtureCallMem`,
  producing both `FstatStep` (a write inside `range 3 0 144`) and
  `HaveSubUidsStep` (no writes).

**Non-vacuity.** Three cases keep the contracts from being met by a constant, and
each is exercised concretely:

- the NSS error-with-found-true case (`"bad"`, status `error`, `found = true`)
  answers `false`, so the status conjunct carries weight on its own, distinct
  from the not-found case (`"bob"`);
- a gapped row set — `gappedRows` covering `300` and `302` — leaves uid `301`
  uncovered: `pointCovered` is false at `301` and `coversDecision` is false for
  `gappedMap`, so coverage is not confused with endpoint coverage;
- `writeFullKernel_rejects` at `res = 2` shows that a result outside `{0, -1}`
  satisfies no post, so the two-outcome contract is not the trivial `True`.

## 9. Reproduction and imports

The toolchain is the pinned Lean 4.35.0 of `lean-toolchain`, from the repository
root:

```bash
lake build Sealean.Newuidmap.Extern
lake env lean tests/newuidmap/extern/Check.lean
bash tests/newuidmap/extern/run.sh
```

The first command compiles the module; the second elaborates the census and runs
the `#guard` facts; the third performs the same two steps and then enforces the
census conditions, exiting nonzero on a missing report, an unexpected axiom, or
`sorryAx`. `run.sh` locates the repository root itself, so it may be invoked from
anywhere.

When the pinned `lake` is not the default one on `PATH`, name it through the
script's `LAKE` hook:

```bash
LAKE="$HOME/.elan/bin/lake" bash tests/newuidmap/extern/run.sh
```

The script honours `LAKE` when set; otherwise it prefers `$HOME/lean-bin/lake`,
then `$HOME/.elan/bin/lake`, when that file is executable, and falls back to
`lake` from `PATH`. The census is an explicit step, not part of `lake build`,
because the `Sealean` library globs cover the library modules only.

The module's imports are the boundary:

```lean
import Sealean.Newuidmap.Policy
import Sealean.Semantics.Extern
import Sealean.Contracts.Footprint
```

and `Sealean/Semantics/Extern.lean` imports `Sealean.Contracts.Footprint` and
`Sealean.Semantics.Run`. `Sealean.Contracts.Footprint` imports only
`Sealean.Core.Basic`, so the new module cannot cycle, and no realizer module is
imported: the interfaces of section 5 enter as hypotheses, never as definitions.
