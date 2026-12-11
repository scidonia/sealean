# SeaLean handoff — `newuidmap` authorization and executable models

## Decision

Build a small Lean theory of UID-map authorization, with an executable reference model. Prove the pinned C slice refines the theory in SeaLean. Use differential and property-based tests to validate C representation boundaries, the executable model, and the behavior of any adapters. Give the first milestone a byte-level exit condition so a proof of an abstract verifier cannot stand in for the source program.

Baseline is shadow-utils at `038dee1d`. Resolve the full commit hash, pin the source closure and record one Linux LP64 build profile, including configured helper providers and widths for `unsigned int`, `unsigned long`, `size_t`, `ptrdiff_t`, `uid_t` and `gid_t`. Start with local-file delegation over an already-loaded database. Scope the claim to the outside/parent UID coordinate used by the helper. Initial-host UID identity would require an additional namespace-composition claim.

## Correct the input theory

The gap register's one-row predicate is too strong for the file backend. At the pinned revision, `have_range` finds a row covering the current start, advances to `last + 1` when more of the request remains, and looks up the next row. One request can therefore be authorized by multiple rows. Mere overlap is insufficient. The semantic requirement is coverage of **every** requested UID by the caller's delegation, or the singleton self-map allowed by the pinned `verify_range`. A row for another principal contributes no coverage. [File backend](https://github.com/shadow-maint/shadow/blob/038dee1d/lib/subordinateio.c#L560-L605) · [Self-map rule](https://github.com/shadow-maint/shadow/blob/038dee1d/src/newuidmap.c#L31-L46)

Use half-open intervals over `Nat` at the policy layer. Use a typed mapping record with named fields `inside`, `outside` and `count`; relate these to C's `upper`, `lower`, `count`. The schematic Lean declarations below describe the target interface.

```lean
def Covers (ds : List Delegation) (caller : Principal) (m : Mapping) : Prop :=
  ∀ uid, m.outside ≤ uid → uid < m.outside + m.count →
    ∃ d ∈ ds, d.owner = caller ∧ d.start ≤ uid ∧ uid < d.start + d.count

def Authorized (ds : List Delegation) (caller : Principal) (m : Mapping) : Prop :=
  0 < m.count ∧
    (Covers ds caller m ∨ (m.count = 1 ∧ m.outside = caller.uid))
```

Tie `d.owner = caller` to an explicit owner-resolution relation. The file lookup uses stored owner names and has additional owner matching logic. Start from resolved rows and a stable identity snapshot. Check the actual owner-resolution cases before claiming equivalence for arbitrary files. Define a finite interval-cover decision procedure and prove it decides `Covers`. Use interval endpoints so it does not enumerate every UID. Prove soundness of the C scan with a covered-prefix invariant and strictly advancing frontier. Claim completeness for the file implementation only after proving the lookup and database assumptions it requires. [Owner lookup](https://github.com/shadow-maint/shadow/blob/038dee1d/lib/subordinateio.c#L211) · [Delegation backends](https://man7.org/linux/man-pages/man5/subuid.5.html)

For NSS, specify backend soundness separately. A positive `has_range` result for the selected principal and requested interval entails permission for every UID in that interval under the configured backend policy. The wrapper's successful-status and positive-result check can be proved against that contract. The file backend's search strategy supplies no evidence about an arbitrary plugin's implementation. [NSS wrapper](https://github.com/shadow-maint/shadow/blob/038dee1d/lib/subordinateio.c#L638-L650)

## Three layers

| Layer | Deliverable | How to check it |
| --- | --- | --- |
| Policy | Principal, delegation snapshot, interval algebra, `Authorized`, and an executable decision procedure | Lean proves soundness and completeness of the executable policy. Check small finite domains exhaustively during development. |
| C source and representation | Concrete argv parsing, verification, serialization and write-call composition for the pinned C | Source-execution theorems under SeaLean's C semantics. Derive every helper premise from an actual caller or a named environment contract. Audit the theorem type and source-to-AST trust boundary. |
| Environment | Contracts for database loading, credentials, target handles, syscall outcomes, allocation and logging | Differential or integration checks against each supported configuration. Report which contracts remain trusted. Kernel application of the mapping is a separate theorem. |

### Required C obligations

- **Parse and arithmetic.** Prove that successful `get_map_ranges` returns the ordered triples and that each endpoint addition is representable under the admitted target profile. Derive the positive-count bound and the bound on both starts from the actual calls to `a2i`. The source requests base 0 for CLI input. Read the selected conversion helper before fixing the accepted syntax, especially signs, prefixes, whitespace and failure status. Check argument-count arithmetic, allocation-size arithmetic and pointer differences as separate obligations, with named admission bounds if required. The map encoder emits decimal. [Parser](https://github.com/shadow-maint/shadow/blob/038dee1d/lib/idmapping.c#L34-L80) · [Conversion helper](https://github.com/shadow-maint/shadow/blob/038dee1d/lib/atoi/a2i.h)
- **Authorization.** Prove that `verify_range` implies `Authorized` and that every row in the same list reaching serialization passed verification. Cover the positive backend result, the singleton self-map, rejection, and fail-stop behavior. Show that verification and any intervening effects preserve the mapping buffer. [Verifier](https://github.com/shadow-maint/shadow/blob/038dee1d/src/newuidmap.c#L31-L66)
- **Formatting.** Give the three-field decimal format an independent decoder and prove `decode (encode rows) = some rows`. Relate the actual formatting loop to `encode`, including buffer extent, advancing position, and the exact byte count handed to the writer. Compare lists with deliberately distinct inside and outside values so swapped columns are observable. [Writer](https://github.com/shadow-maint/shadow/blob/038dee1d/lib/idmapping.c#L192-L220)
- **Identity and effects.** Model the observed credential, passwd and target-stat results. The C guard compares real UID against `pw_uid` and target `st_uid`, and has separate real-GID and configured group conditions. Prove these comparisons from source if including `main`. Contract OS facts about handle identity and the selected file. Give effects on the mapping buffer, database snapshot and event trace explicitly. Keep the effects of capability transitions at a named boundary, including their failure behavior. [Entry and identity checks](https://github.com/shadow-maint/shadow/blob/038dee1d/src/newuidmap.c#L77-L150) · [Map ABI](https://man7.org/linux/man-pages/man7/user_namespaces.7.html)

### Allocation, reallocation and ownership

Reuse the abstract heap and the freshness, bounds and frame lemmas in `Sealean/Semantics/Alloc.lean`. Its allocation kernel provides an always-successful model step with undefined writable bytes, and its release kernel requires a live non-null base pointer. Bind the actual C allocator calls through named source-level contracts that add initialization, alignment, failure and ownership. Keep libc allocator internals behind these contracts.

| Call | Contract for the selected build |
| --- | --- |
| `calloc_T(n, struct map_range)` | A non-null result owns a fresh, suitably aligned allocation for the checked array extent, with zeroed storage. Null returns no new owned region and leaves caller-owned memory unchanged. Pin zero-size behavior separately if reachable. Prove the parser establishes a fully initialized mapping record before any consumer reads it. |
| `xmalloc_T(bufsize, char)` | Normal return supplies a fresh writable allocation for the requested extent, with no initialization guarantee. Allocation failure takes the wrapper's exit path. Prove the disjointness of the serialization buffer and verified maps. Prove the buffer-size expression is representable **before** the call and that only bytes initialized by formatting reach the write request. |
| `free(p)` | Consume a live owned base pointer and invalidate its region, preserving unrelated allocations. If a null call is reachable, handle it as a no-op in the C-facing contract. Follow the actual cleanup and exit paths, including any storage whose lifetime ends at process exit. |
| `reallocf_T(p, n, T)` | Only model this if it enters the selected backend slice. On success, preserve the common prefix and update extent and ownership. Treat old aliases as invalid after successful reallocation even when the address is reused. Newly added storage has no initialization guarantee. On failure the pinned wrapper releases the original allocation. Account for the wrapper's zero-size normalization where relevant. |

Prove that the parser, verifier and formatter use the same live mapping array, with checked stride, element count and initialized fields. Carry an initialized-prefix invariant for the output buffer. Model failure explicitly as a nullable or exiting outcome. If the source adapter lacks effectful extern calls, add the smallest contract-driven call rule that represents those outcomes. An always-successful abstract allocation is sufficient for a smoke fixture; the generic write-request theorem must also cover reachable allocation failure.

In the unprivileged differential harness, compare outcomes and observables, such as the initialized prefix, release events and absence of a map-write request on an allocation failure. Inject failure at each allocation site in scope. Use a heap checker on the local C harness where available. Freshness, framing and ownership for all admitted runs are proof obligations.

[SeaLean allocation kernels](https://github.com/scidonia/sealean/blob/8e549ba/Sealean/Semantics/Alloc.lean) · [Shadow calloc wrapper](https://github.com/shadow-maint/shadow/blob/038dee1d/lib/alloc/calloc.h) · [Shadow malloc wrapper](https://github.com/shadow-maint/shadow/blob/038dee1d/lib/alloc/malloc.h) · [Shadow free-on-error wrapper](https://github.com/shadow-maint/shadow/blob/038dee1d/lib/alloc/reallocf.h)

### First public theorem

Instrument the model at the `write_full` call boundary. For every admitted source execution, if it reaches a write request to the modeled target's `uid_map`, the bytes decode to **exactly the list that passed verification**, and each decoded row satisfies `Authorized` for the bound caller and delegation snapshot. Prove this implication even when the write helper returns an error. Add a corollary that rejection by the authorization loop prevents a map-write request on that trace. Supply nonvacuity witnesses for a write request, a singleton self-map and a rejection.

This is a theorem about the requested bytes under a named target-handle contract. Any later theorem about bytes actually written or mappings installed needs a separate syscall/kernel model, including partial I/O, failure, and kernel acceptance. Keep compiler and binary correspondence outside the first claim.

## Differential and property-based tests

Run tests alongside the proof. Test results are evidence about the sampled C behavior and the chosen model boundary. The source theorem supplies universal coverage within its stated assumptions.

| Comparison | Harness and oracle |
| --- | --- |
| C conversion and formatting vs executable Lean | Compile the pinned helpers into an unprivileged local harness. Compare parse success, ordered values and exact serialized bytes. Pin build profile and locale. Treat errno details as observables only where the contract names them. |
| Loaded file backend vs Lean coverage | Run the selected source path over synthetic rows and deterministic owner-resolution fixtures. Include single-row coverage, adjacent rows, overlap with an uncovered gap, rows belonging to another principal, and the singleton self-map. Compare the exact policy only on the documented admitted snapshot domain. Record expected backend differences explicitly. |
| Selected end-to-end C slice vs Lean trace model | Stub credentials, database opening, capabilities and writes with deterministic interfaces and capture the proposed bytes in memory. Compare reject versus write request and the entire byte payload. Include failure outcomes for the stubbed effects. Run without setuid or writes to procfs. |
| Harness and oracle checks | Use synthetic changes such as swapped output columns, a weakened coverage predicate, or an altered upper bound. Require the tests to distinguish the changed model. Keep deterministic seeds and small independently reviewed fixtures. |

Generate structured lists and database rows near interval boundaries, then vary argv strings separately. Maintain separate checks for parser acceptance, authorization and serialization so a common failure in two stages cannot hide a mismatch. For each discrepancy, record the source pin, configuration, which interface failed to agree, and whether the specification, C reader, environment contract, or test oracle needs correction. Confirm any remaining security-sensitive discrepancy through the project's private reporting process.

## Work order

| Task | Depends on | Exit condition |
| --- | --- | --- |
| A · Freeze the source and build profile | — | Full commit, source digests, selected helper implementations, ABI widths, and an inventory of C grammar/features on the proof path. |
| B · Define policy and executable reference | A | Lean coverage laws and decision procedure checked. Adjacent rows, gapped rows and self-map are distinct fixtures. |
| C · Admit the smallest C slice | A | The source reader admits one real check-and-format path. Extend reusable syntax and semantics only where consumed. Give each addition a positive and negative check. Bind the reachable allocation and release helpers to the contracts above. Record read/write and failure effects for remaining externs. |
| D · Prove file-backend soundness and verifier composition | B, C | Concrete `have_range` implies coverage over the selected snapshot. Successful list traversal discharges every row's authorization and preserves the list. |
| E · Close representation and write request | B, C, D | C parser bounds, exact encoder round trip and a write-request theorem linked to the verified list. Check the full proof on the pinned sources. |
| F · Build differential checks | A, B | Local unprivileged harness with reproducible cases, a pinned profile and a visible oracle. Integrate with E for the final review. |
| G · Expand the environment claim | E, F | Choose one follow-up: actual file parsing and owner resolution, a concrete NSS plugin, or a stronger target-handle/kernel boundary. Publish the exact additional theorem and assumptions. |

**First merge.** Land the corrected policy, the executable coverage decision, and one real C-to-serialized-bytes path for a positive mapping with distinct inside and outside fields. Count that path as evidence for source plumbing. Close the pilot when the generic write-request theorem derives authorization for every row, with the local-file authority result proved and remaining environment contracts enumerated.

For release evidence, record the full Lean theorem statement and transitive axiom footprint, reproduce the source gate from clean pins, run the full project build and differential checks, and document which parts of `main`, the file backend and the OS each definition covers. Reject `sorryAx` and unrecorded axioms. A proof stated directly over a hand-written Lean reimplementation can support model development and differential testing; the source claim must consume the pinned C program in the source semantics.
