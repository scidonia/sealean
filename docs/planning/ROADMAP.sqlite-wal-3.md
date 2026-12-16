# pointerOrder conservatism - item K

`pointerOrder` (`Sealean/C/Source/Exec.lean`) currently orders any two
same-block pointers by offset. That is more defined than C: a dead block or an
offset beyond the allocation is undefined behaviour in C, but the model returns
an ordering, so a proof could certify code C leaves undefined. The block's
identity is the model's allocation/object unit; the missing part is liveness and
extent, not the object unit.

K makes the rule conservative: a same-block comparison orders only when the
block is live (`m.block? b = some blk`) and both offsets are in `[0, blk.size]`
(one-past included); otherwise it faults `undefinedValue`. The WAL P1/P2 proofs
supply those facts from their admissions and loop invariants, so their statements
do not change. The docs lose the "liveness is not checked" caveat and state the
enforced rule.

```json
{
"version": 2,
"collector": "dag/sqlite-wal",
"base": "9672aa7",
"merge": "merge",
"delivery": "branch",
"ci": "advisory",
"gate": "~/.elan/bin/lake build && bash tests/checks/axioms.sh && bash tools/check_parser_source.sh --gate",
"interfaces": [],
"items": [
{
"id": "K",
"title": "Make pointerOrder conservative",
"outcome": "pointerOrder takes the memory and orders a same-block pair only when the block is live and both offsets are within the allocation's size (one past allowed); a dead block, an out-of-extent offset, or a cross-block pair faults undefinedValue. The source evaluation passes the memory; the WAL checksum/decoder proofs are adapted and stay green with unchanged statements; docs state the enforced rule and drop the approximation caveat.",
"dependsOn": [],
"ownedPaths": [
"Sealean/C/Source/Exec.lean",
"Sealean/Sqlite/Wal/Checksum.lean",
"Sealean/Checks.lean",
"docs/c-semantics.md",
"docs/sqlite-wal.md"
],
"profile": "Assurance",
"workflow": "build-first",
"evidence": [
"the live-block and in-extent preconditions in pointerOrder and evalExpr",
"a checked live case, dead-block fault, out-of-extent fault, and cross-block fault",
"the WAL P1/P2 re-gate with unchanged statements",
"docs no longer claim liveness is unchecked"
],
"commit": "c: require live in-extent pointers for order"
}
]
}
```
