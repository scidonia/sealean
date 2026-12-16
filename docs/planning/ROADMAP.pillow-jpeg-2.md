# Pillow JPEG case - release record (P4)

P0-P3 are landed: the pinned Pillow/libjpeg sources and contract, the
`Sealean/Pillow/Jpeg/Contract.lean` row-buffer/write contract, the
`GuardProof.lean` 20-theorem guard proof with the SOF3 refutation, and the native
ASan harness. The phase has no reader-facing record for its Lean side, README
does not list the Pillow unit, AGENTS lacks the conditional native check, and
the roadmap/pin pages need the draft-scale qualification and the forward link.

P4 is documentation only: one tracked record page, the README/AGENTS entries,
and the planning-page corrections. It owns no Lean or native code and must not
change a statement, the pinned bytes, or the measured results.

```json
{
"version": 2,
"collector": "dag/pillow-jpeg",
"base": "9ea5138",
"merge": "merge",
"delivery": "branch",
"ci": "advisory",
"gate": "~/.elan/bin/lake build && bash tests/checks/axioms.sh",
"interfaces": [],
"items": [
{
"id": "P4",
"title": "Record the Pillow JPEG case",
"outcome": "A tracked docs/pillow-jpeg.md answers which pinned C bytes and versions were checked, which geometry/guard path is covered, and what is claimed and trusted: the 26-theorem contract, the 20-theorem guard proof, the SOF3 600/1200 refutation, the 13/8 native checks, the axiom footprint, and the named reader/libjpeg/output boundaries. README lists the Pillow unit as the fourth kernel-checked unit; AGENTS records the conditional native check; the ROADMAP draft-scale qualification and the pin-page forward link are fixed.",
"dependsOn": [],
"ownedPaths": [
"README.md",
"docs/pillow-jpeg.md",
"AGENTS.md",
"docs/planning/pillow-source-pin.md",
"docs/planning/ROADMAP.pillow-jpeg.md"
],
"profile": "Focused",
"workflow": "build-first",
"evidence": [
"the record's three questions answered with source and theorem anchors",
"README fourth-unit entry and AGENTS conditional native check",
"the native command with its pinned-tree prerequisite and never-fetch rule",
"the draft-scale qualification and the pin-page forward link",
"link/prose checks"
],
"commit": "docs: record the Pillow JPEG case"
}
]
}
```
