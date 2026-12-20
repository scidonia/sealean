# Frontend translation fixtures

`units/` holds the checked-in `.i` inputs and `oracle/` the decoded Cabs
fixture. `units/manifest.tsv` records the bytes, sha256 and cpp vector of
`units/json_parser.c.i` and of the handwritten `units/signature.c.i`;
`oracle/manifest.tsv` records the same for `oracle/json_parser.cabs.json`.
`units/admitted.c.i` has no manifest row: its pin is recorded both in the
`Pinned values` list below and in the pin table of
`docs/planning/c-frontend.md` §8.7. Paths under `units/` and `oracle/` are
relative to this directory;
paths under `c/` and `docs/` are relative to the repository root.

`directive/` holds the checked-in fixtures for the additive `--directives` mode
of `tests/frontend/check.sh`: the positive and provenance fixtures, the
refusal fixtures under `directive/refusal/` listed in `directive/refusals.tsv`,
and their normative description in `tests/frontend/directive.contract.md`. The
group drives `Parser.parseUnit` and `Translate.translateUnit` through
`TranslateRun.lean --directives`; a no-argument run includes it alongside the
other groups.

`subset/` holds the checked-in fixtures for the additive `--subset` mode of
`tests/frontend/check.sh`, listed in `subset/manifest.tsv` as `admit` and
`refuse` rows, and described normatively in `tests/frontend/frontend.contract.md`
under F7. It includes the value-position post-increment admitted forms and
their excluded-context refusals, the null-pointer initializer, assignment,
explicit-cast, comparison, conditional-arm, call-argument and return forms,
and a registered-field helper with an allocation route. The group drives
`Parser.parseUnit` and `Translate.translateUnit` through
`TranslateRun.lean --subset`; a no-argument run includes it alongside the
other groups.

`structural/` holds the checked-in fixtures for the additive `--structural`
mode of `tests/frontend/check.sh`, described normatively in
`tests/frontend/frontend.contract.md` under F7b. The mode pins the exact
detail strings of the excluded structural diagnostics: the field-list struct
definition and anonymous struct `TSpec_struct` details (from
`refusal/struct-definition.c.i` and `refusal/anonymous-struct.c.i`, also
manifest rows), the `CabsEmemberof` dot-member detail for an expression
statement, an address-of member and a statement post-increment lvalue, the
`PDecl` pointer-depth detail, the preserved unknown-tag and by-value struct
details, the parser's `_Atomic` qualifier and type refusals (from
`tests/parser/refusal/atomic-qual.c.i` and `atomic-type.c.i`), and the
`Q_Atomic`/`TSpec_Atomic` translation refusals reached by injecting the
qualifier or specifier into a parsed empty function. The group drives
`Parser.parseUnit` and `Translate.translateUnit` through
`TranslateRun.lean --structural`; a no-argument run includes it alongside the
other groups.

## Pinned values

`units/json_parser.c.i`, `units/signature.c.i` and
`oracle/json_parser.cabs.json` are pinned by their manifests;
`units/admitted.c.i` is pinned here.

- `units/json_parser.c.i`: 11,492 bytes, sha256
  `117f842af233faaf0cc3008e10240db28504ec40fc58ea5a2909063ff8631913`.
- `units/signature.c.i`: 163 bytes, sha256
  `1a90d28e9244ee6893724899394ba192aad58fe38f93c19cc8452cff4f4834c4`.
- `units/admitted.c.i`: 897 bytes, sha256
  `89063c6aa4653e63d6aeb80d39b2d29eea0993e83e59592cd03233cd3be0ea98`.
- `oracle/json_parser.cabs.json`: 1,155,455 bytes, sha256
  `0a471777631d7a204cfd78f6a43e0101b5ee54c3b8b8c4fc95dd9f33cb3864ee`.

A regeneration that moves any digest is a contract change, not a refresh.

## Regeneration

`units/json_parser.c.i` is produced by preprocessing `c/json_parser.c` with the
cpp vector recorded in `docs/planning/lean-c-parser.md` section 2.1 in the
oracle staging layout (`repo` -> the repository,
`prefix/lib/cerberus-lib/runtime` -> the supplied runtime). The oracle fixture
is produced by the C2-built OCaml driver with the recipe in
`docs/planning/cerberus-oracle.md` sections 3-4. `units/signature.c.i` and
`units/admitted.c.i` are checked-in snippets that this cpp vector does not
produce; the unit manifest records `signature`'s cpp spelling as `handwritten`,
and `admitted.c.i` has no manifest row. Neither regeneration step is part of
`lake build` or `check.sh`; neither fetches anything.

The oracle fixture was produced from compact JSON. The digest of the pretty
JSON was not retained when the fixture was produced, so the oracle manifest
records only the compact fixture's bytes and sha256 and does not carry a
`pretty_sha256` column.
