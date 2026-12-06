# JSON parser correctness DAG

The goal is a theorem that the C JSON producer is correct against the JSON
specification. The proof lives in Sealean's C semantics and composes with the
reference semantics already proved in Lean-LLVM through the `Reference` /
`Producer` interface in `Sealean/Json/Contract.lean`.

The work splits into four bands:

- **Semantics and proof principles.** The computable interpreter and the first
  scanner loop are the base. The generic loop rule, calls, fields, arrays,
  allocation and extern-kernel contracts extend the semantics to the producer's
  C subset.
- **Scanner primitives.** Whitespace, numbers, literals, strings and packed
  record emission, each a total-correctness proof at its own contract.
- **Grammar.** The structural stack machine and the full value grammar,
  including strings, UTF-8, escapes and refusals.
- **Producer and composition.** Stage-1 kernel contracts, the tape walk, the
  ABI header and records, `Agrees` at the Lean-LLVM reference, and the final
  `SpecCorrect` instantiation.

Items are independent where the interface registry says so. Paths are disjoint;
no two items edit the same file. `W0` and `S0` are already landed on the base
revision and are recorded here for their interfaces.

```json
{
  "version": 2,
  "amendments": [
    {
      "revision": 2,
      "source": "#proposal",
      "reason": "M1's gate required the root import and its semantics change contradicted five status documents",
      "changes": [
        {
          "item": "M1",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "Sealean/Core/Ty.lean",
            "Sealean/Core/Expr.lean",
            "Sealean/Core/Stmt.lean",
            "Sealean/Semantics/Eval.lean",
            "Sealean/Semantics/Step.lean",
            "Sealean/Semantics/Run.lean",
            "Sealean/Semantics/Call.lean"
          ],
          "to": [
            "Sealean.lean",
            "Sealean/Core/Ty.lean",
            "Sealean/Core/Expr.lean",
            "Sealean/Core/Stmt.lean",
            "Sealean/Semantics/Eval.lean",
            "Sealean/Semantics/Step.lean",
            "Sealean/Semantics/Run.lean",
            "Sealean/Semantics/Call.lean",
            "docs/c-semantics.md",
            "docs/roadmap-c-semantics.md",
            "docs/json-correctness.md",
            "docs/json-spec.md",
            "README.md"
          ],
          "basis": "boundary"
        }
      ]
    },
    {
      "revision": 3,
      "source": "#proposal",
      "reason": "an extern step needs the statement, expression, step and interpreter files",
      "changes": [
        {
          "item": "M4",
          "field": "ownedPaths",
          "kind": "ownership",
          "from": [
            "Sealean/Semantics/Extern.lean",
            "Sealean/Contracts/Extern.lean"
          ],
          "to": [
            "Sealean/Semantics/Extern.lean",
            "Sealean/Contracts/Extern.lean",
            "Sealean/Semantics/Step.lean",
            "Sealean/Semantics/Run.lean",
            "Sealean/Core/Stmt.lean",
            "Sealean/Core/Expr.lean"
          ],
          "basis": "boundary"
        }
      ]
    }
  ],
  "collector": "dag/json-proof",
  "base": "origin/main",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "~/.elan/bin/lake build && bash tests/checks/axioms.sh",
  "interfaces": [
    {
      "id": "RUN",
      "name": "computable interpreter",
      "owner": "W0",
      "surface": [
        "Sealean/Semantics/Run.lean"
      ]
    },
    {
      "id": "WHILE",
      "name": "generic loop rule",
      "owner": "W1",
      "surface": [
        "Sealean/Proofs/While.lean"
      ]
    },
    {
      "id": "CALL",
      "name": "call and return semantics",
      "owner": "M1",
      "surface": [
        "Sealean/Semantics/Call.lean"
      ]
    },
    {
      "id": "EXTERN",
      "name": "extern kernel contracts",
      "owner": "M4",
      "surface": [
        "Sealean/Semantics/Extern.lean"
      ]
    },
    {
      "id": "WS",
      "name": "whitespace scanner",
      "owner": "B1",
      "surface": [
        "Sealean/Examples/Whitespace.lean"
      ]
    },
    {
      "id": "NUM",
      "name": "number scanner",
      "owner": "B2",
      "surface": [
        "Sealean/Examples/Number.lean"
      ]
    },
    {
      "id": "LIT",
      "name": "literal scanner",
      "owner": "B3",
      "surface": [
        "Sealean/Examples/Literal.lean"
      ]
    },
    {
      "id": "STR",
      "name": "string scanner",
      "owner": "B4",
      "surface": [
        "Sealean/Examples/String.lean"
      ]
    },
    {
      "id": "EMIT",
      "name": "record emission",
      "owner": "B5",
      "surface": [
        "Sealean/Examples/Emit.lean"
      ]
    },
    {
      "id": "GRAMMAR",
      "name": "structural grammar",
      "owner": "C1",
      "surface": [
        "Sealean/Examples/Grammar.lean"
      ]
    },
    {
      "id": "FULL",
      "name": "full value grammar",
      "owner": "C2",
      "surface": [
        "Sealean/Examples/FullGrammar.lean"
      ]
    },
    {
      "id": "STAGE1",
      "name": "stage-1 kernel contracts",
      "owner": "D1",
      "surface": [
        "Sealean/Json/Stage1.lean"
      ]
    },
    {
      "id": "SPEC",
      "name": "reference and producer contract",
      "owner": "S0",
      "surface": [
        "Sealean/Json/Contract.lean"
      ]
    }
  ],
  "items": [
    {
      "id": "W0",
      "title": "Computable interpreter and first scanner loop",
      "outcome": "The relational step is a computable function with a sound fuel runner, and size_t skip is total correct at its call contract.",
      "dependsOn": [],
      "ownedPaths": [
        "Sealean/Semantics/Run.lean",
        "Sealean/Examples/Skip.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "Step_stepFun",
        "run_sound",
        "skip_totalCorrect",
        "axiom report: propext, Classical.choice, Quot.sound; no sorryAx"
      ],
      "commit": "semantics: prove a C scanner loop total correct"
    },
    {
      "id": "S0",
      "title": "Reference/producer specification",
      "outcome": "The JSON contract is an interface with Agreement, Correct, Complete and SpecCorrect, and Agreement plus the reference theorems yields SpecCorrect.",
      "dependsOn": [],
      "ownedPaths": [
        "Sealean/Json/Contract.lean",
        "docs/json-spec.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "specCorrect_of_agrees reports no axioms",
        "docs/json-spec.md maps every field to Lean-LLVM"
      ],
      "commit": "json: specify the producer contract against the reference semantics"
    },
    {
      "id": "W1",
      "title": "Generic loop rule",
      "outcome": "A while loop over the computable semantics is proved total from an invariant and a strictly decreasing variant, parametrized by the loop condition and body.",
      "dependsOn": [
        "W0"
      ],
      "consumes": [
        "RUN"
      ],
      "ownedPaths": [
        "Sealean/Proofs/While.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "while_rule theorem",
        "one fixture loop discharged through the rule",
        "axiom report"
      ],
      "commit": "proof: add the generic while rule"
    },
    {
      "id": "M1",
      "title": "Calls, fields and arrays",
      "outcome": "The semantics executes first-order calls with frames and returns, and struct fields and array elements are lvalues over caller memory with typed loads, stores and address computation; the step function and interpreter cover all of them.",
      "dependsOn": [
        "W0"
      ],
      "consumes": [
        "RUN"
      ],
      "ownedPaths": [
        "Sealean.lean",
        "Sealean/Core/Ty.lean",
        "Sealean/Core/Expr.lean",
        "Sealean/Core/Stmt.lean",
        "Sealean/Semantics/Eval.lean",
        "Sealean/Semantics/Step.lean",
        "Sealean/Semantics/Run.lean",
        "Sealean/Semantics/Call.lean",
        "docs/c-semantics.md",
        "docs/roadmap-c-semantics.md",
        "docs/json-correctness.md",
        "docs/json-spec.md",
        "README.md"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "call and return step rules",
        "field and element load/store fixtures",
        "Step_stepFun covers call states",
        "interpreter fixture with one call"
      ],
      "commit": "semantics: add calls, fields and arrays"
    },
    {
      "id": "M3",
      "title": "Allocation contract",
      "outcome": "Allocation and release are extern call contracts with freshness, extent and release semantics, so a program allocates through the kernel boundary without a new statement.",
      "dependsOn": [
        "M4"
      ],
      "consumes": [
        "EXTERN"
      ],
      "ownedPaths": [
        "Sealean/Semantics/Alloc.lean"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "alloc/free step rules",
        "freshness and extent theorems",
        "interpreter fixture"
      ],
      "commit": "semantics: add program allocation"
    },
    {
      "id": "M4",
      "title": "Extern kernel contracts",
      "outcome": "A call to an external kernel is a semantic step governed by a named pre/post contract; the producer can call the stage-1 SIMD units without modelling their instructions.",
      "dependsOn": [
        "M1"
      ],
      "consumes": [
        "CALL"
      ],
      "ownedPaths": [
        "Sealean/Semantics/Extern.lean",
        "Sealean/Contracts/Extern.lean",
        "Sealean/Semantics/Step.lean",
        "Sealean/Semantics/Run.lean",
        "Sealean/Core/Stmt.lean",
        "Sealean/Core/Expr.lean"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "extern step and call rule",
        "a fixture kernel call satisfies its contract",
        "contract composition"
      ],
      "commit": "semantics: add extern kernel contracts"
    },
    {
      "id": "B1",
      "title": "Whitespace scanner",
      "outcome": "A C whitespace scanner over a caller buffer returns the first non-whitespace index or the end, leaves the heap unchanged, and is total correct at its contract.",
      "dependsOn": [
        "W1"
      ],
      "consumes": [
        "WHILE"
      ],
      "ownedPaths": [
        "Sealean/Examples/Whitespace.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "SatisfiesTotal at the scanner contract",
        "prefix-all-whitespace and first-non-whitespace post",
        "axiom report"
      ],
      "commit": "examples: verify the whitespace scanner"
    },
    {
      "id": "B2",
      "title": "Number scanner",
      "outcome": "A C unsigned-decimal scanner consumes a maximal digit run, rejects overflow of the target width, and is total correct at its contract.",
      "dependsOn": [
        "W1"
      ],
      "consumes": [
        "WHILE"
      ],
      "ownedPaths": [
        "Sealean/Examples/Number.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "digit-run maximality and value bound",
        "overflow refusal",
        "axiom report"
      ],
      "commit": "examples: verify the number scanner"
    },
    {
      "id": "B3",
      "title": "Literal scanner",
      "outcome": "A C literal scanner accepts null, true and false exactly and returns their end index, total correct at its contract.",
      "dependsOn": [
        "W1"
      ],
      "consumes": [
        "WHILE"
      ],
      "ownedPaths": [
        "Sealean/Examples/Literal.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "three literal arms and their refusal",
        "SatisfiesTotal",
        "axiom report"
      ],
      "commit": "examples: verify the literal scanner"
    },
    {
      "id": "B4",
      "title": "String scanner",
      "outcome": "A C string scanner consumes a quoted string, validates escapes and UTF-8, and is total correct at its contract.",
      "dependsOn": [
        "W1"
      ],
      "consumes": [
        "WHILE"
      ],
      "ownedPaths": [
        "Sealean/Examples/String.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "raw, escape and UTF-8 arms",
        "unterminated and bad-escape refusals",
        "axiom report"
      ],
      "commit": "examples: verify the string scanner"
    },
    {
      "id": "B5",
      "title": "Record emission",
      "outcome": "A C store writes a packed 64-bit record with the kind and source span, and the written buffer decodes to the token, total correct at its contract.",
      "dependsOn": [
        "W1"
      ],
      "consumes": [
        "WHILE"
      ],
      "ownedPaths": [
        "Sealean/Examples/Emit.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "enc/dec round-trip for kind and 30-bit spans",
        "SatisfiesTotal of the record store",
        "axiom report"
      ],
      "commit": "examples: verify record emission"
    },
    {
      "id": "C1",
      "title": "Structural grammar",
      "outcome": "A C state machine over a caller stack accepts exactly the bracket, comma and colon structure, emitting the structural records, and is total correct at its contract.",
      "dependsOn": [
        "B1",
        "B2",
        "B3",
        "B5"
      ],
      "consumes": [
        "WS",
        "NUM",
        "LIT",
        "EMIT"
      ],
      "ownedPaths": [
        "Sealean/Examples/Grammar.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "stack invariant and depth bound",
        "accept/refuse agreement with the structural relation",
        "axiom report"
      ],
      "commit": "examples: verify the structural grammar"
    },
    {
      "id": "C2",
      "title": "Full value grammar",
      "outcome": "The state machine consumes strings, numbers, literals and nested containers, matches the JSON value relation, and is total correct with the §5.1 limits and refusal offsets.",
      "dependsOn": [
        "C1",
        "B4"
      ],
      "consumes": [
        "GRAMMAR",
        "STR"
      ],
      "ownedPaths": [
        "Sealean/Examples/FullGrammar.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "value relation agreement",
        "limit outcomes and refusal offsets",
        "axiom report"
      ],
      "commit": "examples: verify the full value grammar"
    },
    {
      "id": "D1",
      "title": "Stage-1 kernel contracts",
      "outcome": "The entry positions, escape list, UTF-8 verdict and block masks are named extern contracts with the Lean-LLVM unit specifications, and their conjunction is available to the walk proof.",
      "dependsOn": [
        "M4"
      ],
      "consumes": [
        "EXTERN"
      ],
      "ownedPaths": [
        "Sealean/Json/Stage1.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "four kernel contracts and their conjunction",
        "hash pins to the Lean-LLVM unit proofs",
        "axiom report"
      ],
      "commit": "json: add stage-1 kernel contracts"
    },
    {
      "id": "D2",
      "title": "Tape walk",
      "outcome": "The C walk over the staged arrays emits the reference token stream on every input, or refuses with the reference's reason, total correct at its contract.",
      "dependsOn": [
        "C2",
        "D1",
        "M1",
        "M3"
      ],
      "consumes": [
        "FULL",
        "STAGE1",
        "EMIT"
      ],
      "ownedPaths": [
        "Sealean/Json/Walk.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "walk simulation against the value relation",
        "record agreement",
        "axiom report"
      ],
      "commit": "json: verify the tape walk"
    },
    {
      "id": "D3",
      "title": "Tape ABI",
      "outcome": "The header, status, refusal payload and record buffer decode to the observation the specification names, with the count and extent contract.",
      "dependsOn": [
        "B5",
        "S0"
      ],
      "consumes": [
        "EMIT",
        "SPEC"
      ],
      "ownedPaths": [
        "Sealean/Json/Abi.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "header and record decode theorems",
        "extent 16 + 8*count",
        "axiom report"
      ],
      "commit": "json: verify the tape ABI"
    },
    {
      "id": "D4",
      "title": "Producer agreement",
      "outcome": "The C producer's observation agrees with the Lean-LLVM reference on every input: the same tokens on success, the same status and refusal payload otherwise.",
      "dependsOn": [
        "D2",
        "D3",
        "S0"
      ],
      "consumes": [
        "FULL",
        "STAGE1",
        "SPEC"
      ],
      "ownedPaths": [
        "Sealean/Json/Correct.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "Agrees leanllvmReference cProducer",
        "both acceptance and refusal directions",
        "axiom report"
      ],
      "commit": "json: prove producer agreement"
    },
    {
      "id": "D5",
      "title": "JSON specification theorem",
      "outcome": "SpecCorrect leanllvmReference cProducer follows from producer agreement, with soundness, refusal and completeness at the limits.",
      "dependsOn": [
        "D4",
        "S0"
      ],
      "consumes": [
        "SPEC"
      ],
      "ownedPaths": [
        "Sealean/Json/Main.lean"
      ],
      "profile": "Assurance",
      "workflow": "lean-proof",
      "evidence": [
        "specCorrect_of_agrees applied",
        "no axioms beyond the allowed set",
        "no sorryAx"
      ],
      "commit": "json: prove the JSON specification theorem"
    },
    {
      "id": "D6",
      "title": "Artifact alignment",
      "outcome": "The proved producer is the measured source: source hash, build configuration, corpus and binary are recorded and checked against the benchmark artifact.",
      "dependsOn": [
        "D5"
      ],
      "ownedPaths": [
        "Sealean/Json/Artifact.lean",
        "experiments/json-bench/"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "source and binary hashes",
        "check script",
        "benchmark rerun at the recorded revision"
      ],
      "commit": "json: align the proof artifact with the benchmark"
    },
    {
      "id": "D7",
      "title": "Proof report",
      "outcome": "The final report names the theorem, the allowed axioms, the source and artifact at each boundary, and the evidence for every item.",
      "dependsOn": [
        "D6"
      ],
      "ownedPaths": [
        "docs/json-proof.md",
        "Sealean/Checks.lean"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "lake build",
        "axiom report",
        "documented trust boundary"
      ],
      "commit": "docs: report the JSON proof"
    }
  ],
  "settlements": [
    {
      "interface": "RUN",
      "commit": "09d80ca",
      "reason": "interpreter and skip loop landed"
    },
    {
      "interface": "SPEC",
      "commit": "b02da46",
      "reason": "reference/producer contract landed"
    },
    {
      "interface": "WHILE",
      "commit": "89bc19d",
      "reason": "generic while rule landed"
    },
    {
      "interface": "CALL",
      "commit": "5493f96",
      "reason": "calls, fields and arrays landed"
    },
    {
      "interface": "EXTERN",
      "commit": "47a28b5",
      "reason": "extern kernel contracts landed"
    },
    {
      "interface": "EMIT",
      "commit": "7408d60",
      "reason": "record emission landed"
    },
    {
      "interface": "STAGE1",
      "commit": "9bad658",
      "reason": "stage-1 kernel contracts landed"
    },
    {
      "interface": "GRAMMAR",
      "commit": "a83cfd9",
      "reason": "structural grammar landed"
    },
    {
      "interface": "FULL",
      "commit": "d3f1265",
      "reason": "full value grammar landed"
    }
  ]
}
```
