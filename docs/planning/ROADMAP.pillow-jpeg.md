# Pillow JPEG decoder - security case study, phase 1

The case: **CVE-2026-112403** / GHSA-8g5g-8vmr-9782, a heap-buffer overflow in
Pillow's `ImagingJpegDecode`. Pillow <= 12.3.0 reads scanlines into a row buffer
sized for a requested `draft()` scale without checking libjpeg's actual output
geometry; libjpeg-turbo 3.x refuses to scale lossless (SOF3) JPEGs, so a
full-width row is written into a `ceil(W/s)` buffer. Pillow 13.0.0 adds a
geometry guard after `jpeg_start_decompress`.

Phase 1 is the narrow security theorem: the patched guard rejects any geometry
that does not fit the row buffer, and when it passes the libjpeg scanline write
stays inside the buffer; the vulnerable 12.3.0 has the counterexample. This is
not a proof of libjpeg: its write extent and geometry report are the named trust
boundary, as is the trusted C reader and the LP64 target profile. The Python C
API, setjmp/longjmp error handling, and the full suspension state machine are
outside phase 1; the slice is the geometry guard and the read loop.

Base: the WAL-era source semantics at `d7f6dde` (u32/u64, casts, aggregate
fields, addressable locals, extern calls, the cell-free frame layer).

P3's measured result qualifies the 13.0.0 leg: at the default draft request the
13.0.0 decoder rejects the SOF3 stream in its geometry guard (no sanitizer
report), and the clean 1200x1100 decode is the leg whose draft asks for the full
size. `tests/pillow/README.md` records the four legs and the thirteen check
lines, and `docs/planning/pillow-source-pin.md` section 10 records the 600/1200
arithmetic the guard applies.

```json
{
  "version": 2,
  "amendments": [
    {
      "revision": 2,
      "source": "#proposal",
      "reason": "P2's guard slice needs the Pillow struct/extern entries in Typing.lean and the normative prose in docs/c-semantics.md; Exec stays out of scope because the libjpeg write is P1's named contract",
      "changes": [
        {
          "item": "P2",
          "field": "ownedPaths",
          "kind": "scope",
          "from": [
            "Sealean/Pillow/Jpeg/GuardProof.lean",
            "Sealean/Checks.lean"
          ],
          "to": [
            "Sealean/Pillow/Jpeg/GuardProof.lean",
            "Sealean/Checks.lean",
            "Sealean/C/Source/Typing.lean",
            "docs/c-semantics.md"
          ]
        }
      ]
    }
  ],
  "collector": "dag/pillow-jpeg",
  "base": "d7f6dde",
  "merge": "merge",
  "delivery": "branch",
  "ci": "advisory",
  "gate": "~/.elan/bin/lake build && bash tests/checks/axioms.sh",
  "interfaces": [],
  "items": [
    {
      "id": "P0",
      "title": "Pin the Pillow JPEG decoder and the libjpeg contract",
      "outcome": "Pillow 12.3.0 and 13.0.0 and libjpeg-turbo 3.1.4 are pinned by digest; a deterministic projection of src/libImaging/JpegDecode.c (geometry guard, scanline loop, error path), the _setimage row-buffer allocation, and the needed struct fields carry a source-span map and a layout record; the libjpeg extern contract inventory (jpeg_start_decompress geometry, jpeg_read_scanlines write extent and return, state->shuffle) and the SOF3 red/green witness material are recorded.",
      "dependsOn": [],
      "ownedPaths": [
        "c/pillow",
        "docs/planning/pillow-source-pin.md",
        "tools/pillow_source_pin.sh"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "reproduced source hashes for both Pillow versions and libjpeg-turbo",
        "projection with per-line source spans and a layout probe",
        "extern contract inventory with the write-extent premise",
        "the SOF3 witness image generator and the patched/vulnerable function spans"
      ],
      "commit": "pillow: pin the JPEG decoder and the libjpeg contract"
    },
    {
      "id": "P1",
      "title": "Model the row buffer and the libjpeg write contract",
      "outcome": "Sealean/Pillow/Jpeg/Contract.lean states the row-buffer relation (bytes = ceil(bits*xsize/8)), the geometry guard predicate, and the libjpeg read contract (a successful jpeg_read_scanlines writes exactly output_width*output_components bytes to state->buffer and reports that geometry); the arithmetic bridge from a passing guard to the write fitting the buffer is proved.",
      "dependsOn": [
        "P0"
      ],
      "ownedPaths": [
        "Sealean/Pillow/Jpeg/Contract.lean"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the guard and write-extent statements",
        "the product/ceil bound proof",
        "no new axioms; module build"
      ],
      "commit": "pillow: model the row buffer and the libjpeg write contract"
    },
    {
      "id": "P2",
      "title": "Prove the geometry guard prevents the SOF3 overrun",
      "outcome": "The patched and vulnerable ImagingJpegDecode slices are emitted and typed; the patched theorem states that a failing guard returns an error before any read and a passing guard leaves the libjpeg write inside the row buffer; the vulnerable 12.3.0 form is refuted by the SOF3 witness (600-byte buffer, 1200-byte write). The P2 #print axioms entries are added to Sealean/Checks.lean.",
      "dependsOn": [
        "P0",
        "P1"
      ],
      "ownedPaths": [
        "Sealean/Pillow/Jpeg/GuardProof.lean",
        "Sealean/Checks.lean",
        "Sealean/C/Source/Typing.lean",
        "docs/c-semantics.md"
      ],
      "profile": "Assurance",
      "workflow": "build-first",
      "evidence": [
        "the patched guard theorem over the emitted slice",
        "the vulnerable counterexample over the SOF3 witness",
        "focused elaboration, whole build, axiom gate, Checks prints"
      ],
      "commit": "pillow: prove the geometry guard stops the SOF3 overrun"
    },
    {
      "id": "P3",
      "title": "Native ASan witness",
      "outcome": "A tracked native harness builds Pillow 12.3.0 and 13.0.0 against libjpeg-turbo 3.1.4 (or the advisory's pinned containers) and shows the SOF3 image overflowing the row buffer on 12.3.0 and, on 13.0.0, the geometry guard rejecting the drafted 1/2-scale request while the same stream decodes cleanly when the draft asks for the full size, with both source identities recorded.",
      "dependsOn": [
        "P0"
      ],
      "ownedPaths": [
        "tests/pillow",
        "tools/pillow_native.sh"
      ],
      "profile": "Standard",
      "workflow": "build-first",
      "evidence": [
        "the red ASan report on 12.3.0",
        "the green negative control on 13.0.0",
        "recorded compiler, libjpeg, image and buffer sizes"
      ],
      "commit": "pillow: record the native SOF3 witness"
    }
  ]
}
```
