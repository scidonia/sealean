import Sealean.C.Source.Admission.Pinned

open Sealean.C.Source.Admission

/-- Accept an artifact only when decoding succeeds and its value re-encodes to
exactly the original canonical bytes. This checks text identity, not structural
`TypedUnit` equality; P1–P4 and elaboration pin the checked structure. -/
def decodeCanonicalText (text : String) : Bool :=
  match decodeUnits text with
  | .ok units => encodeUnits units == text
  | .error _ => false

/-- Whether the decoder accepts a text artifact. -/
def decodeAcceptsText (text : String) : Bool :=
  match decodeUnits text with
  | .ok _ => true
  | .error _ => false

private def utf8RoundTripUnit : TypedUnit :=
  { unit := "utf8-λ-雪", funcs := [], globals := [], decls := [], typedefs := [],
    records := [], enums := [], strings := [], exprCounts := [], stmtCounts := [] }

-- Affirmative controls: the embedded closure and canonical empty form decode;
-- a non-ASCII unit name survives UTF-8 byte encoding and decoding exactly.
#guard decodeCanonicalText pinnedArtifactText
#guard decodeCanonicalText (encodeUnits pinnedUnits) &&
  decodeCanonicalText (encodeUnits [utf8RoundTripUnit])
#guard decodeAcceptsText "typed-units-v1\nunits 0"
#guard (
  match pinnedUnits.find? (fun u => u.unit = "nss") with
  | none => false
  | some nssUnit =>
    match errnoState with
    | .error _ => false
    | .ok st =>
      match allocateGlobals (ExecCtx.ofUnits [nssUnit]) st
          (ExecCtx.ofUnits [nssUnit]).globalDecls with
      | .error _ => false
      | .ok (_, pairs) => pairs.length == 3
)

-- Equivalent token streams with noncanonical numeric or whitespace spelling
-- are rejected, as are invalid UTF-8 and trailing content.
#guard !decodeAcceptsText "typed-units-v1\nunits 00"
#guard !decodeAcceptsText "typed-units-v1 \nunits 0" &&
  !decodeAcceptsText "typed-units-v1\nunits 0\n"
#guard !decodeAcceptsText "typed-units-v1\nunits 1\nU s 1 255 funcs 0 globals 0 decls 0 typedefs 0 records 0 enums 0 strings 0 exprCounts 0 stmtCounts 0" &&
  !decodeAcceptsText "typed-units-v1\nunits 0 extra"

#print axioms pinned_units_closure
#print axioms pinned_nss_tentative_globals
#print axioms pinned_nss_globals_zero
#print axioms pinned_witness_layout
