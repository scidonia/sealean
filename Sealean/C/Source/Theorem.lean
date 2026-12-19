/-
The final source-level theorem type of the shipped JSON parser: the source
result, the admission predicate, the relational run predicates, the source-to-
model observation, and the exact `Prop` the closure proves.

The source semantics and the model share their value and memory layer
(`Sealean.Val`, `Sealean.Mem`), so the source-to-model relation here is the
identity on a `(Val, Mem)` pair: a `SourceResult` is the model's value and
heap. What connects a run of the independent source program to the model's
observation is `DecodePublicResult`, which applies the model's public decoder
to the final memory, and `ReferenceResult`, the entry observation the reference
policy assigns.

Nothing here is proved about a run of `shippedProgram`: this module fixes the
theorem type S5 proves and the non-vacuity witnesses for its hypothesis class
and its decode half. No declaration named `shipped_json_parse_c_correct`
exists here.

The trust boundary this type sits behind is the reader in
`Sealean.C.Source.Program`: the kernel checks the emitted `Program` term, its
well-formedness, its entry signature, its census and its typing
(`ProgramTyping shippedProgram`), and the pinned-byte digests plus the reader's
own refusals bind that term to `c/json_parser.c` and `c/json_parser.h`. The
theorem type itself is checked as a definition; S5 supplies the proof.
-/

import Sealean.C.Source.Program
import Sealean.C.Source.Exec
import Sealean.Json.CBoundary

namespace Sealean.C.Source

/-- A source run's result: the returned value and the final heap. The source
semantics and the model share both layers, so this is also the model's
`(value, heap)` pair. -/
structure SourceResult where
  v : Val
  mem : Mem

/-- A call admitted at the source entry: the four-argument ABI signature and
the model's source admission. -/
def SourceAdmittedCall (p : Program) (args : List Val) (m : Mem)
    (bs : Json.Bytes) (cap : Nat) : Prop :=
  programEntrySig p = some ([.ptr .u8, .u64, .ptr .u64, .u64], .u64) ∧
    Json.sourceAdmittedCall cap bs args m

/-- Some run of the named entry returns `r`. -/
def CReturns (p : Program) (entry : String) (args : List Val) (m : Mem)
    (r : SourceResult) : Prop :=
  ∃ f, Program.lookup p entry = some f ∧
    SHaltsTo (initState f p args m) (.ret r.v r.mem)

/-- Every maximal run of the named entry returns `r`: existence, terminal
uniqueness, fault freedom, and no divergence. -/
def AllMaximalSourceRunsReturn (p : Program) (entry : String) (args : List Val)
    (m : Mem) (r : SourceResult) : Prop :=
  ∃ f, Program.lookup p entry = some f ∧
    SHaltsTo (initState f p args m) (.ret r.v r.mem) ∧
      (∀ v' m', SHaltsTo (initState f p args m) (.ret v' m') →
        v' = r.v ∧ m' = r.mem) ∧
      (∀ fl, ¬ SHaltsTo (initState f p args m) (.fault fl)) ∧
      ¬ SDiverges (initState f p args m)

/-- The run wrote only inside the caller's tape region, whose length is at
least `8 * cap` bytes for the committed count it declares, and left every
input byte it was handed unchanged. -/
def InputAndCallerFramePreserved (args : List Val) (m m' : Mem) : Prop :=
  ∃ (db tb : Block) (do' to' : Offset) (n cap : Nat),
    args = [.ptr db do', .int (n : Int), .ptr tb to', .int (cap : Int)] ∧
      Sealean.Examples.jsonFrame m m' tb to' (8 * cap) ∧
      (∀ i, i < n → m'.cell? db (do' + i) = m.cell? db (do' + i))

/-- The observation the caller decodes from the final heap: the model's public
decoder applied to the source run's final memory at the caller's tape. -/
def DecodePublicResult (args : List Val) (r : SourceResult) :
    Option Json.Observation :=
  match args with
  | [.ptr _ _, .int _, .ptr tb to', .int _] => Json.decodePublicResult r.mem tb to'
  | _ => none

/-- The observation the reference policy assigns to the call. -/
def ReferenceResult (bs : Json.Bytes) (cap : Nat) : Option Json.Observation :=
  some (Json.cEntryObservation bs cap)

/-- The run's returned value is the policy's status code. -/
def ReturnedStatusAgrees (bs : Json.Bytes) (cap : Nat) (r : SourceResult) : Prop :=
  r.v = .int (Json.Abi.statusCode (Sealean.Examples.refStatus bs cap) : Int)

/-- **The public source-entry contract for a program `p`.** Every source-admitted
`json_parse` call has a return, every maximal run returns the same value and
heap, no run faults, the written region and the input bytes are preserved, the
returned word is the policy's status code, and the final heap decodes to the
reference observation. -/
def PublicContract (p : Program) : Prop :=
  ∀ (args : List Val) (m : Mem) (bs : Json.Bytes) (cap : Nat),
    SourceAdmittedCall p args m bs cap →
      ∃ r : SourceResult,
        CReturns p "json_parse" args m r ∧
          AllMaximalSourceRunsReturn p "json_parse" args m r ∧
          InputAndCallerFramePreserved args m r.mem ∧
          ReturnedStatusAgrees bs cap r ∧
          DecodePublicResult args r = ReferenceResult bs cap

/-- The shipped parser's contract: the generic public contract at the shipped
program. -/
def ShippedJsonParseCCorrect : Prop := PublicContract shippedProgram

/-! ## Non-vacuity witnesses -/

/-- The admission predicate is inhabited: the four-argument call on the witness
heap at capacity three. -/
theorem admitted_call_inhabited :
    ∃ (args : List Val) (m : Mem) (bs : Json.Bytes) (cap : Nat),
      SourceAdmittedCall shippedProgram args m bs cap :=
  ⟨[.ptr 1 0, .int 4, .ptr 2 0, .int 3],
   Sealean.Examples.fullWitnessMem Json.nullBytes 3, Json.nullBytes, 3,
   shippedProgram_entry,
   Json.fullWitnessSourceCall Json.nullBytes 3 (by decide) (by decide) (by decide)⟩

/-- The reference result is a concrete observation, not `none`, on the
accepting `null` input at capacity three. -/
theorem reference_result_null :
    ReferenceResult Json.nullBytes 3 = some (Json.cEntryObservation Json.nullBytes 3) :=
  rfl

/-- The same arguments at capacity one are not admitted: the ABI's two-word
minimum fails. -/
example :
    ¬ Json.sourceAdmittedCall 1 Json.nullBytes
      [.ptr 1 0, .int 4, .ptr 2 0, .int 1]
      (Sealean.Examples.fullWitnessMem Json.nullBytes 1) :=
  fun h => absurd (Json.sourceAdmittedCall_cap_two h) (by decide)

/-- On the refusing `null` call at capacity two the reference observation's
status is the capacity refusal, so the decode half is non-vacuous on the
refusal branch too. -/
example : (Json.cEntryObservation Json.nullBytes 2).status = .outOfCapacity :=
  Json.refStatus_null_two

/-! ## Axiom census -/

#print axioms admitted_call_inhabited
#print axioms reference_result_null

end Sealean.C.Source
