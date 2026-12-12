/-
The write path of `newuidmap`: the verified row list projected to the C
`struct map_range` view, formatted into the request buffer, and handed to the
instrumented `write_full` boundary.

`write_mapping` allocates a `bufSize`-byte buffer, formats one `"%lu %lu %lu\n"`
row per verified row into it, and requests `pos - buf` bytes. This module models
that path as `writeMapping` over the abstract heap, and states that the requested
bytes decode to exactly the list the verifier committed, that every decoded row
is `Authorized`, and that the allocator's reachable failure issues no request.
-/

import Sealean.Newuidmap.Conversion
import Sealean.Newuidmap.Verify
import Sealean.Newuidmap.Serialize
import Sealean.Newuidmap.Alloc
import Sealean.Newuidmap.Extern
import Init.Data.List.Lemmas
import Init.Omega

namespace Sealean.Newuidmap

/-! ## Row view and request bytes -/

def ParsedRow.toC (r : ParsedRow) : CMapRange :=
  ⟨r.upper, r.lower, r.count⟩

def RowsToC (rs : List ParsedRow) : List CMapRange :=
  rs.map ParsedRow.toC

def requestBytes (rs : List ParsedRow) : List UInt8 :=
  encode (RowsToC rs)

/-! ## Buffer byte placement -/

def BytesAt (m : Mem) (b : Block) (off : Nat) (bs : List UInt8) : Prop :=
  ∀ i : Nat, i < bs.length → m.cell? b (off + i) = some (.byte (bs.getD i 0))

/-! ## The write path -/

def writeMapping (m : Mem) (rows : List ParsedRow) : Option (Block × Mem) :=
  if Mem.nextFresh m then
    let p := Mem.alloc m (bufSize (RowsToC rows).length)
    match p.1.writeBytes p.2 0 (requestBytes rows) with
    | .ok m' => some (p.2, m')
    | .error _ => none
  else none

/-! ## The write-path result -/

inductive WriteResult where
  | rejected
  | allocFailure
  | request (rows : List ParsedRow) (buf : Block) (m : Mem)

def WriteResult.IsRequest : WriteResult → Prop
  | .request _ _ _ => True
  | _ => False

def newuidmapWrite (v : Verifier) (is : List RowInputs) (m : Mem) : WriteResult :=
  match verifyInputs v is with
  | none => .rejected
  | some rows =>
      match writeMapping m rows with
      | none => .allocFailure
      | some (buf, m') => .request rows buf m'

/-! ## The `write_full` boundary -/

def writeFullVerified (buf : Block) (off count : Nat) (res : Int)
    (h : res = 0 ∨ res = -1) : VerifiedKernel :=
  ⟨writeFullKernel buf off count res,
    writeFullKernel_satisfies buf off count res h⟩

/-! ## Statements -/

theorem RowsToC_length (rs : List ParsedRow) :
    (RowsToC rs).length = rs.length := by
  sorry

theorem rowsBounded_toC_of_parseRows {is : List RowInputs} {rs : List ParsedRow}
    (h : parseRows is = some rs) : RowsBounded (RowsToC rs) := by
  sorry

theorem bufsize_eq_bufSize (ranges : Nat) : bufsize ranges = bufSize ranges := by
  sorry

theorem requestBytes_length_lt_bufSize {rs : List ParsedRow}
    (h : RowsBounded (RowsToC rs)) :
    (requestBytes rs).length < bufSize (RowsToC rs).length := by
  sorry

theorem loopEncode_request {rs : List ParsedRow}
    (h : RowsBounded (RowsToC rs)) :
    loopEncode 0 (bufsize (RowsToC rs).length) (RowsToC rs) =
      some ((requestBytes rs).length, requestBytes rs) := by
  sorry

theorem loopEncode_request_emits {rs : List ParsedRow} {q : Nat} {bs : List UInt8}
    (h : loopEncode 0 (bufsize (RowsToC rs).length) (RowsToC rs) = some (q, bs)) :
    q = (requestBytes rs).length ∧ bs = requestBytes rs := by
  sorry

theorem bytesAt_writeBytes {m m' : Mem} {b : Block} {blk : Alloc}
    (hblk : m.blocks b = some blk) {off : Nat} {bs : List UInt8}
    (hsize : off + bs.length ≤ blk.size)
    (hw : ∀ i : Nat, i < bs.length → blk.writable (off + i) = true)
    (hs : m.writeBytes b off bs = .ok m') :
    BytesAt m' b off bs := by
  sorry

theorem writeMapping_spec {m : Mem} {rows : List ParsedRow} {buf : Block} {m' : Mem}
    (h : writeMapping m rows = some (buf, m')) :
    buf = m.next ∧
      BytesAt m' buf 0 (requestBytes rows) ∧
      Mem.InitializedRange m' buf 0 (requestBytes rows).length := by
  sorry

theorem writeMapping_none_iff {m : Mem} {rows : List ParsedRow}
    (h : RowsBounded (RowsToC rows)) :
    writeMapping m rows = none ↔ Mem.nextFresh m = false := by
  sorry

theorem xmallocExit_of_writeMapping_none {m : Mem} {rows : List ParsedRow}
    (h : RowsBounded (RowsToC rows)) (hn : writeMapping m rows = none) :
    XmallocExit [.int ((bufSize (RowsToC rows).length : Int))] m := by
  sorry

theorem newuidmapWrite_rejected {v : Verifier} {is : List RowInputs}
    (h : verifyInputs v is = none) (m : Mem) :
    newuidmapWrite v is m = .rejected := by
  sorry

theorem newuidmapWrite_allocFailure {v : Verifier} {is : List RowInputs}
    {rows : List ParsedRow} (hv : verifyInputs v is = some rows)
    (hb : RowsBounded (RowsToC rows)) {m : Mem} (hm : Mem.nextFresh m = false) :
    newuidmapWrite v is m = .allocFailure := by
  sorry

theorem newuidmapWrite_requested {v : Verifier} {is : List RowInputs}
    {rows : List ParsedRow} {m : Mem}
    (hv : verifyInputs v is = some rows) (hb : RowsBounded (RowsToC rows))
    (hm : Mem.nextFresh m = true) :
    ∃ buf m', newuidmapWrite v is m = .request rows buf m' ∧
      writeMapping m rows = some (buf, m') := by
  sorry

theorem newuidmapWrite_request_verify {v : Verifier} {is : List RowInputs}
    {m₀ : Mem} {rows : List ParsedRow} {buf : Block} {m : Mem}
    (h : newuidmapWrite v is m₀ = .request rows buf m) :
    verifyInputs v is = some rows := by
  sorry

theorem newuidmapWrite_request_writeMapping {v : Verifier} {is : List RowInputs}
    {m₀ : Mem} {rows : List ParsedRow} {buf : Block} {m : Mem}
    (h : newuidmapWrite v is m₀ = .request rows buf m) :
    writeMapping m₀ rows = some (buf, m) := by
  sorry

theorem writeRequest_authorized {v : Verifier} {is : List RowInputs}
    {rows : List ParsedRow} {m₀ m : Mem} {buf : Block}
    (h : newuidmapWrite v is m₀ = .request rows buf m) :
    parseRows is = some rows ∧
      RowsAccept is rows ∧
      verifyInputs v is = some rows ∧
      BytesAt m buf 0 (requestBytes rows) ∧
      Mem.InitializedRange m buf 0 (requestBytes rows).length ∧
      decode (requestBytes rows) = some (RowsToC rows) ∧
      ∀ c ∈ RowsToC rows, Authorized v.rows v.snap (MapRange.ofC c) := by
  sorry

theorem writeRequest_post {v : Verifier} {is : List RowInputs}
    {rows : List ParsedRow} {m₀ m : Mem} {buf : Block}
    (h : newuidmapWrite v is m₀ = .request rows buf m)
    (fd : Nat) {res : Int} (hres : res = 0 ∨ res = -1) :
    (writeFullKernel buf 0 (requestBytes rows).length res).post
      [.int (fd : Int), .ptr buf 0, .int ((requestBytes rows).length : Int)]
      m (.int res) m := by
  sorry

theorem writeRequest_step {v : Verifier} {is : List RowInputs}
    {rows : List ParsedRow} {m₀ m : Mem} {buf : Block}
    (h : newuidmapWrite v is m₀ = .request rows buf m)
    {res : Int} (hres : res = 0 ∨ res = -1) {fd : Nat} (hfd : 0 ≤ (fd : Int))
    (env : Env) (dest : Option VarName) (k : Cont) :
    Step ⟨env, m,
        .extern (writeFullVerified buf 0 (requestBytes rows).length res hres)
          [.const (.int (fd : Int)) .i32, .const (.ptr buf 0) (.ptr .void),
            .const (.int ((requestBytes rows).length : Int)) .u64] dest, k⟩
      (finish (bindDest env dest (.int res)) m k) := by
  sorry

theorem writeRequest_rejected {v : Verifier} {is : List RowInputs}
    (h : verifyInputs v is = none) (m : Mem) :
    ¬ WriteResult.IsRequest (newuidmapWrite v is m) := by
  sorry

theorem writeRequest_allocFailure {v : Verifier} {is : List RowInputs}
    {rows : List ParsedRow} (hv : verifyInputs v is = some rows)
    (hb : RowsBounded (RowsToC rows)) {m : Mem} (hm : Mem.nextFresh m = false) :
    newuidmapWrite v is m = .allocFailure ∧
      XmallocExit [.int ((bufSize (RowsToC rows).length : Int))] m ∧
      ¬ WriteResult.IsRequest (newuidmapWrite v is m) := by
  sorry

end Sealean.Newuidmap
