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

/-! ## Proof lemmas for the buffer write -/

/-- The block an allocation hands out is the heap's next identity. -/
theorem mem_alloc_block (m : Mem) (size : Nat) : (Mem.alloc m size).2 = m.next := rfl

/-- The allocation installs a fresh, wholly writable block at the next identity. -/
theorem mem_alloc_blocks_self (m : Mem) (size : Nat) :
    (Mem.alloc m size).1.blocks m.next = some (Alloc.fresh size) := by
  simp [Mem.alloc]

/-- A successful byte write on a live block is in bounds and writes the block's
byte range in place. -/
theorem mem_writeBytes_spec {m m' : Mem} {b : Block} {blk : Alloc} {off : Nat}
    {bs : List UInt8} (hblk : m.blocks b = some blk)
    (hs : m.writeBytes b off bs = .ok m') :
    off + bs.length ≤ blk.size ∧ m'.blocks b = some (blk.writeBytes off bs) := by
  simp only [Mem.writeBytes, hblk] at hs
  split at hs
  · simp at hs
  · split at hs
    · simp at hs
    · cases hs
      exact ⟨by omega, by simp⟩

/-- The byte a byte write places at `off + i`. -/
theorem alloc_writeBytes_data {blk : Alloc} {off : Nat} {bs : List UInt8} {i : Nat}
    (hi : i < bs.length) :
    (blk.writeBytes off bs).data (off + i) = .byte (bs.getD i 0) := by
  simp only [Alloc.writeBytes]
  rw [if_pos (by omega)]
  rw [show off + i - off = i by omega]

/-- A byte write of `bs` into a fresh block of `size` bytes succeeds whenever it
fits, and its result is the fresh block with `bs` written from offset `0`. -/
theorem mem_writeBytes_fresh {m : Mem} {size : Nat} {bs : List UInt8}
    (hlen : bs.length ≤ size) :
    (Mem.alloc m size).1.writeBytes (Mem.alloc m size).2 0 bs =
      .ok { (Mem.alloc m size).1 with
             blocks := fun x =>
               if x = m.next then some ((Alloc.fresh size).writeBytes 0 bs)
               else (Mem.alloc m size).1.blocks x } := by
  have hblk : (Mem.alloc m size).1.blocks (Mem.alloc m size).2
      = some (Alloc.fresh size) := mem_alloc_blocks_self m size
  simp only [Mem.writeBytes, hblk]
  have hsize : (Alloc.fresh size).size = size := rfl
  rw [if_neg (by rw [hsize]; omega)]
  simp [Alloc.canWrite, Alloc.fresh, Mem.alloc]
  funext x
  rfl

/-! ## Proof lemmas for the formatting loop -/

/-- The formatting loop finishes at `pos` plus the length of the whole text and
emits exactly that text. -/
theorem loopEncode_rows {pos limit q : Nat} {rows : List CMapRange} {bs : List UInt8}
    (h : loopEncode pos limit rows = some (q, bs)) :
    q = pos + (encode rows).length ∧ bs = encode rows := by
  induction rows generalizing pos q bs with
  | nil =>
    simp only [loopEncode, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hq, hbs⟩ := h
    subst hq
    subst hbs
    simp [encode]
  | cons r rs ih =>
    simp only [loopEncode] at h
    cases hs : seprintfStep pos limit r with
    | none =>
      rw [hs] at h
      simp at h
    | some pos' =>
      rw [hs] at h
      dsimp only at h
      cases hr : loopEncode pos' limit rs with
      | none =>
        rw [hr] at h
        simp at h
      | some p =>
        rw [hr] at h
        dsimp only at h
        obtain ⟨q', bs'⟩ := p
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hq, hbs⟩ := h
        obtain ⟨hq', hbs'⟩ := ih hr
        have hpos' : pos' = pos + (encodeRow r).length := by
          by_cases hfit : pos + (encodeRow r).length < limit
          · rw [seprintfStep_fit pos limit r hfit] at hs
            exact (Option.some.injEq _ _).mp hs |>.symm
          · rw [show seprintfStep pos limit r = none by simp [seprintfStep, hfit]] at hs
            cases hs
        constructor
        · rw [← hq, hq', hpos']
          simp only [encode, List.length_append]
          omega
        · rw [← hbs, hbs']
          rfl

/-! ## Statements -/

theorem RowsToC_length (rs : List ParsedRow) :
    (RowsToC rs).length = rs.length := by
  simp [RowsToC]

theorem rowsBounded_toC_of_parseRows {is : List RowInputs} {rs : List ParsedRow}
    (h : parseRows is = some rs) : RowsBounded (RowsToC rs) := by
  intro c hc
  simp only [RowsToC, List.mem_map] at hc
  obtain ⟨r, hr, rfl⟩ := hc
  obtain ⟨hu, hl, hc1, hlc, huc⟩ := parseRows_sound h r hr
  have h32 : convU32Max = 4294967295 := by decide
  have hrow : rowUpperMax = 4294967294 := by decide
  have htop : convU32Max < 2 ^ 64 := by decide
  refine ⟨?_, ?_, ?_⟩
  · show r.upper < 2 ^ 64
    omega
  · show r.lower < 2 ^ 64
    omega
  · show r.count < 2 ^ 64
    omega

theorem bufsize_eq_bufSize (ranges : Nat) : bufsize ranges = bufSize ranges := rfl

theorem requestBytes_length_lt_bufSize {rs : List ParsedRow}
    (h : RowsBounded (RowsToC rs)) :
    (requestBytes rs).length < bufSize (RowsToC rs).length := by
  rw [requestBytes, ← bufsize_eq_bufSize]
  exact encode_length_lt_bufsize h

theorem loopEncode_request {rs : List ParsedRow}
    (h : RowsBounded (RowsToC rs)) :
    loopEncode 0 (bufsize (RowsToC rs).length) (RowsToC rs) =
      some ((requestBytes rs).length, requestBytes rs) := by
  simpa [requestBytes] using loopEncode_from_zero h

theorem loopEncode_request_emits {rs : List ParsedRow} {q : Nat} {bs : List UInt8}
    (h : loopEncode 0 (bufsize (RowsToC rs).length) (RowsToC rs) = some (q, bs)) :
    q = (requestBytes rs).length ∧ bs = requestBytes rs := by
  obtain ⟨hq, hbs⟩ := loopEncode_rows h
  constructor
  · rw [hq]
    simp [requestBytes]
  · rw [hbs, requestBytes]

theorem bytesAt_writeBytes {m m' : Mem} {b : Block} {blk : Alloc}
    (hblk : m.blocks b = some blk) {off : Nat} {bs : List UInt8}
    (hsize : off + bs.length ≤ blk.size)
    (hs : m.writeBytes b off bs = .ok m') :
    BytesAt m' b off bs := by
  obtain ⟨-, hblk'⟩ := mem_writeBytes_spec hblk hs
  intro i hi
  have hlt : off + i < (blk.writeBytes off bs).size := by
    rw [Alloc.writeBytes_size]
    omega
  have hcell : m'.cell? b (off + i)
      = some ((blk.writeBytes off bs).data (off + i)) := by
    simp [Mem.cell?, hblk', hlt]
  rw [hcell, alloc_writeBytes_data hi]

/-- With the parser's bounds, a fresh allocation always yields a write result. -/
theorem writeMapping_exists_of_bounded {m : Mem} {rows : List ParsedRow}
    (hb : RowsBounded (RowsToC rows)) (hm : Mem.nextFresh m = true) :
    ∃ buf m', writeMapping m rows = some (buf, m') := by
  have hlen : (requestBytes rows).length ≤ bufSize (RowsToC rows).length :=
    Nat.le_of_lt (requestBytes_length_lt_bufSize hb)
  refine ⟨m.next, { (Mem.alloc m (bufSize (RowsToC rows).length)).1 with
      blocks := fun x =>
        if x = m.next then
          some ((Alloc.fresh (bufSize (RowsToC rows).length)).writeBytes 0
            (requestBytes rows))
        else (Mem.alloc m (bufSize (RowsToC rows).length)).1.blocks x }, ?_⟩
  simp only [writeMapping, hm, if_true]
  rw [mem_writeBytes_fresh hlen]
  rfl

theorem writeMapping_spec {m : Mem} {rows : List ParsedRow} {buf : Block} {m' : Mem}
    (h : writeMapping m rows = some (buf, m')) :
    buf = m.next ∧
      BytesAt m' buf 0 (requestBytes rows) ∧
      Mem.InitializedRange m' buf 0 (requestBytes rows).length := by
  unfold writeMapping at h
  dsimp only at h
  by_cases hfresh : Mem.nextFresh m = true
  · rw [if_pos hfresh] at h
    cases hw : (Mem.alloc m (bufSize (RowsToC rows).length)).1.writeBytes
        (Mem.alloc m (bufSize (RowsToC rows).length)).2 0 (requestBytes rows) with
    | error f =>
      rw [hw] at h
      simp at h
    | ok m'' =>
      rw [hw] at h
      dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hbuf, hm'⟩ := h
      have hblk : (Mem.alloc m (bufSize (RowsToC rows).length)).1.blocks
          (Mem.alloc m (bufSize (RowsToC rows).length)).2
          = some (Alloc.fresh (bufSize (RowsToC rows).length)) :=
        mem_alloc_blocks_self m _
      obtain ⟨hsize, hblk'⟩ := mem_writeBytes_spec hblk hw
      have hbAt : BytesAt m'' (Mem.alloc m (bufSize (RowsToC rows).length)).2 0
          (requestBytes rows) :=
        bytesAt_writeBytes hblk hsize hw
      have hInit : Mem.InitializedRange m'' (Mem.alloc m (bufSize (RowsToC rows).length)).2
          0 (requestBytes rows).length :=
        Mem.initializedRange_of_cells hblk' hsize
          (fun i hi => ⟨(requestBytes rows).getD i 0, hbAt i hi⟩)
      rw [← hbuf, ← hm']
      exact ⟨rfl, hbAt, hInit⟩
  · rw [if_neg hfresh] at h
    simp at h

theorem writeMapping_none_iff {m : Mem} {rows : List ParsedRow}
    (h : RowsBounded (RowsToC rows)) :
    writeMapping m rows = none ↔ Mem.nextFresh m = false := by
  constructor
  · intro hnone
    cases hm : Mem.nextFresh m with
    | false => rfl
    | true =>
      obtain ⟨buf, m', hsome⟩ := writeMapping_exists_of_bounded h hm
      rw [hnone] at hsome
      simp at hsome
  · intro hfalse
    simp [writeMapping, hfalse]

theorem xmallocExit_of_writeMapping_none {m : Mem} {rows : List ParsedRow}
    (h : RowsBounded (RowsToC rows)) (hn : writeMapping m rows = none) :
    XmallocExit [.int ((bufSize (RowsToC rows).length : Int))] m := by
  have hnext : Mem.nextFresh m = false := (writeMapping_none_iff h).mp hn
  unfold XmallocExit
  exact ⟨by simp [allocSizeOf, Int.natCast_nonneg], hnext⟩

theorem newuidmapWrite_rejected {v : Verifier} {is : List RowInputs}
    (h : verifyInputs v is = none) (m : Mem) :
    newuidmapWrite v is m = .rejected := by
  simp [newuidmapWrite, h]

theorem newuidmapWrite_allocFailure {v : Verifier} {is : List RowInputs}
    {rows : List ParsedRow} (hv : verifyInputs v is = some rows)
    (hb : RowsBounded (RowsToC rows)) {m : Mem} (hm : Mem.nextFresh m = false) :
    newuidmapWrite v is m = .allocFailure := by
  have hwm : writeMapping m rows = none := (writeMapping_none_iff hb).mpr hm
  simp [newuidmapWrite, hv, hwm]

theorem newuidmapWrite_requested {v : Verifier} {is : List RowInputs}
    {rows : List ParsedRow} {m : Mem}
    (hv : verifyInputs v is = some rows) (hb : RowsBounded (RowsToC rows))
    (hm : Mem.nextFresh m = true) :
    ∃ buf m', newuidmapWrite v is m = .request rows buf m' ∧
      writeMapping m rows = some (buf, m') := by
  obtain ⟨buf, m', hwm⟩ := writeMapping_exists_of_bounded hb hm
  exact ⟨buf, m', by simp [newuidmapWrite, hv, hwm], hwm⟩

theorem newuidmapWrite_request_verify {v : Verifier} {is : List RowInputs}
    {m₀ : Mem} {rows : List ParsedRow} {buf : Block} {m : Mem}
    (h : newuidmapWrite v is m₀ = .request rows buf m) :
    verifyInputs v is = some rows := by
  unfold newuidmapWrite at h
  cases hvi : verifyInputs v is with
  | none =>
    rw [hvi] at h
    dsimp only at h
    simp at h
  | some rs =>
    rw [hvi] at h
    dsimp only at h
    cases hw : writeMapping m₀ rs with
    | none =>
      rw [hw] at h
      simp at h
    | some p =>
      rw [hw] at h
      dsimp only at h
      cases h
      rfl

theorem newuidmapWrite_request_writeMapping {v : Verifier} {is : List RowInputs}
    {m₀ : Mem} {rows : List ParsedRow} {buf : Block} {m : Mem}
    (h : newuidmapWrite v is m₀ = .request rows buf m) :
    writeMapping m₀ rows = some (buf, m) := by
  unfold newuidmapWrite at h
  cases hvi : verifyInputs v is with
  | none =>
    rw [hvi] at h
    dsimp only at h
    simp at h
  | some rs =>
    rw [hvi] at h
    dsimp only at h
    cases hw : writeMapping m₀ rs with
    | none =>
      rw [hw] at h
      simp at h
    | some p =>
      rw [hw] at h
      dsimp only at h
      cases h
      exact hw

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
  have hv : verifyInputs v is = some rows := newuidmapWrite_request_verify h
  have hwm : writeMapping m₀ rows = some (buf, m) :=
    newuidmapWrite_request_writeMapping h
  obtain ⟨hparse, hacc, hauth⟩ := verifyInputs_authorized hv
  obtain ⟨-, hbytes, hinit⟩ := writeMapping_spec hwm
  refine ⟨hparse, hacc, hv, hbytes, hinit, ?_, ?_⟩
  · simpa [requestBytes] using decode_encode (RowsToC rows)
  · intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
    have hrow := hauth r hr
    simpa [MapRange.ofC, ParsedRow.toC, ParsedRow.toMap] using hrow

theorem writeRequest_post {v : Verifier} {is : List RowInputs}
    {rows : List ParsedRow} {m₀ m : Mem} {buf : Block}
    (h : newuidmapWrite v is m₀ = .request rows buf m)
    {fd : Nat} (hfd : 0 ≤ (fd : Int)) {res : Int} (hres : res = 0 ∨ res = -1) :
    (writeFullKernel buf 0 (requestBytes rows).length res).pre
        [.int (fd : Int), .ptr buf 0, .int ((requestBytes rows).length : Int)] m = true ∧
      (writeFullKernel buf 0 (requestBytes rows).length res).post
        [.int (fd : Int), .ptr buf 0, .int ((requestBytes rows).length : Int)]
        m (.int res) m := by
  have hwm : writeMapping m₀ rows = some (buf, m) :=
    newuidmapWrite_request_writeMapping h
  obtain ⟨-, -, hinit⟩ := writeMapping_spec hwm
  obtain ⟨blk, hblk, hsize, -⟩ := hinit
  have hinb : m.inBounds buf 0 (requestBytes rows).length = true := by
    simp only [Mem.inBounds, hblk, decide_eq_true_eq]
    omega
  refine ⟨?_, ?_⟩
  · simp [writeFullKernel, hfd, hinb]
  · simp [writeFullKernel, hres]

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
  have hwm : writeMapping m₀ rows = some (buf, m) :=
    newuidmapWrite_request_writeMapping h
  obtain ⟨-, -, hinit⟩ := writeMapping_spec hwm
  obtain ⟨blk, hblk, hsize, -⟩ := hinit
  have hinb : m.inBounds buf 0 (requestBytes rows).length = true := by
    simp only [Mem.inBounds, hblk, decide_eq_true_eq]
    omega
  have hargs : evalExprs env m
      [.const (.int (fd : Int)) .i32, .const (.ptr buf 0) (.ptr .void),
        .const (.int ((requestBytes rows).length : Int)) .u64]
      = .ok [.int (fd : Int), .ptr buf 0, .int ((requestBytes rows).length : Int)] := by
    simp [evalExprs, evalExpr]
  have hpre : (writeFullVerified buf 0 (requestBytes rows).length res hres).kernel.pre
      [.int (fd : Int), .ptr buf 0, .int ((requestBytes rows).length : Int)] m = true := by
    simp [writeFullVerified, writeFullKernel, hfd, hinb]
  have hexec : (writeFullVerified buf 0 (requestBytes rows).length res hres).kernel.exec
      [.int (fd : Int), .ptr buf 0, .int ((requestBytes rows).length : Int)] m
      = .ok (.int res) m := by
    simp [writeFullVerified, writeFullKernel, hfd, hinb]
  exact Step.extern hargs hpre hexec (Resume_finish (bindDest env dest (.int res)) m k)

theorem writeRequest_rejected {v : Verifier} {is : List RowInputs}
    (h : verifyInputs v is = none) (m : Mem) :
    ¬ WriteResult.IsRequest (newuidmapWrite v is m) := by
  intro hreq
  unfold newuidmapWrite at hreq
  rw [h] at hreq
  simp [WriteResult.IsRequest] at hreq

theorem writeRequest_allocFailure {v : Verifier} {is : List RowInputs}
    {rows : List ParsedRow} (hv : verifyInputs v is = some rows)
    (hb : RowsBounded (RowsToC rows)) {m : Mem} (hm : Mem.nextFresh m = false) :
    newuidmapWrite v is m = .allocFailure ∧
      XmallocExit [.int ((bufSize (RowsToC rows).length : Int))] m ∧
      ¬ WriteResult.IsRequest (newuidmapWrite v is m) := by
  have hwm : writeMapping m rows = none := (writeMapping_none_iff hb).mpr hm
  have hres : newuidmapWrite v is m = .allocFailure := by
    simp [newuidmapWrite, hv, hwm]
  have hx : XmallocExit [.int ((bufSize (RowsToC rows).length : Int))] m :=
    xmallocExit_of_writeMapping_none hb hwm
  refine ⟨hres, hx, ?_⟩
  rw [hres]
  simp [WriteResult.IsRequest]

/-! ## Checked witnesses -/

example : RowsToC [parsedRow100] = [⟨1000, 100, 2⟩] := rfl

example : requestBytes [] = [] := rfl

example : RowsBounded (RowsToC [parsedRow100, parsedRow102]) := by
  have hparsed : parseRows [row100, row102] = some [parsedRow100, parsedRow102] := by
    decide
  exact rowsBounded_toC_of_parseRows hparsed

example : bufsize 2 = bufSize 2 := bufsize_eq_bufSize 2

example : (requestBytes [parsedRow100, parsedRow102]).length < bufSize 2 := by
  have hparsed : parseRows [row100, row102] = some [parsedRow100, parsedRow102] := by
    decide
  have hbounded : RowsBounded (RowsToC [parsedRow100, parsedRow102]) :=
    rowsBounded_toC_of_parseRows hparsed
  simpa [RowsToC_length] using requestBytes_length_lt_bufSize hbounded

example : loopEncode 0 (bufsize 2) (RowsToC [parsedRow100, parsedRow102]) =
    some ((requestBytes [parsedRow100, parsedRow102]).length,
      requestBytes [parsedRow100, parsedRow102]) := by
  have hparsed : parseRows [row100, row102] = some [parsedRow100, parsedRow102] := by
    decide
  exact loopEncode_request (rowsBounded_toC_of_parseRows hparsed)

example : ∀ (q : Nat) (bs : List UInt8),
    loopEncode 0 (bufsize 2) (RowsToC [parsedRow100, parsedRow102]) = some (q, bs) →
      q = (requestBytes [parsedRow100, parsedRow102]).length ∧
        bs = requestBytes [parsedRow100, parsedRow102] :=
  fun q bs h => loopEncode_request_emits h

example : BytesAt traceWritten traceBufBlock 0 [49, 50] := by
  obtain ⟨-, -, hwrite, -, -, -, -, -, -⟩ := allocWriteFree_trace
  exact bytesAt_writeBytes
    (m := traceBufHeap) (m' := traceWritten) (b := traceBufBlock)
    (blk := Alloc.fresh (bufSize 2)) (off := 0) (bs := [49, 50])
    (mem_alloc_blocks_self traceMapHeap (bufSize 2)) (by decide) hwrite

example : ∃ buf m', writeMapping Mem.empty [⟨1000, 1000, 1⟩] = some (buf, m') := by
  have hbounded : RowsBounded (RowsToC [⟨1000, 1000, 1⟩]) := by
    intro c hc
    simp only [RowsToC, List.mem_map, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hc
    obtain ⟨r, rfl, rfl⟩ := hc
    exact ⟨by decide, by decide, by decide⟩
  exact writeMapping_exists_of_bounded hbounded (by decide)

example : ∃ buf m', writeMapping Mem.empty [parsedRow100, parsedRow102] = some (buf, m') := by
  have hparsed : parseRows [row100, row102] = some [parsedRow100, parsedRow102] := by
    decide
  exact writeMapping_exists_of_bounded (rowsBounded_toC_of_parseRows hparsed) (by decide)

example : writeMapping occupiedHeap [parsedRow100, parsedRow102] = none := by
  have hparsed : parseRows [row100, row102] = some [parsedRow100, parsedRow102] := by
    decide
  exact (writeMapping_none_iff (rowsBounded_toC_of_parseRows hparsed)).mpr (by decide)

example : XmallocExit [.int ((bufSize 2 : Nat) : Int)] occupiedHeap := by
  have hparsed : parseRows [row100, row102] = some [parsedRow100, parsedRow102] := by
    decide
  have hnone : writeMapping occupiedHeap [parsedRow100, parsedRow102] = none :=
    (writeMapping_none_iff (rowsBounded_toC_of_parseRows hparsed)).mpr (by decide)
  exact xmallocExit_of_writeMapping_none (rowsBounded_toC_of_parseRows hparsed) hnone

example : ∃ (buf : Block) (m : Mem),
    newuidmapWrite twoRowVerifier [row100, row102] Mem.empty =
        .request [parsedRow100, parsedRow102] buf m ∧
      writeMapping Mem.empty [parsedRow100, parsedRow102] = some (buf, m) := by
  have hparsed : parseRows [row100, row102] = some [parsedRow100, parsedRow102] := by
    decide
  have hv : verifyInputs twoRowVerifier [row100, row102]
      = some [parsedRow100, parsedRow102] := by decide
  have hm : Mem.nextFresh Mem.empty = true := by decide
  exact newuidmapWrite_requested hv (rowsBounded_toC_of_parseRows hparsed) hm

example : ∃ (buf : Block) (m : Mem),
    newuidmapWrite emptyVerifier [⟨['1', '0', '0', '0'], ['1', '0', '0', '0'], ['1']⟩]
        Mem.empty = .request [⟨1000, 1000, 1⟩] buf m ∧
      writeMapping Mem.empty [⟨1000, 1000, 1⟩] = some (buf, m) := by
  have hv : verifyInputs emptyVerifier
      [⟨['1', '0', '0', '0'], ['1', '0', '0', '0'], ['1']⟩]
      = some [⟨1000, 1000, 1⟩] := by decide
  have hbounded : RowsBounded (RowsToC [⟨1000, 1000, 1⟩]) := by
    intro c hc
    simp only [RowsToC, List.mem_map, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hc
    obtain ⟨r, rfl, rfl⟩ := hc
    exact ⟨by decide, by decide, by decide⟩
  have hm : Mem.nextFresh Mem.empty = true := by decide
  exact newuidmapWrite_requested hv hbounded hm

example : newuidmapWrite twoRowVerifier [row105] Mem.empty = .rejected := by
  have hnone : verifyInputs twoRowVerifier [row105] = none := by decide
  exact newuidmapWrite_rejected hnone Mem.empty

example : newuidmapWrite twoRowVerifier [row100, row102] occupiedHeap = .allocFailure := by
  have hparsed : parseRows [row100, row102] = some [parsedRow100, parsedRow102] := by
    decide
  have hv : verifyInputs twoRowVerifier [row100, row102]
      = some [parsedRow100, parsedRow102] := by decide
  have hm : Mem.nextFresh occupiedHeap = false := by decide
  exact newuidmapWrite_allocFailure hv (rowsBounded_toC_of_parseRows hparsed) hm

example : ∃ (buf : Block) (m : Mem),
    parseRows [row100, row102] = some [parsedRow100, parsedRow102] ∧
      verifyInputs twoRowVerifier [row100, row102] = some [parsedRow100, parsedRow102] ∧
      decode (requestBytes [parsedRow100, parsedRow102]) =
        some (RowsToC [parsedRow100, parsedRow102]) ∧
      ∀ c ∈ RowsToC [parsedRow100, parsedRow102],
        Authorized twoRowVerifier.rows twoRowVerifier.snap (MapRange.ofC c) := by
  have hparsed : parseRows [row100, row102] = some [parsedRow100, parsedRow102] := by
    decide
  have hv : verifyInputs twoRowVerifier [row100, row102]
      = some [parsedRow100, parsedRow102] := by decide
  have hm : Mem.nextFresh Mem.empty = true := by decide
  obtain ⟨buf, m, hreq, -⟩ :=
    newuidmapWrite_requested hv (rowsBounded_toC_of_parseRows hparsed) hm
  obtain ⟨h1, -, h3, -, -, h6, h7⟩ := writeRequest_authorized hreq
  exact ⟨buf, m, h1, h3, h6, h7⟩

example : ∃ (buf : Block) (m : Mem),
    newuidmapWrite twoRowVerifier [row100, row102] Mem.empty =
        .request [parsedRow100, parsedRow102] buf m ∧
      ((writeFullKernel buf 0 (requestBytes [parsedRow100, parsedRow102]).length 0).pre
          [.int (1 : Int), .ptr buf 0,
            .int ((requestBytes [parsedRow100, parsedRow102]).length : Int)] m = true ∧
        (writeFullKernel buf 0 (requestBytes [parsedRow100, parsedRow102]).length 0).post
          [.int (1 : Int), .ptr buf 0,
            .int ((requestBytes [parsedRow100, parsedRow102]).length : Int)]
          m (.int 0) m) := by
  have hparsed : parseRows [row100, row102] = some [parsedRow100, parsedRow102] := by
    decide
  have hv : verifyInputs twoRowVerifier [row100, row102]
      = some [parsedRow100, parsedRow102] := by decide
  have hm : Mem.nextFresh Mem.empty = true := by decide
  obtain ⟨buf, m, hreq, -⟩ :=
    newuidmapWrite_requested hv (rowsBounded_toC_of_parseRows hparsed) hm
  exact ⟨buf, m, hreq, writeRequest_post (fd := 1) hreq (by decide) (Or.inl rfl)⟩

example : ∃ (buf : Block) (m : Mem),
    newuidmapWrite twoRowVerifier [row100, row102] Mem.empty =
        .request [parsedRow100, parsedRow102] buf m ∧
      ((writeFullKernel buf 0 (requestBytes [parsedRow100, parsedRow102]).length (-1)).pre
          [.int (1 : Int), .ptr buf 0,
            .int ((requestBytes [parsedRow100, parsedRow102]).length : Int)] m = true ∧
        (writeFullKernel buf 0 (requestBytes [parsedRow100, parsedRow102]).length (-1)).post
          [.int (1 : Int), .ptr buf 0,
            .int ((requestBytes [parsedRow100, parsedRow102]).length : Int)]
          m (.int (-1)) m) := by
  have hparsed : parseRows [row100, row102] = some [parsedRow100, parsedRow102] := by
    decide
  have hv : verifyInputs twoRowVerifier [row100, row102]
      = some [parsedRow100, parsedRow102] := by decide
  have hm : Mem.nextFresh Mem.empty = true := by decide
  obtain ⟨buf, m, hreq, -⟩ :=
    newuidmapWrite_requested hv (rowsBounded_toC_of_parseRows hparsed) hm
  exact ⟨buf, m, hreq, writeRequest_post (fd := 1) hreq (by decide) (Or.inr rfl)⟩

example : ∃ (buf : Block) (m : Mem),
    newuidmapWrite twoRowVerifier [row100, row102] Mem.empty =
        .request [parsedRow100, parsedRow102] buf m ∧
      Step ⟨fun _ => none, m,
          .extern (writeFullVerified buf 0
              (requestBytes [parsedRow100, parsedRow102]).length 0 (Or.inl rfl))
            [.const (.int (1 : Int)) .i32, .const (.ptr buf 0) (.ptr .void),
              .const (.int ((requestBytes [parsedRow100, parsedRow102]).length : Int)) .u64]
            none, .stop⟩
        (finish (bindDest (fun _ => none) none (.int 0)) m .stop) := by
  have hparsed : parseRows [row100, row102] = some [parsedRow100, parsedRow102] := by
    decide
  have hv : verifyInputs twoRowVerifier [row100, row102]
      = some [parsedRow100, parsedRow102] := by decide
  have hm : Mem.nextFresh Mem.empty = true := by decide
  obtain ⟨buf, m, hreq, -⟩ :=
    newuidmapWrite_requested hv (rowsBounded_toC_of_parseRows hparsed) hm
  exact ⟨buf, m, hreq,
    writeRequest_step (fd := 1) hreq (Or.inl rfl) (by decide) (fun _ => none) none .stop⟩

example : ∃ (buf : Block) (m : Mem),
    newuidmapWrite twoRowVerifier [row100, row102] Mem.empty =
        .request [parsedRow100, parsedRow102] buf m ∧
      Step ⟨fun _ => none, m,
          .extern (writeFullVerified buf 0
              (requestBytes [parsedRow100, parsedRow102]).length (-1) (Or.inr rfl))
            [.const (.int (1 : Int)) .i32, .const (.ptr buf 0) (.ptr .void),
              .const (.int ((requestBytes [parsedRow100, parsedRow102]).length : Int)) .u64]
            none, .stop⟩
        (finish (bindDest (fun _ => none) none (.int (-1))) m .stop) := by
  have hparsed : parseRows [row100, row102] = some [parsedRow100, parsedRow102] := by
    decide
  have hv : verifyInputs twoRowVerifier [row100, row102]
      = some [parsedRow100, parsedRow102] := by decide
  have hm : Mem.nextFresh Mem.empty = true := by decide
  obtain ⟨buf, m, hreq, -⟩ :=
    newuidmapWrite_requested hv (rowsBounded_toC_of_parseRows hparsed) hm
  exact ⟨buf, m, hreq,
    writeRequest_step (fd := 1) hreq (Or.inr rfl) (by decide) (fun _ => none) none .stop⟩

example : ¬ WriteResult.IsRequest (newuidmapWrite twoRowVerifier [row105] Mem.empty) := by
  have hnone : verifyInputs twoRowVerifier [row105] = none := by decide
  exact writeRequest_rejected hnone Mem.empty

example : newuidmapWrite twoRowVerifier [row100, row102] occupiedHeap = .allocFailure := by
  have hparsed : parseRows [row100, row102] = some [parsedRow100, parsedRow102] := by
    decide
  have hv : verifyInputs twoRowVerifier [row100, row102]
      = some [parsedRow100, parsedRow102] := by decide
  have hm : Mem.nextFresh occupiedHeap = false := by decide
  exact (writeRequest_allocFailure hv (rowsBounded_toC_of_parseRows hparsed) hm).1

example : XmallocExit [.int ((bufSize 2 : Nat) : Int)] occupiedHeap := by
  have hparsed : parseRows [row100, row102] = some [parsedRow100, parsedRow102] := by
    decide
  have hv : verifyInputs twoRowVerifier [row100, row102]
      = some [parsedRow100, parsedRow102] := by decide
  have hm : Mem.nextFresh occupiedHeap = false := by decide
  exact (writeRequest_allocFailure hv (rowsBounded_toC_of_parseRows hparsed) hm).2.1

end Sealean.Newuidmap
