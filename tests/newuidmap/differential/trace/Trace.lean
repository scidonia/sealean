/-
The tracked end-to-end trace for the newuidmap differential.

`main` reads the tab-separated cases file and two case ids on the command
line. For every case it prints the model's parser outcome and, for an accepted
case, the bytes `requestBytes` produces and the allocator extent
`bufSize (RowsToC rows).length`. It then prints the allocation-failure record
for the nominated case, reduced against `occupiedHeap` and `emptyVerifier`, and
the write-error record for the nominated case, reduced against `Mem.empty` and
`writeFullKernel` with result `-1`.

The output is the tracked trace, so it carries no clock, path or host value.
Exit status: 0 on success, 2 on a malformed command line or cases file, a
missing nominated case, or a reduction that contradicts the required outcome.
-/

import Sealean.Newuidmap.Write

namespace Trace

open Sealean
open Sealean.Newuidmap

/-! ## Cases file -/

private structure CaseSpec where
  name : String
  inputs : List RowInputs

/-- The cases file is LF-only, ends with exactly one newline and has no blank
line. Return its lines with the final newline removed. -/
private def casesLines (text : String) : Except String (List String) :=
  if !text.endsWith "\n" then
    .error "cases file does not end with a newline"
  else if text.endsWith "\n\n" then
    .error "cases file ends with a blank line"
  else
    let body := String.ofList text.toList.dropLast
    let lines := body.splitOn "\n"
    if lines.any (fun l => l = "" || l.contains '\r') then
      .error "cases file contains a blank line or a carriage return"
    else .ok lines

/-- Parse the body lines into contiguous case groups, in file order. -/
private def parseCaseRows (lines : List String) : Except String (List CaseSpec) :=
  match lines with
  | [] => .error "cases file is empty"
  | header :: rest =>
      if header ≠ "case\tupper\tlower\tcount" then
        .error "cases header is not 'case<TAB>upper<TAB>lower<TAB>count'"
      else
        go rest [] []
where
  go : List String → List CaseSpec → List String → Except String (List CaseSpec)
    | [], [], _ => .error "cases file names no case"
    | [], acc, _ => .ok acc.reverse
    | line :: rest, acc, seen =>
        match line.splitOn "\t" with
        | [name, upper, lower, count] =>
            if name = "" then
              .error s!"malformed cases row, empty case id: {line}"
            else if upper = "" || lower = "" || count = "" then
              .error s!"malformed cases row, empty field: {line}"
            else
              let row : RowInputs := ⟨upper.toList, lower.toList, count.toList⟩
              match acc with
              | [] => go rest [⟨name, [row]⟩] [name]
              | ⟨head, rows⟩ :: tail =>
                  if head = name then
                    go rest (⟨name, rows ++ [row]⟩ :: tail) seen
                  else if seen.contains name then
                    .error s!"case {name} rows are not contiguous"
                  else
                    go rest (⟨name, [row]⟩ :: acc) (name :: seen)
        | _ => .error s!"malformed cases row, expected 4 fields: {line}"

/-! ## Output encoding -/

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def hexByte (b : UInt8) : String :=
  let n := b.toNat
  String.ofList [hexDigit (n / 16), hexDigit (n % 16)]

private def toHex (bs : List UInt8) : String :=
  String.join (bs.map hexByte)

/-! ## Records -/

private def findCase (cases : List CaseSpec) (name : String) : Except String CaseSpec :=
  match cases.find? (fun c => c.name = name) with
  | some c => .ok c
  | none => .error s!"case not found in the cases file: {name}"

private def acceptedRows (c : CaseSpec) : Except String (List ParsedRow) :=
  match parseRows c.inputs with
  | some rows => .ok rows
  | none => .error s!"case {c.name} is not accepted by parseRows"

private def requestLine (c : CaseSpec) : String :=
  match parseRows c.inputs with
  | some rows =>
      let bytes := requestBytes rows
      s!"request\t{c.name}\tok\t{toHex bytes}\t{bytes.length}\t{bufSize (RowsToC rows).length}\t-"
  | none => s!"request\t{c.name}\trejected\t-\t-\t-\t-"

/-- The allocator refusal record: the nominated case must parse and verify, and
the occupied heap must refuse the mapping allocation. -/
private def allocLine (c : CaseSpec) (rows : List ParsedRow) : Except String String :=
  if Mem.nextFresh occupiedHeap = false then
    match writeMapping occupiedHeap rows with
    | some _ => .error s!"writeMapping occupiedHeap {c.name} did not return none"
    | none =>
        match verifyInputs emptyVerifier c.inputs with
        | none => .error s!"emptyVerifier rejects the alloc case {c.name}"
        | some verified =>
            if verified = rows then
              match newuidmapWrite emptyVerifier c.inputs occupiedHeap with
              | .allocFailure =>
                  .ok s!"alloc\t{c.name}\tallocFailure\t-\t-\t{bufSize (RowsToC rows).length}\t-"
              | _ => .error s!"newuidmapWrite did not report allocFailure for {c.name}"
            else .error s!"verifyInputs rows differ from parseRows for {c.name}"
  else .error "occupiedHeap is not occupied"

/-- At the same heap, `writeFullKernel`'s post reduces to the result value
being the observed integer and that integer being `0` or `-1`. This unfolds
the kernel definition, so a change to the post's shape stops the driver from
compiling rather than silently printing `writeError`. -/
private theorem writeFullKernel_post_self (buf : Block) (off count : Nat)
    (res : Int) (args : List Val) (m : Mem) (v : Val) :
    (writeFullKernel buf off count res).post args m v m ↔
      v = .int res ∧ (res = 0 ∨ res = -1) := by
  simp [writeFullKernel]

/-- The write-error record: the model formats the case, the boundary
precondition holds, the transition returns `-1`, and the post at the same heap
holds. Otherwise the record reports `boundary-mismatch`. -/
private def writeLine (c : CaseSpec) (rows : List ParsedRow) : Except String String :=
  match writeMapping Mem.empty rows with
  | none => .error s!"writeMapping Mem.empty {c.name} returned none"
  | some (buf, m') =>
      let bytes := requestBytes rows
      let len := bytes.length
      let kernel := writeFullKernel buf 0 len (-1)
      let args : List Val := [.int 3, .ptr buf 0, .int (len : Int)]
      let head := s!"write\t{c.name}\t"
      let tail := s!"\t{toHex bytes}\t{len}\t{bufSize (RowsToC rows).length}\t3"
      if kernel.pre args m' = true then
        match kernel.exec args m' with
        | .ok (.int r) _ =>
            if r = -1 then
              have _hpost : kernel.post args m' (.int (-1)) m' :=
                (writeFullKernel_post_self buf 0 len (-1) args m' (.int (-1))).mpr
                  ⟨rfl, Or.inr rfl⟩
              .ok (head ++ "writeError" ++ tail)
            else .ok (head ++ "boundary-mismatch" ++ tail)
        | _ => .ok (head ++ "boundary-mismatch" ++ tail)
      else .ok (head ++ "boundary-mismatch" ++ tail)

private def render (cases : List CaseSpec) (allocCase writeCase : String) :
    Except String (List String) := do
  let requests := cases.map requestLine
  let allocSpec ← findCase cases allocCase
  let allocRows ← acceptedRows allocSpec
  let alloc ← allocLine allocSpec allocRows
  let writeSpec ← findCase cases writeCase
  let writeRows ← acceptedRows writeSpec
  let write ← writeLine writeSpec writeRows
  pure (["record\tcase\toutcome\tbytes\tlength\tbufsize\tfd"] ++ requests ++ [alloc, write])

end Trace

open Trace

def main (args : List String) : IO UInt32 := do
  match args with
  | [casesPath, allocCase, writeCase] => do
      let text ←
        try
          IO.FS.readFile casesPath
        catch e =>
          IO.eprintln s!"trace: cannot read cases file {casesPath}: {e}"
          return 2
      match casesLines text with
      | .error msg =>
          IO.eprintln s!"trace: {msg}"
          return 2
      | .ok lines =>
          match parseCaseRows lines with
          | .error msg =>
              IO.eprintln s!"trace: {msg}"
              return 2
          | .ok cases =>
              match render cases allocCase writeCase with
              | .error msg =>
                  IO.eprintln s!"trace: {msg}"
                  return 2
              | .ok out =>
                  for line in out do
                    IO.println line
                  return 0
  | _ =>
      IO.eprintln "usage: Trace.lean CASES ALLOC-CASE WRITE-CASE"
      return 2
