/-
Executable reference driver for the newuidmap conversion differential.

Reads the shared row table (`rows.tsv`) and prints one line per row:

    <hex bytes of the input>\t<value>\t<status>

`hex` is two lowercase hexadecimal digits per byte, or `-` for the empty
string; `status` is `ok`, `range`, `canceled` or `notsup`. `harness.c` prints
the same shape from the pinned `a2i` chain, and `differential.sh` diffs the two
outputs.

The row table is tab-separated: hex bytes, `lo`, `hi`. Blank lines and lines
beginning with `#` are ignored. Malformed rows and overlong or non-hex input are
rejected with a diagnostic and a nonzero exit, so a corrupted table cannot look
like agreement. The driver uses `parseRef` only; it does not depend on any proof.
-/
import Sealean.Newuidmap.Conversion

open Sealean.Newuidmap

namespace NewuidmapConversionRows

/-- Longest accepted input, in bytes; matches `harness.c`. -/
def maxBytes : Nat := 4096

/-- A hexadecimal digit's value, or `none` for a non-hex character. -/
def hexDigit? (c : Char) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 87)
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat - 55)
  else none

/-- A nonempty decimal numeral. -/
def decNat? (s : String) : Option Nat :=
  match s.toList with
  | [] => none
  | cs =>
      cs.foldl
        (fun acc c =>
          match acc with
          | none => none
          | some n =>
              if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (n * 10 + (c.toNat - 48))
              else none)
        (some 0)

/-- Decode pairs of hex digits into bytes; a zero byte is rejected because the
C harness carries the input in a NUL-terminated buffer. -/
def decodePairs : List Char → Option (List Char)
  | [] => some []
  | a :: b :: rest =>
      match hexDigit? a, hexDigit? b with
      | some hi, some lo =>
          let byte := hi * 16 + lo
          match decodePairs rest with
          | some tail => if byte = 0 then none else some (Char.ofNat byte :: tail)
          | none => none
      | _, _ => none
  | [_] => none

/-- Decode the hex column; `-` is the empty string. -/
def decodeHex (s : String) : Option (List Char) :=
  if s = "-" then some []
  else if s.isEmpty then none
  else if s.toList.length > 2 * maxBytes then none
  else decodePairs s.toList

/-- One lowercase hex digit. -/
def hexDigitChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- Canonical encoding of the input bytes. -/
def encodeHex (cs : List Char) : String :=
  match cs with
  | [] => "-"
  | _ =>
      String.ofList
        (cs.flatMap fun c =>
          let n := c.toNat
          [hexDigitChar (n / 16), hexDigitChar (n % 16)])

/-- Remove a trailing carriage return, so CRLF tables read like LF tables. -/
def dropCR (s : String) : String :=
  match s.toList.reverse with
  | c :: rest => if c.toNat = 13 then String.ofList rest.reverse else s
  | [] => s

/-- A line made only of space, tab or carriage return. -/
def allBlank (cs : List Char) : Bool :=
  cs.all fun c => c.toNat = 32 ∨ c.toNat = 9 ∨ c.toNat = 13

/-- Blank lines and `#` comment lines carry no row. -/
def isIgnorable (s : String) : Bool :=
  match s.toList with
  | [] => true
  | c :: _ => if c.toNat = 35 then true else allBlank s.toList

/-- Split one row into `(hex, lo, hi)`. -/
def parseFields (line : String) : Option (String × Nat × Nat) :=
  match line.splitOn "\t" with
  | [h, lo, hi] =>
      match decNat? lo, decNat? hi with
      | some l, some r => some (h, l, r)
      | _, _ => none
  | _ => none

/-- The status name printed in the row output. -/
def statusName : ConvStatus → String
  | .ok => "ok"
  | .canceled => "canceled"
  | .range => "range"
  | .notsup => "notsup"

/-- Run the rows table through `parseRef`. -/
def run (path : String) : IO UInt32 := do
  let content ← IO.FS.readFile path
  let mut out := ""
  let mut failed := false
  for raw in content.splitOn "\n" do
    let line := dropCR raw
    if isIgnorable line then
      pure ()
    else
      match parseFields line with
      | none => do
          IO.eprintln s!"rows: malformed row: {line}"
          failed := true
      | some (hex, lo, hi) =>
          match decodeHex hex with
          | none => do
              IO.eprintln s!"rows: rejected hex field: {hex}"
              failed := true
          | some cs =>
              let r := parseRef cs lo hi
              out := out ++ encodeHex cs ++ "\t" ++ toString r.value ++ "\t" ++
                statusName r.status ++ "\n"
  IO.print out
  return if failed then 2 else 0

end NewuidmapConversionRows

open NewuidmapConversionRows

def main (args : List String) : IO UInt32 :=
  match args with
  | [path] => NewuidmapConversionRows.run path
  | _ => do
      IO.eprintln "usage: Rows.lean <rows.tsv>"
      return 2
