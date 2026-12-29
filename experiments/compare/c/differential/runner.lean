/-
Runtime driver for the shared compiler differential corpus.

Run from the package directory:
  lake env lean --run c/differential/runner.lean \
    --corpus-dir DIR --manifest FILE --obs FILE

The manifest must parse to exactly `Compare.rows`; any drift or malformed line
exits 2. The observation file has one tab-separated line per manifest row:
  <row>\t<gcc token>\t<clang token>
where each token is a `CompilerObservation.token`. For each row the runner
reads the C bytes, translates them at runtime with `importCandidate` under
`shippedRegistry`, asserts `checkProgram`, initializes the manifest blocks and
arguments, and searches `sRunFun` with fuel up to 4096 for a terminal outcome.
It emits one line per row:
  ROW <id> LEAN=<token> GCC=<token> CLANG=<token> \
      VERDICT_GCC=<token> VERDICT_CLANG=<token>
The runner never references the emitted candidate `Program` constants.

The canonical memory string is the manifest blocks in ascending id order as
`b<id>=<UPPERCASE HEX BYTES>`, joined by ',', or '-' when there are no blocks;
this is the same format `driver.c` prints in `MEM=`.
-/

import Compare.Shared.Differential
import Sealean.C.Source.Candidate
import Sealean.C.Source.Exec
import Sealean.C.Source.SourceRun

namespace DifferentialRunner

open Compare Sealean Sealean.C.Source

private def usage : String :=
  "usage: runner.lean --corpus-dir DIR --manifest FILE --obs FILE"

private def parseNat (s : String) : Option Nat :=
  if s.isEmpty || !s.toList.all (fun c => '0' ≤ c && c ≤ '9') then none
  else some (s.toList.foldl (fun acc c => acc * 10 + (c.toNat - '0'.toNat)) 0)

private def hexValue (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then some (10 + c.toNat - 'A'.toNat)
  else none

private def parseHexBytesAux : List Char → Option (List UInt8)
  | [] => some []
  | a :: b :: rest => do
      let hi ← hexValue a
      let lo ← hexValue b
      let tail ← parseHexBytesAux rest
      pure (UInt8.ofNat (hi * 16 + lo) :: tail)
  | [_] => none

private def parseHexBytes (hex : String) : Option (List UInt8) :=
  let cs := hex.toList
  if cs.length % 2 != 0 then none else parseHexBytesAux cs

private def parseBlockEntry (entry : String) : Except String BlockSpec :=
  match entry.splitOn ":" with
  | [idS, sizeS, permS, hexS] =>
      match parseNat idS, parseNat sizeS with
      | some id, some size =>
          if id = 0 then .error s!"block id 0 in {entry}"
          else if size = 0 then .error s!"block size 0 in {entry}"
          else if permS != "rw" && permS != "ro" then
            .error s!"bad permission in block {entry}"
          else if hexS.toList.length != 2 * size then
            .error s!"bad hex length in block {entry}"
          else
            match parseHexBytes hexS with
            | none => .error s!"bad hex digits in block {entry}"
            | some bytes =>
                if bytes.length != size then .error s!"bad hex bytes in block {entry}"
                else
                  .ok { id := id, size := size, writable := permS == "rw", hex := hexS }
      | _, _ => .error s!"bad block numbers in {entry}"
  | _ => .error s!"malformed block entry {entry}"

private def checkAscending (prev : Nat) : List BlockSpec → Except String Unit
  | [] => .ok ()
  | b :: rest =>
      if b.id > prev then checkAscending b.id rest
      else .error s!"block ids are not strictly ascending at {b.id}"

private def parseBlocks (spec : String) : Except String (List BlockSpec) :=
  if spec == "-" then .ok []
  else do
    let blocks ← (spec.splitOn ",").mapM parseBlockEntry
    checkAscending 0 blocks
    pure blocks

private def parseRowLine (line : String) : Except String RowSpec :=
  match line.splitOn "\t" with
  | [row, file, blocksS, nS, gcc, clang] =>
      match parseNat nS with
      | none => .error s!"bad n in row {row}"
      | some n =>
          match parseBlocks blocksS with
          | .error e => .error s!"row {row}: {e}"
          | .ok blocks =>
              .ok { id := row, file := file, blocks := blocks, n := n,
                    expectGcc := gcc, expectClang := clang }
  | _ => .error s!"malformed manifest line: {line}"

private def nonEmptyLines (content : String) : List String :=
  (content.splitOn "\n").filter (fun l => !l.isEmpty)

private def parseManifest (content : String) : Except String (List RowSpec) :=
  (nonEmptyLines content).mapM parseRowLine

private def parseObsLine (line : String) : Except String (String × String × String) :=
  match line.splitOn "\t" with
  | [row, gcc, clang] => .ok (row, gcc, clang)
  | _ => .error s!"malformed observation line: {line}"

private def parseObs (content : String) :
    Except String (List (String × String × String)) :=
  (nonEmptyLines content).mapM parseObsLine

private def parseCompilerToken (tok : String) : CompilerObservation :=
  if tok == "unclassified" then .unclassified
  else if tok.startsWith "trapped:" then
    match (tok.drop 8).toString with
    | "segv-null" => .trapped .segvNull
    | "segv-other" => .trapped .segvOther
    | "sigfpe" => .trapped .sigfpe
    | _ => .unclassified
  else if tok.startsWith "ret:" then
    let rest := (tok.drop 4).toString
    match rest.splitOn ":" with
    | [] => .unclassified
    | [v] => match parseNat v with | some n => .returned n "" | none => .unclassified
    | v :: ms =>
        match parseNat v with
        | some n => .returned n (String.intercalate ":" ms)
        | none => .unclassified
  else .unclassified

private def readFileSafe (path : String) : IO (Except String String) := do
  try
    pure (.ok (← IO.FS.readFile path))
  catch e =>
    pure (.error s!"cannot read {path}: {e}")

private def allocOf (bs : BlockSpec) : Option Alloc := do
  let bytes ← parseHexBytes bs.hex
  if bytes.length != bs.size then none
  else
    pure { size := bs.size,
           data := fun o => match bytes[o]? with
             | some b => MemVal.byte b
             | none => MemVal.undef,
           writable := fun _ => bs.writable }

private def initialMem (blocks : List BlockSpec) : Option Mem := do
  let pairs ← blocks.mapM fun bs => do
    let alloc ← allocOf bs
    pure (bs.id, alloc)
  let maxId := blocks.foldl (fun acc bs => if bs.id > acc then bs.id else acc) 0
  pure { blocks := fun id => (pairs.find? (fun p => p.1 = id)).map (·.2),
         next := maxId + 1 }

private def hasBlock (blocks : List BlockSpec) (id : Nat) : Bool :=
  blocks.any (fun b => b.id = id)

private def initialArgs (blocks : List BlockSpec) (n : Nat) : List Val :=
  let p1 : Val := if hasBlock blocks 1 then .ptr 1 0 else .ptr 0 0
  let p2 : Val := if hasBlock blocks 2 then .ptr 2 0 else .ptr 0 0
  [p1, p2, .int (Int.ofNat n)]

private def valToNat? : Val → Option Nat
  | .int i => if 0 ≤ i then some i.toNat else none
  | _ => none

private def joinWith (sep : String) : List String → String
  | [] => ""
  | [s] => s
  | s :: rest => s ++ sep ++ joinWith sep rest

private def readByte (m : Mem) (b : Block) (o : Offset) : Option UInt8 :=
  match m.blocks b with
  | none => none
  | some blk =>
      if o < blk.size then
        match blk.data o with
        | .byte v => some v
        | _ => none
      else none

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('A'.toNat + (n - 10))

private def hexByte (b : UInt8) : String :=
  let n := b.toNat
  String.ofList [hexDigit (n / 16), hexDigit (n % 16)]

private def blockHex (m : Mem) (bs : BlockSpec) : Option String := do
  let bytes ← (List.range bs.size).mapM (fun i => readByte m bs.id i)
  pure (s!"b{bs.id}=" ++ joinWith "" (bytes.map hexByte))

private def canonicalMemory (m : Mem) (blocks : List BlockSpec) : Option String :=
  if blocks.isEmpty then some "-"
  else do
    let parts ← blocks.mapM (blockHex m)
    pure (joinWith "," parts)

private def terminalAt (st : SState) (fuel : Nat) : Option SOutcome :=
  match sRunFun fuel st with
  | some o@(.ret _ _) => some o
  | some o@(.fault _) => some o
  | _ => none

private def runToTerminal (st : SState) : Option SOutcome :=
  (List.range 4096).foldl
    (fun acc k =>
      match acc with
      | some _ => acc
      | none => terminalAt st (k + 1))
    none

private def observeRow (corpusDir : String) (r : RowSpec) :
    IO (Except String LeanObservation) := do
  let path := corpusDir ++ "/" ++ r.file
  match ← readFileSafe path with
  | .error e => pure (.error e)
  | .ok src =>
      match importCandidate shippedRegistry "run"
          ([.ptr .u32, .ptr .u32, .u32], .u32) src with
      | .error e => pure (.error s!"row {r.id}: candidate refused: {repr e}")
      | .ok p =>
          if !checkProgram p then
            pure (.error s!"row {r.id}: checkProgram returned false")
          else
            match Program.lookup p "run" with
            | none => pure (.error s!"row {r.id}: missing entry run")
            | some f =>
                match initialMem r.blocks with
                | none => pure (.error s!"row {r.id}: invalid block specification")
                | some m =>
                    let st := initState f p (initialArgs r.blocks r.n) m
                    pure (.ok (match runToTerminal st with
                      | none => .unclassified
                      | some (.ret v m') =>
                          match valToNat? v, canonicalMemory m' r.blocks with
                          | some n, some mem => .returned n mem
                          | _, _ => .unclassified
                      | some (.fault fl) => .faulted fl
                      | some (.step _) => .unclassified))

private def parseArgsAux (dir man obs : Option String) :
    List String → Except String (String × String × String)
  | [] =>
      match dir, man, obs with
      | some d, some m, some o => .ok (d, m, o)
      | _, _, _ => .error usage
  | "--corpus-dir" :: v :: rest =>
      if dir.isSome then .error usage else parseArgsAux (some v) man obs rest
  | "--manifest" :: v :: rest =>
      if man.isSome then .error usage else parseArgsAux dir (some v) obs rest
  | "--obs" :: v :: rest =>
      if obs.isSome then .error usage else parseArgsAux dir man (some v) rest
  | _ => .error usage

def main (args : List String) : IO UInt32 := do
  match parseArgsAux none none none args with
  | .error msg =>
      IO.eprintln msg
      return 2
  | .ok (corpusDir, manifestPath, obsPath) =>
      match ← readFileSafe manifestPath with
      | .error e =>
          IO.eprintln e
          return 2
      | .ok manifestSrc =>
          match parseManifest manifestSrc with
          | .error e =>
              IO.eprintln s!"manifest error: {e}"
              return 2
          | .ok manifestRows =>
              if manifestRows != rows then
                IO.eprintln "manifest does not match Compare.rows"
                return 2
              else
                match ← readFileSafe obsPath with
                | .error e =>
                    IO.eprintln e
                    return 2
                | .ok obsSrc =>
                    match parseObs obsSrc with
                    | .error e =>
                        IO.eprintln s!"observation error: {e}"
                        return 2
                    | .ok obs =>
                        if obs.map (·.1) != rows.map (·.id) then
                          IO.eprintln "observation rows do not match manifest order"
                          return 2
                        else
                          let mut lines : List String := []
                          let mut failed : Option String := none
                          for pair in rows.zip obs do
                            let r := pair.1
                            let (_, gccTok, clangTok) := pair.2
                            match ← observeRow corpusDir r with
                            | .error e => failed := some e
                            | .ok leanObs =>
                                let gccObs := parseCompilerToken gccTok
                                let clangObs := parseCompilerToken clangTok
                                let line :=
                                  s!"ROW {r.id} LEAN={leanObs.token} GCC={gccObs.token} CLANG={clangObs.token} VERDICT_GCC={(classify leanObs gccObs).token} VERDICT_CLANG={(classify leanObs clangObs).token}"
                                lines := lines ++ [line]
                          match failed with
                          | some e =>
                              IO.eprintln s!"runner error: {e}"
                              return 2
                          | none =>
                              for line in lines do
                                IO.println line
                              return 0

end DifferentialRunner

def main (args : List String) : IO UInt32 :=
  DifferentialRunner.main args
