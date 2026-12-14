/-
The executable trace companion of the pinned continuous witness.

It runs the staged conversion, verification, formatting/write and continuous
entry executions of `Sealean.Newuidmap.Bridge.Pinned`, prints each observed row
and compares it with the pinned table `trace.tsv`. Every row is required to be
present and to match; an unpinned observation is a failure.

Run from the repository root:

  lake env lean --run tests/newuidmap/bridge/pinned/WitnessRun.lean \
    --trace tests/newuidmap/bridge/pinned/trace.tsv
-/
import Sealean.Newuidmap.Bridge.Pinned

namespace WitnessRun

open Sealean Sealean.C.Obj Sealean.C.Source Sealean.C.Source.Admission Sealean.Extern
open Sealean.Newuidmap.Bridge

structure Options where
  trace : Option String := none
deriving Repr

def parseOptions : List String → Except String Options
  | [] => .ok {}
  | "--trace" :: v :: rest => do
      let o ← parseOptions rest
      return { o with trace := some v }
  | a :: _ => throw s!"unexpected argument: {a}"

def valStr : Val → String
  | .int n => s!"int {n}"
  | .ptr b o => s!"ptr {b} {o}"
  | .undef => "undef"

def faultStr (f : Fault) : String := s!"fault {repr f}"

def loadU64? (st : WState) (b : Block) (o : Nat) : Option Nat :=
  match loadScalar st.obj { block := b, off := o } .u64 with
  | .ok (.int n) => if 0 ≤ n then some n.toNat else none
  | _ => none

def renderRow (bs : List UInt8) : String :=
  String.join (bs.map (fun b =>
    if b.toNat = 10 then "\\n" else
      String.singleton (Char.ofNat b.toNat)))

def obsC1 : String :=
  match runUnit witnessCtx witnessOracle "idmapping" "get_map_ranges"
      witnessFuel witnessState [.int 1, .int 3, .ptr witnessArgvBlock 0] with
  | .ok (stMap, .ptr b o) =>
      match loadU64? stMap b (o + 0), loadU64? stMap b (o + 8),
          loadU64? stMap b (o + 16) with
      | some u, some l, some c => s!"convert={u},{l},{c}"
      | _, _, _ => "load-fault"
  | .ok (_, v) => "bad-value=" ++ valStr v
  | .error f => faultStr f

def resultStr (r : Except Fault (WState × Val)) : String :=
  match r with
  | .ok (_, .int n) => s!"{n}"
  | .ok (_, v) => valStr v
  | .error f => faultStr f

def obsV1V2V3 : String × String × String :=
  let hu := resultStr (runUnit witnessCtx witnessOracle "subordinateio"
    "have_sub_uids" witnessFuel witnessState
    [.ptr witnessOwnerBlock 0, .int (witnessRowLower : Int),
     .int (witnessRowCount : Int)])
  let grantV :=
    match runUnit witnessCtx witnessOracle "idmapping" "get_map_ranges"
        witnessFuel witnessState [.int 1, .int 3, .ptr witnessArgvBlock 0] with
    | .ok (stMap, mapsPtr) =>
        resultStr (runUnit witnessCtx witnessOracle "newuidmap" "verify_range"
          witnessFuel stMap [.ptr witnessPwBlock 0, mapsPtr])
    | .error f => faultStr f
  let selfmap :=
    "selfmap=" ++ resultStr (runUnit witnessCtx witnessOracle "newuidmap"
      "verify_range" witnessFuel witnessState
      [.ptr witnessPwBlock 0, .ptr witnessSelfmapRangeBlock 0])
  let refusal :=
    "refusal=" ++ resultStr (runUnit witnessCtx witnessOracle "newuidmap"
      "verify_range" witnessFuel witnessState
      [.ptr witnessPwBlock 0, .ptr witnessRefusalRangeBlock 0])
  (s!"grant={hu},have_sub_uids={hu},verify_range={grantV}", selfmap, refusal)

def obsF1 : String :=
  match runUnit witnessCtx witnessOracle "idmapping" "get_map_ranges"
      witnessFuel witnessState [.int 1, .int 3, .ptr witnessArgvBlock 0] with
  | .ok (stMap, mapsPtr) =>
      match runUnit witnessCtx witnessOracle "newuidmap" "verify_ranges"
          witnessFuel stMap
          [.ptr witnessPwBlock 0, .int 1, mapsPtr] with
      | .ok (stVerify, _) =>
          match runUnit witnessCtx witnessOracle "idmapping" "write_mapping"
              witnessFuel stVerify
              [.int 0, .int 1, mapsPtr, .ptr witnessMapPathBlock 0,
               .int (witnessPwUid : Int)] with
          | .ok (stWrite, _) =>
              let file := stWrite.world.files witnessMapPathBytes
              s!"format={renderRow file},write_len={file.length}"
          | .error f => faultStr f
      | .error f => faultStr f
  | .error f => faultStr f

def obsW1 : String :=
  match runProgram witnessCtx witnessOracle "d2Witness" witnessFuel
      witnessState witnessEntryArgs with
  | .ok (st', .int n) =>
      let file := st'.world.files witnessMapPathBytes
      s!"entry={n},file={renderRow file}"
  | .ok (_, v) => "entry=" ++ valStr v
  | .error f => faultStr f

def obsR1 : String :=
  if WitnessStateReadyB witnessState &&
      (witnessCtx.funcAt? witnessVerifyRangesAddr).isSome then
    "state=ready"
  else "state=not-ready"

def readFileOr (p : String) : IO (Except String String) := do
  try
    pure (.ok (← IO.FS.readFile p))
  catch e =>
    pure (.error s!"{p}: {e}")

def parseTrace (text : String) : List (String × String) :=
  (text.splitOn "\n").filterMap (fun line =>
    if line = "" || line.startsWith "#" then none
    else
      match line.splitOn "\t" with
      | ["row", key, value] => some (key, value)
      | _ => none)

end WitnessRun

open WitnessRun

def main (args : List String) : IO UInt32 := do
  let opts ←
    match parseOptions args with
    | .ok o => pure o
    | .error e => IO.eprintln e; IO.Process.exit 2
  let path := opts.trace.getD "tests/newuidmap/bridge/pinned/trace.tsv"
  let text ←
    match ← readFileOr path with
    | .ok t => pure t
    | .error e => IO.eprintln s!"setup: {e}"; IO.Process.exit 2
  let rows := parseTrace text
  let expected : List (String × String) :=
    [("C1", obsC1),
     ("V1", obsV1V2V3.1), ("V2", obsV1V2V3.2.1), ("V3", obsV1V2V3.2.2),
     ("F1", obsF1), ("W1", obsW1), ("R1", obsR1)]
  let keys := expected.map Prod.fst
  let mut passed := 0
  let mut failed := 0
  for (key, observed) in expected do
    IO.println s!"OBS row {key} {observed}"
    match rows.find? (fun r => r.1 = key) with
    | some (_, want) =>
        if want = observed then
          IO.println s!"PASS row {key}"
          passed := passed + 1
        else
          IO.println s!"FAIL row {key}: pinned '{want}', observed '{observed}'"
          failed := failed + 1
    | none =>
        IO.println s!"FAIL row {key}: no pinned row"
        failed := failed + 1
  for (key, _) in rows do
    if !keys.contains key then
      IO.println s!"FAIL row {key}: unpinned row"
      failed := failed + 1
  if rows.length ≠ keys.length then
    IO.println s!"FAIL trace: expected {keys.length} rows, found {rows.length}"
    failed := failed + 1
  IO.println s!"{passed} passed, {failed} failed"
  return if failed = 0 then 0 else 1
