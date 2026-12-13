/-
The registry driver: the source layer's library signatures against the frozen
inventory and the committed signature table.

The driver reads only `libSig` (the source layer's binding) and
`Sealean.Extern.rows` (the frozen inventory); it names no table of its own, so
the same file runs against a tree where only some signatures are bound.

Rows:

- `registry-coverage`: every spelling of `Sealean.Extern.rows` resolves through
  `libSig`.
- `registry-arity`: every resolved signature's declared parameter count relates
  to the frozen contract's modelled call shape: a variadic signature supplies
  at least the contract's fixed parameters; a fixed signature matches the
  contract's count.
- `registry-arity-exceptions`: the only fixed signatures that do not match the
  contract's count are `getpwnam_r` and `getpwuid_r`, each because the contract
  models `(key, buf, len, result)` and omits the declaration's
  `struct passwd *` out-parameter.
- `registry-tsv`: every frozen signature and `signatures.tsv` agree row-for-row
  on symbol, parameter kinds, result type, declared count and variadic flag,
  and the table has one row per frozen symbol. With `--source DIR`, a prototype
  anchored in a project header must name a file under `DIR`.
- `registry-legacy`: the two front-end `jpeg_*` signatures and the five earlier
  `libSig` values are unchanged.

Run from the repository root:

  lake env lean --run tests/newuidmap/refinement/admission/RegistryRun.lean \
    --signatures tests/newuidmap/refinement/admission/signatures.tsv \
    [--source DIR]

Exit 0 when every row passes, 1 when a row fails, 2 on a usage or input error.
-/
import Sealean.C.Source.Typing
import Sealean.Semantics.ExternInventory

namespace RefinementRegistryRun

open Sealean.C.Source

/-! ## Parsing the committed table -/

/-- One row of `signatures.tsv`. -/
structure TsvRow where
  symbol : String
  params : List LibParam
  result : STy
  declared : Nat
  variadic : Bool
  prototype : String
  note : String
deriving Repr

/-- The declared parameter count of a signature: the parameters before a
trailing varargs position. -/
def declaredParams : List LibParam → Nat
  | [] => 0
  | .varargs :: _ => 0
  | _ :: ps => 1 + declaredParams ps

/-- Whether a signature carries a trailing varargs position. -/
def hasVarargs (ps : List LibParam) : Bool := decide (LibParam.varargs ∈ ps)

def parseParam (s : String) : Option LibParam :=
  match s with
  | "objPtr" => some .objPtr
  | "size" => some .size
  | "varargs" => some .varargs
  | _ => none

def parseParams : String → Option (List LibParam)
  | "" => some []
  | s =>
      let rec go : List String → Option (List LibParam)
        | [] => some []
        | p :: ps =>
            match parseParam p, go ps with
            | some q, some qs => some (q :: qs)
            | _, _ => none
      go (s.splitOn ",")

def parseBool (s : String) : Option Bool :=
  match s with
  | "true" => some true
  | "false" => some false
  | _ => none

/-- The spacing-separated tokens of a canonical `STy` spelling, with the
struct parentheses removed. -/
def styTokens (s : String) : List String :=
  (((s.replace "(" " ").replace ")" " ").splitOn " ").filter (fun t => !t.isEmpty)

/-- A quoted record name and its size and alignment. -/
def parseRecord (nm sz al : String) : Option STy :=
  match nm.splitOn "\"" with
  | ["", name, ""] =>
      match sz.toNat?, al.toNat? with
      | some size, some align => some (.struct name size align)
      | _, _ => none
  | _ => none

/-- Parse a canonical `STy` spelling: the nullary types, one pointer level, and
a pointer to a named record with its size and alignment. -/
def parseSTy (s : String) : Option STy :=
  match styTokens s with
  | [".void"] => some .void
  | [".u8"] => some .u8
  | [".u32"] => some .u32
  | [".u64"] => some .u64
  | [".int"] => some .int
  | [".long"] => some .long
  | [".ptr", ".void"] => some (.ptr .void)
  | [".ptr", ".u8"] => some (.ptr .u8)
  | [".ptr", ".u32"] => some (.ptr .u32)
  | [".ptr", ".u64"] => some (.ptr .u64)
  | [".ptr", ".int"] => some (.ptr .int)
  | [".ptr", ".long"] => some (.ptr .long)
  | [".ptr", ".struct", nm, sz, al] =>
      match parseRecord nm sz al with
      | some t => some (.ptr t)
      | none => none
  | _ => none

def parseRow (line : String) : Option TsvRow :=
  match line.splitOn "\t" with
  | sym :: ps :: res :: decl :: va :: proto :: rest =>
      let note := rest.headD ""
      match parseParams ps, parseSTy res, decl.toNat?, parseBool va with
      | some params, some result, some declared, some variadic =>
          some { symbol := sym, params, result, declared, variadic, prototype := proto, note }
      | _, _, _, _ => none
  | _ => none

/-- The data rows of the committed table: comment lines and the header are
skipped, and an unparsable row is an input error. -/
def parseTsv (text : String) : Except String (List TsvRow) := do
  let lines := (text.splitOn "\n").map (fun l => l.trimAscii.toString)
  let data := lines.filter (fun l => !l.isEmpty && !l.startsWith "#" && !l.startsWith "symbol\t")
  let mut rows : List TsvRow := []
  for l in data do
    match parseRow l with
    | some r => rows := rows ++ [r]
    | none => throw s!"unparsable signatures row: {l}"
  return rows

/-! ## The checks -/

def joinWith (sep : String) : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ sep ++ joinWith sep xs

def signatureOf (name : String) : Option (List LibParam × STy) := libSig name

/-- The two frozen contracts whose modelled argument list omits the C
declaration's `struct passwd *` out-parameter. -/
def droppedArguments : List (String × String) :=
  [("getpwnam_r", "struct passwd *"), ("getpwuid_r", "struct passwd *")]

/-- The arity relation between a resolved signature and the frozen contract's
modelled call shape: a variadic signature supplies at least the contract's
fixed parameters; a fixed signature matches the contract's count, except the
two passwd lookups, which have one parameter more than the contract models. -/
def arityOk (r : Sealean.Extern.SymbolSpec) (ps : List LibParam) : Bool :=
  if hasVarargs ps then
    decide (r.arity.min ≥ declaredParams ps)
  else
    match droppedArguments.find? (fun p => p.1 = r.sym.toString) with
    | some _ => decide (declaredParams ps = r.arity.min + 1)
    | none => decide (declaredParams ps = r.arity.min)

/-- The frozen rows whose fixed signature does not match the contract's count;
the exception check requires this list to be exactly `droppedArguments`. -/
def arityMismatches : List String :=
  Sealean.Extern.rows.filterMap (fun r =>
    match signatureOf r.sym.toString with
    | none => some r.sym.toString
    | some (ps, _) =>
        if hasVarargs ps then none
        else if declaredParams ps = r.arity.min then none
        else some r.sym.toString)

def arityFailures : List String :=
  Sealean.Extern.rows.filterMap (fun r =>
    match signatureOf r.sym.toString with
    | none => some s!"{r.sym.toString}: no libSig entry"
    | some (ps, _) =>
        if arityOk r ps then none
        else some s!"{r.sym.toString}: declared {declaredParams ps}, arity.min {r.arity.min}")

/-- The mismatch set must be exactly the documented exceptions, and each must
have one more declared parameter than the contract's count. -/
def exceptionFailures : List String :=
  let expected := droppedArguments.map (fun p => p.1)
  let missing := expected.filter (fun n => !arityMismatches.any (fun m => m = n))
  let unexpected := arityMismatches.filter (fun m => !expected.any (fun n => n = m))
  let counts := droppedArguments.filterMap (fun (n, _) =>
    match Sealean.Extern.rows.find? (fun r => r.sym.toString = n), signatureOf n with
    | some r, some (ps, _) =>
        if declaredParams ps = r.arity.min + 1 then none
        else some s!"{n}: declared {declaredParams ps}, contract {r.arity.min} + 1"
    | _, _ => some s!"{n}: no row or no signature")
  (missing.map (fun n => s!"{n}: expected exception, now matches")) ++
    (unexpected.map (fun n => s!"{n}: unexpected arity mismatch")) ++ counts

/-- The exception row's pass detail. -/
def exceptionDetail : String :=
  let parts := droppedArguments.map (fun (n, dropped) =>
    match Sealean.Extern.rows.find? (fun r => r.sym.toString = n), signatureOf n with
    | some r, some (ps, _) =>
        s!"{n} declared {declaredParams ps} = arity.min {r.arity.min} + 1 (drops {dropped})"
    | _, _ => s!"{n} unresolved")
  joinWith ", " parts

/-- The prototype's header anchor, the text between the last `[` and the
following `]`. -/
def anchorOf (proto : String) : Option String :=
  match proto.splitOn "[" with
  | [] => none
  | [_] => none
  | _ :: rest =>
      match rest.getLast? with
      | some s => some (s.splitOn "]" |>.headD "")
      | none => none

/-- A prototype anchored in a project header (not an angle-bracketed system
header) must name a file under the pinned source directory. -/
def sourceFailures (source : String) (tsv : List TsvRow) : IO (List String) := do
  let mut out : List String := []
  for r in tsv do
    match anchorOf r.prototype with
    | some a =>
        if a.isEmpty || a.startsWith "<" then
          pure ()
        else
          let path := source ++ "/" ++ a
          if ← System.FilePath.pathExists path then pure ()
          else out := out ++ [s!"{r.symbol}: missing {path}"]
    | none => out := out ++ [s!"{r.symbol}: no prototype anchor"]
  return out

def tsvFailures (tsv : List TsvRow) : List String :=
  let mismatches := tsv.filterMap (fun t =>
    match signatureOf t.symbol with
    | none => some s!"{t.symbol}: no libSig entry"
    | some (ps, res) =>
        let bad :=
          (if t.params = ps then [] else ["params"]) ++
          (if t.result = res then [] else ["result"]) ++
          (if t.declared = declaredParams ps then [] else ["declared"]) ++
          (if t.variadic = hasVarargs ps then [] else ["variadic"])
        if bad.isEmpty then none else some s!"{t.symbol}: {joinWith "," bad}")
  let extra := tsv.filter (fun t =>
      !Sealean.Extern.rows.any (fun r => r.sym.toString = t.symbol)) |>.map (fun t => s!"{t.symbol}: not a frozen row")
  let count :=
    if tsv.length = 85 then []
    else [s!"row count {tsv.length} ≠ 85"]
  count ++ mismatches ++ extra

def coverageFailures : List String :=
  Sealean.Extern.rows.filterMap (fun r =>
    if (signatureOf r.sym.toString).isSome then none
    else some s!"{r.sym.toString}: no libSig entry")

def legacyFailures : List String :=
  let check (name : String) (expected : Option (List LibParam × STy)) : List String :=
    if libSig name = expected then [] else [s!"{name}: signature changed"]
  check "jpeg_read_scanlines" (some ([.objPtr, .objPtr, .size], .int)) ++
    check "jpeg_destroy_decompress" (some ([.objPtr], .void)) ++
    check "memcpy" (some ([.objPtr, .objPtr, .size], .void)) ++
    check "have_sub_uids" (some ([.objPtr, .size, .size], .u8)) ++
    check "seprintf" (some ([.objPtr, .objPtr, .objPtr, .varargs], .ptr .u8))

def report (name : String) (failures : List String) : IO Bool := do
  if failures.isEmpty then
    IO.println s!"PASS {name}"
    return true
  else
    IO.println s!"FAIL {name}: {joinWith "; " (failures.take 8)}"
    return false

/-! ## Arguments and entry point -/

structure Options where
  signatures : Option String := none
  source : Option String := none
deriving Repr

def parseOptions : List String → Except String Options
  | [] => .ok {}
  | "--signatures" :: v :: rest => do
      let o ← parseOptions rest
      return { o with signatures := some v }
  | "--source" :: v :: rest => do
      let o ← parseOptions rest
      return { o with source := some v }
  | a :: _ => throw s!"unexpected argument: {a}"

def usage : String :=
  "usage: RegistryRun --signatures FILE [--source DIR]"

end RefinementRegistryRun

open RefinementRegistryRun in
def main (args : List String) : IO UInt32 := do
  let opts ←
    match parseOptions args with
    | .ok o => pure o
    | .error e =>
        IO.eprintln s!"{e}\n{usage}"
        IO.Process.exit 2
  let file ←
    match opts.signatures with
    | some f => pure f
    | none =>
        IO.eprintln s!"missing --signatures\n{usage}"
        IO.Process.exit 2
  let text ←
    try
      IO.FS.readFile file
    catch e =>
      IO.eprintln s!"cannot read {file}: {e}"
      IO.Process.exit 2
  let tsv ←
    match parseTsv text with
    | .ok rows => pure rows
    | .error e =>
        IO.eprintln s!"{file}: {e}"
        IO.Process.exit 2
  let mut passed := 0
  let mut failed := 0
  if ← report "registry-coverage" coverageFailures then passed := passed + 1 else failed := failed + 1
  if ← report "registry-arity" arityFailures then passed := passed + 1 else failed := failed + 1
  let exFailures := exceptionFailures
  if exFailures.isEmpty then
    IO.println s!"PASS registry-arity-exceptions: {exceptionDetail}"
    passed := passed + 1
  else
    IO.println s!"FAIL registry-arity-exceptions: {joinWith "; " (exFailures.take 8)}"
    failed := failed + 1
  let sourceIssues ←
    match opts.source with
    | some dir => sourceFailures dir tsv
    | none => pure []
  if ← report "registry-tsv" (tsvFailures tsv ++ sourceIssues) then passed := passed + 1 else failed := failed + 1
  if ← report "registry-legacy" legacyFailures then passed := passed + 1 else failed := failed + 1
  IO.println s!"{passed} passed, {failed} failed"
  return if failed = 0 then 0 else 1
