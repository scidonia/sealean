/-
The admitted-body and executor measurements for the authorization bridge.

The module imports the pinned closure's eighteen units, types and links them,
initialises the program, and then:

* renders the admitted `verify_range`, `have_sub_uids` and `have_range` bodies
  and requires byte equality with `bodies.tsv` (the decisive shapes: the direct
  backend call, the indirect plugin call, and the store open/scan);
* runs the executor rows through `runUnit` on the unit's own `FuncRef` — these
  functions are `static`, so `runProgram`'s non-static lookup cannot reach
  them: the file-scope tentative globals are allocated and typed-zero-initialised
  (byte flags as zero bytes, pointer globals as null-pointer fragments), so an
  empty request returns `0` without consulting a backend, a non-empty request
  enters `have_sub_uids`'s `get_subid_nss_handle` backend call and falls through
  to `have_range` when the NSS handle is null, `verify_ranges` with no rows
  returns `void`, and a rejected traversal takes the body's failure branch and
  reaches its `eprintf` (`fprintf`) external call;
* asserts the `have_range` structural facts from its rendering (the store's
  open call, `find_range`, and the `subordinate_uid_db` global).

The frame-layout repair sizes each frame by the same cursor-alignment rule the
`.decl` instruction uses: `have_sub_uids`'s frame is 48 bytes (endOff 32 plus
the aligned placements `h` at 32, `found` at 40, `status` at 44), so its body
reaches the backend call instead of faulting `outOfBounds` at its third
declaration. The tentative-global diagnosis is repaired: the typed unit now
allocates `nss_init_started`, `nss_init_completed` and `subid_nss`, so the
backend call reaches `nss_init`, the flags load as zero, and the null NSS handle
makes `have_sub_uids` fall through to `have_range`.

The external-answer boundary is a test-local deterministic `bodyOracle` for the
exercised path, not a kernel contract: it answers `fopen`/`open` with `ENOENT`,
`strcmp` with a deliberately unequal result for the exercised comparison, and
`__errno_location` with the frozen `errnoPointer`; unanswered names (notably
`fprintf`) still yield the `.undefinedValue` boundary for E5b. Its answers match
the corresponding frozen row failure shapes.

Field offsets, record extents and the argument spellings are read from the
imported typed bodies, never retyped. Every observed outcome is printed as an
`OBS` row and compared with the pinned row in `bodies.tsv`; an unpinned
observation is a failure, so nothing is accepted before it is recorded.

Run from the repository root:

  lake env lean --run tests/newuidmap/bridge/authorization/BodyRun.lean \
    --dumps DIR --source DIR --build DIR

Exit 0 when every row passed, 1 when one failed, 2 on usage or setup error.
-/
import Sealean.C.Source.Admission.Check
import Sealean.C.Source.Admission.Init
import Sealean.C.Frontend.ClangImport

namespace AuthorizationBodies

open Sealean Sealean.C.Obj Sealean.C.Source Sealean.C.Source.Admission

/-! ## Options and files -/

structure Options where
  dumps : Option String := none
  source : Option String := none
  build : Option String := none
  nss : Option String := none
  table : Option String := none
deriving Repr

def parseOptions : List String → Except String Options
  | [] => .ok {}
  | "--dumps" :: v :: rest => do
      let o ← parseOptions rest
      return { o with dumps := some v }
  | "--source" :: v :: rest => do
      let o ← parseOptions rest
      return { o with source := some v }
  | "--build" :: v :: rest => do
      let o ← parseOptions rest
      return { o with build := some v }
  | "--nss" :: v :: rest => do
      let o ← parseOptions rest
      return { o with nss := some v }
  | "--table" :: v :: rest => do
      let o ← parseOptions rest
      return { o with table := some v }
  | a :: _ => throw s!"unexpected argument: {a}"

def usage : String :=
  "usage: BodyRun --dumps DIR --source DIR --build DIR [--nss DIR] [--table FILE]"

def readFileOr (p : String) : IO (Except String String) := do
  try
    let t ← IO.FS.readFile p
    pure (.ok t)
  catch e =>
    pure (.error s!"{p}: {e}")

/-- The `kind = tu` subjects of the pinned closure table. -/
def parseClosureUnits (text : String) : List String :=
  (text.splitOn "\n").filterMap (fun line =>
    match line.splitOn "\t" with
    | "tu" :: subject :: _ => if subject = "" then none else some subject
    | _ => none)

/-- A unit's AST and layout dump paths. `nss` is the single-threaded shim's
output, because its preprocessed form is the one the importer admits. -/
def dumpPaths (dumps : String) (nss : Option String) (u : String) :
    Except String (String × String) :=
  match u with
  | "nss" =>
      match nss with
      | some d => .ok (s!"{d}/nss.ast.txt", s!"{d}/nss.layout.txt")
      | none => .error "unit nss needs --nss DIR (the shim's dump directory)"
  | _ => .ok (s!"{dumps}/ast/{u}.ast.txt", s!"{dumps}/layout/{u}.layout.txt")

/-! ## Rendering -/

def renderTy : CTy → String
  | .void => "void" | .i8 => "i8" | .u8 => "u8" | .i16 => "i16" | .u16 => "u16"
  | .i32 => "i32" | .u32 => "u32" | .i64 => "i64" | .u64 => "u64"
  | .ptr t => "ptr(" ++ renderTy t ++ ")"
  | .array t n => s!"array[{n}]({renderTy t})"
  | .record n _ _ => s!"record {n}"
  | .opaque n => s!"opaque {n}"
  | .enum n _ => s!"enum {n}"
  | .func _ _ _ => "fn"

partial def renderE (e : TExpr) : String :=
  match e with
  | .ident n k _ => s!"{n}:{repr k}"
  | .intConst v t => s!"{v}:{renderTy t}"
  | .strLit i _ => s!"str{i}"
  | .generic e _ => s!"generic({renderE e})"
  | .subscript b i _ => s!"{renderE b}[{renderE i}]"
  | .call c as k _ =>
      s!"call[{repr k}]({renderE c}; {String.intercalate ", " (as.map renderE)})"
  | .member b r f _ _ _ _ => s!"{renderE b}.{f}({r})"
  | .memberPtr b r f o _ _ _ => s!"{renderE b}->{f}({r}@{o})"
  | .postIncr e _ => s!"{renderE e}++"
  | .postDecr e _ => s!"{renderE e}--"
  | .compound t _ => s!"compound({renderTy t})"
  | .unary op e _ => s!"({repr op} {renderE e})"
  | .sizeofType t => s!"sizeof({renderTy t})"
  | .sizeofExpr e _ => s!"sizeof({renderE e})"
  | .cast t e => s!"cast({renderTy t}, {renderE e})"
  | .binary op l r _ => s!"({renderE l} {repr op} {renderE r})"
  | .cond c a b _ => s!"({renderE c} ? {renderE a} : {renderE b})"
  | .condGNU c b _ => s!"({renderE c} ?: {renderE b})"
  | .assign op l r _ => s!"({renderE l} {repr op}= {renderE r})"
  | .comma l r _ => s!"({renderE l}, {renderE r})"
  | .stmtExpr _ _ t => s!"stmtExpr:{renderTy t}"

partial def renderS (s : TStmt) : String :=
  match s with
  | .block ss => "{" ++ String.intercalate " " (ss.map renderS) ++ "}"
  | .decl ds =>
      "decl " ++ String.intercalate ", " (ds.map (fun p => p.1 ++ ":" ++ renderTy p.2.1))
  | .expr e => renderE e ++ ";"
  | .null => ";"
  | .ifThen c t el =>
      s!"if ({renderE c}) {renderS t}" ++
        (match el with | none => "" | some e => " else " ++ renderS e)
  | .switch c b => s!"switch ({renderE c}) {renderS b}"
  | .while c b => s!"while ({renderE c}) {renderS b}"
  | .doWhile b c => s!"do {renderS b} while ({renderE c})"
  | .forLoop i c p b =>
      "for (" ++ (match i with | some i => renderS i | none => "") ++ "; " ++
        (match c with | some c => renderE c | none => "") ++ "; " ++
        (match p with | some p => renderE p | none => "") ++ ") " ++ renderS b
  | .label n b => s!"{n}: {renderS b}"
  | .case v b => s!"case {v}: {renderS b}"
  | .default b => s!"default: {renderS b}"
  | .goto l => s!"goto {l};"
  | .continue => "continue;"
  | .break => "break;"
  | .return (some e) => "return " ++ renderE e ++ ";"
  | .return none => "return;"

/-- The rendering joined into one line, so a pinned expectation is one field. -/
def oneLine (s : String) : String :=
  String.intercalate " " ((s.splitOn "\n").filter (fun x => x ≠ ""))

/-! ## Member geometry from the imported bodies -/

/-- One member access found in a body: the record tag, the member, its byte
offset and its type. -/
structure Member where
  record : String
  field : String
  offset : Nat
  ty : CTy

mutual
partial def membersE : TExpr → List Member
  | .ident _ _ _ => []
  | .intConst _ _ => []
  | .strLit _ _ => []
  | .generic e _ => membersE e
  | .subscript b i _ => membersE b ++ membersE i
  | .call c as _ _ => membersE c ++ as.flatMap membersE
  | .member b r f o _ _ t => { record := r, field := f, offset := o, ty := t } :: membersE b
  | .memberPtr b r f o _ _ t => { record := r, field := f, offset := o, ty := t } :: membersE b
  | .postIncr e _ => membersE e
  | .postDecr e _ => membersE e
  | .compound _ is => is.flatMap membersI
  | .unary _ e _ => membersE e
  | .sizeofType _ => []
  | .sizeofExpr e _ => membersE e
  | .cast _ e => membersE e
  | .binary _ l r _ => membersE l ++ membersE r
  | .cond c a b _ => membersE c ++ membersE a ++ membersE b
  | .condGNU c b _ => membersE c ++ membersE b
  | .assign _ l r _ => membersE l ++ membersE r
  | .comma l r _ => membersE l ++ membersE r
  | .stmtExpr b v _ => b.flatMap membersS ++ (match v with | some v => membersE v | none => [])
partial def membersI : TInit → List Member
  | .expr e => membersE e
  | .list is => is.flatMap membersI
partial def membersS : TStmt → List Member
  | .block ss => ss.flatMap membersS
  | .decl ds => ds.flatMap (fun d => match d.2.2 with | some i => membersI i | none => [])
  | .expr e => membersE e
  | .null => []
  | .ifThen c t el => membersE c ++ membersS t ++ (match el with | some e => membersS e | none => [])
  | .switch c b => membersE c ++ membersS b
  | .while c b => membersE c ++ membersS b
  | .doWhile b c => membersS b ++ membersE c
  | .forLoop i c p b =>
      (match i with | some i => membersS i | none => []) ++
        (match c with | some c => membersE c | none => []) ++
        (match p with | some p => membersE p | none => []) ++ membersS b
  | .label _ b => membersS b
  | .case _ b => membersS b
  | .default b => membersS b
  | .goto _ => []
  | .continue => []
  | .break => []
  | .return e => match e with | some e => membersE e | none => []
end

/-- A member's geometry as the imported body records it. -/
def memberOf? (body : TStmt) (record field : String) : Option Member :=
  (membersS body).find? (fun m => m.record = record && m.field = field)

/-! ## Execution helpers -/

/-- The test-local deterministic oracle for the exercised path: file opens
fail with `ENOENT`, the exercised `strcmp` answers unequal, and
`__errno_location` returns the frozen error cell pointer unchanged. Unanswered
names return `none`. -/
def bodyOracle (w : Sealean.Extern.World) (name : String) (args : List Val) :
    Option (Sealean.Extern.World × Val) :=
  match name with
  | "fopen" => some ({ w with errno := some .enoent }, .ptr 0 0)
  | "open" => some ({ w with errno := some .enoent }, .int (-1))
  | "__errno_location" => some (w, Sealean.Extern.errnoPointer)
  | "strcmp" => some (w, .int 1)
  | _ => none

/-- Fetch one allocated file-scope global by unit and name. -/
def globalOf (st : WState) (unit name : String) : Except String Global :=
  match st.globalOf? unit name with
  | some g => .ok g
  | none => .error s!"no global {unit}/{name}"

def fuel : Nat := 512

def funcRefOf? (ctx : ExecCtx) (unit name : String) : Option FuncRef :=
  ctx.funcTable.find? (fun f => f.name = name && f.unit = unit)

def bodyOf (ctx : ExecCtx) (unit name : String) : Except String TStmt :=
  match funcRefOf? ctx unit name with
  | some f => .ok f.body
  | none => .error s!"no function {unit}/{name} in the link table"

def freshState (ctx : ExecCtx) : Except String WState :=
  match initializeProgram ctx with
  | .ok res => .ok res.state
  | .error f => .error s!"initializeProgram: {repr f}"

/-- Allocate one fresh block over the state. -/
def allocBlock (st : WState) (n : Nat) : WState × Block :=
  let r := Mem.alloc st.obj.mem (max 1 n)
  ({ st with obj := { st.obj with mem := r.1 } }, r.2)

def storeAt (st : WState) (b : Block) (o : Nat) (c : Chunk) (v : Val) :
    Except String WState :=
  match Mem.store st.obj.mem c b o v with
  | .ok mem => .ok { st with obj := { st.obj with mem := mem } }
  | .error f => .error s!"store ({b},{o}): {repr f}"

def chunkOfTy (t : CTy) : Except String Chunk :=
  match CTy.chunkOf? t with
  | some c => .ok c
  | none => .error s!"no scalar chunk for {renderTy t}"

def withField (st : WState) (b : Block) (m : Member) (v : Val) : Except String WState := do
  let c ← chunkOfTy m.ty
  storeAt st b m.offset c v

/-- The number of bytes a block for the given members must carry. -/
def extentOf : List Member → Except String Nat
  | [] => .ok 1
  | m :: ms => do
      let c ← chunkOfTy m.ty
      let n ← extentOf ms
      pure (max n (m.offset + c.size))

def storeBytesGo (st : WState) (b : Block) (o : Nat) :
    List Nat → Except String WState
  | [] =>
      storeAt st b o .u8 (.int 0)
  | x :: xs => do
      let st' ← storeAt st b o .u8 (.int (x : Int))
      storeBytesGo st' b (o + 1) xs

/-! ## Row outcomes -/

def valStr : Val → String
  | .int n => s!"int {n}"
  | .ptr b o => s!"ptr {b} {o}"
  | .undef => "undef"

def outcomeStr : Except Fault (WState × Val) → String
  | .ok (_, v) => "ok " ++ valStr v
  | .error f => s!"fault {repr f}"

/-- The `verify_range` block and pointer for a row: the map-range members the
body names, a block sized for them, and the requested field values. -/
def verifyRangeSetup (ctx : ExecCtx) (st : WState) (count lower : Option Int) :
    Except String (WState × Block) := do
  let body ← bodyOf ctx "newuidmap" "verify_range"
  let countM? ← match count with
    | none => pure none
    | some _ =>
        match memberOf? body "map_range" "count" with
        | some m => pure (some m)
        | none => throw "verify_range does not name map_range.count"
  let lowerM? ← match lower with
    | none => pure none
    | some _ =>
        match memberOf? body "map_range" "lower" with
        | some m => pure (some m)
        | none => throw "verify_range does not name map_range.lower"
  let n ← extentOf (countM?.toList ++ lowerM?.toList)
  let (st1, b) := allocBlock st n
  let st2 ← match countM?, count with
    | some m, some v => withField st1 b m (.int v)
    | _, _ => pure st1
  let st3 ← match lowerM?, lower with
    | some m, some v => withField st2 b m (.int v)
    | _, _ => pure st2
  pure (st3, b)

/-- The caller's `passwd` block: the `pw_uid` and `pw_name` members the body
names, with `pw_name` pointing at the name block. -/
def passwdSetup (ctx : ExecCtx) (st : WState) (uid : Int) :
    Except String (WState × Block) := do
  let body ← bodyOf ctx "newuidmap" "verify_range"
  let uidM ← match memberOf? body "passwd" "pw_uid" with
    | some m => pure m
    | none => throw "verify_range does not name passwd.pw_uid"
  let nameM ← match memberOf? body "passwd" "pw_name" with
    | some m => pure m
    | none => throw "verify_range does not name passwd.pw_name"
  let n ← extentOf [uidM, nameM]
  let (st1, pb) := allocBlock st n
  let (st2, nb) := allocBlock st1 6
  let st3 ← storeBytesGo st2 nb 0 [97, 108, 105, 99, 101]
  let st4 ← withField st3 pb uidM (.int uid)
  let st5 ← withField st4 pb nameM (.ptr nb 0)
  pure (st5, pb)

/-- A `map_range` block with every field the failure branch reads initialised:
`upper` and `lower` are zero and `count` is the given value. -/
def mapRangeBlock (ctx : ExecCtx) (st : WState) (count : Int) :
    Except String (WState × Block) := do
  let body ← bodyOf ctx "newuidmap" "verify_ranges"
  let fields ← ["upper", "lower", "count"].mapM (fun f =>
    match memberOf? body "map_range" f with
    | some m => pure m
    | none => throw s!"verify_ranges does not name map_range.{f}")
  let n ← extentOf fields
  let (st1, b) := allocBlock st n
  match fields with
  | [mu, ml, mc] =>
      let st2 ← withField st1 b mu (.int 0)
      let st3 ← withField st2 b ml (.int 0)
      let st4 ← withField st3 b mc (.int count)
      pure (st4, b)
  | _ => throw "verify_ranges does not name the three map_range fields"

/-- E1: the empty request returns `0` with no backend consulted. -/
def rowE1 (ctx : ExecCtx) (st0 : WState) : Except String String := do
  let (st, b) ← verifyRangeSetup ctx st0 (some 0) none
  pure (outcomeStr (runUnit ctx bodyOracle "newuidmap" "verify_range" fuel st
    [.ptr 0 0, .ptr b 0]))

/-- E2: a one-uid request whose lower endpoint is the caller's uid enters the
`have_sub_uids` backend call; the null NSS handle falls through to `have_range`
and the singleton self-map branch accepts (`ok int 1`). -/
def rowE2 (ctx : ExecCtx) (st0 : WState) : Except String String := do
  let (st1, pb) ← passwdSetup ctx st0 100
  let (st2, rb) ← verifyRangeSetup ctx st1 (some 1) (some 100)
  pure (outcomeStr (runUnit ctx bodyOracle "newuidmap" "verify_range" fuel st2
    [.ptr pb 0, .ptr rb 0]))

/-- E3: a two-uid request enters the backend call, falls through to
`have_range`, and the refusal path returns `0` (`ok int 0`). -/
def rowE3 (ctx : ExecCtx) (st0 : WState) : Except String String := do
  let (st1, pb) ← passwdSetup ctx st0 100
  let (st2, rb) ← verifyRangeSetup ctx st1 (some 2) (some 100)
  pure (outcomeStr (runUnit ctx bodyOracle "newuidmap" "verify_range" fuel st2
    [.ptr pb 0, .ptr rb 0]))

/-- E4: `have_sub_uids`'s frame fits, so its body reaches the
`get_subid_nss_handle` backend call and the null handle falls through to
`have_range`; the refusal returns `0` (`ok int 0`). -/
def rowE4 (ctx : ExecCtx) (st0 : WState) : Except String String := do
  let (st1, nb) := allocBlock st0 6
  let st2 ← storeBytesGo st1 nb 0 [97, 108, 105, 99, 101]
  pure (outcomeStr (runUnit ctx bodyOracle "subordinateio" "have_sub_uids" fuel st2
    [.ptr nb 0, .int 100, .int 2]))

/-- E5a: `verify_ranges` with no rows checks nothing and returns `void`. -/
def rowE5a (ctx : ExecCtx) (st0 : WState) : Except String String :=
  pure (outcomeStr (runUnit ctx bodyOracle "newuidmap" "verify_ranges" fuel st0
    [.ptr 0 0, .int 0, .ptr 0 0]))

/-- E5b: a rejected traversal row reaches its failure branch; every field of
the range is initialised, so the branch's `eprintf` (`fprintf`) call is reached
and faults at the no-answer extern boundary rather than uninitialisedRead. -/
def rowE5b (ctx : ExecCtx) (st0 : WState) : Except String String := do
  let (st1, mb) ← mapRangeBlock ctx st0 0
  pure (outcomeStr (runUnit ctx bodyOracle "newuidmap" "verify_ranges" fuel st1
    [.ptr 0 0, .int 1, .ptr mb 0]))

/-- N1: `nss`'/`get_subid_nss_handle` observes the tentative `subid_nss`
pointer as the null pointer rather than an uninitialised value. -/
def rowN1 (ctx : ExecCtx) (st0 : WState) : Except String String :=
  pure (outcomeStr (runUnit ctx bodyOracle "nss" "get_subid_nss_handle" fuel st0 []))

/-- H1: `have_range` reached directly over its zero-initialised
`commonio_db`/open-failure/find-range/close path returns `0` without a frame or
uninitialised-read fault. -/
def rowH1 (ctx : ExecCtx) (st0 : WState) : Except String String := do
  let db ← globalOf st0 "subordinateio" "subordinate_uid_db"
  let (st1, ob) := allocBlock st0 6
  let st2 ← storeBytesGo st1 ob 0 [97, 108, 105, 99, 101]
  pure (outcomeStr (runUnit ctx bodyOracle "subordinateio" "have_range" fuel st2
    [.ptr db.block db.off, .ptr ob 0, .int 100, .int 2]))

/-- F1: the cursor-aligned frame sizes of the four selected bodies, read from the
imported typed functions: `endOff` plus aligned declarations only. -/
def rowF1 (ctx : ExecCtx) : Except String String := do
  let subjects : List (String × String) :=
    [("newuidmap", "verify_range"), ("newuidmap", "verify_ranges"),
     ("subordinateio", "have_sub_uids"), ("subordinateio", "have_range")]
  let parts ← subjects.mapM (fun p => do
    match funcRefOf? ctx p.1 p.2 with
    | some f =>
        let (_, endOff) := slotLayout (retReserve f.ret) f.params
        let size := frameSizeWith
          (fun ty init => ctx.initExtent (some f.unit) ty init) endOff f.body
        pure s!"{p.2}={size}"
    | none => throw s!"no function {p.1}/{p.2} in the link table")
  pure (String.intercalate "," parts)

/-- E6: `have_range`'s decisive structure, read from its rendering. -/
def rowE6 (ctx : ExecCtx) : Except String String := do
  let body ← bodyOf ctx "subordinateio" "have_range"
  let text := oneLine (renderS body)
  let has (sub : String) : Bool := decide ((text.splitOn sub).length > 1)
  let tokens : List (String × Bool) :=
    [("sub_uid_open", has "sub_uid_open"),
     ("find_range", has "find_range"),
     ("subordinate_uid_db", has "subordinate_uid_db")]
  let missing := tokens.filterMap (fun p => if p.2 then none else some p.1)
  if missing.isEmpty then
    pure "tokens:sub_uid_open,find_range,subordinate_uid_db"
  else
    throw s!"missing structure: {String.intercalate ", " missing}"

/-! ## The pinned table -/

def readTable (p : String) : IO (Except String (List (String × String × String))) := do
  match ← readFileOr p with
  | .error e => pure (.error e)
  | .ok text =>
      let rows := text.splitOn "\n" |>.filterMap (fun line =>
        if line = "" || line.startsWith "#" then none
        else
          match line.splitOn "\t" with
          | [k, key, v] => some (k, key, v)
          | _ => none)
      pure (.ok rows)

def pinned? (rows : List (String × String × String)) (kind key : String) :
    Option String :=
  (rows.find? (fun r => r.1 = kind && r.2.1 = key)).map (fun r => r.2.2)

end AuthorizationBodies

open AuthorizationBodies Sealean Sealean.C.Obj Sealean.C.Source Sealean.C.Source.Admission in
def main (args : List String) : IO UInt32 := do
  let opts ←
    match parseOptions args with
    | .ok o => pure o
    | .error e => IO.eprintln s!"{e}\n{usage}"; IO.Process.exit 2
  let dumps ← match opts.dumps with
    | some v => pure v
    | none => IO.eprintln s!"missing --dumps\n{usage}"; IO.Process.exit 2
  let source ← match opts.source with
    | some v => pure v
    | none => IO.eprintln s!"missing --source\n{usage}"; IO.Process.exit 2
  let build ← match opts.build with
    | some v => pure v
    | none => IO.eprintln s!"missing --build\n{usage}"; IO.Process.exit 2
  let closureText ← match ← readFileOr "c/newuidmap/admission/closure.tsv" with
    | .ok t => pure t
    | .error e => IO.eprintln s!"setup: {e}"; IO.Process.exit 2
  let units := parseClosureUnits closureText
  if units.length ≠ 18 then
    IO.eprintln s!"setup: expected 18 closure units, found {units.length}"
    IO.Process.exit 2
  let roots : Sealean.C.Frontend.ClangImport.Roots := { source, build }
  let mut imported : List (String × translation_unit) := []
  for u in units do
    let paths ← match dumpPaths dumps opts.nss u with
      | .ok p => pure p
      | .error e => IO.eprintln s!"FAIL import {u}: {e}"; IO.Process.exit 1
    match (← readFileOr paths.1), (← readFileOr paths.2) with
    | .ok astText, .ok layoutText =>
        match Sealean.C.Frontend.ClangImport.importUnit roots astText layoutText with
        | .ok tu => imported := imported ++ [(u, tu)]
        | .error e =>
            IO.eprintln s!"FAIL import {u}: {e.construct} at {e.position.file}:{e.position.line}: {e.message}"
            IO.Process.exit 1
    | .error e, _ => IO.eprintln s!"FAIL import {u}: {e}"; IO.Process.exit 1
    | _, .error e => IO.eprintln s!"FAIL import {u}: {e}"; IO.Process.exit 1
  let prog ← match buildProgramCtx imported with
    | .ok p => pure p
    | .error e =>
        IO.eprintln s!"FAIL link: {e.construct} at {e.reason}"
        IO.Process.exit 1
  let mut typed : List TypedUnit := []
  for (u, tu) in imported do
    match checkTranslationUnit prog u tu with
    | .ok t => typed := typed ++ [t]
    | .error e =>
        IO.eprintln s!"FAIL check {u}: {e.construct} at {e.reason}"
        IO.Process.exit 1
  let ctx := ExecCtx.ofUnits typed
  let st0 ← match freshState ctx with
    | .ok s => pure s
    | .error e => IO.eprintln s!"FAIL init: {e}"; IO.Process.exit 1
  for f in ctx.funcTable do
    if (f.unit = "newuidmap" && (f.name = "verify_range" || f.name = "verify_ranges")) ||
       (f.unit = "subordinateio" && (f.name = "have_sub_uids" || f.name = "have_range")) then
      IO.println s!"INFO func {f.unit}/{f.name} static={f.static} params={f.params.map (fun p => p.1 ++ ":" ++ renderTy p.2)}"
  let tablePath := opts.table.getD "tests/newuidmap/bridge/authorization/bodies.tsv"
  let bodies ←
    match ← readTable tablePath with
    | .ok t => pure t
    | .error e => IO.eprintln s!"FAIL setup: {e}"; IO.Process.exit 2
  let mut passed := 0
  let mut failed := 0
  let report (kind key observed : String) : IO Bool := do
    IO.println s!"OBS {kind} {key} {observed}"
    match pinned? bodies kind key with
    | some want =>
        if want = observed then
          IO.println s!"PASS {kind} {key}"
          pure true
        else
          IO.println s!"FAIL {kind} {key}: pinned '{want}', observed '{observed}'"
          pure false
    | none =>
        IO.println s!"FAIL {kind} {key}: no pinned row (observed '{observed}')"
        pure false
  let bodyRows : List (String × String × Except String TStmt) :=
    [("newuidmap", "verify_range", bodyOf ctx "newuidmap" "verify_range"),
     ("subordinateio", "have_sub_uids", bodyOf ctx "subordinateio" "have_sub_uids"),
     ("subordinateio", "have_range", bodyOf ctx "subordinateio" "have_range")]
  for (_unit, name, rb) in bodyRows do
    match rb with
    | .ok body =>
        if ← report "body" name (oneLine (renderS body)) then
          passed := passed + 1
        else
          failed := failed + 1
    | .error e => IO.println s!"FAIL body {name}: {e}"; failed := failed + 1
  let rows : List (String × Except String String) :=
    [("E1", rowE1 ctx st0), ("E2", rowE2 ctx st0), ("E3", rowE3 ctx st0),
     ("E4", rowE4 ctx st0),      ("E5a", rowE5a ctx st0), ("E5b", rowE5b ctx st0),
     ("E6", rowE6 ctx), ("F1", rowF1 ctx), ("N1", rowN1 ctx st0),
     ("H1", rowH1 ctx st0)]
  for (key, r) in rows do
    match r with
    | .ok observed =>
        if ← report "row" key observed then
          passed := passed + 1
        else
          failed := failed + 1
    | .error e => IO.println s!"FAIL row {key}: {e}"; failed := failed + 1
  IO.println s!"{passed} passed, {failed} failed"
  return if failed = 0 then 0 else 1
