/-
  Reader for the printed text AST that Clang emits with `-Xclang -ast-dump`.

  The input is one node per physical line: a run of `|`, `` ` ``, `-` and
  spaces whose length is twice the depth, a node kind, an optional `0x`
  address, a location span, an optional own location, tags, a name and a
  single-quoted type spelling (optionally followed by `:'` and its canonical
  spelling).  A line that does not begin with a node kind is a continuation of
  the node above it (`|-value: Int 2`), not a node.

  Locations are `begin, end` spans. An endpoint is an absolute path with
  `:line:col`, a `line:L:C` relative line, or a `col:C` relative column; the
  relative forms inherit the last absolute path seen in document order, and
  the last line seen. `<invalid sloc>`, `<built-in>` and `<scratch space>` are
  not locations, and neither are the cast and type tags Clang prints inside
  angle brackets (`<BitCast>`, `<FunctionToPointerDecay>`); only an angle group
  whose content matches the location grammar is read as a span. Type spellings
  are single-quoted and quote-aware: a `:` inside one is not a location and not
  a type/canonical separator.

  `projectNodes` keeps a located node exactly when its resolved location lies
  under the source root or the build root. A node with no own location — a
  printed type node, or the lowercase `case` block of a `_Generic` selection —
  is kept exactly when its nearest located ancestor is kept, so a structural
  child survives under a project parent while a loc-less node under a dropped
  one stays dropped with that subtree. The dump's root translation unit carries
  no location and is kept; filtering starts at its children. A dropped subtree
  is reported when it nevertheless contained a project-located descendant, so a
  future Clang that nests a project node under a system node is reported
  instead of silently losing it. `census` counts only located nodes, so the
  loc-less children kept for the mapper do not inflate the kind histogram.
-/

namespace Sealean.C.Frontend.ClangAst

/-- A resolved source position: the presumed file, the 1-based line and the
1-based column. -/
structure Pos where
  file : String
  line : Nat
  col : Nat
  deriving Repr, BEq, Inhabited

/-- One printed AST node: its kind (the first word after the tree prefix), the
tree depth the prefix encodes, the physical line verbatim, the resolved own
location, the resolved location span, the continuation lines indented beneath
it, and its children in document order. A node with no location at all (a
`BuiltinType`, a `Typedef` or an attribute with `<invalid sloc>`) has
`loc := none`. -/
structure Node where
  kind : String
  depth : Nat
  text : String
  loc : Option Pos
  span : Option (Pos × Pos)
  continuations : List String
  children : List Node
  deriving Repr, BEq

/-- A parsed dump: its top-level nodes in document order (the translation unit
is the only root of a well-formed dump). -/
structure Dump where
  nodes : List Node
  deriving Repr, BEq

/-- Why a dump could not be read. Every refusal here is a defect in the input
text rather than a construct the reader declines: a node kind that the dump
grammar cannot place. -/
inductive ParseErrorKind where
  | malformedDump
  deriving Repr, BEq

/-- A structured read refusal: what went wrong, and the physical line it was
seen on (0 when the input as a whole is unusable). -/
structure ParseError where
  kind : ParseErrorKind
  line : Nat
  message : String
  deriving Repr, BEq

/-- A dropped non-project subtree that contained at least one project-located
descendant. `droppedKind` and `droppedLoc` identify the excluded node; each
element of `projectDescendants` is a project node that the drop would have
lost, kept so the report can name its kind and location. -/
structure DropViolation where
  droppedKind : String
  droppedLoc : Option Pos
  projectDescendants : List Node
  deriving Repr, BEq

/-- The project filter's result: the kept forest, the number of non-project
subtrees dropped, and the dropped subtrees that contained project nodes. -/
structure Projection where
  nodes : List Node
  droppedSubtrees : Nat
  violations : List DropViolation
  deriving Repr, BEq

/-! ## Character classes and string helpers -/

private def code (c : Char) : Nat := c.toNat

private def isPrefixChar (c : Char) : Bool :=
  code c = 124 || code c = 96 || code c = 45 || code c = 32

private def isSpaceChar (c : Char) : Bool := code c = 32 || code c = 9

private def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

private def isLetter (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

private def isUpper (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'

private def isIdentStart (c : Char) : Bool := isLetter c || code c = 95

private def isIdentCont (c : Char) : Bool := isIdentStart c || isDigit c

private def isQuote (c : Char) : Bool := code c = 39

private def isOpenAngle (c : Char) : Bool := code c = 60

private def isCloseAngle (c : Char) : Bool := code c = 62

private def isCR (c : Char) : Bool := code c = 13

private def joinWith (sep : String) : List String → String
  | [] => ""
  | [s] => s
  | s :: rest => s ++ sep ++ joinWith sep rest

-- Strip one trailing carriage return, so a dump checked out with CRLF line
-- endings reads like the Unix dump Clang printed.
private def stripCR (s : String) : String :=
  match s.toList.reverse with
  | c :: rest => if isCR c then String.ofList rest.reverse else s
  | [] => s

private def trimStr (s : String) : String :=
  let cs := s.toList.dropWhile isSpaceChar
  String.ofList (cs.reverse.dropWhile isSpaceChar).reverse

private def natOfString (s : String) : Option Nat :=
  if s.isEmpty || !s.toList.all isDigit then none
  else some (s.toList.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0)

/-- Split at the first `:`; `none` when there is no colon. -/
private def splitFirstColon (s : String) : Option (String × String) :=
  let rec go (left : List Char) : List Char → Option (String × String)
    | [] => none
    | c :: rest =>
      if c.toNat = 58 then
        some (String.ofList left.reverse, String.ofList rest)
      else go (c :: left) rest
  go [] s.toList

/-- Every angle-bracket group on a line, in order, ignoring quoted text. The
content of a double-angle form such as `<<invalid sloc>>` yields `"<invalid
sloc"` first, which the location grammar rejects. -/
private partial def closeAngle (cur : List Char) : List Char → Option String × List Char
  | [] => (none, [])
  | d :: ds =>
    if isCloseAngle d then (some (String.ofList cur.reverse), ds)
    else closeAngle (d :: cur) ds

private partial def angleGroupsFrom (inQuote : Bool) : List Char → List String
  | [] => []
  | c :: rest =>
    if isQuote c then angleGroupsFrom (!inQuote) rest
    else if !inQuote && isOpenAngle c then
      match closeAngle [] rest with
      | (some content, after) => content :: angleGroupsFrom false after
      | (none, _) => []
    else angleGroupsFrom inQuote rest

private def angleGroups (cs : List Char) : List String := angleGroupsFrom false cs

/-- Split a line into whitespace-separated tokens, ignoring quoted text. Used
to find the node's own location, which Clang prints after the span. -/
private def tokenize (cs : List Char) : List String :=
  let rec go (inQuote : Bool) (cur : List Char) (acc : List String) :
      List Char → List String
    | [] =>
      let acc := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
      acc.reverse
    | c :: rest =>
      if isQuote c then go (!inQuote) cur acc rest
      else if inQuote then go inQuote cur acc rest
      else if isSpaceChar c then
        let acc := if cur.isEmpty then acc else String.ofList cur.reverse :: acc
        go false [] acc rest
      else go false (c :: cur) acc rest
  go false [] [] cs

/-! ## Locations -/

/-- A printed endpoint before inheritance: an absolute `file` (with `line` and
`col` set), a `line:L:C` endpoint (`file := none`, `line` set) or a `col:C`
endpoint (`file := none`, `line := 0`). -/
private structure RawEndpoint where
  file : Option String
  line : Nat
  col : Nat

private def parseEndpoint (raw : String) : Option RawEndpoint :=
  let s := trimStr raw
  if s.startsWith "col:" then
    match natOfString (s.drop 4).toString with
    | some col => some { file := none, line := 0, col := col }
    | none => none
  else if s.startsWith "line:" then
    match splitFirstColon (s.drop 5).toString with
    | some (lineText, colText) =>
      match natOfString lineText, natOfString colText with
      | some line, some col => some { file := none, line := line, col := col }
      | _, _ => none
    | none => none
  else if s.startsWith "/" then
    -- An absolute endpoint: split on ':' and take the rightmost two fields as
    -- the line and column, so a path containing ':' still resolves.
    match (s.splitOn ":").reverse with
    | colText :: lineText :: pathRev =>
      match natOfString lineText, natOfString colText with
      | some line, some col =>
        some { file := some (joinWith ":" pathRev.reverse), line := line, col := col }
      | _, _ => none
    | _ => none
  else none

/-- Document-order location state: the last absolute path seen, and the last
line seen. -/
private structure ScanState where
  file : Option String
  line : Nat := 0

private def resolveEndpoint (st : ScanState) (e : RawEndpoint) :
    Option (ScanState × Pos) :=
  match e.file with
  | some f =>
    some ({ file := some f, line := e.line }, { file := f, line := e.line, col := e.col })
  | none =>
    match st.file with
    | none => none
    | some f =>
      let line := if e.line = 0 then st.line else e.line
      some ({ file := some f, line := line }, { file := f, line := line, col := e.col })

private def resolveAll (st : ScanState) (eps : List RawEndpoint) :
    Option (ScanState × List Pos) :=
  match eps with
  | [] => some (st, [])
  | e :: rest =>
    match resolveEndpoint st e with
    | none => none
    | some (st', p) =>
      match resolveAll st' rest with
      | none => none
      | some (st'', ps) => some (st'', p :: ps)

/-- A group content is a location span when it is one or two endpoints. -/
private def parseLocationGroup (content : String) : Option (List RawEndpoint) :=
  let parts := (trimStr content).splitOn ","
  let eps := parts.map (fun p => parseEndpoint p)
  if eps.isEmpty || eps.length > 2 then none
  else if eps.all (fun e => e.isSome) then some (eps.filterMap (fun e => e))
  else none

/-- The first angle group that matches the location grammar, resolved against
the document-order state. -/
private def scanSpan (st : ScanState) (groups : List String) :
    ScanState × Option (Pos × Pos) :=
  let rec go (st : ScanState) : List String → ScanState × Option (Pos × Pos)
    | [] => (st, none)
    | g :: gs =>
      match parseLocationGroup g with
      | none => go st gs
      | some eps =>
        match resolveAll st eps with
        | none => go st gs
        | some (st', ps) =>
          match ps with
          | [p] => (st', some (p, p))
          | [p, q] => (st', some (p, q))
          | _ => go st' gs
  go st groups

/-- The node's own location is the last endpoint token printed outside quotes,
resolved after the span's endpoints. -/
private def scanOwn (st : ScanState) (tokens : List String) :
    ScanState × Option Pos :=
  let rec go (st : ScanState) (best : Option Pos) : List String → ScanState × Option Pos
    | [] => (st, best)
    | t :: ts =>
      match parseEndpoint t with
      | none => go st best ts
      | some e =>
        match resolveEndpoint st e with
        | none => go st best ts
        | some (st', p) => go st' (some p) ts
  go st none tokens

/-! ## Lines -/

private structure RawNode where
  kind : String
  depth : Nat
  text : String
  loc : Option Pos
  span : Option (Pos × Pos)
  continuations : List String

/-- Read one physical line. `none` means a continuation line; the state is
still advanced when the line carries a location, so document-order inheritance
sees every absolute path printed. -/
private def scanLine (lineNo : Nat) (st : ScanState) (raw : String) :
    Except ParseError (ScanState × Option RawNode) :=
  let raw := stripCR raw
  let cs := raw.toList
  let treePrefix := cs.takeWhile isPrefixChar
  let depth := treePrefix.length / 2
  let body := cs.drop treePrefix.length
  let nodeKind? :=
    match body with
    | [] => none
    | c :: rest =>
      if isIdentStart c then
        let idents := rest.takeWhile isIdentCont
        let after := rest.drop idents.length
        let kind := String.ofList (c :: idents)
        match after with
        | [] => some kind
        | d :: _ => if isSpaceChar d then some kind else none
      else none
  let (st1, span) := scanSpan st (angleGroups cs)
  let (st2, own) := scanOwn st1 (tokenize cs)
  match nodeKind? with
  | none => pure (st2, none)
  | some kind =>
    if treePrefix.length % 2 != 0 then
      throw { kind := .malformedDump, line := lineNo,
              message := s!"tree prefix of length {treePrefix.length} is not twice a depth" }
    else
      let loc := match own with
        | some p => some p
        | none => span.map (fun (b, _) => b)
      pure (st2, some { kind := kind, depth := depth, text := raw, loc := loc,
                        span := span, continuations := [] })

private def scanAll (lineNo : Nat) (lines : List String) (st : ScanState)
    (acc : List RawNode) : Except ParseError (List RawNode) :=
  match lines with
  | [] => pure acc.reverse
  | line :: rest =>
    match scanLine lineNo st line with
    | .error e => .error e
    | .ok (st', none) =>
      match acc with
      | n :: ns =>
        scanAll (lineNo + 1) rest st'
          ({ n with continuations := n.continuations ++ [stripCR line] } :: ns)
      | [] => scanAll (lineNo + 1) rest st' acc
    | .ok (st', some n) => scanAll (lineNo + 1) rest st' (n :: acc)

/-- Close every open node at depth `d` or deeper, attaching it to the node now
on top of the stack (or to the root list when the stack empties). -/
private partial def closeTo (d : Nat) (stack : List (Nat × Node)) (roots : List Node) :
    List (Nat × Node) × List Node :=
  match stack with
  | (sd, n) :: rest =>
    if sd ≥ d then
      match rest with
      | (pd, p) :: rest' =>
        closeTo d ((pd, { p with children := p.children ++ [n] }) :: rest') roots
      | [] => closeTo d [] (roots ++ [n])
    else (stack, roots)
  | [] => (stack, roots)

private partial def buildTree (raws : List RawNode) (stack : List (Nat × Node))
    (roots : List Node) : List Node :=
  match raws with
  | [] =>
    let (_, roots') := closeTo 0 stack roots
    roots'
  | r :: rest =>
    let (stack', roots') := closeTo r.depth stack roots
    let node : Node :=
      { kind := r.kind, depth := r.depth, text := r.text, loc := r.loc,
        span := r.span, continuations := r.continuations, children := [] }
    buildTree rest ((r.depth, node) :: stack') roots'

/-- Parse a printed text AST. Nodes are read one per physical line, the tree
shape comes from the prefix depth, continuations are attached to the node
above them, and every location span is resolved in document order. -/
def parseDump (text : String) : Except ParseError Dump :=
  let lines := text.splitOn "\n"
  if lines.all (fun l => (stripCR l).isEmpty) then
    .error { kind := .malformedDump, line := 0, message := "empty dump" }
  else
    match scanAll 1 lines { file := none } [] with
    | .error e => .error e
    | .ok raws => .ok { nodes := buildTree raws [] [] }

/-! ## Traversal, census and the project filter -/

private partial def allNodes (nodes : List Node) : List Node :=
  nodes.flatMap (fun n => n :: allNodes n.children)

/-- The kind histogram of a node forest, using the census rule: a kind is the
capitalised C++-style word Clang prints (`[A-Z][A-Za-z]*`), so a `case`
association block is a node for the mapper but not a kind for the census. Only
nodes with a resolved location count: the loc-less children the filter keeps
under a project node are structural, and counting them would inflate the
histogram. The translation unit is not a construct and is not counted. The
result is sorted by kind, so two readers' histograms compare directly. -/
def census (nodes : List Node) : List (String × Nat) :=
  let bump (acc : List (String × Nat)) (k : String) : List (String × Nat) :=
    let rec go : List (String × Nat) → List (String × Nat)
      | [] => [(k, 1)]
      | (k', n) :: rest =>
        if k' = k then (k', n + 1) :: rest else (k', n) :: go rest
    go acc
  let kinds := (allNodes nodes).filter (fun n => n.loc.isSome)
    |>.map (fun n => n.kind) |>.filter
    (fun k => match k.toList with
      | [] => false
      | c :: rest => isUpper c && rest.all isLetter && k != "TranslationUnitDecl")
  let counts := kinds.foldl bump []
  counts.mergeSort (fun a b =>
    match compare a.1 b.1 with
    | .gt => false
    | _ => true)

/-- The printed subtree, one physical line per line, continuations included. -/
private partial def subtreeLines (n : Node) : List String :=
  (n.text :: n.continuations) ++ n.children.flatMap subtreeLines

/-- Render a node and its descendants as the dump would print them. -/
def subtree (n : Node) : String := joinWith "\n" (subtreeLines n)

private def dropTrailingSlashes (root : String) : String :=
  String.ofList (root.toList.reverse.dropWhile (fun c => c.toNat = 47)).reverse

/-- `file` is `root` itself or lies beneath it. Roots and files are the
absolute paths printed in the dump; no symlink resolution is attempted. -/
private def isUnder (root file : String) : Bool :=
  let root := dropTrailingSlashes root
  if root.isEmpty then false
  else file = root || file.startsWith (root ++ "/")

private def isProjectLoc (sourceRoot buildRoot : String) (p : Pos) : Bool :=
  isUnder sourceRoot p.file || isUnder buildRoot p.file

private def isProjectNode (sourceRoot buildRoot : String) (n : Node) : Bool :=
  match n.loc with
  | some p => isProjectLoc sourceRoot buildRoot p
  | none => false

private partial def collectProject (sourceRoot buildRoot : String) (n : Node) :
    List Node :=
  let here := if isProjectNode sourceRoot buildRoot n then [n] else []
  here ++ n.children.flatMap (collectProject sourceRoot buildRoot)

/-- Keep a child when it is located under the roots, or when it has no own
location and its nearest located ancestor (`parentProject`) is kept. Drop a
non-project child with its subtree and report it when the subtree held a
project-located node; a loc-less descendant of a dropped node is not itself a
project node and is not reported. -/
private partial def filterChildren (sourceRoot buildRoot : String)
    (parentProject : Bool) :
    List Node → List Node × Nat × List DropViolation
  | [] => ([], 0, [])
  | n :: rest =>
    let (keptRest, droppedRest, violRest) :=
      filterChildren sourceRoot buildRoot parentProject rest
    let selfProject : Option Bool :=
      match n.loc with
      | some p => some (isProjectLoc sourceRoot buildRoot p)
      | none => none
    let keep := match selfProject with
      | some b => b
      | none => parentProject
    let childParent := match selfProject with
      | some b => b
      | none => parentProject
    if keep then
      let (keptKids, droppedKids, violKids) :=
        filterChildren sourceRoot buildRoot childParent n.children
      ({ n with children := keptKids } :: keptRest,
       droppedKids + droppedRest, violKids ++ violRest)
    else
      let descendants := collectProject sourceRoot buildRoot n
      let viol := if descendants.isEmpty then []
        else [{ droppedKind := n.kind, droppedLoc := n.loc,
                projectDescendants := descendants }]
      (keptRest, droppedRest + 1, viol ++ violRest)

private def filterRoots (sourceRoot buildRoot : String) :
    List Node → List Node × Nat × List DropViolation
  | [] => ([], 0, [])
  | root :: rest =>
    let rootProject : Bool :=
      match root.loc with
      | some p => isProjectLoc sourceRoot buildRoot p
      | none => false
    let (keptKids, droppedKids, violKids) :=
      filterChildren sourceRoot buildRoot rootProject root.children
    let (keptRest, droppedRest, violRest) := filterRoots sourceRoot buildRoot rest
    ({ root with children := keptKids } :: keptRest,
     droppedKids + droppedRest, violKids ++ violRest)

/-- Apply the project/system filter. The dump root is always kept and filtering
starts at its children. A located node is kept when its resolved location lies
under the source root or the build root; a node with no location is kept when
its nearest located ancestor is kept. A dropped node takes its subtree with it,
and `violations` names every dropped subtree that contained a project-located
node. -/
def projectNodes (sourceRoot buildRoot : String) (dump : Dump) : Projection :=
  let (nodes, dropped, violations) := filterRoots sourceRoot buildRoot dump.nodes
  { nodes := nodes, droppedSubtrees := dropped, violations := violations }

end Sealean.C.Frontend.ClangAst
