/-
The SQL model over flat relations.

This module gives the abstract values, three-valued Boolean logic, expression
language, SELECT surface, relational execution semantics, and CSV and JSON
Lines renderers. `ParquetSpec.SqlParser` defines the surface parser and
`ParquetSpec.SqlMain` binds file paths and runs queries from the command line.
-/

import ParquetSpec.Core

namespace ParquetSpec

inductive SqlValue where
  | null
  | bool (value : Bool)
  | int (value : Int)
  | float (value : Float)
  | text (value : String)
  | binary (value : Bytes)
deriving Repr, Inhabited

inductive SqlType where
  | boolean
  | integer
  | floating
  | text
  | binary
deriving Repr, DecidableEq, BEq

inductive SqlBool where
  | yes
  | no
  | unknown
deriving Repr, DecidableEq, BEq

inductive UnaryOp where
  | not
  | negate
deriving Repr, DecidableEq, BEq

inductive BinaryOp where
  | or
  | andOp
  | eq
  | notEq
  | lt
  | ltEq
  | gt
  | gtEq
  | add
  | subtract
  | multiply
  | divide
  | modulo
  | concat
deriving Repr, DecidableEq, BEq

inductive CastTarget where
  | boolean
  | integer
  | floating
  | text
  | binary
deriving Repr, DecidableEq, BEq

inductive Expr where
  | literal (value : SqlValue)
  | column (qualifier : Option String) (name : String)
  | unary (op : UnaryOp) (expr : Expr)
  | binary (left : Expr) (op : BinaryOp) (right : Expr)
  | isNull (expr : Expr) (negated : Bool)
  | like (expr : Expr) (pattern : Expr) (negated : Bool)
  | inList (expr : Expr) (list : List Expr) (negated : Bool)
  | between (expr : Expr) (low : Expr) (high : Expr) (negated : Bool)
  | function (name : String) (args : List Expr) (distinct : Bool)
  | cast (expr : Expr) (target : CastTarget)
  | star
deriving Repr

inductive JoinType where
  | inner
  | left
  | cross
deriving Repr, DecidableEq, BEq

inductive TableSource where
  | named (name : String)
  | path (path : String)
deriving Repr, DecidableEq, BEq

structure TableRef where
  source : TableSource
  alias : Option String := none
deriving Repr

structure Join where
  joinType : JoinType
  table : TableRef
  on : Option Expr := none
deriving Repr

inductive SelectItem where
  | wildcard (qualifier : Option String)
  | expr (expr : Expr) (alias : Option String)
deriving Repr

structure OrderByExpr where
  expr : Expr
  descending : Bool := false
  nullsFirst : Option Bool := none
deriving Repr

structure SelectQuery where
  distinct : Bool := false
  projection : List SelectItem := []
  from? : Option TableRef := none
  joins : List Join := []
  filter? : Option Expr := none
  groupBy : List Expr := []
  having? : Option Expr := none
  orderBy : List OrderByExpr := []
  limit? : Option Nat := none
  offset : Nat := 0
deriving Repr

structure ScopedColumn where
  qualifier : Option String
  name : String
deriving Repr

structure ScopedRelation where
  columns : List ScopedColumn
  rows : List (List SqlValue)
deriving Repr

structure SqlRelation where
  columns : List String
  rows : List (List SqlValue)
deriving Repr

structure SqlCatalog where
  tables : List (String × SqlRelation)
deriving Repr

abbrev SqlResult (α : Type) := Except String α

def SqlValue.isNull : SqlValue → Bool
  | .null => true
  | _ => false

def cmpBool (a b : Bool) : Ordering :=
  if a == b then .eq else if a then .gt else .lt

def cmpInt (a b : Int) : Ordering :=
  if a == b then .eq else if a < b then .lt else .gt

def cmpFloat (a b : Float) : Ordering :=
  if a == b then .eq else if a < b then .lt else .gt

def cmpCharList (a b : List Char) : Ordering :=
  match a, b with
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | x :: xs, y :: ys =>
      if x.toNat == y.toNat then cmpCharList xs ys
      else if x.toNat < y.toNat then .lt else .gt

def cmpByteList (a b : List UInt8) : Ordering :=
  match a, b with
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | x :: xs, y :: ys =>
      if x.toNat == y.toNat then cmpByteList xs ys
      else if x.toNat < y.toNat then .lt else .gt

def compareSql (a b : SqlValue) : Option Ordering :=
  match a, b with
  | .null, _ => none
  | _, .null => none
  | .bool x, .bool y => some (cmpBool x y)
  | .int x, .int y => some (cmpInt x y)
  | .float x, .float y => some (cmpFloat x y)
  | .int x, .float y => some (cmpFloat (Float.ofInt x) y)
  | .float x, .int y => some (cmpFloat x (Float.ofInt y))
  | .text x, .text y => some (cmpCharList x.toList y.toList)
  | .binary x, .binary y => some (cmpByteList x y)
  | _, _ => none

def sqlValueEq (a b : SqlValue) : Bool :=
  match a, b with
  | .null, .null => true
  | .null, _ => false
  | _, .null => false
  | _, _ => compareSql a b == some .eq

def SqlBool.not : SqlBool → SqlBool
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown

def SqlBool.and (a b : SqlBool) : SqlBool :=
  match a, b with
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

def SqlBool.or (a b : SqlBool) : SqlBool :=
  match a, b with
  | .yes, _ => .yes
  | _, .yes => .yes
  | .no, .no => .no
  | _, _ => .unknown

def SqlBool.toValue : SqlBool → SqlValue
  | .yes => .bool true
  | .no => .bool false
  | .unknown => .null

def sqlBoolFromValue : SqlValue → SqlResult SqlBool
  | .null => Except.ok .unknown
  | .bool b => Except.ok (if b then .yes else .no)
  | _ => Except.error "predicate is not boolean"

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def hexPadded (value width : Nat) : String :=
  let rec go (k value : Nat) (acc : List Char) : List Char :=
    match k with
    | 0 => acc
    | k + 1 => go k (value / 16) (hexDigit (value % 16) :: acc)
  String.ofList (go width value [])

def bytesToHex (data : Bytes) : String :=
  String.ofList (data.flatMap (fun b => (hexPadded b.toNat 2).toList))

def bytesToUtf8 (data : Bytes) : String :=
  match String.fromUTF8? (ByteArray.mk data.toArray) with
  | some s => s
  | none => "X'" ++ bytesToHex data ++ "'"

def bytesFromString (s : String) : Bytes :=
  (String.toUTF8 s).toList

def trimString (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

def floatToString (f : Float) : String :=
  let s := toString f
  if s.contains 'e' || s.contains 'E' || s.contains 'n' || s.contains 'i' then
    s
  else if s.contains '.' then
    let chars := s.toList
    let rec drop (xs : List Char) : List Char :=
      match xs with
      | '0' :: rest => drop rest
      | '.' :: rest => rest
      | _ => xs
    let trimmed := (drop chars.reverse).reverse
    String.ofList (if trimmed.isEmpty then ['0'] else trimmed)
  else s

def canonicalValueString : SqlValue → String
  | .null => "NULL"
  | .bool b => if b then "true" else "false"
  | .int n => toString n
  | .float f => floatToString f
  | .text s => s
  | .binary d => "X'" ++ bytesToHex d ++ "'"

def valueToSql (col : Column) : Value → SqlValue
  | .boolean b => .bool b
  | .int32 n => .int n
  | .int64 n => .int n
  | .float32 bits => .float (Float32.ofBits bits).toFloat
  | .float64 bits => .float (Float.ofBits bits)
  | .bytes data =>
      match col.convertedType with
      | .utf8 => .text (bytesToUtf8 data)
      | _ => .binary data

def cellToSql (col : Column) : Cell → SqlValue
  | none => .null
  | some v => valueToSql col v

def Relation.toSqlRelation (r : Relation) : SqlRelation :=
  { columns := r.schema.columns.map (fun c => c.name),
    rows := r.rows.map (fun row =>
      (List.range r.schema.columns.length).map (fun i =>
        match listGet? r.schema.columns i, listGet? row i with
        | some col, some cell => cellToSql col cell
        | _, _ => .null)) }

def sqlValueKindName : SqlValue → String
  | .null => "NULL"
  | .bool _ => "BOOLEAN"
  | .int _ => "INTEGER"
  | .float _ => "FLOATING"
  | .text _ => "TEXT"
  | .binary _ => "BINARY"

def isAggregateName (name : String) : Bool :=
  let n := name.toLower
  n == "count" || n == "sum" || n == "avg" || n == "min" || n == "max"

partial def containsAggregate : Expr → Bool
  | .literal _ => false
  | .column _ _ => false
  | .star => false
  | .unary _ e => containsAggregate e
  | .binary l _ r => containsAggregate l || containsAggregate r
  | .isNull e _ => containsAggregate e
  | .like e p _ => containsAggregate e || containsAggregate p
  | .inList e xs _ => containsAggregate e || xs.any containsAggregate
  | .between e lo hi _ => containsAggregate e || containsAggregate lo || containsAggregate hi
  | .function name args _ =>
      isAggregateName name || args.any containsAggregate
  | .cast e _ => containsAggregate e

structure EvalContext where
  columns : List ScopedColumn
  row : List SqlValue
  groupRows : Option (List (List SqlValue)) := none
  aliases : List (String × SqlValue) := []

private def lookupColumn (ctx : EvalContext) (qualifier : Option String) (name : String) :
    SqlResult SqlValue :=
  let lowerName := name.toLower
  let aliasHit :=
    if qualifier.isNone then
      ctx.aliases.findSome? (fun (n, v) =>
        if n.toLower == lowerName then some v else none)
    else none
  match aliasHit with
  | some v => Except.ok v
  | none =>
      let hits := (List.zip ctx.columns ctx.row).filter (fun (col, _) =>
        col.name.toLower == lowerName &&
          match qualifier with
          | none => true
          | some q => match col.qualifier with
            | none => false
            | some cq => cq.toLower == q.toLower)
      match hits with
      | [] => Except.error s!"unknown column {name}"
      | [(_, v)] => Except.ok v
      | _ => Except.error s!"ambiguous column {name}"

private def arithmetic (op : BinaryOp) (a b : SqlValue) : SqlResult SqlValue :=
  match a, b with
  | .null, _ => Except.ok .null
  | _, .null => Except.ok .null
  | .int x, .int y =>
      match op with
      | .add => Except.ok (.int (x + y))
      | .subtract => Except.ok (.int (x - y))
      | .multiply => Except.ok (.int (x * y))
      | .divide => if y == 0 then Except.error "division by zero" else Except.ok (.int (x / y))
      | .modulo => if y == 0 then Except.error "modulo by zero" else Except.ok (.int (x % y))
      | _ => Except.error "arithmetic operator on integers"
  | .int x, .float y =>
      let xf := Float.ofInt x
      match op with
      | .add => Except.ok (.float (xf + y))
      | .subtract => Except.ok (.float (xf - y))
      | .multiply => Except.ok (.float (xf * y))
      | .divide => if y == 0 then Except.error "division by zero" else Except.ok (.float (xf / y))
      | .modulo => Except.error "modulo requires integers"
      | _ => Except.error "arithmetic operator on mixed numbers"
  | .float x, .int y =>
      let yf := Float.ofInt y
      match op with
      | .add => Except.ok (.float (x + yf))
      | .subtract => Except.ok (.float (x - yf))
      | .multiply => Except.ok (.float (x * yf))
      | .divide => if yf == 0 then Except.error "division by zero" else Except.ok (.float (x / yf))
      | .modulo => Except.error "modulo requires integers"
      | _ => Except.error "arithmetic operator on mixed numbers"
  | .float x, .float y =>
      match op with
      | .add => Except.ok (.float (x + y))
      | .subtract => Except.ok (.float (x - y))
      | .multiply => Except.ok (.float (x * y))
      | .divide => if y == 0 then Except.error "division by zero" else Except.ok (.float (x / y))
      | .modulo => Except.error "modulo requires integers"
      | _ => Except.error "arithmetic operator on floating numbers"
  | _, _ => Except.error s!"arithmetic requires numbers, got {sqlValueKindName a} and {sqlValueKindName b}"

private def likeMatch (text pattern : String) : Bool :=
  let t := text.toList
  let p := pattern.toList
  let rec go (t p : List Char) : Bool :=
    match p with
    | [] => t.isEmpty
    | '\\' :: c :: rest =>
        match t with
        | x :: xs => x == c && go xs rest
        | [] => false
    | '%' :: rest =>
        go t rest || (match t with
          | [] => false
          | _ :: xs => go xs p)
    | '_' :: rest =>
        match t with
        | _ :: xs => go xs rest
        | [] => false
    | c :: rest =>
        match t with
        | x :: xs => x == c && go xs rest
        | [] => false
  go t p

def parseSqlFloat (s : String) : Option Float :=
  let t := trimString s
  let chars := t.toList
  let (neg, chars) := match chars with
    | '-' :: rest => (true, rest)
    | '+' :: rest => (false, rest)
    | _ => (false, chars)
  let (mantissaChars, expChars) :=
    match chars.splitOn 'e' with
    | [m, e] => (m, some e)
    | _ =>
        match chars.splitOn 'E' with
        | [m, e] => (m, some e)
        | _ => (chars, none)
  let expPart : Option Int := match expChars with
    | none => some 0
    | some e => String.toInt? (trimString (String.ofList e))
  let digitChars := mantissaChars.filter (fun c => c != '.')
  let dotPositions := mantissaChars.findIdx? (fun c => c == '.')
  let fracDigits := match dotPositions with
    | none => 0
    | some i => mantissaChars.length - i - 1
  match String.toNat? (String.ofList digitChars), expPart with
  | some m, some e =>
      let exp := e - Int.ofNat fracDigits
      let absExp : Nat := if exp < 0 then Int.toNat (-exp) else Int.toNat exp
      let base := Float.ofScientific m (exp < 0) absExp
      some (if neg then -base else base)
  | _, _ => none

private def floatToInt (f : Float) : Int :=
  if f < 0 then
    -Int.ofNat ((-f).floor.toUInt64.toNat)
  else
    Int.ofNat (f.floor.toUInt64.toNat)

private def castValue (target : CastTarget) (v : SqlValue) : SqlResult SqlValue :=
  match v with
  | .null => Except.ok .null
  | _ =>
      match target with
      | .boolean =>
          match v with
          | .bool b => Except.ok (.bool b)
          | .int n => Except.ok (.bool (n != 0))
          | .float f => Except.ok (.bool (f != 0))
          | .text s =>
              let t := (trimString s).toLower
              if t == "true" || t == "1" then Except.ok (.bool true)
              else if t == "false" || t == "0" then Except.ok (.bool false)
              else Except.error s!"cannot cast '{s}' to BOOLEAN"
          | _ => Except.error "cannot cast to BOOLEAN"
      | .integer =>
          match v with
          | .int n => Except.ok (.int n)
          | .bool b => Except.ok (.int (if b then 1 else 0))
          | .float f => Except.ok (.int (floatToInt f))
          | .text s =>
              match String.toInt? (trimString s) with
              | some n => Except.ok (.int n)
              | none => Except.error s!"cannot cast '{s}' to INTEGER"
          | _ => Except.error "cannot cast to INTEGER"
      | .floating =>
          match v with
          | .int n => Except.ok (.float (Float.ofInt n))
          | .float f => Except.ok (.float f)
          | .bool b => Except.ok (.float (if b then 1.0 else 0.0))
          | .text s =>
              match parseSqlFloat s with
              | some f => Except.ok (.float f)
              | none => Except.error s!"cannot cast '{s}' to FLOATING"
          | _ => Except.error "cannot cast to FLOATING"
      | .text => Except.ok (.text (canonicalValueString v))
      | .binary =>
          match v with
          | .binary d => Except.ok (.binary d)
          | .text s => Except.ok (.binary (bytesFromString s))
          | _ => Except.error "cannot cast to BINARY"

private def aggregateValues (name : String) (distinct : Bool) (values : List SqlValue) :
    SqlResult SqlValue :=
  let present := values.filter (fun v => !v.isNull)
  let unique :=
    if distinct then
      present.foldl (fun acc v =>
        if acc.any (fun x => sqlValueEq x v) then acc else acc ++ [v]) []
    else present
  let n := name.toLower
  if n == "count" then Except.ok (.int (Int.ofNat unique.length))
  else if n == "sum" then
    if unique.isEmpty then Except.ok .null
    else if unique.all (fun v => match v with | .int _ => true | _ => false) then
      let rec addInts (acc : Int) : List SqlValue → SqlResult Int
        | [] => Except.ok acc
        | .int x :: xs => addInts (acc + x) xs
        | _ :: _ => Except.error "SUM requires numbers"
      match addInts 0 unique with
      | .ok v => Except.ok (.int v)
      | .error e => Except.error e
    else
      let rec addFloats (acc : Float) : List SqlValue → SqlResult Float
        | [] => Except.ok acc
        | .int x :: xs => addFloats (acc + Float.ofInt x) xs
        | .float x :: xs => addFloats (acc + x) xs
        | _ :: _ => Except.error "SUM requires numbers"
      match addFloats 0.0 unique with
      | .ok f => Except.ok (.float f)
      | .error e => Except.error e
  else if n == "avg" then
    if unique.isEmpty then Except.ok .null
    else
      let rec sum (acc : Float) : List SqlValue → SqlResult Float
        | [] => Except.ok acc
        | .int x :: xs => sum (acc + Float.ofInt x) xs
        | .float x :: xs => sum (acc + x) xs
        | _ :: _ => Except.error "AVG requires numbers"
      match sum 0.0 unique with
      | .error e => Except.error e
      | .ok total => Except.ok (.float (total / Float.ofNat unique.length))
  else if n == "min" || n == "max" then
    if unique.isEmpty then Except.ok .null
    else
      let choose (a b : SqlValue) : SqlResult SqlValue :=
        match compareSql a b with
        | none => Except.error "MIN/MAX requires comparable values"
        | some ord =>
            if n == "min" then
              if ord == .gt then Except.ok b else Except.ok a
            else
              if ord == .lt then Except.ok b else Except.ok a
      let rec go (best : SqlValue) : List SqlValue → SqlResult SqlValue
        | [] => Except.ok best
        | x :: xs =>
            match choose best x with
            | .error e => Except.error e
            | .ok b => go b xs
      match unique with
      | x :: xs => go x xs
      | [] => Except.ok .null
  else Except.error s!"unknown aggregate {name}"

mutual

partial def evalExpr (ctx : EvalContext) (expr : Expr) : SqlResult SqlValue :=
  match expr with
  | .literal v => Except.ok v
  | .star => Except.error "bare * is only valid as a projection item"
  | .column q name => lookupColumn ctx q name
  | .unary op e =>
      match evalExpr ctx e with
      | .error err => Except.error err
      | .ok v =>
          match op with
          | .not =>
              match sqlBoolFromValue v with
              | .error err => Except.error err
              | .ok b => Except.ok (SqlBool.toValue b.not)
          | .negate =>
              match v with
              | .null => Except.ok .null
              | .int n => Except.ok (.int (-n))
              | .float f => Except.ok (.float (-f))
              | _ => Except.error "negation requires a number"
  | .binary l op r =>
      match op with
      | .andOp =>
          match evalExpr ctx l, evalExpr ctx r with
          | .error e, _ => Except.error e
          | _, .error e => Except.error e
          | .ok lv, .ok rv =>
              match sqlBoolFromValue lv, sqlBoolFromValue rv with
              | .error e, _ => Except.error e
              | _, .error e => Except.error e
              | .ok lb, .ok rb => Except.ok (SqlBool.toValue (lb.and rb))
      | .or =>
          match evalExpr ctx l, evalExpr ctx r with
          | .error e, _ => Except.error e
          | _, .error e => Except.error e
          | .ok lv, .ok rv =>
              match sqlBoolFromValue lv, sqlBoolFromValue rv with
              | .error e, _ => Except.error e
              | _, .error e => Except.error e
              | .ok lb, .ok rb => Except.ok (SqlBool.toValue (lb.or rb))
      | .concat =>
          match evalExpr ctx l, evalExpr ctx r with
          | .error e, _ => Except.error e
          | _, .error e => Except.error e
          | .ok .null, _ => Except.ok .null
          | _, .ok .null => Except.ok .null
          | .ok lv, .ok rv =>
              match lv, rv with
              | .text a, .text b => Except.ok (.text (a ++ b))
              | _, _ => Except.ok (.text (canonicalValueString lv ++ canonicalValueString rv))
      | .eq | .notEq | .lt | .ltEq | .gt | .gtEq =>
          match evalExpr ctx l, evalExpr ctx r with
          | .error e, _ => Except.error e
          | _, .error e => Except.error e
          | .ok .null, _ => Except.ok .null
          | _, .ok .null => Except.ok .null
          | .ok lv, .ok rv =>
              match compareSql lv rv with
              | none => Except.error s!"cannot compare {sqlValueKindName lv} with {sqlValueKindName rv}"
              | some ord =>
                  let b := match op with
                    | .eq => ord == .eq
                    | .notEq => ord != .eq
                    | .lt => ord == .lt
                    | .ltEq => ord != .gt
                    | .gt => ord == .gt
                    | .gtEq => ord != .lt
                    | _ => false
                  Except.ok (.bool b)
      | .add | .subtract | .multiply | .divide | .modulo =>
          match evalExpr ctx l, evalExpr ctx r with
          | .error e, _ => Except.error e
          | _, .error e => Except.error e
          | .ok lv, .ok rv => arithmetic op lv rv
  | .isNull e negated =>
      match evalExpr ctx e with
      | .error err => Except.error err
      | .ok v =>
          let b := v.isNull
          Except.ok (.bool (if negated then !b else b))
  | .like e pattern negated =>
      match evalExpr ctx e, evalExpr ctx pattern with
      | .error err, _ => Except.error err
      | _, .error err => Except.error err
      | .ok .null, _ => Except.ok .null
      | _, .ok .null => Except.ok .null
      | .ok lv, .ok pv =>
          match lv, pv with
          | .text t, .text p =>
              let b := likeMatch t p
              Except.ok (.bool (if negated then !b else b))
          | _, _ => Except.error "LIKE requires text operands"
  | .inList e list negated =>
      match evalExpr ctx e with
      | .error err => Except.error err
      | .ok .null => Except.ok .null
      | .ok lv =>
          let rec collect (items : List Expr) (sawUnknown : Bool) : SqlResult (Bool × Bool) :=
            match items with
            | [] => Except.ok (false, sawUnknown)
            | item :: rest =>
                match evalExpr ctx item with
                | .error err => Except.error err
                | .ok .null => collect rest true
                | .ok iv =>
                    match compareSql lv iv with
                    | none => Except.error "IN comparison type mismatch"
                    | some .eq => Except.ok (true, sawUnknown)
                    | some _ => collect rest sawUnknown
          match collect list false with
          | .error err => Except.error err
          | .ok (found, sawUnknown) =>
              let result : SqlBool :=
                if found then .yes
                else if sawUnknown then .unknown
                else .no
              Except.ok (SqlBool.toValue (if negated then result.not else result))
  | .between e low high negated =>
      let ge := Expr.binary e .gtEq low
      let le := Expr.binary e .ltEq high
      let both := Expr.binary ge .andOp le
      match evalExpr ctx both with
      | .error err => Except.error err
      | .ok v =>
          match sqlBoolFromValue v with
          | .error err => Except.error err
          | .ok b => Except.ok (SqlBool.toValue (if negated then b.not else b))
  | .function name args distinct => evalFunction ctx name args distinct
  | .cast e target =>
      match evalExpr ctx e with
      | .error err => Except.error err
      | .ok v => castValue target v

partial def evalFunction (ctx : EvalContext) (name : String) (args : List Expr)
    (distinct : Bool) : SqlResult SqlValue :=
  let lower := name.toLower
  if isAggregateName lower then
    match ctx.groupRows with
    | none => Except.error s!"aggregate {name} is not valid in this context"
    | some rows =>
        let isStar : Bool := match args with
          | [Expr.star] => true
          | _ => false
        if lower == "count" && isStar then
          aggregateValues lower distinct (rows.map (fun _ => .int 1))
        else
          match args with
          | [arg] =>
              let rec evalOne (rows : List (List SqlValue)) : SqlResult (List SqlValue) :=
                match rows with
                | [] => Except.ok []
                | row :: rest =>
                    let ctxRow := { columns := ctx.columns, row := row,
                                    groupRows := none, aliases := [] }
                    match evalExpr ctxRow arg with
                    | .error e => Except.error e
                    | .ok v =>
                        match evalOne rest with
                        | .error e => Except.error e
                        | .ok vs => Except.ok (v :: vs)
              match evalOne rows with
              | .error e => Except.error e
              | .ok vals => aggregateValues lower distinct vals
          | _ => Except.error s!"aggregate {name} expects one argument"
  else
    let rec evalArgs : List Expr → SqlResult (List SqlValue)
      | [] => Except.ok []
      | a :: rest =>
          match evalExpr ctx a with
          | .error e => Except.error e
          | .ok v =>
              match evalArgs rest with
              | .error e => Except.error e
              | .ok vs => Except.ok (v :: vs)
    match evalArgs args with
    | .error e => Except.error e
    | .ok vals =>
        match lower with
        | "lower" =>
            match vals with
            | [.text s] => Except.ok (.text s.toLower)
            | [.null] => Except.ok .null
            | _ => Except.error "LOWER expects one text argument"
        | "upper" =>
            match vals with
            | [.text s] => Except.ok (.text s.toUpper)
            | [.null] => Except.ok .null
            | _ => Except.error "UPPER expects one text argument"
        | "trim" =>
            match vals with
            | [.text s] => Except.ok (.text (trimString s))
            | [.null] => Except.ok .null
            | _ => Except.error "TRIM expects one text argument"
        | "length" =>
            match vals with
            | [.text s] => Except.ok (.int (Int.ofNat s.length))
            | [.null] => Except.ok .null
            | _ => Except.error "LENGTH expects one text argument"
        | "abs" =>
            match vals with
            | [.int n] => Except.ok (.int (if n < 0 then -n else n))
            | [.float f] => Except.ok (.float (if f < 0 then -f else f))
            | [.null] => Except.ok .null
            | _ => Except.error "ABS expects one number argument"
        | "coalesce" =>
            let rec first : List SqlValue → SqlValue
              | [] => .null
              | v :: rest => if v.isNull then first rest else v
            Except.ok (first vals)
        | "nullif" =>
            match vals with
            | [a, b] =>
                if a.isNull then Except.ok .null
                else if b.isNull then Except.ok a
                else if sqlValueEq a b then Except.ok .null
                else Except.ok a
            | _ => Except.error "NULLIF expects two arguments"
        | "concat" =>
            let rec goText (acc : String) : List SqlValue → SqlResult String
              | [] => Except.ok acc
              | .null :: _ => Except.error "CONCAT does not accept NULL"
              | v :: rest => goText (acc ++ canonicalValueString v) rest
            match goText "" vals with
            | .error e => Except.error e
            | .ok s => Except.ok (.text s)
        | _ => Except.error s!"unknown function {name}"

end


def TableSource.key : TableSource → String
  | .named name => name
  | .path p => "@path:" ++ p

def TableRef.qualifier (ref : TableRef) : Option String :=
  match ref.alias with
  | some a => some a
  | none => match ref.source with
    | .named name => some name
    | .path p => some p

def SqlCatalog.find (catalog : SqlCatalog) (source : TableSource) : Option SqlRelation :=
  let key := source.key
  match catalog.tables.find? (fun (k, _) => k == key) with
  | some (_, r) => some r
  | none =>
      let lower := key.toLower
      catalog.tables.findSome? (fun (k, r) =>
        if k.toLower == lower then some r else none)

def scopedFromTable (ref : TableRef) (rel : SqlRelation) : ScopedRelation :=
  { columns := rel.columns.map (fun name => { qualifier := ref.qualifier, name := name }),
    rows := rel.rows }

private def listValuesEq {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => eq x y && listValuesEq eq xs ys
  | _, _ => false

private def rowsValueEq (a b : List SqlValue) : Bool :=
  listValuesEq sqlValueEq a b

private def evalPredicate (ctx : EvalContext) (e : Expr) : SqlResult Bool :=
  match evalExpr ctx e with
  | .error err => Except.error err
  | .ok v =>
      match sqlBoolFromValue v with
      | .error err => Except.error err
      | .ok .yes => Except.ok true
      | .ok _ => Except.ok false

private def filterRows (columns : List ScopedColumn) (e : Option Expr)
    (rows : List (List SqlValue)) : SqlResult (List (List SqlValue)) :=
  match e with
  | none => Except.ok rows
  | some expr =>
      let rec go : List (List SqlValue) → SqlResult (List (List SqlValue))
        | [] => Except.ok []
        | row :: rest =>
            let ctx : EvalContext := { columns := columns, row := row }
            match evalPredicate ctx expr with
            | .error err => Except.error err
            | .ok keep =>
                match go rest with
                | .error err => Except.error err
                | .ok kept => Except.ok (if keep then row :: kept else kept)
      go rows

private def nullRow (n : Nat) : List SqlValue := List.replicate n .null

private def joinScoped (left right : ScopedRelation) (joinType : JoinType)
    (on : Option Expr) : SqlResult ScopedRelation :=
  let columns := left.columns ++ right.columns
  let rightNulls := nullRow right.columns.length
  let rec onRows (leftRow : List SqlValue) : List (List SqlValue) → SqlResult (List (List SqlValue) × Bool)
    | [] => Except.ok ([], false)
    | rightRow :: rest =>
        let combined := leftRow ++ rightRow
        match on with
        | none =>
            let keep := joinType == .inner || joinType == .cross || joinType == .left
            match onRows leftRow rest with
            | .error e => Except.error e
            | .ok (rows, matched) =>
                Except.ok (if keep then combined :: rows else rows, matched || keep)
        | some expr =>
            let ctx : EvalContext := { columns := columns, row := combined }
            match evalPredicate ctx expr with
            | .error e => Except.error e
            | .ok keep =>
                match onRows leftRow rest with
                | .error e => Except.error e
                | .ok (rows, matched) =>
                    if keep then Except.ok (combined :: rows, true)
                    else Except.ok (rows, matched)
  let rec goLeft : List (List SqlValue) → SqlResult (List (List SqlValue))
    | [] => Except.ok []
    | leftRow :: rest =>
        match onRows leftRow right.rows with
        | .error e => Except.error e
        | .ok (hits, matched) =>
            match goLeft rest with
            | .error e => Except.error e
            | .ok tail =>
                let extra :=
                  if joinType == .left && !matched then [leftRow ++ rightNulls] else []
                Except.ok (hits ++ extra ++ tail)
  match joinType with
  | .cross =>
      let rec cross : List (List SqlValue) → SqlResult (List (List SqlValue))
        | [] => Except.ok []
        | l :: ls =>
            match cross ls with
            | .error e => Except.error e
            | .ok tail => Except.ok ((right.rows.map (fun r => l ++ r)) ++ tail)
      match cross left.rows with
      | .error e => Except.error e
      | .ok rows => Except.ok { columns := columns, rows := rows }
  | _ =>
      match goLeft left.rows with
      | .error e => Except.error e
      | .ok rows => Except.ok { columns := columns, rows := rows }

private def buildFrom (catalog : SqlCatalog) (q : SelectQuery) : SqlResult ScopedRelation :=
  match q.from? with
  | none => Except.ok { columns := [], rows := [[]] }
  | some ref =>
      match catalog.find ref.source with
      | none => Except.error s!"unknown table {ref.source.key}"
      | some rel =>
          let base := scopedFromTable ref rel
          let rec apply (current : ScopedRelation) (joins : List Join) : SqlResult ScopedRelation :=
            match joins with
            | [] => Except.ok current
            | j :: rest =>
                match catalog.find j.table.source with
                | none => Except.error s!"unknown table {j.table.source.key}"
                | some rel2 =>
                    match joinScoped current (scopedFromTable j.table rel2) j.joinType j.on with
                    | .error e => Except.error e
                    | .ok next => apply next rest
          apply base q.joins

private def exprColumnName : Expr → String
  | .column _ name => name
  | .function name _ _ => name
  | .literal _ => "column"
  | .cast e _ => exprColumnName e
  | _ => "expr"

private def projectionNames (items : List SelectItem) (columns : List ScopedColumn) :
    SqlResult (List String) :=
  let rec go : List SelectItem → SqlResult (List String)
    | [] => Except.ok []
    | item :: rest =>
        match item with
        | .wildcard qualifier =>
            let selected := columns.filter (fun c =>
              match qualifier with
              | none => true
              | some q => match c.qualifier with
                | none => false
                | some cq => cq.toLower == q.toLower)
            if qualifier.isSome && selected.isEmpty then
              Except.error "unknown table qualifier in wildcard projection"
            else
              match go rest with
              | .error e => Except.error e
              | .ok names => Except.ok (selected.map (fun c => c.name) ++ names)
        | .expr expr alias =>
            match go rest with
            | .error e => Except.error e
            | .ok names =>
                let name := alias.getD (exprColumnName expr)
                Except.ok (name :: names)
  go items

private def evalProjection (ctx : EvalContext) (items : List SelectItem) :
    SqlResult (List SqlValue) :=
  let rec go : List SelectItem → SqlResult (List SqlValue)
    | [] => Except.ok []
    | item :: rest =>
        match item with
        | .wildcard qualifier =>
            let selected := (List.zip ctx.columns ctx.row).filter (fun (col, _) =>
              match qualifier with
              | none => true
              | some q => match col.qualifier with
                | none => false
                | some cq => cq.toLower == q.toLower)
            let vals := selected.map (fun (_, v) => v)
            match go rest with
            | .error e => Except.error e
            | .ok vs => Except.ok (vals ++ vs)
        | .expr expr _ =>
            match evalExpr ctx expr with
            | .error e => Except.error e
            | .ok v =>
                match go rest with
                | .error e => Except.error e
                | .ok vs => Except.ok (v :: vs)
  go items

private def itemContainsAggregate : SelectItem → Bool
  | .wildcard _ => false
  | .expr expr _ => containsAggregate expr

private def queryHasAggregate (q : SelectQuery) : Bool :=
  q.groupBy.length > 0 ||
  q.projection.any itemContainsAggregate ||
  (match q.having? with | some e => containsAggregate e | none => false) ||
  q.orderBy.any (fun o => containsAggregate o.expr)

private def groupKeyEq (a b : List SqlValue) : Bool := rowsValueEq a b

private def addToGroup (groups : List (List SqlValue × List (List SqlValue)))
    (key : List SqlValue) (row : List SqlValue) :
    List (List SqlValue × List (List SqlValue)) :=
  let rec go : List (List SqlValue × List (List SqlValue)) →
      List (List SqlValue × List (List SqlValue))
    | [] => [(key, [row])]
    | (k, rows) :: rest =>
        if groupKeyEq k key then (k, rows ++ [row]) :: rest
        else (k, rows) :: go rest
  go groups

private def buildGroups (columns : List ScopedColumn) (keys : List Expr)
    (rows : List (List SqlValue)) : SqlResult (List (List SqlValue × List (List SqlValue))) :=
  if keys.isEmpty then Except.ok [([], rows)]
  else
    let rec go (groups : List (List SqlValue × List (List SqlValue)))
        (rest : List (List SqlValue)) :
        SqlResult (List (List SqlValue × List (List SqlValue))) :=
      match rest with
      | [] => Except.ok groups
      | row :: more =>
          let ctx : EvalContext := { columns := columns, row := row }
          let rec evalKeys : List Expr → SqlResult (List SqlValue)
            | [] => Except.ok []
            | k :: ks =>
                match evalExpr ctx k with
                | .error e => Except.error e
                | .ok v =>
                    match evalKeys ks with
                    | .error e => Except.error e
                    | .ok vs => Except.ok (v :: vs)
          match evalKeys keys with
          | .error e => Except.error e
          | .ok key => go (addToGroup groups key row) more
    go [] rows

private def representativeRow (columns : List ScopedColumn) (rows : List (List SqlValue)) :
    List SqlValue :=
  match rows with
  | row :: _ => row
  | [] => nullRow columns.length

private def compareOrderValue (descending : Bool) (nullsFirst : Bool)
    (a b : SqlValue) : Ordering :=
  match a, b with
  | .null, .null => .eq
  | .null, _ => if nullsFirst then .lt else .gt
  | _, .null => if nullsFirst then .gt else .lt
  | _, _ =>
      let ord := (compareSql a b).getD .eq
      if descending then
        match ord with | .lt => .gt | .gt => .lt | .eq => .eq
      else ord

private def compareOrderLists (orders : List OrderByExpr) (a b : List SqlValue) : Ordering :=
  let rec go (orders : List OrderByExpr) (a b : List SqlValue) : Ordering :=
    match orders, a, b with
    | [], _, _ => .eq
    | o :: os, av :: as, bv :: bs =>
        let desc := o.descending
        let nf := o.nullsFirst.getD desc
        match compareOrderValue desc nf av bv with
        | .eq => go os as bs
        | ord => ord
    | _, _, _ => .eq
  go orders a b

private def insertProjected (q : SelectQuery) (x : List SqlValue × List SqlValue)
    : List (List SqlValue × List SqlValue) → List (List SqlValue × List SqlValue)
  | [] => [x]
  | y :: ys =>
      if compareOrderLists q.orderBy x.2 y.2 == .lt then x :: y :: ys
      else y :: insertProjected q x ys

private def sortProjected (q : SelectQuery)
    (rows : List (List SqlValue × List SqlValue)) :
    List (List SqlValue × List SqlValue) :=
  if q.orderBy.isEmpty then rows
  else rows.foldl (fun acc x => insertProjected q x acc) []

private def dedupeProjected (rows : List (List SqlValue × List SqlValue)) :
    List (List SqlValue × List SqlValue) :=
  rows.foldl (fun acc (values, order) =>
    if acc.any (fun (existing, _) => rowsValueEq existing values) then acc
    else acc ++ [(values, order)]) []

private def projectWithNames (q : SelectQuery) (names : List String)
    (_columns : List ScopedColumn) (contexts : List (EvalContext)) :
    SqlResult (List (List SqlValue × List SqlValue)) :=
  let rec evalOrders (ctx : EvalContext) : List OrderByExpr → SqlResult (List SqlValue)
    | [] => Except.ok []
    | o :: rest =>
        match evalExpr ctx o.expr with
        | .error e => Except.error e
        | .ok v =>
            match evalOrders ctx rest with
            | .error e => Except.error e
            | .ok vs => Except.ok (v :: vs)
  let rec go : List EvalContext → SqlResult (List (List SqlValue × List SqlValue))
    | [] => Except.ok []
    | ctx :: rest =>
        match evalProjection ctx q.projection with
        | .error e => Except.error e
        | .ok values =>
            let aliases := List.zip names values
            let orderCtx := { ctx with aliases := aliases }
            match evalOrders orderCtx q.orderBy with
            | .error e => Except.error e
            | .ok orderValues =>
                match go rest with
                | .error e => Except.error e
                | .ok tail => Except.ok ((values, orderValues) :: tail)
  go contexts

def executeSelect (catalog : SqlCatalog) (q : SelectQuery) : SqlResult SqlRelation :=
  match buildFrom catalog q with
  | .error err => Except.error err
  | .ok fromRel =>
      let columns := fromRel.columns
      match filterRows columns q.filter? fromRel.rows with
      | .error err => Except.error err
      | .ok filtered =>
          match projectionNames q.projection columns with
          | .error err => Except.error err
          | .ok names =>
              let contexts : SqlResult (List EvalContext) :=
                if queryHasAggregate q then
                  match buildGroups columns q.groupBy filtered with
                  | .error err => Except.error err
                  | .ok groups =>
                      let rec mk : List (List SqlValue × List (List SqlValue)) → SqlResult (List EvalContext)
                        | [] => Except.ok []
                        | (_, groupRows) :: rest =>
                            let ctx : EvalContext :=
                              { columns := columns,
                                row := representativeRow columns groupRows,
                                groupRows := some groupRows }
                            let keep : SqlResult Bool :=
                              match q.having? with
                              | none => Except.ok true
                              | some h => evalPredicate ctx h
                            match keep with
                            | .error e => Except.error e
                            | .ok ok =>
                                if !ok then mk rest
                                else match mk rest with
                                  | .error e => Except.error e
                                  | .ok cs => Except.ok (ctx :: cs)
                      mk groups
                else
                  let rec mkRows (rows : List (List SqlValue)) : SqlResult (List EvalContext) :=
                    match rows with
                    | [] => Except.ok []
                    | row :: rest =>
                        let ctx : EvalContext := { columns := columns, row := row }
                        let keep : SqlResult Bool :=
                          match q.having? with
                          | none => Except.ok true
                          | some h => evalPredicate ctx h
                        match keep with
                        | .error e => Except.error e
                        | .ok ok =>
                            if !ok then mkRows rest
                            else match mkRows rest with
                              | .error e => Except.error e
                              | .ok cs => Except.ok (ctx :: cs)
                  mkRows filtered
              match contexts with
              | .error err => Except.error err
              | .ok ctxs =>
                  match projectWithNames q names columns ctxs with
                  | .error err => Except.error err
                  | .ok projected0 =>
                      let projected :=
                        if q.distinct then dedupeProjected projected0 else projected0
                      let sorted := sortProjected q projected
                      let sliced := (List.drop q.offset (sorted.map (fun x => x.1)))
                      let limited := match q.limit? with
                        | some n => List.take n sliced
                        | none => sliced
                      Except.ok { columns := names, rows := limited }

private def csvQuote (s : String) : String :=
  if s.contains ',' || s.contains '"' || s.contains '\n' || s.contains '\r' then
    let rec escape : List Char → List Char
      | [] => []
      | '"' :: rest => '"' :: '"' :: escape rest
      | c :: rest => c :: escape rest
    "\"" ++ String.ofList (escape s.toList) ++ "\""
  else s

def renderCsv (rel : SqlRelation) : String :=
  let header := String.intercalate "," (rel.columns.map csvQuote)
  let renderCell : SqlValue → String
    | .null => ""
    | v => csvQuote (canonicalValueString v)
  let rows := rel.rows.map (fun row =>
    String.intercalate "," (row.map renderCell))
  String.intercalate "\n" (header :: rows) ++ "\n"

private def jsonEscape (s : String) : String :=
  let rec go : List Char → List Char
    | [] => []
    | '"' :: rest => '\\' :: '"' :: go rest
    | '\\' :: rest => '\\' :: '\\' :: go rest
    | '\n' :: rest => '\\' :: 'n' :: go rest
    | '\r' :: rest => '\\' :: 'r' :: go rest
    | '\t' :: rest => '\\' :: 't' :: go rest
    | c :: rest => c :: go rest
  String.ofList (go s.toList)

private def renderJsonValue : SqlValue → String
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .int n => toString n
  | .float f => if Float.isNaN f then "null" else floatToString f
  | .text s => "\"" ++ jsonEscape s ++ "\""
  | .binary d => "\"X'" ++ bytesToHex d ++ "'\""

def renderJsonLines (rel : SqlRelation) : String :=
  rel.rows.map (fun row =>
    let fields := List.zip rel.columns row |>.map (fun (name, value) =>
      "\"" ++ jsonEscape name ++ "\":" ++ renderJsonValue value)
    "{" ++ String.intercalate "," fields ++ "}") |>.map (fun line => line ++ "\n")
    |> String.intercalate ""

end ParquetSpec
