/-
The relational view of a flat Parquet table.

A Parquet file is treated as a relation whose schema fixes the ordered
columns and whose rows carry cells aligned with that order. The supported
subset is flat, with required and optional columns and no repeated fields;
null is represented by `none` at a cell and is permitted only for an optional
column. Page and file decoding are defined in `ParquetSpec.Decode`.
-/

namespace ParquetSpec

abbrev Byte := UInt8
abbrev Bytes := List Byte

/-- The physical types supported by the bounded flat Parquet subset. -/
inductive PhysicalType where
  | boolean
  | int32
  | int64
  | float
  | double
  | byteArray
  | fixedLenByteArray (len : Nat)
deriving Repr, DecidableEq, BEq

/-- The repetition types of the flat subset. `repeated` is named here so the
relation checker rejects it explicitly rather than silently treating it as
optional. -/
inductive Repetition where
  | required
  | optional
  | repeated
deriving Repr, DecidableEq, BEq

/-- Converted logical types tracked for the first subset. `utf8` marks a
`byteArray` whose payload is intended as UTF-8 text; the first slice keeps the
payload as bytes and records the marker. -/
inductive ConvertedType where
  | none
  | utf8
  | other (code : Nat)
deriving Repr, DecidableEq, BEq

/-- One leaf column of a flat schema. -/
structure Column where
  name : String
  physicalType : PhysicalType
  repetition : Repetition
  convertedType : ConvertedType := .none
deriving Repr, DecidableEq, BEq

/-- A flat schema: one ordered list of leaf columns. -/
structure Schema where
  columns : List Column
deriving Repr, DecidableEq, BEq

/-- A Parquet scalar value as seen by the relation. Floating-point values are
kept as their IEEE-754 bit patterns so equality and rendering are exact. -/
inductive Value where
  | boolean (value : Bool)
  | int32 (value : Int)
  | int64 (value : Int)
  | float32 (bits : UInt32)
  | float64 (bits : UInt64)
  | bytes (data : Bytes)
deriving Repr, DecidableEq

/-- A cell is either null or a scalar. -/
abbrev Cell := Option Value

/-- A row has one cell per schema column in schema order. -/
abbrev Row := List Cell

/-- The relation a Parquet file describes. -/
structure Relation where
  schema : Schema
  rows : List Row
deriving Repr, DecidableEq

def inInt32Range (n : Int) : Bool :=
  (-2147483648 : Int) ≤ n && n ≤ 2147483647

def inInt64Range (n : Int) : Bool :=
  (-9223372036854775808 : Int) ≤ n && n ≤ 9223372036854775807

/-- A value conforms to a physical type, including range and length bounds. -/
def valueConforms (v : Value) : PhysicalType → Bool
  | .boolean => match v with | .boolean _ => true | _ => false
  | .int32 => match v with | .int32 n => inInt32Range n | _ => false
  | .int64 => match v with | .int64 n => inInt64Range n | _ => false
  | .float => match v with | .float32 _ => true | _ => false
  | .double => match v with | .float64 _ => true | _ => false
  | .byteArray => match v with | .bytes _ => true | _ => false
  | .fixedLenByteArray len => match v with
      | .bytes data => data.length = len
      | _ => false

/-- A cell conforms to a column: null is allowed exactly when the column is
optional, a value must match the physical type, and repeated columns are
outside the flat relation. -/
def cellConforms (col : Column) : Cell → Bool
  | none => col.repetition == .optional
  | some v =>
      valueConforms v col.physicalType &&
        (col.repetition == .required || col.repetition == .optional)

def rowConforms (cols : List Column) (row : Row) : Bool :=
  match cols, row with
  | [], [] => true
  | col :: cols, cell :: cells =>
      cellConforms col cell && rowConforms cols cells
  | _, _ => false

/-- The relation checker: every row has one conforming cell per schema
column, with required columns non-null. -/
def Relation.WellFormed (r : Relation) : Bool :=
  r.schema.columns.all (fun _ => true) &&
    r.rows.all (rowConforms r.schema.columns)

theorem rowConforms_length :
    ∀ (cols : List Column) (row : Row),
      rowConforms cols row = true → row.length = cols.length := by
  intro cols
  induction cols with
  | nil =>
      intro row h
      cases row with
      | nil => rfl
      | cons _ _ => simp [rowConforms] at h
  | cons col cols ih =>
      intro row h
      cases row with
      | nil => simp [rowConforms] at h
      | cons cell rest =>
          have h' := Bool.and_eq_true_iff.mp h
          exact congrArg (fun n => n + 1) (ih rest h'.2)

theorem wellFormed_row_length {r : Relation} (h : r.WellFormed = true) :
    ∀ row ∈ r.rows, row.length = r.schema.columns.length := by
  intro row hrow
  unfold Relation.WellFormed at h
  have hall := (Bool.and_eq_true_iff.mp h).2
  have hrow' : rowConforms r.schema.columns row = true :=
    (List.all_eq_true.mp hall) row hrow
  exact rowConforms_length _ _ hrow'

/-- The height of the relation in rows. -/
def Relation.height (r : Relation) : Nat := r.rows.length

/-- The width of the relation in columns. -/
def Relation.width (r : Relation) : Nat := r.schema.columns.length

/-- Lookup at an index without depending on a `GetElem?` instance. -/
def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => listGet? xs n

/-- The cells of one column, in row order. For a well-formed relation every
row has a cell at `index`. -/
def Relation.column (r : Relation) (index : Nat) : List Cell :=
  r.rows.map (fun row => (listGet? row index).getD none)

/-- A relation projected to an explicit list of column indices. The projection
preserves row order and yields the selected schema columns in requested order. -/
def Relation.project (r : Relation) (indices : List Nat) : Relation :=
  let columns := indices.filterMap (fun i => listGet? r.schema.columns i)
  let rows := r.rows.map (fun row => indices.filterMap (fun i => listGet? row i))
  { schema := { columns := columns }, rows := rows }

theorem project_preserves_height (r : Relation) (indices : List Nat) :
    (r.project indices).height = r.height := by
  simp [Relation.project, Relation.height]

theorem project_preserves_width (r : Relation) (indices : List Nat) :
    (r.project indices).width = (indices.filterMap (fun i => listGet? r.schema.columns i)).length := by
  simp [Relation.project, Relation.width]

end ParquetSpec
