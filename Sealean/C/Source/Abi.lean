/-
The bridge from the source subset's `STy` to the object model's `OTy`, and the
object model's own registry of the nine admitted records.

The registry here is not `Sealean.C.Source.structInfo`: the object model carries
its own definitions and its own pinned layout rows, so the existing source
semantics and its documented field table are unchanged. The pinned rows are
transcribed from `c/newuidmap/admission/layouts.tsv`; the table remains the
observation they are checked against.
-/

import Sealean.C.Source.Syntax
import Sealean.Core.OTy
import Sealean.Core.ObjMem

namespace Sealean.C.Source

open Sealean.C.Obj

/-- Embed a source-subset type in the object-type vocabulary. The mapping is
total: `int` is `.i32`, `long` is `.i64`, a pointer is `.ptr` of its target, an
array is `.array`, and a struct tag becomes a record carrying the size and
alignment its declaration recorded. -/
def ofSTy : STy → OTy
  | .void => .void
  | .u8 => .u8
  | .u32 => .u32
  | .u64 => .u64
  | .int => .i32
  | .long => .i64
  | .ptr t => .ptr (ofSTy t)
  | .array t n => .array (ofSTy t) n
  | .struct name size align => .record name size align

/-- A pointer to a function returning `ret` and taking `params`. -/
private def fnPtr (ret : OTy) (params : List OTy) : OTy :=
  .ptr (.func ret params false)

private def cleanupInfoMod : RecordDef :=
  { name := "cleanup_info_mod"
    kind := .struct
    fields :=
      [ { name := "audit_msg", ty := .ptr .i8, bitWidth := none }
      , { name := "action", ty := .ptr .i8, bitWidth := none }
      , { name := "name", ty := .ptr .i8, bitWidth := none } ] }

private def commonioEntry : RecordDef :=
  { name := "commonio_entry"
    kind := .struct
    fields :=
      [ { name := "line", ty := .ptr .i8, bitWidth := none }
      , { name := "eptr", ty := .ptr .void, bitWidth := none }
      , { name := "prev", ty := .ptr (.record "commonio_entry" 40 8), bitWidth := none }
      , { name := "next", ty := .ptr (.record "commonio_entry" 40 8), bitWidth := none }
      , { name := "changed", ty := .u8, bitWidth := some 1 } ] }

private def commonioOps : RecordDef :=
  { name := "commonio_ops"
    kind := .struct
    fields :=
      [ { name := "cio_dup", ty := fnPtr (.ptr .void) [.ptr .void], bitWidth := none }
      , { name := "cio_free", ty := fnPtr .void [.ptr .void], bitWidth := none }
      , { name := "cio_getname", ty := fnPtr (.ptr .i8) [.ptr .void], bitWidth := none }
      , { name := "cio_parse", ty := fnPtr (.ptr .void) [.ptr .i8], bitWidth := none }
      , { name := "cio_put", ty := fnPtr .i32 [.ptr .void, .ptr .void], bitWidth := none }
      , { name := "cio_open_hook", ty := fnPtr .i32 [], bitWidth := none }
      , { name := "cio_close_hook", ty := fnPtr .i32 [], bitWidth := none } ] }

private def commonioDb : RecordDef :=
  { name := "commonio_db"
    kind := .struct
    fields :=
      [ { name := "filename", ty := .array .i8 1024, bitWidth := none }
      , { name := "ops", ty := .ptr (.record "commonio_ops" 56 8), bitWidth := none }
      , { name := "fp", ty := .ptr .void, bitWidth := none }
      , { name := "st_mode", ty := .u32, bitWidth := none }
      , { name := "st_uid", ty := .u32, bitWidth := none }
      , { name := "st_gid", ty := .u32, bitWidth := none }
      , { name := "head", ty := .ptr (.record "commonio_entry" 40 8), bitWidth := none }
      , { name := "tail", ty := .ptr (.record "commonio_entry" 40 8), bitWidth := none }
      , { name := "cursor", ty := .ptr (.record "commonio_entry" 40 8), bitWidth := none }
      , { name := "changed", ty := .u8, bitWidth := some 1 }
      , { name := "isopen", ty := .u8, bitWidth := some 1 }
      , { name := "locked", ty := .u8, bitWidth := some 1 }
      , { name := "readonly", ty := .u8, bitWidth := some 1 }
      , { name := "setname", ty := .u8, bitWidth := some 1 } ] }

private def itemdef : RecordDef :=
  { name := "itemdef"
    kind := .struct
    fields :=
      [ { name := "name", ty := .ptr .i8, bitWidth := none }
      , { name := "value", ty := .ptr .i8, bitWidth := none } ] }

private def mapRange : RecordDef :=
  { name := "map_range"
    kind := .struct
    fields :=
      [ { name := "upper", ty := .u64, bitWidth := none }
      , { name := "lower", ty := .u64, bitWidth := none }
      , { name := "count", ty := .u64, bitWidth := none } ] }

private def subidNssOps : RecordDef :=
  { name := "subid_nss_ops"
    kind := .struct
    fields :=
      [ { name := "has_range"
          ty := fnPtr (.enum "subid_status" .i32)
            [.ptr .i8, .u64, .u64, .enum "subid_type" .i32, .ptr .u8]
          bitWidth := none }
      , { name := "list_owner_ranges"
          ty := fnPtr (.enum "subid_status" .i32)
            [.ptr .i8, .enum "subid_type" .i32,
             .ptr (.ptr (.record "subid_range" 16 8)), .ptr .i32]
          bitWidth := none }
      , { name := "find_subid_owners"
          ty := fnPtr (.enum "subid_status" .i32)
            [.u64, .enum "subid_type" .i32, .ptr (.ptr .u32), .ptr .i32]
          bitWidth := none }
      , { name := "free", ty := fnPtr .void [.ptr .void], bitWidth := none }
      , { name := "handle", ty := .ptr .void, bitWidth := none } ] }

private def subidRange : RecordDef :=
  { name := "subid_range"
    kind := .struct
    fields :=
      [ { name := "start", ty := .u64, bitWidth := none }
      , { name := "count", ty := .u64, bitWidth := none } ] }

private def subordinateRange : RecordDef :=
  { name := "subordinate_range"
    kind := .struct
    fields :=
      [ { name := "owner", ty := .ptr .i8, bitWidth := none }
      , { name := "start", ty := .u64, bitWidth := none }
      , { name := "count", ty := .u64, bitWidth := none } ] }

/-- The nine admitted records of the object model, in table order. -/
def recordDefs : List RecordDef :=
  [ cleanupInfoMod, commonioDb, commonioEntry, commonioOps, itemdef,
    mapRange, subidNssOps, subidRange, subordinateRange ]

/-- Resolve a record by tag. -/
def recordDefOf? (name : String) : Option RecordDef :=
  recordDefs.find? (fun d => d.name == name)

/-- The tags the registry defines. -/
def abiRecordNames : List String :=
  recordDefs.map (fun d => d.name)

/-- The enum tags of the admitted vocabulary and the model's fixed base type. -/
def enumDefs : List (String × OTy) :=
  [("subid_type", .i32), ("subid_status", .i32)]

private def plain (name : String) (offset : Nat) (ty : OTy) : FieldLayout :=
  { name := name, offset := offset, ty := ty, bitOffset := none, bitWidth := none }

private def bits (name : String) (offset bit : Nat) : FieldLayout :=
  { name := name, offset := offset, ty := .u8, bitOffset := some bit, bitWidth := some 1 }

/-- The pinned layout rows, one `Pin` per record, transcribed from
`c/newuidmap/admission/layouts.tsv`. -/
def layoutPins : List Pin :=
  [ { record := cleanupInfoMod, size := 24, align := 8
      fields :=
        [ plain "audit_msg" 0 (.ptr .i8)
        , plain "action" 8 (.ptr .i8)
        , plain "name" 16 (.ptr .i8) ] }
  , { record := commonioDb, size := 1088, align := 8
      fields :=
        [ plain "filename" 0 (.array .i8 1024)
        , plain "ops" 1024 (.ptr (.record "commonio_ops" 56 8))
        , plain "fp" 1032 (.ptr .void)
        , plain "st_mode" 1040 .u32
        , plain "st_uid" 1044 .u32
        , plain "st_gid" 1048 .u32
        , plain "head" 1056 (.ptr (.record "commonio_entry" 40 8))
        , plain "tail" 1064 (.ptr (.record "commonio_entry" 40 8))
        , plain "cursor" 1072 (.ptr (.record "commonio_entry" 40 8))
        , bits "changed" 1080 0
        , bits "isopen" 1080 1
        , bits "locked" 1080 2
        , bits "readonly" 1080 3
        , bits "setname" 1080 4 ] }
  , { record := commonioEntry, size := 40, align := 8
      fields :=
        [ plain "line" 0 (.ptr .i8)
        , plain "eptr" 8 (.ptr .void)
        , plain "prev" 16 (.ptr (.record "commonio_entry" 40 8))
        , plain "next" 24 (.ptr (.record "commonio_entry" 40 8))
        , bits "changed" 32 0 ] }
  , { record := commonioOps, size := 56, align := 8
      fields :=
        [ plain "cio_dup" 0 (fnPtr (.ptr .void) [.ptr .void])
        , plain "cio_free" 8 (fnPtr .void [.ptr .void])
        , plain "cio_getname" 16 (fnPtr (.ptr .i8) [.ptr .void])
        , plain "cio_parse" 24 (fnPtr (.ptr .void) [.ptr .i8])
        , plain "cio_put" 32 (fnPtr .i32 [.ptr .void, .ptr .void])
        , plain "cio_open_hook" 40 (fnPtr .i32 [])
        , plain "cio_close_hook" 48 (fnPtr .i32 []) ] }
  , { record := itemdef, size := 16, align := 8
      fields :=
        [ plain "name" 0 (.ptr .i8)
        , plain "value" 8 (.ptr .i8) ] }
  , { record := mapRange, size := 24, align := 8
      fields :=
        [ plain "upper" 0 .u64
        , plain "lower" 8 .u64
        , plain "count" 16 .u64 ] }
  , { record := subidNssOps, size := 40, align := 8
      fields :=
        [ plain "has_range" 0
            (fnPtr (.enum "subid_status" .i32)
              [.ptr .i8, .u64, .u64, .enum "subid_type" .i32, .ptr .u8])
        , plain "list_owner_ranges" 8
            (fnPtr (.enum "subid_status" .i32)
              [.ptr .i8, .enum "subid_type" .i32,
               .ptr (.ptr (.record "subid_range" 16 8)), .ptr .i32])
        , plain "find_subid_owners" 16
            (fnPtr (.enum "subid_status" .i32)
              [.u64, .enum "subid_type" .i32, .ptr (.ptr .u32), .ptr .i32])
        , plain "free" 24 (fnPtr .void [.ptr .void])
        , plain "handle" 32 (.ptr .void) ] }
  , { record := subidRange, size := 16, align := 8
      fields :=
        [ plain "start" 0 .u64
        , plain "count" 8 .u64 ] }
  , { record := subordinateRange, size := 24, align := 8
      fields :=
        [ plain "owner" 0 (.ptr .i8)
        , plain "start" 8 .u64
        , plain "count" 16 .u64 ] } ]

/-! ## Approved bridge and registry statements

The statements below are the checked form of the bridge and the pinned rows.
Their proofs are the next slice's work. -/

theorem abiLayoutPins {p : Pin} (hp : p ∈ layoutPins) :
    ∃ fls, packRecord p.record = some (p.size, p.align, fls) ∧ fls = p.fields := by
  simp only [layoutPins, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_, rfl, rfl⟩

theorem ofSTy_size (t : STy) : Obj.sizeOf (ofSTy t) = STy.sizeOf t := by
  induction t with
  | void => rfl
  | u8 => rfl
  | u32 => rfl
  | u64 => rfl
  | int => rfl
  | long => rfl
  | ptr t _ =>
      simp [ofSTy, Obj.sizeOf, STy.sizeOf, STy.target]
  | array t n ih =>
      simp [ofSTy, Obj.sizeOf, STy.sizeOf, STy.target, Ty.sizeOf, ih]
  | struct name size align =>
      simp [ofSTy, Obj.sizeOf, STy.sizeOf, STy.target, Ty.sizeOf]

theorem ofSTy_align (t : STy) : Obj.alignOf (ofSTy t) = STy.alignOf t := by
  induction t with
  | void => rfl
  | u8 => rfl
  | u32 => rfl
  | u64 => rfl
  | int => rfl
  | long => rfl
  | ptr t _ =>
      simp [ofSTy, Obj.alignOf, STy.alignOf, STy.target]
  | array t n ih =>
      simp [ofSTy, Obj.alignOf, STy.alignOf, STy.target, Ty.alignOf, ih]
  | struct name size align =>
      simp [ofSTy, Obj.alignOf, STy.alignOf, STy.target, Ty.alignOf]

theorem abiRecord_coverage {name : String} (h : name ∈ abiRecordNames) :
    (recordDefOf? name).isSome := by
  simp only [abiRecordNames, recordDefs, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

end Sealean.C.Source
