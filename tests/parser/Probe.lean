/-
  Temporary diagnostic for the parser (deleted once the differential harness
  supersedes it).

  Usage: lean --run tests/parser/Probe.lean <decls|unit> <preprocessed-file> <input-path>

  Parses the preprocessed file through `Parser.parseUnit`, whose first argument
  is the unit path that becomes the position's `lexingFile`. On success prints
  the top-level declaration count, the recursive constructor-tag histogram
  (one `tag count` line per tag, sorted), and the first/last top-level
  declaration tags; in `decls` mode it also prints one line per top-level
  declaration. On a structured refusal it prints
  `error=<construct> file=<f> line=<n>` and exits 1.
-/
import Sealean.C.Frontend.Parser

open Sealean.C.Frontend
open Sealean.C.Frontend.Parser

namespace Probe

private def listTags {α : Type} (xs : List α) (f : α → List String) : List String :=
  xs.flatMap f

private def storageTag : storage_class_specifier → String
  | SC_typedef => "SC_typedef"
  | SC_extern => "SC_extern"
  | SC_static => "SC_static"
  | SC_Thread_local => "SC_Thread_local"
  | SC_auto => "SC_auto"
  | SC_register => "SC_register"

private def qualTag : cabs_type_qualifier → String
  | Q_const => "Q_const"
  | Q_restrict => "Q_restrict"
  | Q_volatile => "Q_volatile"
  | Q_Atomic => "Q_Atomic"

private def funcSpecTag : function_specifier → String
  | FS_inline => "FS_inline"
  | FS_Noreturn => "FS_Noreturn"

private def unaryTag : cabs_unary_operator → String
  | CabsAddress => "CabsAddress"
  | CabsIndirection => "CabsIndirection"
  | CabsPlus => "CabsPlus"
  | CabsMinus => "CabsMinus"
  | CabsBnot => "CabsBnot"
  | CabsNot => "CabsNot"

private def binaryTag : cabs_binary_operator → String
  | CabsMul => "CabsMul"
  | CabsDiv => "CabsDiv"
  | CabsMod => "CabsMod"
  | CabsAdd => "CabsAdd"
  | CabsSub => "CabsSub"
  | CabsShl => "CabsShl"
  | CabsShr => "CabsShr"
  | CabsLt => "CabsLt"
  | CabsGt => "CabsGt"
  | CabsLe => "CabsLe"
  | CabsGe => "CabsGe"
  | CabsEq => "CabsEq"
  | CabsNe => "CabsNe"
  | CabsBand => "CabsBand"
  | CabsBxor => "CabsBxor"
  | CabsBor => "CabsBor"
  | CabsAnd => "CabsAnd"
  | CabsOr => "CabsOr"

private def assignTag : cabs_assignment_operator → String
  | Assign => "Assign"
  | Assign_Mul => "Assign_Mul"
  | Assign_Div => "Assign_Div"
  | Assign_Mod => "Assign_Mod"
  | Assign_Add => "Assign_Add"
  | Assign_Sub => "Assign_Sub"
  | Assign_Shl => "Assign_Shl"
  | Assign_Shr => "Assign_Shr"
  | Assign_Band => "Assign_Band"
  | Assign_Bxor => "Assign_Bxor"
  | Assign_Bor => "Assign_Bor"

private def basicTsTag : cabs_type_specifier_ → String
  | TSpec_void => "TSpec_void"
  | TSpec_char => "TSpec_char"
  | TSpec_short => "TSpec_short"
  | TSpec_int => "TSpec_int"
  | TSpec_long => "TSpec_long"
  | TSpec_float => "TSpec_float"
  | TSpec_double => "TSpec_double"
  | TSpec_signed => "TSpec_signed"
  | TSpec_unsigned => "TSpec_unsigned"
  | TSpec_Bool => "TSpec_Bool"
  | TSpec_Complex => "TSpec_Complex"
  | TSpec_Atomic _ => "TSpec_Atomic"
  | TSpec_struct _ _ _ => "TSpec_struct"
  | TSpec_union _ _ _ => "TSpec_union"
  | TSpec_enum _ _ _ => "TSpec_enum"
  | TSpec_name _ => "TSpec_name"
  | TSpec_typeof_expr _ => "TSpec_typeof_expr"
  | TSpec_typeof_type _ => "TSpec_typeof_type"


mutual

private partial def attrsTags : attributes → List String
  | Attrs xs => "Attrs" :: listTags xs attrTags

private partial def attrTags (a : attribute0) : List String :=
  ["Attribute"]

private partial def specTags (sp : specifiers) : List String :=
  "Specifiers" ::
    listTags sp.storage_classes (fun x => [storageTag x]) ++
    listTags sp.type_specifiers tsTags ++
    listTags sp.type_qualifiers (fun x => [qualTag x]) ++
    listTags sp.function_specifiers (fun x => [funcSpecTag x]) ++
    listTags sp.alignment_specifiers alignTags ++
    attrsTags sp.specifier_attributes

private partial def alignTags : alignment_specifier → List String
  | AS_expr e => "AS_expr" :: exprTags e
  | AS_type ty => "AS_type" :: typeNameTags ty

private partial def tsTags : cabs_type_specifier → List String
  | TSpec _ inner => "TSpec" :: tsInnerTags inner

private partial def tsInnerTags : cabs_type_specifier_ → List String
  | TSpec_struct ats tag members =>
      "TSpec_struct" :: attrsTags ats ++
        (match members with
         | some ms => listTags ms structDeclTags
         | none => [])
  | TSpec_union ats tag members =>
      "TSpec_union" :: attrsTags ats ++
        (match members with
         | some ms => listTags ms structDeclTags
         | none => [])
  | other => [basicTsTag other]

private partial def structDeclTags : struct_declaration → List String
  | Struct_declaration leading specA ts tq al decls =>
      "Struct_declaration" :: attrsTags leading ++ attrsTags specA ++
        listTags ts tsTags ++ listTags tq (fun x => [qualTag x]) ++ listTags al alignTags ++
        listTags decls structDeclrTags
  | Struct_assert sa =>
      match sa with
      | Static_assert e _ => ["Struct_assert", "Static_assert"] ++ exprTags e

private partial def structDeclrTags : struct_declarator → List String
  | SDecl_simple d => "SDecl_simple" :: decltorTags d
  | SDecl_bitfield d _ =>
      "SDecl_bitfield" :: (match d with | some x => decltorTags x | none => [])

private partial def decltorTags : declarator → List String
  | Declarator ptr dd =>
      "Declarator" :: (match ptr with | some p => pdeclTags p | none => []) ++
        ddeclTags dd

private partial def pdeclTags : pointer_declarator → List String
  | PDecl _ ats quals tail =>
      "PDecl" :: attrsTags ats ++ listTags quals (fun x => [qualTag x]) ++
        (match tail with | some p => pdeclTags p | none => [])

private partial def ddeclTags : direct_declarator → List String
  | DDecl_identifier ats _ => "DDecl_identifier" :: attrsTags ats
  | DDecl_declarator inner => "DDecl_declarator" :: decltorTags inner
  | DDecl_array base ad => "DDecl_array" :: ddeclTags base ++ adeclTags ad
  | DDecl_function base ptl =>
      "DDecl_function" :: ddeclTags base ++ paramsTags ptl

private partial def adeclTags : array_declarator → List String
  | ADecl _ ats quals _ size =>
      "ADecl" :: attrsTags ats ++ listTags quals (fun x => [qualTag x]) ++
        (match size with
         | some (ADeclSize_expression e) => "ADeclSize_expression" :: exprTags e
         | some ADeclSize_asterisk => ["ADeclSize_asterisk"]
         | none => [])

private partial def paramsTags : parameter_type_list → List String
  | Params ps _ ats =>
      "Params" :: listTags ps paramDeclTags ++ attrsTags ats

private partial def paramDeclTags : parameter_declaration → List String
  | PDeclaration_decl ats sp d =>
      "PDeclaration_decl" :: attrsTags ats ++ specTags sp ++ decltorTags d
  | PDeclaration_abs_decl ats sp abs =>
      "PDeclaration_abs_decl" :: attrsTags ats ++ specTags sp ++
        (match abs with | some a => absDeclTags a | none => [])

private partial def absDeclTags : abstract_declarator → List String
  | AbsDecl_pointer p => "AbsDecl_pointer" :: pdeclTags p
  | AbsDecl_direct ptr dabs =>
      "AbsDecl_direct" :: (match ptr with | some p => pdeclTags p | none => [])

private partial def typeNameTags : type_name → List String
  | Type_name ats ts tq al abs =>
      "Type_name" :: attrsTags ats ++ listTags ts tsTags ++
        listTags tq (fun x => [qualTag x]) ++ listTags al alignTags ++
        (match abs with | some a => absDeclTags a | none => [])

private partial def initTags : initializer_ → List String
  | Init_expr e => "Init_expr" :: exprTags e
  | Init_list _ elems =>
      "Init_list" :: listTags elems (fun p =>
        (match p.1 with
         | some ds => listTags ds desigTags
         | none => []) ++ initTags p.2)

private partial def desigTags : designator → List String
  | Desig_array e => "Desig_array" :: exprTags e
  | Desig_member _ => ["Desig_member"]

private partial def initDeclTags : init_declarator → List String
  | InitDecl _ d init =>
      "InitDecl" :: decltorTags d ++
        (match init with | some i => initTags i | none => [])

private partial def declTags : cabs_declaration → List String
  | Declaration_base ats sp idecls =>
      "Declaration_base" :: attrsTags ats ++ specTags sp ++
        listTags idecls initDeclTags
  | Declaration_static_assert sa =>
      match sa with
      | Static_assert e _ => ["Declaration_static_assert", "Static_assert"] ++ exprTags e
  | Declaration_attribute ats => "Declaration_attribute" :: attrsTags ats

private partial def funDefTags : function_definition → List String
  | FunDef _ ats sp d stmt =>
      "FunDef" :: attrsTags ats ++ specTags sp ++ decltorTags d ++
        statementTags stmt

private partial def externTags : external_declaration → List String
  | EDecl_decl d => "EDecl_decl" :: declTags d
  | EDecl_func f => "EDecl_func" :: funDefTags f
  | _ => ["EDecl_other"]

private partial def statementTags : cabs_statement → List String
  | CabsStatement _ ats s =>
      "CabsStatement" :: attrsTags ats ++ stmtInnerTags s

private partial def stmtInnerTags : cabs_statement_ → List String
  | CabsSblock xs => "CabsSblock" :: listTags xs statementTags
  | CabsSdecl d => "CabsSdecl" :: declTags d
  | CabsSexpr e => "CabsSexpr" :: exprTags e
  | CabsSnull => ["CabsSnull"]
  | CabsSif c s1 s2 =>
      "CabsSif" :: exprTags c ++ statementTags s1 ++
        (match s2 with | some s => statementTags s | none => [])
  | CabsSwhile c s => "CabsSwhile" :: exprTags c ++ statementTags s
  | CabsSdo c s => "CabsSdo" :: exprTags c ++ statementTags s
  | CabsSfor clause cond upd s =>
      "CabsSfor" ::
        (match clause with
         | some (FC_expr e) => "FC_expr" :: exprTags e
         | some (FC_decl _ d) => "FC_decl" :: declTags d
         | none => []) ++
        (match cond with | some e => exprTags e | none => []) ++
        (match upd with | some e => exprTags e | none => []) ++
        statementTags s
  | CabsSreturn e =>
      "CabsSreturn" :: (match e with | some x => exprTags x | none => [])
  | CabsSbreak => ["CabsSbreak"]
  | CabsScontinue => ["CabsScontinue"]
  | CabsSswitch c s => "CabsSswitch" :: exprTags c ++ statementTags s
  | CabsScase e s => "CabsScase" :: exprTags e ++ statementTags s
  | CabsSdefault s => "CabsSdefault" :: statementTags s
  | CabsSgoto _ => ["CabsSgoto"]
  | CabsSlabel _ s => "CabsSlabel" :: statementTags s
  | CabsSpar xs => "CabsSpar" :: listTags xs statementTags
  | CabsSasm _ _ _ => ["CabsSasm"]
  | CabsScaseGNU a b s =>
      "CabsScaseGNU" :: exprTags a ++ exprTags b ++ statementTags s
  | CabsSmarker s => "CabsSmarker" :: statementTags s

private partial def exprTags : cabs_expression → List String
  | CabsExpression _ inner => "CabsExpression" :: exprInnerTags inner

private partial def exprInnerTags : cabs_expression_ → List String
  | CabsEident _ => ["CabsEident"]
  | CabsEconst c => "CabsEconst" :: constTags c
  | CabsEstring _ => ["CabsEstring"]
  | CabsEsubscript a b => "CabsEsubscript" :: exprTags a ++ exprTags b
  | CabsEcall f args _ => "CabsEcall" :: exprTags f ++ listTags args exprTags
  | CabsEmemberof e _ => "CabsEmemberof" :: exprTags e
  | CabsEmemberofptr e _ => "CabsEmemberofptr" :: exprTags e
  | CabsEpostincr e => "CabsEpostincr" :: exprTags e
  | CabsEpostdecr e => "CabsEpostdecr" :: exprTags e
  | CabsEpreincr e => "CabsEpreincr" :: exprTags e
  | CabsEpredecr e => "CabsEpredecr" :: exprTags e
  | CabsEunary op e => "CabsEunary" :: [unaryTag op] ++ exprTags e
  | CabsEsizeof_expr e => "CabsEsizeof_expr" :: exprTags e
  | CabsEsizeof_type ty => "CabsEsizeof_type" :: typeNameTags ty
  | CabsEalignof ty => "CabsEalignof" :: typeNameTags ty
  | CabsEcast ty e => "CabsEcast" :: typeNameTags ty ++ exprTags e
  | CabsEbinary op a b =>
      "CabsEbinary" :: [binaryTag op] ++ exprTags a ++ exprTags b
  | CabsEcond a b c => "CabsEcond" :: exprTags a ++ exprTags b ++ exprTags c
  | CabsEassign op a b =>
      "CabsEassign" :: [assignTag op] ++ exprTags a ++ exprTags b
  | CabsEcomma a b => "CabsEcomma" :: exprTags a ++ exprTags b
  | CabsEassert e => "CabsEassert" :: exprTags e
  | CabsEoffsetof ty _ => "CabsEoffsetof" :: typeNameTags ty
  | CabsEcompound ty elems =>
      "CabsEcompound" :: typeNameTags ty ++
        listTags elems (fun p => initTags p.2)
  | other => ["CabsEother"]

private partial def constTags : cabs_constant → List String
  | CabsInteger_const _ => ["CabsInteger_const"]
  | CabsFloating_const _ => ["CabsFloating_const"]
  | CabsCharacter_const _ => ["CabsCharacter_const"]

end

private def bump (acc : List (String × Nat)) (tag : String) :
    List (String × Nat) :=
  match acc.find? (fun p => p.1 == tag) with
  | some _ => acc.map (fun p => if p.1 == tag then (p.1, p.2 + 1) else p)
  | none => (tag, 1) :: acc

private def countTag (acc : List (String × Nat)) (tag : String) : Nat :=
  match acc.find? (fun p => p.1 == tag) with
  | some p => p.2
  | none => 0

private def insertStr (x : String) : List String → List String
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else y :: insertStr x ys

private def sortStrs : List String → List String
  | [] => []
  | x :: xs => insertStr x (sortStrs xs)

private def topTag : external_declaration → String
  | EDecl_decl _ => "EDecl_decl"
  | EDecl_func _ => "EDecl_func"
  | _ => "EDecl_other"

end Probe

open Probe

def main (args : List String) : IO Unit := do
  match args with
  | mode :: file :: inputPath :: _ =>
      let src ← IO.FS.readFile file
      match Sealean.C.Frontend.Parser.parseUnit inputPath src with
      | .error e =>
          IO.println s!"error={e.construct} file={e.file} line={e.line}"
          IO.Process.exit 1
      | .ok (TUnit decls) =>
          IO.println s!"decls={decls.length}"
          match decls with
          | [] =>
              IO.println "first=none"
              IO.println "last=none"
          | first :: _ =>
              IO.println s!"first={topTag first}"
              IO.println s!"last={topTag decls.getLast!}"
          if mode = "decls" then
            let rec go (i : Nat) : List external_declaration → IO Unit
              | [] => pure ()
              | d :: ds => do
                  IO.println s!"decl {i} {topTag d}"
                  go (i + 1) ds
            go 0 decls
          let tags := "TUnit" :: decls.flatMap externTags
          let hist := tags.foldl bump []
          for tag in sortStrs (hist.map (fun p => p.1)) do
            IO.println s!"{tag} {countTag hist tag}"
  | _ =>
      IO.println "usage: Probe <decls|unit> <preprocessed-file> <input-path>"
      IO.Process.exit 2
