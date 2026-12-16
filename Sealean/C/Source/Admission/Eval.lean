/-
Expression evaluation for the whole-program executor.

Every `TExpr` constructor has one rule here. The side that touches statements —
calls and GNU statement expressions — is reached through `Hooks`, so the
expression machine and the statement machine stay total and mutually
recursive without a module cycle: a call classifies its callee (a designator's
spelling, or the value of a function-pointer expression) and hands it to the
executor's dispatch; a statement expression hands its statement list to the
executor and takes back the last expression statement's value.

Values are `Val`: a canonical fixed-width integer, a pointer, or the undefined
value. An aggregate-typed expression denotes its object's address, which is the
representation every aggregate operation here uses (member selection, compound
literals, aggregate assignment and aggregate initialisation all work on
addresses). `sizeof` never evaluates its operand: its result is the operand
type's packed size.

Conversions are C's assignment and argument conversions at the admitted
vocabulary: integers normalise to the target width, a pointer converts to any
pointer, a null integer constant converts to a null pointer, `void` discards,
and an aggregate or function target accepts its address. Integer/pointer
punning is refused, as the object model refuses it.

The errno cell is ordinary memory here: `*__errno_location()` is a load or a
store at R3's reserved block. The executor's extern step is what ties that cell
to `World.errno`.
-/
import Sealean.C.Source.Admission.State

namespace Sealean.C.Source.Admission

open Sealean Sealean.C.Obj

/-! ## Types as arithmetic types -/

-- A structurally recursive projection from admitted C types to object-model
-- types, matching `CTy.toOTy?` and reducible in the kernel.
mutual
def ctyToOTyList : List CTy → Option (List OTy)
  | [] => some []
  | t :: ts =>
      match ctyToOTy? t, ctyToOTyList ts with
      | some a, some as => some (a :: as)
      | _, _ => none

def ctyToOTy? : CTy → Option OTy
  | .void => some .void
  | .i8 => some .i8
  | .u8 => some .u8
  | .i16 => some .i16
  | .u16 => some .u16
  | .i32 => some .i32
  | .u32 => some .u32
  | .i64 => some .i64
  | .u64 => some .u64
  | .ptr t =>
      match ctyToOTy? t with
      | some u => some (.ptr u)
      | none => some (.ptr .void)
  | .array t n => (ctyToOTy? t).map (fun u => .array u n)
  | .record name size align => some (.record name size align)
  | .opaque _ => none
  | .enum name base => (ctyToOTy? base).map (fun b => .enum name b)
  | .func ret params variadic =>
      match ctyToOTy? ret, ctyToOTyList params with
      | some r, some ps => some (.func r ps variadic)
      | _, _ => none
end

namespace CTy

/-- The arithmetic type of a C type: an enum is its base, a pointer is the
pointer chunk's `Ty`, and an aggregate is not an arithmetic type. -/
def toTy : CTy → Ty
  | .void => .void
  | .i8 => .i8
  | .u8 => .u8
  | .i16 => .i16
  | .u16 => .u16
  | .i32 => .i32
  | .u32 => .u32
  | .i64 => .i64
  | .u64 => .u64
  | .ptr _ => .ptr .void
  | .array t n => .array t.toTy n
  | .record name size align => .struct name size align
  | .opaque _ => .void
  | .enum _ base => base.toTy
  | .func _ _ _ => .ptr .void

/-- An integer type's width in bits; an enum through its base. -/
def intWidth? : CTy → Option Nat
  | .i8 | .u8 => some 8
  | .i16 | .u16 => some 16
  | .i32 | .u32 => some 32
  | .i64 | .u64 => some 64
  | .enum _ base => intWidth? base
  | _ => none

/-- The mathematical integer a canonical word denotes under the type: signed
types sign-extend, unsigned types leave the canonical word. -/
def interpret (t : CTy) (x : Int) : Int :=
  match t.intWidth? with
  | some w => if t.isUnsigned then Val.normalize w x else Val.signedValue w x
  | none => x

/-- C's assignment conversion to a type: integers normalise, a pointer is kept
(a null integer constant becomes the null pointer), `void` discards, an
aggregate or function target keeps the value's address, and an undefined value
propagates so a later use faults. -/
def convert (to : CTy) (v : Val) : Except Fault Val :=
  match to.intWidth? with
  | some w =>
      match v with
      | .int x => .ok (.int (Val.normalize w x))
      | .undef => .ok .undef
      | .ptr _ _ => .error .invalidCast
  | none =>
      match to, v with
      | .void, _ => .ok .undef
      | .ptr _, .ptr _ _ => .ok v
      | .ptr _, .int 0 => .ok .null
      | .ptr _, .int _ => .error .invalidCast
      | .record _ _ _, .ptr _ _ => .ok v
      | .opaque _, .ptr _ _ => .ok v
      | .array _ _, .ptr _ _ => .ok v
      | .func _ _ _, .ptr _ _ => .ok v
      | _, .undef => .ok .undef
      | _, _ => .error .invalidCast

/-- Convert from a source type to a target type: interpret the source value
under its own type (signed sources sign-extend), then normalize to the target. -/
def convertFrom («from» to : CTy) (v : Val) : Except Fault Val :=
  match to.intWidth? with
  | some w =>
      match v with
      | .int x => .ok (.int (Val.normalize w («from».interpret x)))
      | .undef => .ok .undef
      | .ptr _ _ => .error .invalidCast
  | none => convert to v

theorem convertFrom_i32_i64_neg_one :
    CTy.convertFrom .i32 .i64 (.int (Val.normalize 32 (-1))) =
      .ok (.int (Val.normalize 64 (-1))) := by
  rfl

end CTy

/-! ## Operator correspondence -/

/-- The arithmetic operation of a binary operator. -/
def arithOpOf : TBOp → Option Val.ArithOp
  | .mul => some .mul
  | .div => some .div
  | .mod => some .mod
  | .add => some .add
  | .sub => some .sub
  | .shl => some .shl
  | .shr => some .shr
  | .band => some .band
  | .bxor => some .bxor
  | .bor => some .bor
  | _ => none

/-- The comparison operation of a binary operator. -/
def cmpOpOf : TBOp → Option Val.CmpOp
  | .eq => some .eq
  | .ne => some .ne
  | .lt => some .lt
  | .le => some .le
  | .gt => some .gt
  | .ge => some .ge
  | _ => none

/-- The binary operation of a compound assignment. -/
def compoundBinOp : TAssignOp → TBOp
  | .assign => .add
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .mod => .mod
  | .shl => .shl
  | .shr => .shr
  | .band => .band
  | .bxor => .bxor
  | .bor => .bor

/-! ## Lvalues and memory accesses -/

/-- An lvalue: the object bytes it denotes, its type, and, for a bitfield, the
bit offset inside the addressed byte and the field width. -/
structure LValue where
  ref : Ref
  ty : CTy
  bit : Option (Nat × Nat) := none
deriving Repr

/-- The object bytes `n` long at `src`, copied to `dst`. An undefined source
byte faults `uninitializedRead`. -/
def copyRefObj (obj : ObjMem) (src dst : Ref) (n : Nat) : Except Fault ObjMem :=
  match byteView obj src n with
  | .error f => .error f
  | .ok cells => storeBytes obj dst cells

/-- Write `n` zero bytes at a reference. -/
def zeroRefObj (obj : ObjMem) (r : Ref) (n : Nat) : Except Fault ObjMem :=
  storeBytes obj r (List.replicate n (.byte 0))

/-- Store a value at a reference of a type: a scalar through its chunk, an
aggregate by copying the source object's bytes. -/
def storeAtObj (obj : ObjMem) (r : Ref) (ty : CTy) (v : Val) : Except Fault ObjMem :=
  if ty.isScalar then
    match ctyToOTy? ty with
    | some t => storeScalar obj r t v
    | none => .error .badChunk
  else
    match v with
    | .ptr b o => copyRefObj obj { block := b, off := o } r ty.sizeOf
    | _ => .error .undefinedValue

/-- Read an lvalue: a bitfield through the byte read-modify-write, a scalar
through its chunk, an aggregate as its address. -/
def readLValue (lv : LValue) : EvalM Val := do
  let st ← EvalM.get
  match lv.bit with
  | some (bit, w) =>
      match loadBit st.obj lv.ref.block lv.ref.off bit w with
      | .error f => EvalM.fail f
      | .ok n => match CTy.convert lv.ty (.int (n : Int)) with
          | .error f => EvalM.fail f
          | .ok v => EvalM.pure v
  | none =>
      if lv.ty.isScalar then
        match ctyToOTy? lv.ty with
        | some t =>
            match loadScalar st.obj lv.ref t with
            | .error f => EvalM.fail f
            | .ok v => EvalM.pure v
        | none => EvalM.fail .badChunk
      else
        EvalM.pure (.ptr lv.ref.block lv.ref.off)

/-- Write an lvalue: a bitfield through the byte read-modify-write, a scalar
through its chunk, an aggregate by copying the source object's bytes. -/
def writeLValue (lv : LValue) (v : Val) : EvalM Unit := do
  let st ← EvalM.get
  match lv.bit with
  | some (bit, w) =>
      match v with
      | .int x =>
          match storeBit st.obj lv.ref.block lv.ref.off bit w x.toNat with
          | .error f => EvalM.fail f
          | .ok obj => EvalM.set (st.setObj obj)
      | _ => EvalM.fail .undefinedValue
  | none =>
      if lv.ty.isScalar then
        match ctyToOTy? lv.ty with
        | some t =>
            match storeScalar st.obj lv.ref t v with
            | .error f => EvalM.fail f
            | .ok obj => EvalM.set (st.setObj obj)
        | none => EvalM.fail .badChunk
      else
        match v with
        | .ptr b o =>
            match copyRefObj st.obj { block := b, off := o } lv.ref lv.ty.sizeOf with
            | .error f => EvalM.fail f
            | .ok obj => EvalM.set (st.setObj obj)
        | _ => EvalM.fail .undefinedValue

/-- The value of a scalar reference, or its address for an aggregate. -/
def readRef (r : Ref) (ty : CTy) : EvalM Val :=
  readLValue { ref := r, ty := ty, bit := none }

/-- A C truth value. -/
def truthyM (v : Val) : EvalM Bool :=
  match Val.truthy v with
  | .error f => EvalM.fail f
  | .ok b => EvalM.pure b

/-- A conversion as a monadic step. -/
def convertM (to : CTy) (v : Val) : EvalM Val :=
  match CTy.convert to v with
  | .error f => EvalM.fail f
  | .ok v' => EvalM.pure v'

/-! ## Binary operators -/

/-- Pointer arithmetic: add `k` elements of the pointer's target type. -/
def ptrStep (obj : ObjMem) (p : Val) (k : Int) (target : CTy) : Except Fault Val :=
  Mem.ptrAdd obj.mem p (k * (target.sizeOf : Int))

/-- The difference of two pointers in the same live object, in elements. -/
def ptrDiff (obj : ObjMem) (ty : CTy) (ta : CTy) (a b : Val) : Except Fault Val :=
  let step : Int := match ta.target? with
    | some t => (max 1 t.sizeOf : Int)
    | none => 1
  match a, b with
  | .ptr ba oa, .ptr bb ob =>
      if ba = bb then
        match obj.mem.block? ba with
        | some blk =>
            if oa ≤ blk.size && ob ≤ blk.size then
              CTy.convert ty (.int (((oa : Int) - (ob : Int)).tdiv step))
            else .error .undefinedValue
        | none => .error .invalidPointer
      else .error .undefinedValue
  | _, _ => .error .undefinedValue

/-- Pointer comparison: equality on the address, ordering inside one live
object. Comparing unrelated objects is undefined. -/
def ptrCompare (obj : ObjMem) (op : TBOp) (a b : Val) : Except Fault Val :=
  let bit (x : Bool) : Val := .int (if x then 1 else 0)
  match a, b with
  | .ptr ba oa, .ptr bb ob =>
      match op with
      | .eq => .ok (bit (ba = bb && oa = ob))
      | .ne => .ok (bit (¬ (ba = bb && oa = ob)))
      | _ =>
          if ba = bb then
            match obj.mem.block? ba with
            | some blk =>
                if oa ≤ blk.size && ob ≤ blk.size then
                  .ok (bit (match op with
                    | .lt => oa < ob
                    | .le => oa ≤ ob
                    | .gt => oa > ob
                    | .ge => oa ≥ ob
                    | _ => false))
                else .error .undefinedValue
            | none => .error .invalidPointer
          else .error .undefinedValue
  | .ptr ba oa, .int 0 =>
      match op with
      | .eq => .ok (bit (ba = 0 && oa = 0))
      | .ne => .ok (bit (¬ (ba = 0 && oa = 0)))
      | _ => .error .undefinedValue
  | .int 0, .ptr bb ob =>
      match op with
      | .eq => .ok (bit (bb = 0 && ob = 0))
      | .ne => .ok (bit (¬ (bb = 0 && ob = 0)))
      | _ => .error .undefinedValue
  | _, _ => .error .undefinedValue

/-- One binary operation at the result type `ty`, over operands of static types
`ta` and `tb`. -/
def applyBin (obj : ObjMem) (op : TBOp) (ty ta tb : CTy) (a b : Val) :
    Except Fault Val :=
  match op with
  | .and | .or => .error .undefinedValue
  | .add | .sub =>
      if ta.isPointer ∧ tb.isInteger then
        match a, b with
        | .ptr blk off, .int k =>
            match ta with
            | .ptr t =>
                let d := if op = .add then k * (t.sizeOf : Int)
                         else -(k * (t.sizeOf : Int))
                Mem.ptrAdd obj.mem (.ptr blk off) d
            | _ => .error .undefinedValue
        | _, _ => .error .undefinedValue
      else if ta.isInteger ∧ tb.isPointer ∧ op = .add then
        match a, b with
        | .int k, .ptr blk off =>
            match tb with
            | .ptr t => ptrStep obj (.ptr blk off) k t
            | _ => .error .undefinedValue
        | _, _ => .error .undefinedValue
      else if ta.isPointer ∧ tb.isPointer ∧ op = .sub then
        ptrDiff obj ty ta a b
      else
        match arithOpOf op with
        | none => .error .undefinedValue
        | some o =>
            match CTy.convert ty a, CTy.convert ty b with
            | .ok a', .ok b' => Val.arith ty.toTy o a' b'
            | .error f, _ => .error f
            | _, .error f => .error f
  | .lt | .gt | .le | .ge | .eq | .ne =>
      if ta.isPointer ∨ tb.isPointer then ptrCompare obj op a b
      else
        let cmpTy := CTy.commonArith ta.decay tb.decay
        match cmpOpOf op with
        | none => .error .undefinedValue
        | some o =>
            match CTy.convertFrom ta.decay cmpTy a, CTy.convertFrom tb.decay cmpTy b with
            | .ok a', .ok b' => Val.compare cmpTy.toTy o a' b'
            | .error f, _ => .error f
            | _, .error f => .error f
  | _ =>
      match arithOpOf op with
      | none => .error .undefinedValue
      | some o =>
          match CTy.convert ty a, CTy.convert ty b with
          | .ok a', .ok b' => Val.arith ty.toTy o a' b'
          | .error f, _ => .error f
          | _, .error f => .error f

theorem applyBin_eq_i64_i32_neg_one (obj : ObjMem) :
    applyBin obj .eq .i32 .i64 .i32
      (.int (Val.normalize 64 (-1))) (.int (Val.normalize 32 (-1))) =
      .ok (.int 1) := by
  rfl

/-- Increment or decrement an object of type `ty` by one element or unit: a
pointer by its target's size, an integer by one at its own type. -/
def stepValue (st : WState) (ty : CTy) (v : Val) (k : Int) : Except Fault Val :=
  match ty with
  | .ptr t => ptrStep st.obj v k t
  | _ => Val.arith ty.toTy (if k < 0 then .sub else .add) v (.int 1)

/-! ## Evaluation -/

/-- The mutually recursive evaluation operations at one fuel level. -/
private structure EvalFns where
  expr : TExpr → EvalM Val
  lvalue : TExpr → EvalM LValue
  args : List TExpr → EvalM (List Val)
  into : Ref → CTy → TInit → EvalM Unit
  items : Ref → CTy → List TInit → EvalM Unit
  array : Ref → CTy → Nat → List TInit → EvalM Unit
  fields : Ref → List FieldSlot → List TInit → EvalM Unit

/-- The family of evaluation operations with `fuel` levels available. It is
built with the primitive `Nat.rec` recursor, so kernel reduction does not
materialise the course-of-values structure of `Nat.brecOn`. -/
private def evalFnsAt (ctx : ExecCtx) (h : Hooks) (fuel : Nat) : EvalFns :=
  Nat.rec (motive := fun _ => EvalFns)
    { expr := fun _ => EvalM.fail .undefinedValue
      lvalue := fun _ => EvalM.fail .undefinedValue
      args := fun _ => EvalM.fail .undefinedValue
      into := fun _ _ _ => EvalM.fail .undefinedValue
      items := fun _ _ _ => EvalM.fail .undefinedValue
      array := fun _ _ _ _ => EvalM.fail .undefinedValue
      fields := fun _ _ _ => EvalM.fail .undefinedValue }
    (fun fuel prev =>
      { expr := fun e =>
          match e with
          | .ident name kind ty =>
              match kind with
              | .local => do
                  let st ← EvalM.get
                  match st.frames.head? with
                  | none => EvalM.fail .unboundVariable
                  | some f =>
                      match f.local? name with
                      | none => EvalM.fail .unboundVariable
                      | some lv => readRef { block := f.block, off := lv.off } ty
              | .global => do
                  let st ← EvalM.get
                  match st.currentUnit with
                  | none => EvalM.fail .undefinedValue
                  | some u =>
                      match st.globalOf? u name with
                      | some g => readRef { block := g.block, off := g.off } ty
                      | none => EvalM.pure (.ptr libObjectBlockBase 0)
              | .func => do
                  let st ← EvalM.get
                  match st.currentUnit with
                  | none => EvalM.fail .undefinedValue
                  | some u =>
                      match ctx.funcOf? u name with
                      | some f => EvalM.pure f.addr
                      | none => EvalM.fail .invalidPointer
              | .libFunc => EvalM.pure (.ptr libFuncBlockBase 0)
              | .enumConst => do
                  let st ← EvalM.get
                  match ctx.enumValue? st.currentUnit name with
                  | some v => convertM ty (.int v)
                  | none => EvalM.fail .undefinedValue
          | .intConst v ty => convertM ty (.int v)
          | .strLit idx _ => do
              let st ← EvalM.get
              match ctx.stringBytes? st.currentUnit idx with
              | none => EvalM.fail .undefinedValue
              | some bytes =>
                  match st.stringBlock? bytes with
                  | some b => EvalM.pure (.ptr b 0)
                  | none => EvalM.fail .undefinedValue
          | .generic selected _ => prev.expr selected
          | .subscript base idx ty => do
              let lv ← prev.lvalue (.subscript base idx ty)
              readLValue lv
          | .call callee args kind ty =>
              match kind with
              | .direct =>
                  match callee with
                  | .ident name k _ => do
                      let vs ← prev.args args
                      h.call fuel (.direct name (k == .libFunc)) vs ty
                  | _ => EvalM.fail .undefinedValue
              | .indirect => do
                  let cv ← prev.expr callee
                  let vs ← prev.args args
                  h.call fuel (.indirect cv) vs ty
          | .member base record field offset bitOffset bitWidth ty =>
              match bitOffset, bitWidth with
              | some bit, some w => do
                  let p ← prev.expr base
                  let st ← EvalM.get
                  match p with
                  | .ptr b o =>
                      match loadBit st.obj b (o + offset + bit / 8) (bit % 8) w with
                      | .error f => EvalM.fail f
                      | .ok n => convertM ty (.int (n : Int))
                  | _ => EvalM.fail .undefinedValue
              | _, _ => do
                  let lv ← prev.lvalue
                    (.member base record field offset bitOffset bitWidth ty)
                  readLValue lv
          | .memberPtr base record field offset bitOffset bitWidth ty =>
              match bitOffset, bitWidth with
              | some bit, some w => do
                  let p ← prev.expr base
                  let st ← EvalM.get
                  match p with
                  | .ptr b o =>
                      match loadBit st.obj b (o + offset + bit / 8) (bit % 8) w with
                      | .error f => EvalM.fail f
                      | .ok n => convertM ty (.int (n : Int))
                  | _ => EvalM.fail .undefinedValue
              | _, _ => do
                  let lv ← prev.lvalue
                    (.memberPtr base record field offset bitOffset bitWidth ty)
                  readLValue lv
          | .postIncr e ty => do
              let lv ← prev.lvalue e
              let old ← readLValue lv
              let st ← EvalM.get
              match stepValue st lv.ty old 1 with
              | .error f => EvalM.fail f
              | .ok new => do
                  writeLValue lv new
                  convertM ty old
          | .postDecr e ty => do
              let lv ← prev.lvalue e
              let old ← readLValue lv
              let st ← EvalM.get
              match stepValue st lv.ty old (-1) with
              | .error f => EvalM.fail f
              | .ok new => do
                  writeLValue lv new
                  convertM ty old
          | .compound ty inits => do
              let st ← EvalM.get
              let extent := match ty with
                | .array elem 0 => max 1 (inits.length * elem.sizeOf)
                | _ => max 1 ty.sizeOf
              let r := Mem.alloc st.obj.mem extent
              EvalM.set (st.setObj { st.obj with mem := r.1 })
              prev.into { block := r.2, off := 0 } ty (.list inits)
              -- A scalar compound literal is an lvalue converted to its stored value;
              -- an aggregate compound literal is represented by the object's address.
              if ty.isScalar then
                readRef { block := r.2, off := 0 } ty
              else
                EvalM.pure (.ptr r.2 0)
          | .unary op e ty =>
              match op with
              | .address =>
                  match e with
                  | .ident name .func _ => do
                      let st ← EvalM.get
                      match st.currentUnit with
                      | none => EvalM.fail .undefinedValue
                      | some u =>
                          match ctx.funcOf? u name with
                          | some f => EvalM.pure f.addr
                          | none => EvalM.fail .invalidPointer
                  | .ident _ .libFunc _ => EvalM.pure (.ptr libFuncBlockBase 0)
                  | _ => do
                      let lv ← prev.lvalue e
                      match lv.bit with
                      | some _ => EvalM.fail .badChunk
                      | none => EvalM.pure (.ptr lv.ref.block lv.ref.off)
              | .indirection => do
                  let p ← prev.expr e
                  match p with
                  | .ptr b o => readRef { block := b, off := o } ty
                  | _ => EvalM.fail .undefinedValue
              | .plus => do
                  let v ← prev.expr e
                  convertM ty v
              | .minus => do
                  let v ← prev.expr e
                  let v' ← convertM ty v
                  match Val.unary ty.toTy .neg v' with
                  | .error f => EvalM.fail f
                  | .ok r => EvalM.pure r
              | .not => do
                  let v ← prev.expr e
                  let b ← truthyM v
                  convertM ty (.int (if b then 0 else 1))
              | .bnot => do
                  let v ← prev.expr e
                  let v' ← convertM ty v
                  match Val.unary ty.toTy .bitNot v' with
                  | .error f => EvalM.fail f
                  | .ok r => EvalM.pure r
          | .sizeofType operand => EvalM.pure (.int (operand.sizeOf : Int))
          | .sizeofExpr _ operandTy => EvalM.pure (.int (operandTy.sizeOf : Int))
          | .cast to e => do
              let v ← prev.expr e
              convertM to v
          | .binary op lhs rhs ty => do
              let a ← prev.expr lhs
              match op with
              | .and => do
                  let a' ← truthyM a
                  if a' then do
                    let b ← prev.expr rhs
                    let b' ← truthyM b
                    convertM ty (.int (if b' then 1 else 0))
                  else convertM ty (.int 0)
              | .or => do
                  let a' ← truthyM a
                  if a' then convertM ty (.int 1)
                  else do
                    let b ← prev.expr rhs
                    let b' ← truthyM b
                    convertM ty (.int (if b' then 1 else 0))
              | _ => do
                  let b ← prev.expr rhs
                  let st ← EvalM.get
                  match applyBin st.obj op ty lhs.ty rhs.ty a b with
                  | .error f => EvalM.fail f
                  | .ok v => EvalM.pure v
          | .cond c a b ty => do
              let cv ← prev.expr c
              let t ← truthyM cv
              let v ← if t then prev.expr a else prev.expr b
              convertM ty v
          | .condGNU c b ty => do
              let cv ← prev.expr c
              let t ← truthyM cv
              if t then convertM ty cv else do
                let v ← prev.expr b
                convertM ty v
          | .assign op lhs rhs ty => do
              let lv ← prev.lvalue lhs
              if op = .assign then do
                let v ← prev.expr rhs
                let v' ← convertM lv.ty v
                writeLValue lv v'
                convertM ty v'
              else do
                let old ← readLValue lv
                let v ← prev.expr rhs
                let st ← EvalM.get
                match applyBin st.obj (compoundBinOp op) lv.ty lv.ty rhs.ty old v with
                | .error f => EvalM.fail f
                | .ok new => do
                    let new' ← convertM lv.ty new
                    writeLValue lv new'
                    convertM ty new'
          | .comma lhs rhs ty => do
              let _ ← prev.expr lhs
              let v ← prev.expr rhs
              convertM ty v
          | .stmtExpr body value ty => do
              let last ← h.block fuel body
              match value with
              | some _ =>
                  match last with
                  | some v => convertM ty v
                  | none => EvalM.fail .undefinedValue
              | none => EvalM.pure .undef
        lvalue := fun e =>
          match e with
          | .ident name .local ty => do
              let st ← EvalM.get
              match st.frames.head? with
              | none => EvalM.fail .unboundVariable
              | some f =>
                  match f.local? name with
                  | none => EvalM.fail .unboundVariable
                  | some lv =>
                      EvalM.pure { ref := { block := f.block, off := lv.off }, ty := ty, bit := none }
          | .ident name .global ty => do
              let st ← EvalM.get
              match st.currentUnit with
              | none => EvalM.fail .undefinedValue
              | some u =>
                  match st.globalOf? u name with
                  | some g =>
                      EvalM.pure { ref := { block := g.block, off := g.off }, ty := ty, bit := none }
                  | none => EvalM.fail .invalidPointer
          | .subscript base idx ty => do
              let p ← prev.expr base
              let k ← prev.expr idx
              match p, k with
              | .ptr b o, .int i => do
                  let st ← EvalM.get
                  match Mem.ptrAdd st.obj.mem (.ptr b o) (i * (ty.sizeOf : Int)) with
                  | .error f => EvalM.fail f
                  | .ok (.ptr b' o') =>
                      EvalM.pure { ref := { block := b', off := o' }, ty := ty, bit := none }
                  | .ok _ => EvalM.fail .undefinedValue
              | _, _ => EvalM.fail .undefinedValue
          | .member base _ _ offset bitOffset bitWidth ty => do
              let p ← prev.expr base
              match p, bitOffset, bitWidth with
              | .ptr b o, some bit, some w =>
                  EvalM.pure { ref := { block := b, off := o + offset + bit / 8 },
                               ty := ty, bit := some (bit % 8, w) }
              | .ptr b o, _, _ =>
                  EvalM.pure { ref := { block := b, off := o + offset }, ty := ty, bit := none }
              | _, _, _ => EvalM.fail .undefinedValue
          | .memberPtr base _ _ offset bitOffset bitWidth ty => do
              let p ← prev.expr base
              match p, bitOffset, bitWidth with
              | .ptr b o, some bit, some w =>
                  EvalM.pure { ref := { block := b, off := o + offset + bit / 8 },
                               ty := ty, bit := some (bit % 8, w) }
              | .ptr b o, _, _ =>
                  EvalM.pure { ref := { block := b, off := o + offset }, ty := ty, bit := none }
              | _, _, _ => EvalM.fail .undefinedValue
          | .unary .indirection e ty => do
              let p ← prev.expr e
              match p with
              | .ptr b o => EvalM.pure { ref := { block := b, off := o }, ty := ty, bit := none }
              | _ => EvalM.fail .undefinedValue
          | .compound ty inits => do
              let st ← EvalM.get
              let extent := match ty with
                | .array elem 0 => max 1 (inits.length * elem.sizeOf)
                | _ => max 1 ty.sizeOf
              let r := Mem.alloc st.obj.mem extent
              EvalM.set (st.setObj { st.obj with mem := r.1 })
              prev.into { block := r.2, off := 0 } ty (.list inits)
              EvalM.pure { ref := { block := r.2, off := 0 }, ty := ty, bit := none }
          | _ => EvalM.fail .undefinedValue
        args := fun es =>
          match es with
          | [] => EvalM.pure []
          | a :: rest => do
              let v ← prev.expr a
              let vs ← prev.args rest
              EvalM.pure (v :: vs)
        into := fun r ty init =>
          match init with
          | .expr e =>
              match ty, e with
              | .array .i8 _, .strLit idx _ => do
                  let st ← EvalM.get
                  let bytes := (ctx.stringBytes? st.currentUnit idx).getD []
                  let extent := ctx.initExtent st.currentUnit ty (some (.expr e))
                  let cells := bytes.map (fun b => MemVal.byte (UInt8.ofNat b)) ++ [MemVal.byte 0]
                  match zeroRefObj st.obj r extent with
                  | .error f => EvalM.fail f
                  | .ok obj =>
                      match storeBytes obj r (cells.take extent) with
                      | .error f => EvalM.fail f
                      | .ok obj' => EvalM.set (st.setObj obj')
              | _, _ => do
                  let v ← prev.expr e
                  let v' ← convertM ty v
                  writeLValue { ref := r, ty := ty, bit := none } v'
          | .list items => do
              let st ← EvalM.get
              let extent := match ty with
                | .array elem 0 => max 1 (items.length * elem.sizeOf)
                | _ => ty.sizeOf
              match zeroRefObj st.obj r extent with
              | .error f => EvalM.fail f
              | .ok obj => do
                  EvalM.set (st.setObj obj)
                  prev.items r ty items
        items := fun r ty items =>
          match ty with
          | .array elem _ => prev.array r elem 0 items
          | .record tag _ _ => do
              let st ← EvalM.get
              match ctx.fieldsOf? st.currentUnit tag with
              | some fs => prev.fields r fs items
              | none => EvalM.fail .badChunk
          | .opaque _ => EvalM.fail .badChunk
          | t =>
              match items with
              | [] => EvalM.pure ()
              | [i] => prev.into r t i
              | _ => EvalM.fail .undefinedValue
        array := fun r elem i items =>
          match items with
          | [] => EvalM.pure ()
          | x :: rest => do
              prev.into { block := r.block, off := r.off + i * elem.sizeOf } elem x
              prev.array r elem (i + 1) rest
        fields := fun r fs items =>
          match fs, items with
          | _, [] => EvalM.pure ()
          | [], _ => EvalM.fail .undefinedValue
          | f :: frest, x :: rest => do
              match f.bitWidth, f.bitOffset with
              | some w, some bit => do
                  match x with
                  | .expr e => do
                      let v ← prev.expr e
                      let v' ← convertM f.ty v
                      match v' with
                      | .int k =>
                          writeLValue
                            { ref := { block := r.block, off := r.off + f.offset + bit / 8 },
                              ty := f.ty, bit := some (bit % 8, w) }
                            (.int k)
                      | _ => EvalM.fail .undefinedValue
                  | .list _ => EvalM.fail .undefinedValue
              | _, _ => do
                  prev.into { block := r.block, off := r.off + f.offset } f.ty x
              prev.fields r frest rest })
    fuel

/-- Evaluate an expression against the state, consuming one unit of fuel per
node. -/
def evalExpr (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (e : TExpr) : EvalM Val :=
  (evalFnsAt ctx h fuel).expr e

/-- Evaluate an expression as an lvalue. -/
def evalLValue (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (e : TExpr) : EvalM LValue :=
  (evalFnsAt ctx h fuel).lvalue e

/-- Evaluate an argument list left to right. -/
def evalArgs (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (args : List TExpr) :
    EvalM (List Val) :=
  (evalFnsAt ctx h fuel).args args

/-- Initialise the object at `r` of type `ty` from a typed initializer. -/
def initInto (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (r : Ref) (ty : CTy)
    (init : TInit) : EvalM Unit :=
  (evalFnsAt ctx h fuel).into r ty init

/-- Write an initializer list positionally into an aggregate. -/
def initItems (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (r : Ref) (ty : CTy)
    (items : List TInit) : EvalM Unit :=
  (evalFnsAt ctx h fuel).items r ty items

/-- Write an array initializer element by element. -/
def initArray (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (r : Ref) (elem : CTy)
    (i : Nat) (items : List TInit) : EvalM Unit :=
  (evalFnsAt ctx h fuel).array r elem i items

/-- Write a record initializer member by member, in declaration order. -/
def initFields (ctx : ExecCtx) (h : Hooks) (fuel : Nat) (r : Ref)
    (fs : List FieldSlot) (items : List TInit) : EvalM Unit :=
  (evalFnsAt ctx h fuel).fields r fs items

end Sealean.C.Source.Admission
