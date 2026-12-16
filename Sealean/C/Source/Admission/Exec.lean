/-
Statement execution for the whole-program executor.

A function body is compiled once into a flat instruction list: labels are
resolved to program counters, `if`/`while`/`do`/`for` become conditional and
unconditional jumps, `break` and `continue` become jumps to the innermost
enclosing loop's or switch's exit and continuation labels, and a `switch`
becomes one dispatch instruction whose case table names the pc of each case
label. The machine is a program counter over that list, so `goto` is an
ordinary jump: the label table is the function's, and jumping out of (or into)
a block re-establishes the target label's lexical scope depth, which is the
depth its `mark` recorded at compile time.

Scope discipline. The frame holds a list of visible local bindings and a bump
cursor. `enterScope` saves both; `exitScope` restores them. A `goto` (and a
`break`/`continue`, compiled the same way) sets the dynamic scope depth to the
target's lexical depth: it pops saved scopes when jumping out and pushes empty
ones when jumping in, so the binding list stays consistent either way.

Calls. A direct call to a project function resolves through the link table with
static linkage read from the calling unit; an indirect call looks the callee's
address up in the function address table, and an address outside it (a library
function designator, an NSS plugin, a `dlsym` result) faults
`invalidPointer`. A direct call to a library signature evaluates its arguments
and dispatches through the extern oracle; the C prototype's parameter kinds are
applied first, then the row adapter's shape. Around that call the errno cell is
materialised: the cell's current value becomes `World.errno`, and the world the
oracle returns has its errno written back into the cell before the C code
resumes.
-/
import Sealean.C.Source.Admission.Eval

namespace Sealean.C.Source.Admission

open Sealean Sealean.C.Obj

/-! ## Instructions -/

/-- A resolved instruction. `goto` carries the lexical scope depth its target
label had; the machine sets the dynamic depth before jumping. -/
inductive Instr where
  | nop
  | eval (e : TExpr)
  | decl (name : String) (ty : CTy) (init : Option TInit)
  | enterScope
  | exitScope
  | setScope (depth : Nat)
  | jumpTo (pc : Nat)
  | goto (depth : Nat) (pc : Nat)
  | jumpIfFalse (e : TExpr) (pc : Nat)
  | jumpIfTrue (e : TExpr) (pc : Nat)
  | jumpSwitch (e : TExpr) (cases : List (Int × Nat × Nat))
      (dflt : Option (Nat × Nat)) (endPc endDepth : Nat)
  | ret (e : Option TExpr)

/-- A symbolic instruction, before labels are resolved. -/
inductive RawInstr where
  | nop
  | eval (e : TExpr)
  | decl (name : String) (ty : CTy) (init : Option TInit)
  | enterScope
  | exitScope
  | jump (label : String)
  | jumpIfFalse (e : TExpr) (label : String)
  | jumpIfTrue (e : TExpr) (label : String)
  | jumpSwitch (e : TExpr) (cases : List (Int × String))
      (dflt : Option String) (endLabel : String)
  | ret (e : Option TExpr)
  | mark (label : String) (depth : Nat)

/-- The compiler's state: the fresh-label counter, the enclosing loop and
switch exit/continuation labels, the open switch frames and the lexical scope
depth. -/
structure CompState where
  next : Nat
  breakL : List String
  contL : List String
  frames : List (List (Int × String) × Option String)
  depth : Nat

/-- The initial compiler state. -/
def CompState.empty : CompState :=
  { next := 0, breakL := [], contL := [], frames := [], depth := 0 }

/-- A fresh label with the given tag. -/
def freshLabel (s : CompState) (tag : String) : String × CompState :=
  (tag ++ toString s.next, { s with next := s.next + 1 })

/-- Record a case label in the innermost open switch. -/
def addCase (s : CompState) (v : Int) (l : String) : Except Fault CompState :=
  match s.frames with
  | [] => .error .undefinedValue
  | (cs, d) :: rest => .ok { s with frames := ((v, l) :: cs, d) :: rest }

/-- Record the innermost open switch's default label. -/
def addDefault (s : CompState) (l : String) : Except Fault CompState :=
  match s.frames with
  | [] => .error .undefinedValue
  | (cs, _) :: rest => .ok { s with frames := (cs, some l) :: rest }

/-! ## Compilation -/

/-- The mutually recursive compilation operations at one fuel level. -/
private structure CompileFns where
  stmt : CompState → TStmt → Except Fault (List RawInstr × CompState)
  list : CompState → List TStmt → Except Fault (List RawInstr × CompState)

/-- The compiler operations with `fuel` levels available, built with the
primitive `Nat.rec` recursor so kernel reduction avoids `Nat.brecOn`'s
course-of-values structure. The public entry points supply the syntax weight as
fuel, so every recursive call has fuel left. -/
private def compileFnsAt (fuel : Nat) : CompileFns :=
  Nat.rec (motive := fun _ => CompileFns)
    { stmt := fun _ _ => .error .undefinedValue
      list := fun _ _ => .error .undefinedValue }
    (fun _fuel prev =>
      { stmt := fun st s =>
          match s with
          | .block ss => do
              let (body, s1) ← prev.list { st with depth := st.depth + 1 } ss
              .ok (.enterScope :: (body ++ [.exitScope]), { s1 with depth := st.depth })
          | .decl ds =>
              .ok (ds.map (fun d => RawInstr.decl d.1 d.2.1 d.2.2), st)
          | .expr e => .ok ([.eval e], st)
          | .null => .ok ([], st)
          | .ifThen c t e => do
              let (k, s0) := freshLabel st "if"
              let (tt, s1) ← prev.stmt s0 t
              let (ee, s2) ← match e with
                | some s => prev.stmt s1 s
                | none => .ok ([], s1)
              let endL := k ++ "end"
              match e with
              | some _ =>
                  .ok ([.jumpIfFalse c (k ++ "else")] ++ tt ++
                       [.jump endL, .mark (k ++ "else") st.depth] ++ ee ++
                       [.mark endL st.depth], s2)
              | none =>
                  .ok ([.jumpIfFalse c endL] ++ tt ++ [.mark endL st.depth], s2)
          | .switch c body => do
              let (k, s0) := freshLabel st "sw"
              let endL := k ++ "end"
              let s1 := { s0 with breakL := endL :: s0.breakL,
                                  frames := ([], none) :: s0.frames }
              let (bodyCode, s2) ← prev.stmt s1 body
              let (frame, rest) ← match s2.frames with
                | f :: rest => .ok (f, rest)
                | [] => .error .undefinedValue
              .ok ([.jumpSwitch c frame.1 frame.2 endL] ++ bodyCode ++
                   [.mark endL st.depth],
                   { s2 with breakL := s0.breakL, frames := rest })
          | .while c body => do
              let (k, s0) := freshLabel st "wh"
              let cont := k ++ "cont"
              let fin := k ++ "end"
              let s1 := { s0 with breakL := fin :: s0.breakL, contL := cont :: s0.contL }
              let (bodyCode, s2) ← prev.stmt s1 body
              .ok ([.mark cont st.depth, .jumpIfFalse c fin] ++ bodyCode ++
                   [.jump cont, .mark fin st.depth],
                   { s2 with breakL := s0.breakL, contL := s0.contL })
          | .doWhile body c => do
              let (k, s0) := freshLabel st "do"
              let top := k ++ "cont"
              -- `continue` runs the condition, so its label sits on the condition and
              -- not on the loop's entry.
              let cont := k ++ "cond"
              let fin := k ++ "end"
              let s1 := { s0 with breakL := fin :: s0.breakL, contL := cont :: s0.contL }
              let (bodyCode, s2) ← prev.stmt s1 body
              .ok ([.mark top st.depth] ++ bodyCode ++
                   [.mark cont st.depth, .jumpIfTrue c top, .mark fin st.depth],
                   { s2 with breakL := s0.breakL, contL := s0.contL })
          | .forLoop init cond post body => do
              let (k, s0) := freshLabel st "for"
              -- `continue` runs the post expression and then the condition, so the
              -- continuation label sits after the body and before the post expression;
              -- the back edge from the post expression targets the condition.
              let condL := k ++ "cond"
              let cont := k ++ "cont"
              let fin := k ++ "end"
              let inner : CompState :=
                { s0 with depth := st.depth + 1, breakL := fin :: s0.breakL,
                           contL := cont :: s0.contL }
              let (initCode, s1) ← match init with
                | some s => prev.stmt inner s
                | none => .ok ([], inner)
              let (condCode, s2) ← match cond with
                | some e => .ok ([.jumpIfFalse e fin], s1)
                | none => .ok ([], s1)
              let (bodyCode, s3) ← prev.stmt s2 body
              let (postCode, s4) ← match post with
                | some e => .ok ([.eval e], s3)
                | none => .ok ([], s3)
              .ok ([.enterScope] ++ initCode ++ [.mark condL (st.depth + 1)] ++ condCode ++
                   bodyCode ++ [.mark cont (st.depth + 1)] ++ postCode ++
                   [.jump condL, .mark fin (st.depth + 1), .exitScope],
                   { s4 with depth := st.depth, breakL := s0.breakL, contL := s0.contL })
          | .label name body => do
              let (bodyCode, s1) ← prev.stmt st body
              .ok (.mark name st.depth :: bodyCode, s1)
          | .case v body => do
              let (k, s0) := freshLabel st "case"
              let lbl := k ++ "c"
              let s1 ← addCase s0 v lbl
              let (bodyCode, s2) ← prev.stmt s1 body
              .ok (.mark lbl st.depth :: bodyCode, s2)
          | .default body => do
              let (k, s0) := freshLabel st "def"
              let lbl := k ++ "d"
              let s1 ← addDefault s0 lbl
              let (bodyCode, s2) ← prev.stmt s1 body
              .ok (.mark lbl st.depth :: bodyCode, s2)
          | .goto name => .ok ([.jump name], st)
          | .continue =>
              match st.contL with
              | [] => .error .continueOutsideLoop
              | l :: _ => .ok ([.jump l], st)
          | .break =>
              match st.breakL with
              | [] => .error .breakOutsideLoop
              | l :: _ => .ok ([.jump l], st)
          | .return e => .ok ([.ret e], st)
        list := fun st ss =>
          match ss with
          | [] => .ok ([], st)
          | s :: rest => do
              let (one, s1) ← prev.stmt st s
              let (more, s2) ← prev.list s1 rest
              .ok (one ++ more, s2) })
    fuel

/-- Compile one statement. Each nested block alternates a statement level and a
list level in the dispatcher, so twice the statement weight bounds the
recursion depth. -/
def compileStmt (st : CompState) (s : TStmt) :
    Except Fault (List RawInstr × CompState) :=
  (compileFnsAt (2 * stmtWeight s)).stmt st s

/-- Compile a statement list. The list step plus its statement and list
sub-steps stay within twice the list weight and one level. -/
def compileList (st : CompState) (ss : List TStmt) :
    Except Fault (List RawInstr × CompState) :=
  (compileFnsAt (2 * blockWeight ss + 1)).list st ss


/-! ## Label resolution -/

/-- The pc and lexical depth of every emitted label. -/
def markTable (raws : List RawInstr) : List (String × Nat × Nat) :=
  (List.range raws.length).filterMap (fun i =>
    match raws[i]? with
    | some (RawInstr.mark l d) => some (l, i, d)
    | _ => none)

/-- A label's pc and depth. -/
def lookupMark (ms : List (String × Nat × Nat)) (l : String) :
    Except Fault (Nat × Nat) :=
  match ms.find? (fun p => p.1 = l) with
  | some p => .ok (p.2.1, p.2.2)
  | none => .error .undefinedValue

/-- Resolve a case table. -/
def resolveCases (ms : List (String × Nat × Nat)) :
    List (Int × String) → Except Fault (List (Int × Nat × Nat))
  | [] => .ok []
  | (v, l) :: rest => do
      let (pc, d) ← lookupMark ms l
      let rest' ← resolveCases ms rest
      .ok ((v, pc, d) :: rest')

/-- Resolve one symbolic instruction. -/
def resolveRaw (ms : List (String × Nat × Nat)) : RawInstr → Except Fault Instr
  | .nop => .ok .nop
  | .eval e => .ok (.eval e)
  | .decl n t i => .ok (.decl n t i)
  | .enterScope => .ok .enterScope
  | .exitScope => .ok .exitScope
  | .jump l => do
      let (pc, d) ← lookupMark ms l
      .ok (.goto d pc)
  | .jumpIfFalse e l => do
      let (pc, _) ← lookupMark ms l
      .ok (.jumpIfFalse e pc)
  | .jumpIfTrue e l => do
      let (pc, _) ← lookupMark ms l
      .ok (.jumpIfTrue e pc)
  | .jumpSwitch e cs dflt endL => do
      let cs' ← resolveCases ms cs
      let dflt' ← match dflt with
        | some l => do
            let (pc, d) ← lookupMark ms l
            .ok (some (pc, d))
        | none => .ok none
      let (endPc, endD) ← lookupMark ms endL
      .ok (.jumpSwitch e cs' dflt' endPc endD)
  | .ret e => .ok (.ret e)
  | .mark _ _ => .ok .nop

/-- Resolve a compiled body's symbolic jumps. -/
def resolveAll (raws : List RawInstr) : Except Fault (List Instr) :=
  let ms := markTable raws
  raws.mapM (resolveRaw ms)

/-- Compile and resolve a statement list. -/
def compileBody (body : List TStmt) : Except Fault (List Instr) := do
  let (raws, _) ← compileList CompState.empty body
  resolveAll raws

/-! ## Scope bookkeeping -/

/-- Pop saved scopes until at most `d` remain. -/
def popTo (fuel : Nat) (f : Frame) (d : Nat) : Frame :=
  match fuel with
  | 0 => f
  | fuel + 1 =>
      match f.scopes with
      | [] => f
      | (ls, cur) :: rest =>
          if f.scopes.length ≤ d then f
          else popTo fuel { f with scopes := rest, locals := ls, cursor := cur } d

/-- Set the dynamic scope depth to `d`: pop when jumping out, push empty
scopes when jumping in. -/
def setScopeTo (f : Frame) (d : Nat) : Frame :=
  let f1 := popTo f.scopes.length f d
  if f1.scopes.length < d then
    { f1 with scopes :=
        List.replicate (d - f1.scopes.length) (f1.locals, f1.cursor) ++ f1.scopes }
  else f1

/-- Run a state update on the innermost frame, if there is one. -/
def updateTop (st : WState) (g : Frame → Frame) : WState :=
  match st.frames with
  | [] => st
  | f :: rest => { st with frames := g f :: rest }

/-! ## Link-time frame layout -/

/-- The parameter slots of a frame, laid out from `base`, and the first free
offset after them. -/
def slotLayout : Nat → List (String × CTy) → List (String × LocalVal) × Nat
  | base, [] => ([], base)
  | base, (n, t) :: rest =>
      let off := alignTo base t.alignOf
      let (tl, endOff) := slotLayout (off + t.sizeOf) rest
      ((n, { off := off, ty := t }) :: tl, endOff)

/-- The bytes reserved for a function's return value at the frame's offset
zero. -/
def retReserve (t : CTy) : Nat := max 8 t.sizeOf

/-- Store a call's arguments into the parameter slots. -/
def bindParams (blk : Block) :
    List (String × LocalVal) → List Val → WState → Except Fault WState
  | [], _, st => .ok st
  | _ :: _, [], st => .ok st
  | (_, lv) :: rest, v :: vs, st =>
      match CTy.convert lv.ty v with
      | .error e => .error e
      | .ok v' =>
          match storeAtObj st.obj { block := blk, off := lv.off } lv.ty v' with
          | .error e => .error e
          | .ok obj => bindParams blk rest vs (st.setObj obj)

/-- Allocate and bind one call frame. -/
def openFrame (ctx : ExecCtx) (f : FuncRef) (args : List Val) (st : WState) :
    Except Fault (WState × Frame) :=
  let (pslots, endOff) := slotLayout (retReserve f.ret) f.params
  let size := frameSizeWith (fun ty init => ctx.initExtent (some f.unit) ty init)
    endOff f.body
  let r := Mem.alloc st.obj.mem size
  let st1 := st.setObj { st.obj with mem := r.1 }
  let frame : Frame :=
    { func := f.name, unit := f.unit, block := r.2, retSlot := 0, retTy := f.ret,
      locals := pslots, variadic := args.drop f.params.length, scopes := [],
      cursor := endOff }
  match bindParams r.2 pslots args st1 with
  | .error e => .error e
  | .ok st2 => .ok (st2, frame)

/-! ## Exit boundary -/

def exitBoundaryBlock : Block := 2 ^ 24

def exitBoundaryVal (code : Nat) : Val := .ptr exitBoundaryBlock code

def isExitBoundaryVal : Val → Option Nat
  | .ptr b o => if b = exitBoundaryBlock then some o else none
  | _ => none

def ExitBoundaryResult (v : Val) : Prop :=
  ∃ code : Nat, v = exitBoundaryVal code

theorem isExitBoundaryVal_eq_some_iff {v : Val} {code : Nat} :
    isExitBoundaryVal v = some code ↔ v = exitBoundaryVal code := by
  cases v with
  | undef => simp [isExitBoundaryVal, exitBoundaryVal]
  | int x => simp [isExitBoundaryVal, exitBoundaryVal]
  | ptr b o =>
      by_cases hb : b = exitBoundaryBlock <;>
        simp [isExitBoundaryVal, exitBoundaryVal, hb]

/-! ## Extern calls and the errno cell -/

/-- An errno code as the integer the errno cell holds; "no error" is zero. -/
def errnoCodeOf : Option Sealean.Extern.Errno → Int
  | none => 0
  | some e => e.number

/-- The errno code a cell value denotes. -/
def errnoOfCode (x : Int) : Option Sealean.Extern.Errno :=
  Sealean.Extern.Errno.all.find? (fun e => e.number = x)

/-- The world's errno as the C code reads it: the value of the reserved cell. -/
def readErrno (m : Mem) : Except Fault (Option Sealean.Extern.Errno) :=
  match m.load .i32 errnoCellBlock 0 with
  | .error e => .error e
  | .ok (.int x) => .ok (errnoOfCode x)
  | .ok _ => .error .undefinedValue

/-- Write the world's errno into the reserved cell, which is what a C read of
`*__errno_location()` observes. -/
def writeErrno (obj : ObjMem) (e : Option Sealean.Extern.Errno) : Except Fault ObjMem :=
  storeScalar obj { block := errnoCellBlock, off := 0 } .i32 (.int (errnoCodeOf e))

/-- Apply a library signature's parameter kinds to evaluated argument values. -/
def adaptLibVals : List Val → List LibParam → Except Fault (List Val)
  | [], [] => .ok []
  | [], _ :: _ => .ok []
  | _ :: _, [] => .ok []
  | v :: vs, p :: ps =>
      match p with
      | .objPtr =>
          match v with
          | .ptr _ _ => adaptLibVals vs ps >>= fun r => .ok (v :: r)
          | .undef => adaptLibVals vs ps >>= fun r => .ok (v :: r)
          | _ => .error .undefinedValue
      | .size =>
          match CTy.convert .u64 v with
          | .error e => .error e
          | .ok v' => adaptLibVals vs ps >>= fun r => .ok (v' :: r)
      | .varargs => .ok (v :: vs)

/-- A library call's outcome: the C argument conversion, the frozen inventory's
row dispatch through the oracle (or the uninterpreted transition for a name
outside it), and the errno cell kept in step with the world around the call. -/
def externStep (o : ExternOracle) (st : WState) (name : String) (vs : List Val) :
    Except Fault (WState × Val) :=
  match libSig name with
  | none => .error .unboundVariable
  | some (ps, _) =>
      match adaptLibVals vs ps with
      | .error e => .error e
      | .ok vs' =>
          match rowOf? name with
          | some _ =>
              match readErrno st.obj.mem with
              | .error e => .error e
              | .ok e0 =>
                  let w0 := { st.world with mem := st.obj.mem, errno := e0 }
                  match o w0 name (adaptArgs name vs') with
                  | none => .error .undefinedValue
                  | some (w', v) =>
                      match writeErrno { st.obj with mem := w'.mem } w'.errno with
                      | .error e => .error e
                      | .ok obj' =>
                          .ok ({ (st.setObj obj') with
                                  world := { w' with mem := obj'.mem } }, v)
          | none =>
              match externExec name st.obj.mem vs' with
              | .error e => .error e
              | .ok (m', v) => .ok (st.setObj { st.obj with mem := m' }, v)

/-! ## The statement machine -/

/-- One fuel level of the machine: the four operations, each already closed
over the level below. `machineAt` builds the tower by recursion on the fuel, so
every operation's sub-step reaches a machine with strictly less fuel than the
step that called it. -/
structure Machine where
  call : Nat → Callee → List Val → CTy → EvalM Val
  block : Nat → List TStmt → EvalM (Option Val)
  func : Nat → FuncRef → List Val → EvalM Val
  run : Nat → List Instr → Nat → Option Val → EvalM (Option Val)

/-- Convert and materialise a callee's return value, then report the flow as
normal. -/
def finishReturn (frame : Frame) (st : WState) (fl : Flow) :
    Except Fault (WState × Val) :=
  match fl with
  | .normal =>
      if frame.retTy.isVoid then .ok (st, .undef) else .error .fellOffEnd
  | .ret none =>
      if frame.retTy.isVoid then .ok (st, .undef) else .error .fellOffEnd
  | .ret (some v) =>
      if frame.retTy.isVoid then .ok (st, .undef)
      else
        match CTy.convert frame.retTy v with
        | .error e => .error e
        | .ok v' =>
            if frame.retTy.isScalar then
              match ctyToOTy? frame.retTy with
              | none => .error .badChunk
              | some t =>
                  match storeScalar st.obj
                      { block := frame.block, off := frame.retSlot } t v' with
                  | .error e => .error e
                  | .ok obj =>
                      match loadScalar obj
                          { block := frame.block, off := frame.retSlot } t with
                      | .error e => .error e
                      | .ok r => .ok (st.setObj obj, r)
            else
              match v' with
              | .ptr b o =>
                  match copyRefObj st.obj { block := b, off := o }
                      { block := frame.block, off := frame.retSlot }
                      frame.retTy.sizeOf with
                  | .error e => .error e
                  | .ok obj => .ok (st.setObj obj, .ptr frame.block frame.retSlot)
              | _ => .error .undefinedValue

/-- The call and statement hooks of one machine level. -/
def machineHooks (m : Machine) : Hooks :=
  { call := m.call
    block := m.block }

/-- Execute instructions from a program counter, carrying the last expression
statement's value. -/
def runInstrsWith (ctx : ExecCtx) (o : ExternOracle) (m : Machine) :
    Nat → List Instr → Nat → Option Val → EvalM (Option Val) :=
  fun fuel =>
    Nat.rec (motive := fun _ => List Instr → Nat → Option Val → EvalM (Option Val))
      (fun _ _ _ => EvalM.fail .undefinedValue)
      (fun fuel ih code pc last =>
        match code[pc]? with

        | none => EvalM.pure last
        | some ins =>
            match ins with
            | .nop => ih code (pc + 1) last
            | .eval e => do
                let v ← evalExpr ctx (machineHooks m) fuel e
                ih code (pc + 1) (some v)
            | .decl name ty init => do
                let st ← EvalM.get
                match st.frames.head? with
                | none => EvalM.fail .undefinedValue
                | some f =>
                    let off := alignTo f.cursor ty.alignOf
                    let extent := ctx.initExtent st.currentUnit ty init
                    match st.obj.mem.block? f.block with
                    | none => EvalM.fail .invalidPointer
                    | some blk =>
                        if off + extent > blk.size then EvalM.fail .outOfBounds
                        else do
                          EvalM.set (st.setTop
                            { f with cursor := off + extent,
                                     locals := (name, { off := off, ty := ty }) :: f.locals })
                          match init with
                          | none => EvalM.pure ()
                          | some i =>
                              initInto ctx (machineHooks m) fuel
                                { block := f.block, off := off } ty i
                ih code (pc + 1) last
            | .enterScope => do
                EvalM.modify (fun st => updateTop st (fun f =>
                  { f with scopes := (f.locals, f.cursor) :: f.scopes }))
                ih code (pc + 1) last
            | .exitScope => do
                EvalM.modify (fun st => updateTop st (fun f =>
                  match f.scopes with
                  | [] => f
                  | (ls, cur) :: rest => { f with scopes := rest, locals := ls, cursor := cur }))
                ih code (pc + 1) last
            | .setScope d => do
                EvalM.modify (fun st => updateTop st (fun f => setScopeTo f d))
                ih code (pc + 1) last
            | .jumpTo pc' => ih code pc' last
            | .goto d pc' => do
                EvalM.modify (fun st => updateTop st (fun f => setScopeTo f d))
                ih code pc' last
            | .jumpIfFalse e pc' => do
                let v ← evalExpr ctx (machineHooks m) fuel e
                let b ← truthyM v
                ih code (if b then pc + 1 else pc') last
            | .jumpIfTrue e pc' => do
                let v ← evalExpr ctx (machineHooks m) fuel e
                let b ← truthyM v
                ih code (if b then pc' else pc + 1) last
            | .jumpSwitch e cases dflt endPc endDepth => do
                let v ← evalExpr ctx (machineHooks m) fuel e
                let x := match v with
                  | .int x => x
                  | _ => 0
                let cv := e.ty.interpret x
                match cases.find? (fun c => c.1 = cv) with
                | some c => do
                    EvalM.modify (fun st => updateTop st (fun f => setScopeTo f c.2.2))
                    ih code c.2.1 last
                | none =>
                    match dflt with
                    | some d => do
                        EvalM.modify (fun st => updateTop st (fun f => setScopeTo f d.2))
                        ih code d.1 last
                    | none => do
                        EvalM.modify (fun st => updateTop st (fun f => setScopeTo f endDepth))
                        ih code endPc last
            | .ret e =>
                match e with
                | none => EvalM.ret none
                | some e => do
                    let v ← evalExpr ctx (machineHooks m) fuel e
                    EvalM.ret (some v)
      )
      fuel
/-- Call a function: open its frame, run its body on the next level down, read
its return value, and pop the frame. -/
def runFunctionWith (ctx : ExecCtx) (o : ExternOracle) (m : Machine) :
    Nat → FuncRef → List Val → EvalM Val
  | 0, _, _ => EvalM.fail .undefinedValue
  | fuel + 1, f, args => fun st =>
      match openFrame ctx f args st with
      | .error e => .error e
      | .ok (st1, frame) =>
          match compileBody [f.body] with
          | .error e => .error e
          | .ok code =>
              let st1' := { st1 with frames := frame :: st1.frames }
              match m.run fuel code 0 none st1' with
              | .error e => .error e
              | .ok (st2, fl, _) =>
                  let st3 := match st2.frames with
                    | _ :: rest => { st2 with frames := rest }
                    | [] => st2
                  match fl with
                  | .ret (some v) =>
                      match isExitBoundaryVal v with
                      | some _ => (EvalM.ret (some v)) st3
                      | none => match finishReturn frame st3 fl with
                          | .error e => .error e
                          | .ok (st4, v) => .ok (st4, .normal, some v)
                  | _ =>
                      match finishReturn frame st3 fl with
                      | .error e => .error e
                      | .ok (st4, v) => .ok (st4, .normal, some v)

/-- Dispatch a library call through the extern step and convert its value to
the call expression's type. -/
def externCall (o : ExternOracle) (st : WState) (name : String)
    (vs : List Val) (ty : CTy) : EvalM Val := do
  match externStep o st name vs with
  | .error e => EvalM.fail e
  | .ok (st', v) =>
      match isExitBoundaryVal v with
      | some _ => EvalM.abort st' (some v)
      | none => do
          EvalM.set st'
          convertM ty v

/-- Dispatch one call. A declaration of a library signature that has no
project definition in the link table is dispatched through the extern step, so
the compiler builtins and undeclared-in-body libc symbols route to their
inventory rows; an unknown direct callee still faults `invalidPointer`. -/
def callWith (ctx : ExecCtx) (o : ExternOracle) (m : Machine) :
    Nat → Callee → List Val → CTy → EvalM Val
  | 0, _, _, _ => EvalM.fail .undefinedValue
  | fuel + 1, callee, vs, ty => do
      let st ← EvalM.get
      match callee with
      | .direct name lib =>
          if lib then
            externCall o st name vs ty
          else
            match st.currentUnit with
            | none => EvalM.fail .undefinedValue
            | some u =>
                match ctx.funcOf? u name with
                | some f => m.func fuel f vs
                | none =>
                    match libSig name with
                    | some _ => externCall o st name vs ty
                    | none => EvalM.fail .invalidPointer
      | .indirect v =>
          match ctx.funcAt? v with
          | some f => m.func fuel f vs
          | none => EvalM.fail .invalidPointer

/-- Execute a GNU statement expression's statement list on the next level
down, returning its last expression statement's value. -/
def blockWith (ctx : ExecCtx) (o : ExternOracle) (m : Machine) :
    Nat → List TStmt → EvalM (Option Val)
  | 0, _ => EvalM.fail .undefinedValue
  | fuel + 1, body => do
      let code ← match compileBody body with
        | .error e => EvalM.fail e
        | .ok c => EvalM.pure c
      let code := .enterScope :: (code ++ [.exitScope])
      let st ← EvalM.get
      match m.run fuel code 0 none st with
      | .error e => EvalM.fail e
      | .ok (st', .normal, last) => do
          EvalM.set st'
          EvalM.pure (last.getD none)
      | .ok (st', fl, last) => EvalM.abort st' (match fl with
          | .ret v => v
          | .normal => last.getD none)

/-- The machine tower: level `n + 1` runs one step and hands its sub-steps to
level `n`. Level zero has no fuel left and faults. -/
def machineAt (ctx : ExecCtx) (o : ExternOracle) : Nat → Machine
  | 0 =>
      { call := fun _ _ _ _ => EvalM.fail .undefinedValue
        block := fun _ _ => EvalM.fail .undefinedValue
        func := fun _ _ _ => EvalM.fail .undefinedValue
        run := fun _ _ _ _ => EvalM.fail .undefinedValue }
  | n + 1 =>
      { call := callWith ctx o (machineAt ctx o n)
        block := blockWith ctx o (machineAt ctx o n)
        func := runFunctionWith ctx o (machineAt ctx o n)
        run := runInstrsWith ctx o (machineAt ctx o n) }

/-! ## Entry points -/

/-- Execute one statement as its own program: compile it, run it, and report
the flow it produced. -/
def execStmt (ctx : ExecCtx) (o : ExternOracle) (fuel : Nat) (s : TStmt) :
    EvalM Flow :=
  match fuel with
  | 0 => EvalM.fail .undefinedValue
  | fuel + 1 => fun st =>
      match compileStmt CompState.empty s with
      | .error e => .error e
      | .ok (raws, _) =>
          match resolveAll raws with
          | .error e => .error e
          | .ok code =>
              match runInstrsWith ctx o (machineAt ctx o fuel) fuel code 0 none st with
              | .error e => .error e
              | .ok (st2, fl, _) => .ok (st2, .normal, some fl)

/-- Run a function definition on a state. -/
def runDef (ctx : ExecCtx) (o : ExternOracle) (fuel : Nat) (f : FuncRef)
    (args : List Val) (st : WState) : Except Fault (WState × Val) :=
  match runFunctionWith ctx o (machineAt ctx o fuel) fuel f args st with
  | .error e => .error e
  | .ok (st', .normal, some v) => .ok (st', v)
  | .ok (st', .ret (some v), _) =>
      match isExitBoundaryVal v with
      | some _ => .ok (st', v)
      | none => .error .fellOffEnd
  | .ok (_, _, _) => .error .fellOffEnd

/-- Run the program's entry function with a small argument list. -/
def runProgram (ctx : ExecCtx) (o : ExternOracle) (entry : String) (fuel : Nat)
    (st : WState) (args : List Val) : Except Fault (WState × Val) :=
  match ctx.funcTable.find? (fun f => f.name = entry && !f.static) with
  | none => .error .invalidPointer
  | some f => runDef ctx o fuel f args st

/-- Run one unit's entry function. -/
def runUnit (ctx : ExecCtx) (o : ExternOracle) (unit entry : String) (fuel : Nat)
    (st : WState) (args : List Val) : Except Fault (WState × Val) :=
  match ctx.funcTable.find? (fun f => f.name = entry && f.unit = unit) with
  | none => .error .invalidPointer
  | some f => runDef ctx o fuel f args st

end Sealean.C.Source.Admission
