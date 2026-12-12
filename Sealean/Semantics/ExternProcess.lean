/-
The process, dynamic-loading, logging, assertion, sorting and compiler-builtin
contracts: one named pre/post/effect contract per symbol, over the process world
of `Sealean.Semantics.ExternWorld`.

The process reads are observations of the process's credentials, identity and
pid; the credential change and the capability syscall are stated effects; the
fail-stop contracts (`exit`, `abort`, `__assert_fail`) have no returning post at
all; the compiler builtins initialize and clear a `va_list` object; `qsort`
states the array's permutation and extent, with orderedness by the call site's
comparator deferred to the object-model item. The `syscall` contract is the one
observed call site, `syscall(SYS_capset, hdrp, datap)` in
`lib/idmapping.c`: its operation is a capability-set request, selected by the
call site rather than by a generic escape hatch.
-/

import Sealean.Semantics.ExternWorld

namespace Sealean.Extern

open Sealean.Contracts

/-- The block identity of a dynamic-loading handle. -/
def dlHandleBlock : Block := 2 ^ 20 + 4

/-- The block identity of a resolved symbol address. -/
def symbolBlock : Block := 2 ^ 20 + 5

/-- The block identity of the static login name. -/
def loginBlock : Block := 2 ^ 20 + 6

/-- The block identity of the static dynamic-loader error message. -/
def dlErrorBlock : Block := 2 ^ 20 + 7

/-- Two byte lists have the same byte multiset. -/
def multisetEqB (a b : List UInt8) : Bool :=
  (a.all (fun x => decide (a.count x = b.count x))) &&
    (b.all (fun x => decide (a.count x = b.count x)))

/-! ## process contracts -/

/-- A no-argument read's precondition. -/
def procReadPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB && decide (args = [])

/-- `getuid`'s post: the real uid and an unchanged world. -/
def getuidPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  args = [] ∧ v = .int (w.creds.uid : Int) ∧ w' = w

/-- The `getuid` contract. -/
def getuidCore : Core where
  pre := procReadPre
  post := getuidPost
  effect := { Effect.empty with creds := .read }

def getuidContract : Contract := getuidCore.toContract "getuid" .process ⟨0, false⟩

/-- `geteuid`'s post: the effective uid and an unchanged world. -/
def geteuidPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  args = [] ∧ v = .int (w.creds.euid : Int) ∧ w' = w

/-- The `geteuid` contract. -/
def geteuidCore : Core where
  pre := procReadPre
  post := geteuidPost
  effect := { Effect.empty with creds := .read }

def geteuidContract : Contract := geteuidCore.toContract "geteuid" .process ⟨0, false⟩

/-- `getgid`'s post: the real gid and an unchanged world. -/
def getgidPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  args = [] ∧ v = .int (w.creds.gid : Int) ∧ w' = w

/-- The `getgid` contract. -/
def getgidCore : Core where
  pre := procReadPre
  post := getgidPost
  effect := { Effect.empty with creds := .read }

def getgidContract : Contract := getgidCore.toContract "getgid" .process ⟨0, false⟩

/-- `getpid`'s post: the pid and an unchanged world. -/
def getpidPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  args = [] ∧ v = .int (w.pid : Int) ∧ w' = w

/-- The `getpid` contract. -/
def getpidCore : Core where
  pre := procReadPre
  post := getpidPost
  effect := Effect.empty

def getpidContract : Contract := getpidCore.toContract "getpid" .process ⟨0, false⟩

/-- `getlogin`'s post: the static login name's pointer, or null, with the world
unchanged. -/
def getloginPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  args = [] ∧
    ((w.creds.login ≠ [] ∧ v = .ptr loginBlock 0 ∧ w' = w) ∨
      (w.creds.login = [] ∧ v = .ptr 0 0 ∧ w' = w))

/-- The `getlogin` contract. -/
def getloginCore : Core where
  pre := procReadPre
  post := getloginPost
  effect := { Effect.empty with creds := .read }

def getloginContract : Contract := getloginCore.toContract "getlogin" .process ⟨0, false⟩

/-- `seteuid`'s precondition: a uid. -/
def seteuidPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB && (match args with | [.int _] => true | _ => false)

/-- `seteuid`'s post: `0` and the new effective uid, or `-1` with `EPERM`. -/
def seteuidPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ uid : Nat, args = [.int (uid : Int)] ∧ v = .int 0 ∧
      w' = { w with creds := { w.creds with euid := uid } }) ∨
    (∃ uid : Nat, args = [.int (uid : Int)] ∧ v = .int (-1) ∧
      failedFrom w .eperm w')

/-- The `seteuid` contract. -/
def seteuidCore : Core where
  pre := seteuidPre
  post := seteuidPost
  effect := { Effect.empty with creds := .change, errno := .onFailure .eperm }

def seteuidContract : Contract := seteuidCore.toContract "seteuid" .process ⟨1, false⟩

/-- `kill`'s precondition: a pid and a signal. -/
def killPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB && (match args with | [.int _, .int _] => true | _ => false)

/-- `kill`'s post: `0`, or `-1` with `EPERM`. -/
def killPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ pid : Int, ∃ sig : Int, args = [.int pid, .int sig] ∧ v = .int 0 ∧ w' = w) ∨
    (∃ pid : Int, ∃ sig : Int, args = [.int pid, .int sig] ∧ v = .int (-1) ∧
      failedFrom w .eperm w')

/-- The `kill` contract. -/
def killCore : Core where
  pre := killPre
  post := killPost
  effect := { Effect.empty with errno := .onFailure .eperm }

def killContract : Contract := killCore.toContract "kill" .process ⟨2, false⟩

/-- `prctl`'s precondition: an operation and its arguments. -/
def prctlPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB && (match args with | .int _ :: _ => true | _ => false)

/-- `prctl`'s post: `0` with the world unchanged, or `-1` with `EINVAL`. The
operation is the call site's parameter. -/
def prctlPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (args ≠ [] ∧ v = .int 0 ∧ w' = w) ∨
    (args ≠ [] ∧ v = .int (-1) ∧ failedFrom w .einval w')

/-- The `prctl` contract; its argument list is variadic. -/
def prctlCore : Core where
  pre := prctlPre
  post := prctlPost
  effect := { Effect.empty with errno := .onFailure .einval }

def prctlContract : Contract := prctlCore.toContract "prctl" .process ⟨1, true⟩

/-- `sleep`'s precondition: a seconds argument. -/
def sleepPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB && (match args with | [.int _] => true | _ => false)

/-- `sleep`'s post: `0` with the world unchanged. Time is not modeled. -/
def sleepPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  ∃ n : Int, args = [.int n] ∧ v = .int 0 ∧ w' = w

/-- The `sleep` contract. -/
def sleepCore : Core where
  pre := sleepPre
  post := sleepPost
  effect := Effect.empty

def sleepContract : Contract := sleepCore.toContract "sleep" .process ⟨1, false⟩

/-- `usleep`'s precondition: a microseconds argument. -/
def usleepPre (w : World) (args : List Val) : Bool := sleepPre w args

/-- `usleep`'s post: `0` with the world unchanged. -/
def usleepPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  ∃ n : Int, args = [.int n] ∧ v = .int 0 ∧ w' = w

/-- The `usleep` contract. -/
def usleepCore : Core where
  pre := usleepPre
  post := usleepPost
  effect := Effect.empty

def usleepContract : Contract := usleepCore.toContract "usleep" .process ⟨1, false⟩

/-- `atexit`'s precondition: a handler pointer. -/
def atexitPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB && (match args with | [.ptr b _] => decide (b ≠ 0) | _ => false)

/-- `atexit`'s post: `0` and the handler appended. -/
def atexitPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  ∃ b : Block, ∃ o : Offset,
    args = [.ptr b o] ∧ v = .int 0 ∧ w' = { w with exitHandlers := w.exitHandlers ++ [b] }

/-- The `atexit` contract. -/
def atexitCore : Core where
  pre := atexitPre
  post := atexitPost
  effect := Effect.empty

def atexitContract : Contract := atexitCore.toContract "atexit" .process ⟨1, false⟩

/-- `exit`'s post: there is none; the call does not return. -/
def exitPost (_w : World) (_args : List Val) (_w' : World) (_v : Val) : Prop := False

/-- The `exit` contract. -/
def exitCore : Core where
  pre := fun w _ => w.wellFormedB
  post := exitPost
  effect := { Effect.empty with noReturn := true }

def exitContract : Contract := exitCore.toContract "exit" .process ⟨1, false⟩

/-- `abort`'s post: there is none; the call does not return. -/
def abortPost (_w : World) (_args : List Val) (_w' : World) (_v : Val) : Prop := False

/-- The `abort` contract. -/
def abortCore : Core where
  pre := fun w _ => w.wellFormedB
  post := abortPost
  effect := { Effect.empty with noReturn := true }

def abortContract : Contract := abortCore.toContract "abort" .process ⟨0, false⟩

/-- `__assert_fail`'s post: there is none; the call does not return. -/
def assertFailPost (_w : World) (_args : List Val) (_w' : World) (_v : Val) : Prop := False

/-- The `__assert_fail` contract. -/
def assertFailCore : Core where
  pre := fun w _ => w.wellFormedB
  post := assertFailPost
  effect := { Effect.empty with noReturn := true }

def assertFailContract : Contract :=
  assertFailCore.toContract "__assert_fail" .assertRole ⟨4, false⟩

/-- `syscall`'s precondition: the observed call site
`syscall(SYS_capset, hdrp, datap)`. The syscall number is pinned to x86-64
`__NR_capset`, 126, and the two pointers are non-null. -/
def syscallPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.int 126, .ptr hb _, .ptr db _] => decide (hb ≠ 0) && decide (db ≠ 0)
     | _ => false)

/-- `syscall`'s post at the observed call site: `0` with the modeled world
unchanged, or `-1` with `EPERM` for a refused capability-set request. -/
def syscallPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ hb : Block, ∃ ho : Offset, ∃ db : Block, ∃ do_ : Offset,
      args = [.int 126, .ptr hb ho, .ptr db do_] ∧ v = .int 0 ∧ w' = w) ∨
    (∃ hb : Block, ∃ ho : Offset, ∃ db : Block, ∃ do_ : Offset,
      args = [.int 126, .ptr hb ho, .ptr db do_] ∧ v = .int (-1) ∧
      failedFrom w .eperm w')

/-- The `syscall` contract. The capability state is outside the world model:
this layer excludes the capability transition, so the effect carries no
credential change and a successful call leaves the modeled world unchanged. -/
def syscallCore : Core where
  pre := syscallPre
  post := syscallPost
  effect := { Effect.empty with errno := .onFailure .eperm }

def syscallContract : Contract := syscallCore.toContract "syscall" .process ⟨3, false⟩

/-- `dlopen`'s precondition: a path and flags. -/
def dlopenPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB && (match args with | [.ptr b _, .int _] => decide (b ≠ 0) | _ => false)

/-- `dlopen`'s post: a fresh handle, or null with `ENOENT`. -/
def dlopenPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ b : Block, ∃ o : Offset, ∃ fl : Int,
      args = [.ptr b o, .int fl] ∧
      v = .ptr dlHandleBlock (w.dlHandles.length + 1) ∧
      w'.dlHandles = w.dlHandles ++ [w.dlHandles.length + 1] ∧
      w'.fds = w.fds ∧ w'.files = w.files ∧ w'.mem = w.mem ∧
      w'.errno = w.errno) ∨
    (∃ b : Block, ∃ o : Offset, ∃ fl : Int,
      args = [.ptr b o, .int fl] ∧ v = .ptr 0 0 ∧ failedFrom w .enoent w')

/-- The `dlopen` contract. -/
def dlopenCore : Core where
  pre := dlopenPre
  post := dlopenPost
  effect := { Effect.empty with dl := .handle, errno := .onFailure .enoent }

def dlopenContract : Contract := dlopenCore.toContract "dlopen" .dl ⟨2, false⟩

/-- `dlclose`'s precondition: a handle. -/
def dlclosePre (w : World) (args : List Val) : Bool :=
  w.wellFormedB && (match args with | [.ptr hb _] => decide (hb = dlHandleBlock) | _ => false)

/-- `dlclose`'s post: `0` with the handle removed, or `-1` with `EINVAL`. -/
def dlclosePost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ hb : Block, ∃ ho : Offset,
      args = [.ptr hb ho] ∧ v = .int 0 ∧
      w' = { w with dlHandles := w.dlHandles.filter (fun h => h ≠ ho) }) ∨
    (∃ hb : Block, ∃ ho : Offset,
      args = [.ptr hb ho] ∧ v = .int (-1) ∧ failedFrom w .einval w')

/-- The `dlclose` contract. -/
def dlcloseCore : Core where
  pre := dlclosePre
  post := dlclosePost
  effect := { Effect.empty with dl := .handle, errno := .onFailure .einval }

def dlcloseContract : Contract := dlcloseCore.toContract "dlclose" .dl ⟨1, false⟩

/-- `dlsym`'s precondition: a handle and a symbol name. -/
def dlsymPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr hb _, .ptr nb _] => decide (hb = dlHandleBlock) && decide (nb ≠ 0)
     | _ => false)

/-- `dlsym`'s post: the symbol's address, or null with `ENOENT`. -/
def dlsymPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  (∃ hb : Block, ∃ ho : Offset, ∃ nb : Block, ∃ no : Offset, ∃ name : List UInt8,
      args = [.ptr hb ho, .ptr nb no] ∧ hb = dlHandleBlock ∧
      CStringAt w.mem nb no name ∧ v = .ptr symbolBlock 0 ∧ w' = w) ∨
    (∃ hb : Block, ∃ ho : Offset, ∃ nb : Block, ∃ no : Offset,
      args = [.ptr hb ho, .ptr nb no] ∧ hb = dlHandleBlock ∧
      v = .ptr 0 0 ∧ failedFrom w .enoent w')

/-- The `dlsym` contract. -/
def dlsymCore : Core where
  pre := dlsymPre
  post := dlsymPost
  effect := { Effect.empty with dl := .symbol, errno := .onFailure .enoent }

def dlsymContract : Contract := dlsymCore.toContract "dlsym" .dl ⟨2, false⟩

/-- `dlerror`'s post: the last error's static message pointer, or null when
none; the world is unchanged. -/
def dlerrorPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  args = [] ∧
    ((v = .ptr 0 0 ∧ w' = w) ∨ (v = .ptr dlErrorBlock 0 ∧ w' = w))

/-- The `dlerror` contract. -/
def dlerrorCore : Core where
  pre := procReadPre
  post := dlerrorPost
  effect := { Effect.empty with dl := .error }

def dlerrorContract : Contract := dlerrorCore.toContract "dlerror" .dl ⟨0, false⟩

/-- `syslog`'s precondition: a priority, a format and its arguments. -/
def syslogPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB && (match args with | .int _ :: .ptr fb _ :: _ => decide (fb ≠ 0) | _ => false)

/-- `syslog`'s post: the message appended to the log stream. -/
def syslogPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  ∃ pri : Int, ∃ fb : Block, ∃ fo : Offset, ∃ rest : List Val, ∃ msg : List UInt8,
    args = .int pri :: .ptr fb fo :: rest ∧ v = .undef ∧
    w'.log = w.log ++ [msg] ∧ w'.fds = w.fds ∧ w'.files = w.files ∧
    w'.mem = w.mem ∧ w'.errno = w.errno

/-- The `syslog` contract; its argument list is variadic. -/
def syslogCore : Core where
  pre := syslogPre
  post := syslogPost
  effect := { Effect.empty with log := true }

def syslogContract : Contract := syslogCore.toContract "syslog" .syslogRole ⟨2, true⟩

/-- `qsort`'s precondition: a writable array extent. -/
def qsortPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr b o, .int nm, .int sz, .ptr fb _] =>
         decide (b ≠ 0) && decide (fb ≠ 0) && decide (0 ≤ nm) && decide (0 ≤ sz) &&
           w.mem.inBounds b o (nm.toNat * sz.toNat) &&
           w.mem.writable b o (nm.toNat * sz.toNat)
     | _ => false)

/-- `qsort`'s post: the array in the buffer is a permutation of its input bytes
with the same length. Orderedness is by the call site's comparator, a function
pointer outside this layer; the comparator-determined order is an object-model
item, deferred. -/
def qsortPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  ∃ b : Block, ∃ o : Offset, ∃ nm : Nat, ∃ sz : Nat, ∃ fb : Block, ∃ fo : Offset,
  ∃ arr : List UInt8, ∃ arr' : List UInt8,
    args = [.ptr b o, .int (nm : Int), .int (sz : Int), .ptr fb fo] ∧
    memBytesEq w.mem b o arr ∧ arr.length = nm * sz ∧
    multisetEqB arr arr' = true ∧
    arr'.length = arr.length ∧
    w'.mem = memWriteBytes w.mem b o arr' ∧
    memBytesEq w'.mem b o arr' ∧
    w'.fds = w.fds ∧ w'.files = w.files ∧ w'.errno = w.errno ∧ v = .undef

/-- The `qsort` contract. -/
def qsortCore : Core where
  pre := qsortPre
  post := qsortPost
  effect := { Effect.empty with writes := Footprint.empty, bufferWrites := [0]}

def qsortContract : Contract := qsortCore.toContract "qsort" .other ⟨4, false⟩

/-- `__builtin_c23_va_start`'s precondition: a writable `va_list` object. -/
def vaStartPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr ap apo, _] => decide (ap ≠ 0) && w.mem.inBounds ap apo 24 &&
         w.mem.writable ap apo 24
     | _ => false)

/-- The builtin's post: the `va_list` object initialized, no value. -/
def vaStartPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  ∃ ap : Block, ∃ apo : Offset, ∃ second : Val,
    args = [.ptr ap apo, second] ∧ v = .undef ∧
    w'.mem = memWriteBytes w.mem ap apo (List.replicate 24 (0 : UInt8)) ∧
    w'.fds = w.fds ∧ w'.files = w.files ∧ w'.errno = w.errno

/-- The `__builtin_c23_va_start` contract. -/
def vaStartCore : Core where
  pre := vaStartPre
  post := vaStartPost
  effect := { Effect.empty with writes := Footprint.empty, bufferWrites := [0]}

def vaStartContract : Contract :=
  vaStartCore.toContract "__builtin_c23_va_start" .compilerBuiltin ⟨2, false⟩

/-- `__builtin_va_end`'s precondition: a writable `va_list` object. -/
def vaEndPre (w : World) (args : List Val) : Bool :=
  w.wellFormedB &&
    (match args with
     | [.ptr ap apo] => decide (ap ≠ 0) && w.mem.inBounds ap apo 24 &&
         w.mem.writable ap apo 24
     | _ => false)

/-- `__builtin_va_end`'s post: the `va_list` object cleared, no value. -/
def vaEndPost (w : World) (args : List Val) (w' : World) (v : Val) : Prop :=
  ∃ ap : Block, ∃ apo : Offset,
    args = [.ptr ap apo] ∧ v = .undef ∧
    w'.mem = memWriteBytes w.mem ap apo (List.replicate 24 (0 : UInt8)) ∧
    w'.fds = w.fds ∧ w'.files = w.files ∧ w'.errno = w.errno

/-- The `__builtin_va_end` contract. -/
def vaEndCore : Core where
  pre := vaEndPre
  post := vaEndPost
  effect := { Effect.empty with writes := Footprint.empty, bufferWrites := [0]}

def vaEndContract : Contract :=
  vaEndCore.toContract "__builtin_va_end" .compilerBuiltin ⟨1, false⟩

/-! ## process laws -/

/-- The credential reads return the process's values and change nothing; the
effective-id change and the refused operations are stated alternatives. -/
theorem credential_laws :
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      getuidCore.post w args w' v → v = .int (w.creds.uid : Int) ∧ w' = w) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      geteuidCore.post w args w' v → v = .int (w.creds.euid : Int) ∧ w' = w) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      getgidCore.post w args w' v → v = .int (w.creds.gid : Int) ∧ w' = w) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      getpidCore.post w args w' v → v = .int (w.pid : Int) ∧ w' = w) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      getloginCore.post w args w' v →
        (w.creds.login ≠ [] ∧ v = .ptr loginBlock 0 ∧ w' = w) ∨
          (w.creds.login = [] ∧ v = .ptr 0 0 ∧ w' = w)) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      seteuidCore.post w args w' v →
        (∃ uid : Nat, v = .int 0 ∧ w'.creds.euid = uid) ∨
          (v = .int (-1) ∧ w'.errno = some .eperm)) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      killCore.post w args w' v →
        (v = .int 0 ∧ w' = w) ∨ (v = .int (-1) ∧ w'.errno = some .eperm)) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      prctlCore.post w args w' v →
        (v = .int 0 ∧ w' = w) ∨ (v = .int (-1) ∧ w'.errno = some .einval)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w args w' v h
    obtain ⟨-, hv, hw⟩ := h
    exact ⟨hv, hw⟩
  · intro w args w' v h
    obtain ⟨-, hv, hw⟩ := h
    exact ⟨hv, hw⟩
  · intro w args w' v h
    obtain ⟨-, hv, hw⟩ := h
    exact ⟨hv, hw⟩
  · intro w args w' v h
    obtain ⟨-, hv, hw⟩ := h
    exact ⟨hv, hw⟩
  · intro w args w' v h
    obtain ⟨-, hlogin⟩ := h
    exact hlogin
  · intro w args w' v h
    rcases h with hs | hf
    · obtain ⟨uid, h'⟩ := hs
      exact Or.inl ⟨uid, h'.2.1, by rw [h'.2.2]⟩
    · obtain ⟨uid, h'⟩ := hf
      exact Or.inr ⟨h'.2.1, failedFrom_errno h'.2.2⟩
  · intro w args w' v h
    rcases h with hs | hf
    · obtain ⟨pid, sg, h'⟩ := hs
      exact Or.inl ⟨h'.2.1, h'.2.2⟩
    · obtain ⟨pid, sg, h'⟩ := hf
      exact Or.inr ⟨h'.2.1, failedFrom_errno h'.2.2⟩
  · intro w args w' v h
    rcases h with hs | hf
    · obtain ⟨hargs, hv, hw⟩ := hs
      exact Or.inl ⟨hv, hw⟩
    · obtain ⟨hargs, hv, hfail⟩ := hf
      exact Or.inr ⟨hv, failedFrom_errno hfail⟩

/-- The fail-stop contracts have no returning post: their `post` is `False` and
their effect declares `noReturn`. -/
theorem fail_stop_laws :
    exitCore.effect.noReturn = true ∧
      (∀ (w : World) (args : List Val) (w' : World) (v : Val),
        exitCore.post w args w' v → False) ∧
    abortCore.effect.noReturn = true ∧
      (∀ (w : World) (args : List Val) (w' : World) (v : Val),
        abortCore.post w args w' v → False) ∧
    assertFailCore.effect.noReturn = true ∧
      (∀ (w : World) (args : List Val) (w' : World) (v : Val),
        assertFailCore.post w args w' v → False) :=
  ⟨rfl, fun _ _ _ _ h => h, rfl, fun _ _ _ _ h => h, rfl, fun _ _ _ _ h => h⟩

/-- `atexit` registers the handler and returns `0` without running it. -/
theorem atexit_laws {w : World} {args : List Val} {w' : World} {v : Val}
    (h : atexitCore.post w args w' v) :
    ∃ b : Block, v = .int 0 ∧ w'.exitHandlers = w.exitHandlers ++ [b] := by
  obtain ⟨b, -, -, hv, hw⟩ := h
  exact ⟨b, hv, by rw [hw]⟩

/-- The clock calls report `0` and change nothing; no clock is modeled. -/
theorem time_laws :
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      sleepCore.post w args w' v →
        ∃ n : Int, args = [.int n] ∧ v = .int 0 ∧ w' = w) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      usleepCore.post w args w' v →
        ∃ n : Int, args = [.int n] ∧ v = .int 0 ∧ w' = w) :=
  ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩

/-- The dynamic-loading family: `dlopen` appends a fresh handle, `dlclose`
removes it, `dlsym` returns the symbol address, and `dlerror` returns the last
error's message or null. -/
theorem dl_laws :
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      dlopenCore.post w args w' v →
        ((∃ b : Block, ∃ o : Offset, ∃ fl : Int,
            args = [.ptr b o, .int fl] ∧
            v = .ptr dlHandleBlock (w.dlHandles.length + 1) ∧
            w'.dlHandles = w.dlHandles ++ [w.dlHandles.length + 1]) ∨
          (v = .ptr 0 0 ∧ w'.errno = some .enoent))) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      dlcloseCore.post w args w' v →
        (∃ ho : Offset, v = .int 0 ∧
            w' = { w with dlHandles := w.dlHandles.filter (fun h => h ≠ ho) }) ∨
          (v = .int (-1) ∧ w'.errno = some .einval)) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      dlsymCore.post w args w' v →
        (v = .ptr symbolBlock 0) ∨ (v = .ptr 0 0 ∧ w'.errno = some .enoent)) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      dlerrorCore.post w args w' v →
        (v = .ptr 0 0 ∧ w' = w) ∨ (v = .ptr dlErrorBlock 0 ∧ w' = w)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w args w' v h
    rcases h with hs | hf
    · obtain ⟨b, o, fl, h'⟩ := hs
      exact Or.inl ⟨b, o, fl, h'.1, h'.2.1, h'.2.2.1⟩
    · obtain ⟨b, o, fl, h'⟩ := hf
      exact Or.inr ⟨h'.2.1, failedFrom_errno h'.2.2⟩
  · intro w args w' v h
    rcases h with hs | hf
    · obtain ⟨hb, ho, h'⟩ := hs
      exact Or.inl ⟨ho, h'.2.1, h'.2.2⟩
    · obtain ⟨hb, ho, h'⟩ := hf
      exact Or.inr ⟨h'.2.1, failedFrom_errno h'.2.2⟩
  · intro w args w' v h
    rcases h with hs | hf
    · obtain ⟨hb, ho, nb, no, name, h'⟩ := hs
      exact Or.inl h'.2.2.2.1
    · obtain ⟨hb, ho, nb, no, h'⟩ := hf
      exact Or.inr ⟨h'.2.2.1, failedFrom_errno h'.2.2.2⟩
  · intro w args w' v h
    obtain ⟨-, hv⟩ := h
    exact hv

/-- `syslog` appends one record to the log stream and carries no value. -/
theorem syslog_laws {w : World} {args : List Val} {w' : World} {v : Val}
    (h : syslogCore.post w args w' v) :
    ∃ msg : List UInt8, w'.log = w.log ++ [msg] := by
  obtain ⟨-, -, -, -, msg, -, -, hlog, -, -, -, -⟩ := h
  exact ⟨msg, hlog⟩

/-- `qsort` leaves a permutation of the array's bytes in the buffer with the
same extent; the order is the call-site comparator's, outside this layer. -/
theorem qsort_laws {w : World} {args : List Val} {w' : World} {v : Val}
    (h : qsortCore.post w args w' v) :
    ∃ b : Block, ∃ o : Offset, ∃ arr : List UInt8, ∃ arr' : List UInt8,
      memBytesEq w.mem b o arr ∧ multisetEqB arr arr' = true ∧
        arr'.length = arr.length ∧ memBytesEq w'.mem b o arr' := by
  obtain ⟨b, o, -, -, -, -, arr, arr', -, hmem, -, hperm, hlen, -, hbytes,
    -, -, -, -⟩ := h
  exact ⟨b, o, arr, arr', hmem, hperm, hlen, hbytes⟩

/-- The compiler builtins initialize and clear the `va_list` object. -/
theorem builtin_laws :
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      vaStartCore.post w args w' v →
        ∃ ap : Block, ∃ apo : Offset,
          w'.mem = memWriteBytes w.mem ap apo (List.replicate 24 0)) ∧
    (∀ (w : World) (args : List Val) (w' : World) (v : Val),
      vaEndCore.post w args w' v →
        ∃ ap : Block, ∃ apo : Offset,
          w'.mem = memWriteBytes w.mem ap apo (List.replicate 24 0)) := by
  refine ⟨?_, ?_⟩
  · intro w args w' v h
    obtain ⟨ap, apo, -, -, -, hmem, -, -, -⟩ := h
    exact ⟨ap, apo, hmem⟩
  · intro w args w' v h
    obtain ⟨ap, apo, -, -, hmem, -, -, -⟩ := h
    exact ⟨ap, apo, hmem⟩

/-- The observed `syscall` call site is a capability-set request: it succeeds
with the world unchanged or is refused with `EPERM`. -/
theorem syscall_laws {w : World} {args : List Val} {w' : World} {v : Val}
    (h : syscallCore.post w args w' v) :
    (v = .int 0 ∧ w' = w) ∨ (v = .int (-1) ∧ w'.errno = some .eperm) := by
  rcases h with hs | hf
  · obtain ⟨-, -, -, -, -, hv, hw⟩ := hs
    exact Or.inl ⟨hv, hw⟩
  · obtain ⟨-, -, -, -, -, hv, hfail⟩ := hf
    exact Or.inr ⟨hv, failedFrom_errno hfail⟩

/-! ## process witnesses -/

/-- A heap with block `1` holding `vals` in a 24-byte writable allocation and
block `2` a fresh eight-byte pointer cell. -/
def procHeap (vals : List UInt8) : Mem where
  blocks := fun x =>
    if x = 1 then
      some { size := 24
             data := fun j => if j < vals.length then MemVal.byte (vals.getD j 0) else MemVal.byte 0
             writable := fun _ => true }
    else if x = 2 then some (Alloc.fresh 8)
    else none
  next := 3

/-- The world the process witnesses start from. -/
def procWorld (vals : List UInt8) : World := { World.empty with mem := procHeap vals }

theorem procWorld_wf (vals : List UInt8) : (procWorld vals).wellFormedB = true := by
  simp [procWorld, procHeap, World.wellFormedB, World.empty, Mem.empty]

/-- A world with uid, gid and effective ids all `1000`. -/
def credWorld : World :=
  { World.empty with
    creds := { uid := 1000, gid := 1000, euid := 1000, egid := 1000, login := [] } }

theorem credWorld_wf : credWorld.wellFormedB = true := by
  simp [credWorld, World.wellFormedB, World.empty, Mem.empty]

/-- `getuid` returns the process's uid. -/
theorem credential_witness :
    getuidCore.pre credWorld [] = true ∧ getuidPost credWorld [] credWorld (.int 1000) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp [getuidCore, procReadPre, credWorld_wf, decide_eq_true_eq]

/-- A fail-stop call has no returning post. -/
theorem fail_stop_witness :
    exitCore.effect.noReturn = true ∧ ¬ exitCore.post World.empty [.int 1] World.empty .undef :=
  ⟨rfl, fun h => h⟩

/-- `atexit` appends the handler and returns `0`. -/
theorem atexit_witness :
    atexitCore.pre World.empty [.ptr 1 0] = true ∧
      atexitPost World.empty [.ptr 1 0]
        { World.empty with exitHandlers := [1] } (.int 0) := by
  refine ⟨?_, 1, 0, rfl, rfl, rfl⟩
  simp [atexitCore, atexitPre, World.wellFormedB, World.empty, Mem.empty, decide_eq_true_eq]

/-- `sleep` reports `0` and changes nothing. -/
theorem time_witness :
    sleepCore.pre World.empty [.int 1] = true ∧
      sleepPost World.empty [.int 1] World.empty (.int 0) := by
  refine ⟨?_, 1, rfl, rfl, rfl⟩
  simp [sleepCore, sleepPre, World.wellFormedB, World.empty, Mem.empty, decide_eq_true_eq]

/-- `dlopen` appends the first handle. -/
theorem dl_witness :
    dlopenCore.pre World.empty [.ptr 1 0, .int 1] = true ∧
      dlopenPost World.empty [.ptr 1 0, .int 1]
        { World.empty with dlHandles := [1] } (.ptr dlHandleBlock 1) := by
  refine ⟨?_, Or.inl ⟨1, 0, 1, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  simp [dlopenCore, dlopenPre, World.wellFormedB, World.empty, Mem.empty, decide_eq_true_eq]

/-- `syslog` appends one record. -/
theorem syslog_witness :
    syslogCore.pre World.empty [.int 6, .ptr 1 0, .int 42] = true ∧
      syslogPost World.empty [.int 6, .ptr 1 0, .int 42]
        { World.empty with log := [[1, 2, 3]] } .undef := by
  refine ⟨?_, 6, 1, 0, [.int 42], [1, 2, 3], rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [syslogCore, syslogPre, World.wellFormedB, World.empty, Mem.empty, decide_eq_true_eq]

/-- `qsort` permutes `[3, 1, 2]` into `[1, 2, 3]` in the buffer. -/
theorem qsort_witness :
    qsortCore.pre (procWorld [3, 1, 2]) [.ptr 1 0, .int 3, .int 1, .ptr 2 0] = true ∧
      qsortPost (procWorld [3, 1, 2]) [.ptr 1 0, .int 3, .int 1, .ptr 2 0]
        { procWorld [3, 1, 2] with
          mem := memWriteBytes (procWorld [3, 1, 2]).mem 1 0 [1, 2, 3] } .undef := by
  refine ⟨?_, 1, 0, 3, 1, 2, 0, [3, 1, 2], [1, 2, 3], rfl, ?_, rfl, by decide,
    rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  · simp only [qsortCore, qsortPre]
    rw [procWorld_wf]
    decide
  · intro i hi
    have h3 : i < 3 := by simpa using hi
    have hi24 : i < 24 := by omega
    simp [procWorld, procHeap, Mem.cell?, h3, hi24]
  · intro i hi
    have hi3 : i < 3 := hi
    have hi' : i < [1, 2, 3].length := hi
    have hcell := memWriteBytes_cell_self (procWorld [3, 1, 2]).mem 1 0 [1, 2, 3]
      (blk := { size := 24
                data := fun j => if j < [3, 1, 2].length then MemVal.byte ([3, 1, 2].getD j 0)
                          else MemVal.byte 0
                writable := fun _ => true })
      (by simp [procWorld, procHeap]) (by decide) hi'
    exact hcell

/-- `__builtin_c23_va_start` initializes the `va_list` object. -/
theorem builtin_witness :
    vaStartCore.pre (procWorld []) [.ptr 1 0, .int 0] = true ∧
      vaStartPost (procWorld []) [.ptr 1 0, .int 0]
        { procWorld [] with
          mem := memWriteBytes (procWorld []).mem 1 0 (List.replicate 24 0) } .undef := by
  refine ⟨?_, 1, 0, .int 0, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [vaStartCore, vaStartPre]
  rw [procWorld_wf]
  decide

/-- `syscall(SYS_capset, ...)` succeeds with the modeled world unchanged. -/
theorem syscall_witness :
    syscallCore.pre World.empty [.int 126, .ptr 1 0, .ptr 2 0] = true ∧
      syscallPost World.empty [.int 126, .ptr 1 0, .ptr 2 0] World.empty (.int 0) := by
  refine ⟨?_, Or.inl ⟨1, 0, 2, 0, rfl, rfl, rfl⟩⟩
  simp [syscallCore, syscallPre, World.wellFormedB, World.empty, Mem.empty, decide_eq_true_eq]

/-! ## Axiom report -/

#print axioms credential_laws
#print axioms fail_stop_laws
#print axioms atexit_laws
#print axioms time_laws
#print axioms dl_laws
#print axioms syslog_laws
#print axioms qsort_laws
#print axioms builtin_laws
#print axioms syscall_laws
#print axioms qsort_witness

end Sealean.Extern
