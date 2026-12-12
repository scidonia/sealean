/-
The exported inventory of the 85 external and compiler-builtin symbols the
pinned program calls: one constructor per symbol, its exact C spelling, the role
the frozen role table gives it, its argument shape, and its contract from the
family modules.

`rows` is the table; `emitTable` renders one `TABLE<TAB>symbol<TAB>role` line per
row for the executable comparison with `calls.tsv` and `roles.tsv`. The
structural facts proved here are about the Lean table itself — the symbol
spellings are distinct, the symbols are distinct, the length is `85`, and the
thirteen role counts are the frozen ones. The equality to the frozen tables is
the composition of these facts with that comparison; neither half alone is the
equality.
-/

import Sealean.Semantics.ExternWorld
import Sealean.Semantics.ExternFd
import Sealean.Semantics.ExternString
import Sealean.Semantics.ExternProcess

namespace Sealean.Extern

open Sealean.Contracts

/-- One symbol of the frozen external call inventory. -/
inductive Sym where
  | symAssertFail
  | symBuiltinC23VaStart
  | symBuiltinVaEnd
  | symErrnoLocation
  | symAbort
  | symAccess
  | symAtexit
  | symBzero
  | symCalloc
  | symClose
  | symDlclose
  | symDlerror
  | symDlopen
  | symDlsym
  | symExit
  | symExplicitBzero
  | symFchmod
  | symFchown
  | symFclose
  | symFdatasync
  | symFdopen
  | symFerror
  | symFflush
  | symFgets
  | symFileno
  | symFopen
  | symFprintf
  | symFputs
  | symFree
  | symFseek
  | symFstat
  | symFsync
  | symGetc
  | symGeteuid
  | symGetgid
  | symGetline
  | symGetlogin
  | symGetpid
  | symGetpwnam
  | symGetpwnamR
  | symGetpwuid
  | symGetpwuidR
  | symGetuid
  | symKill
  | symLckpwdf
  | symLink
  | symMalloc
  | symMemcpy
  | symMkostemp
  | symOpen
  | symPrctl
  | symPrintf
  | symPutc
  | symQsort
  | symRead
  | symReallocarray
  | symRename
  | symSeteuid
  | symSleep
  | symSscanf
  | symStat
  | symStpcpy
  | symStrcasecmp
  | symStrchr
  | symStrcmp
  | symStrcpy
  | symStrdup
  | symStrerror
  | symStrlen
  | symStrncasecmp
  | symStrncmp
  | symStrsep
  | symStrspn
  | symStrtoimax
  | symStrtoumax
  | symSyscall
  | symSyslog
  | symUlckpwdf
  | symUnlink
  | symUsleep
  | symUtime
  | symVasprintf
  | symVfprintf
  | symVsnprintf
  | symWrite
deriving DecidableEq, Repr

/-- The exact C spelling of a symbol. -/
def Sym.toString : Sym → String
  | .symAssertFail => "__assert_fail"
  | .symBuiltinC23VaStart => "__builtin_c23_va_start"
  | .symBuiltinVaEnd => "__builtin_va_end"
  | .symErrnoLocation => "__errno_location"
  | .symAbort => "abort"
  | .symAccess => "access"
  | .symAtexit => "atexit"
  | .symBzero => "bzero"
  | .symCalloc => "calloc"
  | .symClose => "close"
  | .symDlclose => "dlclose"
  | .symDlerror => "dlerror"
  | .symDlopen => "dlopen"
  | .symDlsym => "dlsym"
  | .symExit => "exit"
  | .symExplicitBzero => "explicit_bzero"
  | .symFchmod => "fchmod"
  | .symFchown => "fchown"
  | .symFclose => "fclose"
  | .symFdatasync => "fdatasync"
  | .symFdopen => "fdopen"
  | .symFerror => "ferror"
  | .symFflush => "fflush"
  | .symFgets => "fgets"
  | .symFileno => "fileno"
  | .symFopen => "fopen"
  | .symFprintf => "fprintf"
  | .symFputs => "fputs"
  | .symFree => "free"
  | .symFseek => "fseek"
  | .symFstat => "fstat"
  | .symFsync => "fsync"
  | .symGetc => "getc"
  | .symGeteuid => "geteuid"
  | .symGetgid => "getgid"
  | .symGetline => "getline"
  | .symGetlogin => "getlogin"
  | .symGetpid => "getpid"
  | .symGetpwnam => "getpwnam"
  | .symGetpwnamR => "getpwnam_r"
  | .symGetpwuid => "getpwuid"
  | .symGetpwuidR => "getpwuid_r"
  | .symGetuid => "getuid"
  | .symKill => "kill"
  | .symLckpwdf => "lckpwdf"
  | .symLink => "link"
  | .symMalloc => "malloc"
  | .symMemcpy => "memcpy"
  | .symMkostemp => "mkostemp"
  | .symOpen => "open"
  | .symPrctl => "prctl"
  | .symPrintf => "printf"
  | .symPutc => "putc"
  | .symQsort => "qsort"
  | .symRead => "read"
  | .symReallocarray => "reallocarray"
  | .symRename => "rename"
  | .symSeteuid => "seteuid"
  | .symSleep => "sleep"
  | .symSscanf => "sscanf"
  | .symStat => "stat"
  | .symStpcpy => "stpcpy"
  | .symStrcasecmp => "strcasecmp"
  | .symStrchr => "strchr"
  | .symStrcmp => "strcmp"
  | .symStrcpy => "strcpy"
  | .symStrdup => "strdup"
  | .symStrerror => "strerror"
  | .symStrlen => "strlen"
  | .symStrncasecmp => "strncasecmp"
  | .symStrncmp => "strncmp"
  | .symStrsep => "strsep"
  | .symStrspn => "strspn"
  | .symStrtoimax => "strtoimax"
  | .symStrtoumax => "strtoumax"
  | .symSyscall => "syscall"
  | .symSyslog => "syslog"
  | .symUlckpwdf => "ulckpwdf"
  | .symUnlink => "unlink"
  | .symUsleep => "usleep"
  | .symUtime => "utime"
  | .symVasprintf => "vasprintf"
  | .symVfprintf => "vfprintf"
  | .symVsnprintf => "vsnprintf"
  | .symWrite => "write"

/-- A row of the exported table. -/
structure SymbolSpec where
  sym : Sym
  role : Role
  arity : ArgShape
  contract : Contract

/-- A row from a family core: the symbol's spelling, the row's role and arity,
and the core's pre, post and effect. -/
def mkRowC (s : Sym) (role : Role) (arity : ArgShape) (c : Core) : SymbolSpec :=
  { sym := s, role := role, arity := arity,
    contract := c.toContract s.toString role arity }

/-- The exported table: one row per symbol. -/
def rows : List SymbolSpec :=
  [
    mkRowC .symAssertFail .assertRole ⟨4, false⟩ assertFailCore,
    mkRowC .symBuiltinC23VaStart .compilerBuiltin ⟨2, false⟩ vaStartCore,
    mkRowC .symBuiltinVaEnd .compilerBuiltin ⟨1, false⟩ vaEndCore,
    mkRowC .symErrnoLocation .errnoRole ⟨0, false⟩ errnoLocationCore,
    mkRowC .symAbort .process ⟨0, false⟩ abortCore,
    mkRowC .symAccess .fdFile ⟨2, false⟩ accessCore,
    mkRowC .symAtexit .process ⟨1, false⟩ atexitCore,
    mkRowC .symBzero .stringFormat ⟨2, false⟩ bzeroCore,
    mkRowC .symCalloc .alloc ⟨2, false⟩ callocCore,
    mkRowC .symClose .fdFile ⟨1, false⟩ closeCore,
    mkRowC .symDlclose .dl ⟨1, false⟩ dlcloseCore,
    mkRowC .symDlerror .dl ⟨0, false⟩ dlerrorCore,
    mkRowC .symDlopen .dl ⟨2, false⟩ dlopenCore,
    mkRowC .symDlsym .dl ⟨2, false⟩ dlsymCore,
    mkRowC .symExit .process ⟨1, false⟩ exitCore,
    mkRowC .symExplicitBzero .stringFormat ⟨2, false⟩ explicitBzeroCore,
    mkRowC .symFchmod .fdFile ⟨2, false⟩ fchmodCore,
    mkRowC .symFchown .fdFile ⟨3, false⟩ fchownCore,
    mkRowC .symFclose .fdFile ⟨1, false⟩ fcloseCore,
    mkRowC .symFdatasync .fdFile ⟨1, false⟩ fdatasyncCore,
    mkRowC .symFdopen .fdFile ⟨2, false⟩ fdopenCore,
    mkRowC .symFerror .fdFile ⟨1, false⟩ ferrorCore,
    mkRowC .symFflush .fdFile ⟨1, false⟩ fflushCore,
    mkRowC .symFgets .fdFile ⟨3, false⟩ fgetsCore,
    mkRowC .symFileno .fdFile ⟨1, false⟩ filenoCore,
    mkRowC .symFopen .fdFile ⟨2, false⟩ fopenCore,
    mkRowC .symFprintf .stringFormat ⟨2, true⟩ fprintfCore,
    mkRowC .symFputs .stringFormat ⟨2, false⟩ fputsCore,
    mkRowC .symFree .alloc ⟨1, false⟩ freeCore,
    mkRowC .symFseek .fdFile ⟨3, false⟩ fseekCore,
    mkRowC .symFstat .fdFile ⟨2, false⟩ fstatCore,
    mkRowC .symFsync .fdFile ⟨1, false⟩ fsyncCore,
    mkRowC .symGetc .fdFile ⟨1, false⟩ getcCore,
    mkRowC .symGeteuid .process ⟨0, false⟩ geteuidCore,
    mkRowC .symGetgid .process ⟨0, false⟩ getgidCore,
    mkRowC .symGetline .fdFile ⟨3, false⟩ getlineCore,
    mkRowC .symGetlogin .process ⟨0, false⟩ getloginCore,
    mkRowC .symGetpid .process ⟨0, false⟩ getpidCore,
    mkRowC .symGetpwnam .passwdGroup ⟨1, false⟩ getpwnamCore,
    mkRowC .symGetpwnamR .passwdGroup ⟨4, false⟩ getpwnamrCore,
    mkRowC .symGetpwuid .passwdGroup ⟨1, false⟩ getpwuidCore,
    mkRowC .symGetpwuidR .passwdGroup ⟨4, false⟩ getpwuidrCore,
    mkRowC .symGetuid .process ⟨0, false⟩ getuidCore,
    mkRowC .symKill .process ⟨2, false⟩ killCore,
    mkRowC .symLckpwdf .passwdGroup ⟨0, false⟩ lckpwdfCore,
    mkRowC .symLink .fdFile ⟨2, false⟩ linkCore,
    mkRowC .symMalloc .alloc ⟨1, false⟩ mallocCore,
    mkRowC .symMemcpy .stringFormat ⟨3, false⟩ memcpyCore,
    mkRowC .symMkostemp .fdFile ⟨2, false⟩ mkostempCore,
    mkRowC .symOpen .fdFile ⟨3, false⟩ openCore,
    mkRowC .symPrctl .process ⟨1, true⟩ prctlCore,
    mkRowC .symPrintf .stringFormat ⟨1, true⟩ printfCore,
    mkRowC .symPutc .fdFile ⟨2, false⟩ putcCore,
    mkRowC .symQsort .other ⟨4, false⟩ qsortCore,
    mkRowC .symRead .fdFile ⟨3, false⟩ readCore,
    mkRowC .symReallocarray .alloc ⟨3, false⟩ reallocCore,
    mkRowC .symRename .fdFile ⟨2, false⟩ renameCore,
    mkRowC .symSeteuid .process ⟨1, false⟩ seteuidCore,
    mkRowC .symSleep .process ⟨1, false⟩ sleepCore,
    mkRowC .symSscanf .stringFormat ⟨3, false⟩ sscanfCore,
    mkRowC .symStat .fdFile ⟨2, false⟩ statCore,
    mkRowC .symStpcpy .stringFormat ⟨2, false⟩ stpcpyCore,
    mkRowC .symStrcasecmp .stringFormat ⟨2, false⟩ strcasecmpCore,
    mkRowC .symStrchr .stringFormat ⟨2, false⟩ strchrCore,
    mkRowC .symStrcmp .stringFormat ⟨2, false⟩ strcmpCore,
    mkRowC .symStrcpy .stringFormat ⟨2, false⟩ strcpyCore,
    mkRowC .symStrdup .alloc ⟨1, false⟩ strdupCore,
    mkRowC .symStrerror .stringFormat ⟨1, false⟩ strerrorCore,
    mkRowC .symStrlen .stringFormat ⟨1, false⟩ strlenCore,
    mkRowC .symStrncasecmp .stringFormat ⟨3, false⟩ strncasecmpCore,
    mkRowC .symStrncmp .stringFormat ⟨3, false⟩ strncmpCore,
    mkRowC .symStrsep .stringFormat ⟨2, false⟩ strsepCore,
    mkRowC .symStrspn .stringFormat ⟨2, false⟩ strspnCore,
    mkRowC .symStrtoimax .stringFormat ⟨3, false⟩ strtoimaxCore,
    mkRowC .symStrtoumax .stringFormat ⟨3, false⟩ strtoumaxCore,
    mkRowC .symSyscall .process ⟨3, false⟩ syscallCore,
    mkRowC .symSyslog .syslogRole ⟨2, true⟩ syslogCore,
    mkRowC .symUlckpwdf .passwdGroup ⟨0, false⟩ ulckpwdfCore,
    mkRowC .symUnlink .fdFile ⟨1, false⟩ unlinkCore,
    mkRowC .symUsleep .process ⟨1, false⟩ usleepCore,
    mkRowC .symUtime .fdFile ⟨2, false⟩ utimeCore,
    mkRowC .symVasprintf .stringFormat ⟨3, false⟩ vasprintfCore,
    mkRowC .symVfprintf .stringFormat ⟨3, false⟩ vfprintfCore,
    mkRowC .symVsnprintf .stringFormat ⟨4, false⟩ vsnprintfCore,
    mkRowC .symWrite .fdFile ⟨3, false⟩ writeCore
    ]

/-- The row's contract is keyed by its symbol and carries its role and arity. -/
def rowSpec (r : SymbolSpec) : Prop :=
  r.contract.name = r.sym.toString ∧ r.contract.role = r.role ∧
    r.contract.arity = r.arity

/-- Computable form of `rowSpec`. -/
def rowSpecB (r : SymbolSpec) : Bool :=
  decide (r.contract.name = r.sym.toString) &&
    decide (r.contract.role = r.role) && decide (r.contract.arity = r.arity)

/-- The table's length is the frozen count. -/
theorem rows_length : rows.length = 85 := by decide

/-- The table's symbols are distinct. -/
theorem rows_symbols_nodup : (rows.map (fun r => r.sym)).Nodup := by decide

/-- The table's emitted spellings are distinct. -/
theorem rows_spellings_nodup : (rows.map (fun r => r.sym.toString)).Nodup := by decide

/-- Every row's contract is keyed by its symbol and carries its role and its
arity. -/
theorem row_spec {r : SymbolSpec} (hr : r ∈ rows) : rowSpec r := by
  have hall : rows.all rowSpecB = true := by decide
  have h := List.all_eq_true.mp hall r hr
  unfold rowSpecB at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.1, of_decide_eq_true h.1.2,
    of_decide_eq_true h.2⟩

/-- The row structure check: the length, the symbol and spelling distinctness,
and every row's `rowSpec`. -/
theorem rows_wellformed : rows.all rowSpecB = true := by decide

/-! ## Role counts -/

/-- The thirteen role counts, in the frozen order. -/
theorem role_counts :
    (rows.filter (fun r => r.role = .fdFile)).length = 27 ∧
    (rows.filter (fun r => r.role = .stringFormat)).length = 23 ∧
    (rows.filter (fun r => r.role = .process)).length = 14 ∧
    (rows.filter (fun r => r.role = .passwdGroup)).length = 6 ∧
    (rows.filter (fun r => r.role = .alloc)).length = 5 ∧
    (rows.filter (fun r => r.role = .dl)).length = 4 ∧
    (rows.filter (fun r => r.role = .compilerBuiltin)).length = 2 ∧
    (rows.filter (fun r => r.role = .errnoRole)).length = 1 ∧
    (rows.filter (fun r => r.role = .syslogRole)).length = 1 ∧
    (rows.filter (fun r => r.role = .assertRole)).length = 1 ∧
    (rows.filter (fun r => r.role = .other)).length = 1 ∧
    (rows.filter (fun r => r.role = .getopt)).length = 0 ∧
    (rows.filter (fun r => r.role = .timeRandom)).length = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- The frozen inventory calls no `getopt`. -/
theorem getopt_empty : ∀ r ∈ rows, r.role ≠ .getopt := by
  intro r hr h
  have hall : rows.all (fun r => decide (r.role ≠ .getopt)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall r hr) h

/-- The frozen inventory calls no time or random function. -/
theorem time_random_empty : ∀ r ∈ rows, r.role ≠ .timeRandom := by
  intro r hr h
  have hall : rows.all (fun r => decide (r.role ≠ .timeRandom)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall r hr) h

/-- The passwd/group role contains only passwd symbols: no group lookup is
called by the frozen inventory. -/
theorem group_calls_empty : ∀ r ∈ rows, r.role = .passwdGroup →
    r.sym.toString = "getpwnam" ∨ r.sym.toString = "getpwnam_r" ∨
      r.sym.toString = "getpwuid" ∨ r.sym.toString = "getpwuid_r" ∨
      r.sym.toString = "lckpwdf" ∨ r.sym.toString = "ulckpwdf" := by
  intro r hr hrole
  have hall : rows.all (fun r => decide (r.role = .passwdGroup →
      r.sym.toString = "getpwnam" ∨ r.sym.toString = "getpwnam_r" ∨
        r.sym.toString = "getpwuid" ∨ r.sym.toString = "getpwuid_r" ∨
        r.sym.toString = "lckpwdf" ∨ r.sym.toString = "ulckpwdf")) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hall r hr) hrole

/-- The table rendered as `TABLE<TAB>symbol<TAB>role` lines, the machine-readable
form the comparison script reads. -/
def emitTable : List String :=
  rows.map (fun r => "TABLE\t" ++ r.sym.toString ++ "\t" ++ r.role.toString)

/-! ## Axiom report -/

#print axioms rows_length
#print axioms rows_symbols_nodup
#print axioms rows_spellings_nodup
#print axioms row_spec
#print axioms rows_wellformed
#print axioms role_counts
#print axioms getopt_empty
#print axioms time_random_empty
#print axioms group_calls_empty

end Sealean.Extern
