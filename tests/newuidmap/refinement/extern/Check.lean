/-
The executable and axiom checks for the libc/syscall contract layer.

Every theorem the layer rests on is reported here, the table's structural facts
are guarded, and one concrete fixture per family runs its precondition. The
`TABLE` lines emitted at the end are the machine-readable form of the frozen
symbol inventory; `inventory-check.sh` compares them with `calls.tsv` and
`roles.tsv`.
-/
import Sealean.Semantics.ExternInventory
import Sealean.Semantics.ExternBridge

namespace RefinementExternCheck

open Sealean.Extern
open Sealean.Contracts

/-! ## Axiom census -/

#print axioms Sealean.Extern.World.empty_wellFormed
#print axioms Sealean.Extern.errnoLocation_stable
#print axioms Sealean.Extern.errnoLocation_witness

#print axioms Sealean.Extern.open_laws
#print axioms Sealean.Extern.close_laws
#print axioms Sealean.Extern.read_laws
#print axioms Sealean.Extern.write_laws
#print axioms Sealean.Extern.fstat_laws
#print axioms Sealean.Extern.fopen_laws
#print axioms Sealean.Extern.fdopen_laws
#print axioms Sealean.Extern.fileno_laws
#print axioms Sealean.Extern.fclose_laws
#print axioms Sealean.Extern.fflush_laws
#print axioms Sealean.Extern.ferror_laws
#print axioms Sealean.Extern.getc_laws
#print axioms Sealean.Extern.putc_laws
#print axioms Sealean.Extern.fgets_laws
#print axioms Sealean.Extern.getline_laws
#print axioms Sealean.Extern.fseek_laws
#print axioms Sealean.Extern.stdio_laws
#print axioms Sealean.Extern.access_laws
#print axioms Sealean.Extern.link_laws
#print axioms Sealean.Extern.unlink_laws
#print axioms Sealean.Extern.rename_laws
#print axioms Sealean.Extern.utime_laws
#print axioms Sealean.Extern.fchmod_laws
#print axioms Sealean.Extern.fchown_laws
#print axioms Sealean.Extern.mkostemp_laws
#print axioms Sealean.Extern.path_laws
#print axioms Sealean.Extern.open_witness
#print axioms Sealean.Extern.close_witness
#print axioms Sealean.Extern.read_witness
#print axioms Sealean.Extern.write_witness
#print axioms Sealean.Extern.fstat_witness
#print axioms Sealean.Extern.stdio_witness
#print axioms Sealean.Extern.path_witness

#print axioms Sealean.Extern.malloc_laws
#print axioms Sealean.Extern.calloc_laws
#print axioms Sealean.Extern.realloc_laws
#print axioms Sealean.Extern.free_laws
#print axioms Sealean.Extern.strdup_laws
#print axioms Sealean.Extern.malloc_witness
#print axioms Sealean.Extern.calloc_witness
#print axioms Sealean.Extern.realloc_witness
#print axioms Sealean.Extern.free_witness
#print axioms Sealean.Extern.strdup_witness

#print axioms Sealean.Extern.passwd_lookup_laws
#print axioms Sealean.Extern.passwd_lock_laws
#print axioms Sealean.Extern.passwd_found_witness
#print axioms Sealean.Extern.passwd_absent_witness
#print axioms Sealean.Extern.passwd_lock_witness

#print axioms Sealean.Extern.strlen_length
#print axioms Sealean.Extern.strcmp_laws
#print axioms Sealean.Extern.strcpy_laws
#print axioms Sealean.Extern.strchr_spn_laws
#print axioms Sealean.Extern.memcpy_laws
#print axioms Sealean.Extern.strto_laws
#print axioms Sealean.Extern.sscanf_laws
#print axioms Sealean.Extern.format_laws
#print axioms Sealean.Extern.strlen_witness
#print axioms Sealean.Extern.strcmp_witness
#print axioms Sealean.Extern.strcpy_witness
#print axioms Sealean.Extern.strchr_witness
#print axioms Sealean.Extern.strto_witness
#print axioms Sealean.Extern.strto_erange_witness
#print axioms Sealean.Extern.vsnprintf_witness
#print axioms Sealean.Extern.sscanf_witness

#print axioms Sealean.Extern.credential_laws
#print axioms Sealean.Extern.fail_stop_laws
#print axioms Sealean.Extern.atexit_laws
#print axioms Sealean.Extern.time_laws
#print axioms Sealean.Extern.dl_laws
#print axioms Sealean.Extern.syslog_laws
#print axioms Sealean.Extern.qsort_laws
#print axioms Sealean.Extern.builtin_laws
#print axioms Sealean.Extern.syscall_laws
#print axioms Sealean.Extern.credential_witness
#print axioms Sealean.Extern.fail_stop_witness
#print axioms Sealean.Extern.atexit_witness
#print axioms Sealean.Extern.time_witness
#print axioms Sealean.Extern.dl_witness
#print axioms Sealean.Extern.syslog_witness
#print axioms Sealean.Extern.qsort_witness
#print axioms Sealean.Extern.builtin_witness
#print axioms Sealean.Extern.syscall_witness

#print axioms Sealean.Extern.rows_length
#print axioms Sealean.Extern.rows_symbols_nodup
#print axioms Sealean.Extern.rows_spellings_nodup
#print axioms Sealean.Extern.row_spec
#print axioms Sealean.Extern.rows_wellformed
#print axioms Sealean.Extern.role_counts
#print axioms Sealean.Extern.getopt_empty
#print axioms Sealean.Extern.time_random_empty
#print axioms Sealean.Extern.group_calls_empty

#print axioms Sealean.Extern.strlenKernel_satisfies
#print axioms Sealean.Extern.worldPreserving_step
#print axioms Sealean.Extern.worldPreserving_worldFrame
#print axioms Sealean.Extern.strlen_step
#print axioms Sealean.Extern.strlen_step_alice

/-! ## The row check

`checkRows` is the computable form of the table's structural claim: the frozen
length, distinct symbols, distinct spellings, the row/contract key agreement
and the thirteen role counts. The positive guard below and the four mutation
guards use the same detector. -/

/-- The thirteen frozen role counts, in the order `role_counts` states them. -/
def expectedRoleCounts : List (Role × Nat) :=
  [(.fdFile, 27), (.stringFormat, 23), (.process, 14), (.passwdGroup, 6),
   (.alloc, 5), (.dl, 4), (.compilerBuiltin, 2), (.errnoRole, 1), (.syslogRole, 1),
   (.assertRole, 1), (.other, 1), (.getopt, 0), (.timeRandom, 0)]

/-- The table's structural check. -/
def checkRows (rs : List SymbolSpec) : Bool :=
  decide (rs.length = 85) &&
    decide ((rs.map (fun r => r.sym)).Nodup) &&
    decide ((rs.map (fun r => r.sym.toString)).Nodup) &&
    rs.all rowSpecB &&
    expectedRoleCounts.all
      (fun p => decide ((rs.filter (fun r => decide (r.role = p.1))).length = p.2))

/-- The `strlen` row, named for the sampled-row guard. -/
def sampledRow : SymbolSpec :=
  { sym := .symStrlen, role := .stringFormat, arity := ⟨1, false⟩,
    contract := strlenContract }

/-- A row that is not in the table: appending it makes the table longer than
`85`. -/
def extraRow : SymbolSpec :=
  { sym := .symWrite, role := .fdFile, arity := ⟨3, false⟩,
    contract := writeContract }

/-- The table with the `strlen` row's role changed to `process` and its contract
left alone. -/
def roleFlippedRows : List SymbolSpec :=
  rows.map (fun r =>
    if decide (r.sym = .symStrlen) then { r with role := .process } else r)

/-! ## Table facts -/

#guard rows.length == 85
#guard checkRows rows
#guard (rows.filter (fun r => decide (r.role = .fdFile))).length == 27
#guard (rows.filter (fun r => decide (r.role = .stringFormat))).length == 23
#guard (rows.filter (fun r => decide (r.role = .process))).length == 14
#guard (rows.filter (fun r => decide (r.role = .passwdGroup))).length == 6
#guard (rows.filter (fun r => decide (r.role = .alloc))).length == 5
#guard (rows.filter (fun r => decide (r.role = .dl))).length == 4
#guard (rows.filter (fun r => decide (r.role = .compilerBuiltin))).length == 2
#guard (rows.filter (fun r => decide (r.role = .errnoRole))).length == 1
#guard (rows.filter (fun r => decide (r.role = .syslogRole))).length == 1
#guard (rows.filter (fun r => decide (r.role = .assertRole))).length == 1
#guard (rows.filter (fun r => decide (r.role = .other))).length == 1
#guard (rows.filter (fun r => decide (r.role = .getopt))).length == 0
#guard (rows.filter (fun r => decide (r.role = .timeRandom))).length == 0
#guard decide ((rows.map (fun r => r.sym)).Nodup)
#guard decide ((rows.map (fun r => r.sym.toString)).Nodup)
#guard rowSpecB sampledRow
#guard (rows.filter (fun r => decide (r.sym = .symStrlen))).all rowSpecB

/-! ## Lean-side mutation controls

Each appends, drops, flips or duplicates one row; the shared detector must
reject every one. `#guard checkRows rows` above is the affirmative control. -/

#guard !checkRows (rows.eraseIdx 0)
#guard !checkRows (rows ++ [extraRow])
#guard !checkRows roleFlippedRows
#guard !checkRows (rows ++ [sampledRow])

/-! ## One positive fixture per family -/

#guard errnoLocationCore.pre World.empty []
#guard openCore.pre openWitnessWorld [.ptr 1 0, .int 0, .int 0]
#guard readCore.pre readWitnessWorld [.int 3, .ptr 2 0, .int 2]
#guard writeCore.pre writeWitnessWorld [.int 3, .ptr 1 0, .int 3]
#guard mallocCore.pre (World.heapOnly Sealean.Mem.empty) [.int 4]
#guard callocCore.pre (World.heapOnly Sealean.Mem.empty) [.int 2, .int 2]
#guard freeCore.pre
  { (World.heapOnly (Sealean.Mem.alloc Sealean.Mem.empty 4).1) with
    mem := (Sealean.Mem.alloc Sealean.Mem.empty 4).1 }
  [.ptr 1 0]
#guard passwdLookupPre passwdWitnessWorld [.int 1000, .ptr 1 0, .int 40, .ptr 2 0]
#guard passwdLookupPre passwdAbsentWorld [.int 42, .ptr 1 0, .int 40, .ptr 2 0]
#guard lckpwdfPre World.empty []
#guard strlenCore.pre strWorld [.ptr 1 0]
#guard strcmpCore.pre strWorld [.ptr 1 0, .ptr 1 0]
#guard strtoPre (strPtrWorld [49, 48, 48, 48] (.ptr 1 4))
  [.ptr 1 0, .ptr 2 0, .int 10]
#guard vsnprintfPre (strBufWorld [97, 108, 105, 99, 101] 8)
  [.ptr 2 0, .int 4, .ptr 1 0, .ptr 1 0]
#guard qsortCore.pre (procWorld [3, 1, 2]) [.ptr 1 0, .int 3, .int 1, .ptr 2 0]
#guard getuidCore.pre credWorld []
#guard dlopenCore.pre World.empty [.ptr 1 0, .int 1]
#guard syslogCore.pre World.empty [.int 6, .ptr 1 0, .int 42]
#guard vaStartCore.pre (procWorld []) [.ptr 1 0, .int 0]

/-! ## The bridge fixture -/

#guard (match strlenScan (heapWithString [97, 108, 105, 99, 101]) 1 0 6 with
  | .ok 5 => true
  | _ => false)

/-! ## The emitted table

One `TABLE<TAB>symbol<TAB>role` line per row, the form the comparison reads. The
trailing empty element terminates the last line. -/

#eval IO.print (String.intercalate "\n" (emitTable ++ [""]))

end RefinementExternCheck
