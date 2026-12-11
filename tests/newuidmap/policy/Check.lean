/-
The axiom census for the newuidmap policy layer.

Every theorem the policy page and the executable decision rest on is reported
here. `run.sh` elaborates this file and requires each report to name only the
repository's allowed axioms, with no `sorryAx`.
-/
import Sealean.Newuidmap.Policy

#print axioms Sealean.Newuidmap.mem_iff_sub
#print axioms Sealean.Newuidmap.InRange.iff_add
#print axioms Sealean.Newuidmap.InRange.pos
#print axioms Sealean.Newuidmap.InRange.start_mem
#print axioms Sealean.Newuidmap.InRange.not_end
#print axioms Sealean.Newuidmap.MapRange.mem_toC
#print axioms Sealean.Newuidmap.ownerResolves_uid
#print axioms Sealean.Newuidmap.ownerResolves_name
#print axioms Sealean.Newuidmap.not_ownerResolves_of_uid_ne
#print axioms Sealean.Newuidmap.not_ownerResolves_of_name_not_mem
#print axioms Sealean.Newuidmap.Covers.owner_uid
#print axioms Sealean.Newuidmap.Covers.mono
#print axioms Sealean.Newuidmap.not_covers_nil
#print axioms Sealean.Newuidmap.Authorized.count_pos
#print axioms Sealean.Newuidmap.Authorized.of_covers
#print axioms Sealean.Newuidmap.Authorized.selfMap
#print axioms Sealean.Newuidmap.lastUid_le_u64Max
#print axioms Sealean.Newuidmap.lastUid_lt_two_pow
#print axioms Sealean.Newuidmap.lastUid_mod64
#print axioms Sealean.Newuidmap.lastUid_succ
#print axioms Sealean.Newuidmap.pointCovered_iff
#print axioms Sealean.Newuidmap.mem_candidates_iff
#print axioms Sealean.Newuidmap.length_candidates_le
#print axioms Sealean.Newuidmap.coversDecision_sound
#print axioms Sealean.Newuidmap.coversDecision_complete
#print axioms Sealean.Newuidmap.coversDecision_iff
#print axioms Sealean.Newuidmap.authorizedDecision_sound
#print axioms Sealean.Newuidmap.authorizedDecision_complete
#print axioms Sealean.Newuidmap.authorizedDecision_iff
#print axioms Sealean.Newuidmap.authorizedDecision_rejects_zero
#print axioms Sealean.Newuidmap.authorizedDecision_rejects_uncovered
