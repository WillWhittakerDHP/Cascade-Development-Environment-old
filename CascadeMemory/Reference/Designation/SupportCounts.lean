import CascadeMemory.Reference.Designation.AttributionPreservation

/-!
# The number of supports does not decide a named withdrawal

One claim of absence, accepted from source `0` alone or from source `1` alone: one supporting source each, and the same
cases admitted.  Withdrawing source `0` reopens the first and leaves the second.  A summary must keep which sources support
the claim.
-/

set_option autoImplicit false

namespace Cascade.Reference.Designation

open Answer

theorem equal_counts_withdraw_differently :
    ([obsAbsent 0].map ExClaim.src).dedup.length = 1 ∧ ([obsAbsent 1].map ExClaim.src).dedup.length = 1 ∧
      famC (fixedDesig 1) ExClaim.holds [obsAbsent 0] = famC (fixedDesig 1) ExClaim.holds [obsAbsent 1] ∧
      Field (famC (fixedDesig 1) ExClaim.holds (withdraw 0 [obsAbsent 0])) (fun c => c.ex 1) = Set.univ ∧
      Field (famC (fixedDesig 1) ExClaim.holds (withdraw 0 [obsAbsent 1])) (fun c => c.ex 1) = {false} := by
  refine ⟨rfl, rfl, ?_, withdraw_discriminates.2⟩
  ext c
  simp only [famC, Set.mem_setOf_eq, List.mem_singleton, forall_eq]
  exact and_congr_right fun h => by simp [ExClaim.holds, obsAbsent, h _]

end Cascade.Reference.Designation
