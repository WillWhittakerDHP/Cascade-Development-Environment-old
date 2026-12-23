import Cascade.Support

/-!
# Intervening on advice, without a diagnosed failure

An intervention restricts the admitted family by adding premises, and its warrant is the exclusion it obtains.  Advice,
a manufacturer's instruction or an established practice enters as one of these premises.  It is imported when it is
not among the recorded premises about the case; by `Support.recorded_iff_support`, for a finite catalogue
that obtains the exclusion, the recorded premises do not suffice for it iff every support contains an imported one.  Nothing in this asks for a failure among the premises, and
maintenance need not have one (`maintenance_without_diagnosis`).
-/

set_option autoImplicit false

namespace Cascade.Supply
open Cascade.Answer Cascade.Support

/-- A case `(f, d, l)` says whether there is a fault now, whether the maintenance is done, and whether there is a fault
later.  Premise `false` is the advice that maintenance prevents the later fault, premise `true` that it is done.
Together they exclude the later fault, neither can be spared, and whether there is a fault now stays open. -/
theorem maintenance_without_diagnosis :
    let prem : Bool → Bool × Bool × Bool → Prop := fun p c => cond p (c.2.1 = true) (c.2.1 = true → c.2.2 = false)
    IsSupport Set.univ prem (fun c => c.2.2) {true} Set.univ Set.univ ∧
      Field.Underdetermined (fam Set.univ prem Set.univ) (fun c => c.1) := by
  intro prem
  refine ⟨(isSupport_iff_single subset_rfl fun c hc => ?_).2 fun p _ h => ?_, ?_⟩
  · simpa using hc.2 false trivial (hc.2 true trivial)
  · refine h (false, !p, true) ⟨trivial, fun r hr => ?_⟩ rfl
    obtain rfl : r = !p := Bool.eq_not.2 hr.2
    cases p <;> simp [prem]
  · exact ⟨(true, true, false), ⟨trivial, by simp [prem]⟩, (false, true, false), ⟨trivial, by simp [prem]⟩, by simp⟩

end Cascade.Supply
