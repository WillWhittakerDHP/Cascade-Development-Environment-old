import CascadeMemory.DutyAssignment.Contribution.ButFor
import Cascade.Support

/-!
# But-for contributors are the essential premises

Take the readings `m i = x i` of an admitted configuration as premises over the admitted family, and "outside `C`" as
the unwanted answer.  Then `i` is but-for at `x` exactly when its premise is essential.  So with finitely many
coordinates the but-for contributors lie in every support (`Support.essential_iff_forall_support`), and `i` can matter
at its value exactly when its premise is essential for the readings of some configuration in `Γ ∩ C` with that value.
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Contribution

open Support

variable {ι : Type} {X : ι → Type} {Γ C : Set (∀ i, X i)} {i : ι} {x : ∀ i, X i}

theorem essential_iff_pivotal (hx : x ∈ Γ) :
    Essential Γ (fun j m => m j = x j) (· ∈ C) {False} Set.univ i ↔ Pivotal Γ C i x := by
  have hall : Excludes Γ (fun j m => m j = x j) (· ∈ C) {False} Set.univ ↔ x ∈ C := by
    refine ⟨fun h => by simpa using h x ⟨hx, fun _ _ => rfl⟩, fun h m hm => ?_⟩
    obtain rfl : m = x := funext fun j => hm.2 j trivial
    simpa using h
  simp only [Essential, hall, Pivotal, hx, Set.mem_univ, true_and]
  simp [Excludes, fam, OnlyAt, eq_comm]

end Cascade.DutyAssignment.Contribution
