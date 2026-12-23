import CascadeMemory.DutyAssignment.Services.Division

/-!
# Dividing a service interval by interval

Coordinates may carry a time, and a part's window may be cut into one window per interval.  Dividing with cut windows
is possible for every service that divides with the whole ones exactly when every admitted history in the hull of the
intended ones for the cut windows is in their hull for the whole windows.  A service that relates two instants shows
that this can fail.  With the windows left fixed, a conjunction of services divides exactly when each conjunct does.
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Division

open Form.Splits.LocalHull

variable {ι J : Type} {X : ι → Type}

theorem divides_with_iff {K : Type} (u : J → Set ι) (v : K → Set ι) (Γ G : Set (∀ i, X i)) :
    (∀ W, (∃ D, WindowLocal u D ∧ Clears G D ∧ Sound Γ W D) → ∃ D, WindowLocal v D ∧ Clears G D ∧ Sound Γ W D) ↔
      Γ ∩ H v G ⊆ H u G := by
  simp only [division]
  exact ⟨fun h => h _ Set.inter_subset_right, fun h W hW x hx => hW ⟨hx.1, h hx⟩⟩

theorem division_iInter_iff {T : Type} (u : J → Set ι) (Γ G : Set (∀ i, X i)) (W : T → Set (∀ i, X i)) :
    (∃ D, WindowLocal u D ∧ Clears G D ∧ Sound Γ (⋂ t, W t) D) ↔
      ∀ t, ∃ D, WindowLocal u D ∧ Clears G D ∧ Sound Γ (W t) D := by
  simp only [division, Set.subset_iInter_iff]

/-- Two instants, `false` and `true`, and the service that they agree.  One part whose window holds both can bear it;
with its window cut at each instant, no division is sound. -/
theorem cut_at_instants_no_division :
    let W : Set (Bool → Bool) := {x | x false = x true}
    (∃ D, WindowLocal (fun _ : Unit => Set.univ) D ∧ Clears W D ∧ Sound Set.univ W D) ∧
      ¬ ∃ D, WindowLocal (fun t : Bool => {t}) D ∧ Clears W D ∧ Sound Set.univ W D := by
  intro W
  rw [division, division]
  constructor
  · rintro x ⟨-, hx⟩
    obtain ⟨g, hg, h⟩ := hx ()
    exact (h _ trivial).trans (Eq.trans hg (h _ trivial).symm)
  · exact fun h => Bool.false_ne_true (@h id ⟨trivial, fun t => ⟨fun _ => t, rfl, by simp [AgreeOn]⟩⟩)

end Cascade.DutyAssignment.Services.Division
