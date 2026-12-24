import CascadeMemory.Inquiry.ChangeVersusRevision.Change
import CascadeMemory.Organization.Views.Separation

/-!
# Changes and grounds read through views

The present attribution after a change, read through the views, is the image under the later-time views of the
histories that satisfy the law and the grounds (`profile_update`).

Let a state be the organization in force, by which the conditions are read through the views `v o`, and the set of
conditions admitted.  Accepting a given ground keeps the conditions in `φ` and also puts the organization `o₁` in force;
a reorganization puts `o₀` in force.  If for some `Γ` the two organizations report differently on `Γ ∩ φ`, no pair of
components that determines the report has the ground acting on one component alone and the reorganization on the other
alone (`ground_not_separate`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Views

open Agreement.Rejoining.Reconstruction (E)

open Inquiry.ChangeVersusRevision in
theorem profile_update {W ι : Type} {L : ι → Type} (v : ∀ i, W → L i) (τ : W → W → Prop) (A φ : Set W) :
    E v (update τ A φ) = E (fun i h => v i h.2) (lawful τ ∩ before A ∩ after φ) := by
  rw [update_eq_present]
  exact funext fun i => Set.image_image (v i) Prod.snd _

theorem ground_not_separate {W ι O : Type} {L : ι → Type} (v : O → ∀ i, W → L i) {o₀ o₁ : O} {Γ φ : Set W}
    (h : E (v o₀) (Γ ∩ φ) ≠ E (v o₁) (Γ ∩ φ)) {A B : Type*} (enc : O × Set W → A × B)
    (read : A × B → ∀ i, Set (L i)) (hread : ∀ s, read (enc s) = E (v s.1) s.2) (f : A → A) (g : B → B)
    (reorganize : ∀ s, enc (o₀, s.2) = (f (enc s).1, (enc s).2)) :
    ¬ ∀ s, enc (o₁, s.2 ∩ φ) = ((enc s).1, g (enc s).2) := fun ground => h <| by
  have e : enc (o₀, Γ ∩ φ) = enc (o₁, Γ ∩ φ) := by
    rw [reorganize (o₁, Γ ∩ φ), ground (o₀, Γ)]
    exact Prod.ext (congrArg Prod.fst (reorganize (o₀, Γ))).symm rfl
  exact (hread _).symm.trans ((congrArg read e).trans (hread _))

end Cascade.Organization.Views
