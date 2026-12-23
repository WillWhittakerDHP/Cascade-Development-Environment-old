import CascadeMemory.State.Present.FourAccounts

/-!
# Lifting derived states along a coarser record language

A derived state is a maximal coherent set of records.  When each coarse record is read as a fine one and coarse
coherence is the coherence of the fine readings, every coarse derived state is the restriction of a fine derived
state, provided fine coherence passes to subsets and every coherent fine set extends to a maximal one
(`maximal_lift`).  Joint coherence over the coarse
images of the fine worlds is such a reading (`jointCoh_image_iff`).  The family of worlds stays supplied throughout.
-/

set_option autoImplicit false

namespace Cascade.State.Present.Accounts

variable {R R' W W' : Type}

theorem maximal_lift (ρ : R' → R) {Coh : Set R → Prop} (anti : ∀ S T, S ⊆ T → Coh T → Coh S)
    (extend : ∀ S, Coh S → ∃ T, S ⊆ T ∧ Accounts.Maximal Coh T) {S' : Set R'}
    (h : Accounts.Maximal (fun S => Coh (ρ '' S)) S') : ∃ S, Accounts.Maximal Coh S ∧ S' = ρ ⁻¹' S := by
  obtain ⟨S, hS, hmax⟩ := extend _ h.1
  exact ⟨S, hmax, (h.2 _ (anti _ _ (Set.image_preimage_subset ρ S) hmax.1) (Set.image_subset_iff.1 hS)).symm⟩

theorem jointCoh_image_iff {sem : R → W → Prop} {sem' : R' → W' → Prop} {ρ : R' → R} {π : W → W'}
    (hsem : ∀ r w, sem' r (π w) ↔ sem (ρ r) w) (Γ : Set W) (S : Set R') :
    JointCoh sem' (π '' Γ) S ↔ JointCoh sem Γ (ρ '' S) := by
  simp [JointCoh, hsem]

end Cascade.State.Present.Accounts
