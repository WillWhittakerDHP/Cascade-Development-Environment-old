import CascadeMemory.State.Present.FourAccounts

/-!
# Lifting derived states along a coarser record language

A derived state is a maximal coherent set of records.  When each coarse record is read as a fine one and coarse
coherence is the coherence of the fine readings, every coarse derived state is the restriction of a fine derived
state, provided fine coherence passes to subsets and every coherent fine set extends to a maximal one
(`maximal_lift`).  Joint coherence over the coarse
images of the fine worlds is such a reading (`jointCoh_image_iff`), and it has the maximal extensions when every fine
record has a contrary (`jointCoh_maximal_lift`).  The family of worlds stays supplied throughout.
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

theorem jointCoh_maximal_lift {sem : R → W → Prop} {sem' : R' → W' → Prop} {ρ : R' → R} {π : W → W'}
    (hsem : ∀ r w, sem' r (π w) ↔ sem (ρ r) w) (Γ : Set W) (neg : R → R)
    (hneg : ∀ r w, sem (neg r) w ↔ ¬ sem r w) {S' : Set R'}
    (h : Accounts.Maximal (JointCoh sem' (π '' Γ)) S') :
    ∃ S, Accounts.Maximal (JointCoh sem Γ) S ∧ S' = ρ ⁻¹' S := by
  rw [funext fun S => propext (jointCoh_image_iff hsem Γ S)] at h
  exact maximal_lift ρ (fun _ _ hST ⟨w, hw, a⟩ => ⟨w, hw, fun r hr => a r (hST hr)⟩)
    (fun _ ⟨_, hw, a⟩ => ⟨_, fun r hr => a r hr, profile_maximal_of_negations sem neg hneg hw⟩) h

end Cascade.State.Present.Accounts
