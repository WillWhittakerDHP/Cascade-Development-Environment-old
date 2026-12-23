import CascadeMemory.Organization.Containment.SumRealization

/-!
# Joint negations in a class of realizations

In a class closed under sums, accepted inclusions with finitely many negated ones are jointly realizable iff
each negation is realizable with the accepted ones (`joint_negations_iff_of_sum_closed`); the class of all
faithful realizations gives `joint_negations_iff`. The lawful realizations are not such a class: a sum is lawful iff
both summands are and no two distinct wholes share a member in each of them (`sumRep_pairLaw_iff`).
-/

set_option autoImplicit false

universe u

namespace Cascade.Organization.Containment

variable {G : Type u} [Preorder G]

theorem joint_negations_iff_of_sum_closed (K : ∀ U : Type u, (G → Set U) → Prop)
    (hK : ∀ U₁ U₂ F₁ F₂, K U₁ F₁ → K U₂ F₂ → K (U₁ ⊕ U₂) (sumRep F₁ F₂))
    (Φ : Set (Set G × Set G)) (Ψ : Finset (Set G × Set G)) (hΨ : Ψ.Nonempty) :
    (∃ U F, K U F ∧ (∀ φ ∈ Φ, unionF F φ.1 ⊆ unionF F φ.2) ∧ ∀ ψ ∈ Ψ, ¬ unionF F ψ.1 ⊆ unionF F ψ.2) ↔
      ∀ ψ ∈ Ψ, ∃ U F, K U F ∧ (∀ φ ∈ Φ, unionF F φ.1 ⊆ unionF F φ.2) ∧ ¬ unionF F ψ.1 ⊆ unionF F ψ.2 := by
  refine ⟨fun ⟨U, F, hF, hΦ, h⟩ ψ hψ => ⟨U, F, hF, hΦ, h ψ hψ⟩, fun h => ?_⟩
  induction hΨ using Finset.Nonempty.cons_induction with
  | singleton ψ => simpa using h
  | cons ψ Ψ hψ _ ih =>
    simp only [Finset.mem_cons, forall_eq_or_imp] at h ⊢
    obtain ⟨⟨U₁, F₁, hF₁, hΦ₁, h₁⟩, h⟩ := h
    obtain ⟨U₂, F₂, hF₂, hΦ₂, h₂⟩ := ih h
    refine ⟨_, _, hK _ _ _ _ hF₁ hF₂, fun φ hφ => ?_, ?_, fun χ hχ => ?_⟩ <;> rw [sumRep_subset_iff]
    exacts [⟨hΦ₁ φ hφ, hΦ₂ φ hφ⟩, fun hs => h₁ hs.1, fun hs => h₂ χ hχ hs.2]

theorem sumRep_pairLaw_iff {U₁ U₂ : Type u} {F₁ : G → Set U₁} {F₂ : G → Set U₂} :
    PairLaw (sumRep F₁ F₂) ↔ PairLaw F₁ ∧ PairLaw F₂ ∧
      ∀ g h, g ≠ h → ¬ ((F₁ g ∩ F₁ h).Nonempty ∧ (F₂ g ∩ F₂ h).Nonempty) := by
  constructor
  · intro hL
    refine ⟨fun g h a b hab => ?_, fun g h a b hab => ?_, fun g h hne ⟨⟨_, hx⟩, ⟨_, hy⟩⟩ =>
      sum_breaks_pairLaw F₁ F₂ hne hx hy hL⟩
    · simpa [mem_sumRep_inl] using hL g h (.inl a) (.inl b) (by simpa)
    · simpa [mem_sumRep_inr] using hL g h (.inr a) (.inr b) (by simpa)
  · rintro ⟨h₁, h₂, h₃⟩ g h (a | a) (b | b) hab hag hbg hah hbh <;>
      simp only [mem_sumRep_inl, mem_sumRep_inr] at hag hbg hah hbh
    · exact h₁ g h a b (by simpa using hab) hag hbg hah hbh
    · by_contra hne; exact h₃ g h hne ⟨⟨a, hag, hah⟩, ⟨b, hbg, hbh⟩⟩
    · by_contra hne; exact h₃ g h hne ⟨⟨b, hbg, hbh⟩, ⟨a, hag, hah⟩⟩
    · exact h₂ g h a b (by simpa using hab) hag hbg hah hbh

end Cascade.Organization.Containment
