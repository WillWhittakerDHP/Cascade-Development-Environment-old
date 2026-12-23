import CascadeMemory.Inquiry.ChangeVersusRevision.Change

/-!
# When change explains revision, and revision with a fallback

* Change explains every narrowing that revision explains iff the law is reflexive (`change_explains_revision_iff_refl`);
  under the empty law it does not (`change_explains_of_revision_fails_irrefl`).
* Under a revision that falls back on the new ground (`reviseFB`), any two disjoint grounds that are not both empty give
  different results in the two orders, from any starting attribution (`reviseFB_conflict_order_general`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.ChangeVersusRevision

variable {W : Type}

theorem change_explains_revision_iff_refl (τ : W → W → Prop) :
    (∀ A B : Set W, (∃ φ, revise A φ = B) → ∃ φ, update τ A φ = B) ↔ ∀ w, τ w w := by
  constructor
  · intro h w
    obtain ⟨φ, hφ⟩ := h {w} {w} ⟨{w}, by simp [revise]⟩
    have : w ∈ update τ {w} φ := by rw [hφ]; rfl
    obtain ⟨⟨v, hv, ht⟩, -⟩ := this
    rw [Set.mem_singleton_iff] at hv
    subst hv; exact ht
  · rintro hr A B ⟨φ, rfl⟩
    refine ⟨A ∩ φ, ?_⟩
    ext w
    constructor
    · intro hw; exact hw.2
    · intro hw; exact ⟨⟨w, hw.1, hr w⟩, hw⟩

theorem revise_union (A B φ : Set W) : revise (A ∪ B) φ = revise A φ ∪ revise B φ :=
  Set.union_inter_distrib_right A B φ

theorem change_explains_of_revision_fails_irrefl :
    (∃ φ, revise ({()} : Set Unit) φ = {()}) ∧
      ¬ ∃ φ, update (fun _ _ : Unit => False) ({()} : Set Unit) φ = {()} := by
  refine ⟨⟨Set.univ, by simp [revise]⟩, ?_⟩
  rintro ⟨φ, hφ⟩
  have : () ∈ update (fun _ _ : Unit => False) ({()} : Set Unit) φ := by rw [hφ]; rfl
  obtain ⟨⟨_, _, h⟩, -⟩ := this
  exact h

open Classical in
/-- Revision with a fallback: a ground that conflicts with the attribution takes its place. -/
noncomputable def reviseFB (A φ : Set W) : Set W := if (A ∩ φ).Nonempty then A ∩ φ else φ

theorem reviseFB_twice_disjoint (A ψ ψ' : Set W) (hd : ψ ∩ ψ' = ∅) :
    reviseFB (reviseFB A ψ) ψ' = ψ' := by
  have hsub : reviseFB A ψ ⊆ ψ := by
    unfold reviseFB; split_ifs
    · exact Set.inter_subset_right
    · exact le_rfl
  have : ¬ (reviseFB A ψ ∩ ψ').Nonempty := by
    rintro ⟨x, hx, hx'⟩
    have : x ∈ ψ ∩ ψ' := ⟨hsub hx, hx'⟩
    rw [hd] at this; exact this
  rw [reviseFB, if_neg this]

theorem reviseFB_conflict_order_general (A ψ ψ' : Set W) (hd : ψ ∩ ψ' = ∅)
    (hne : ψ.Nonempty ∨ ψ'.Nonempty) :
    reviseFB (reviseFB A ψ) ψ' ≠ reviseFB (reviseFB A ψ') ψ := by
  rw [reviseFB_twice_disjoint A ψ ψ' hd, reviseFB_twice_disjoint A ψ' ψ (by rw [Set.inter_comm]; exact hd)]
  intro h
  rcases hne with ⟨x, hx⟩ | ⟨x, hx⟩
  · have : x ∈ ψ ∩ ψ' := ⟨hx, h ▸ hx⟩
    rw [hd] at this; exact this
  · have : x ∈ ψ ∩ ψ' := ⟨h ▸ hx, hx⟩
    rw [hd] at this; exact this

end Cascade.Inquiry.ChangeVersusRevision
