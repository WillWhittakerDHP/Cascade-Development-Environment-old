import CascadeMemory.Withdrawal.Core

/-!
# Stocks judged by different families

Two stocks, each with its own family, have the same grounds as soon as they agree after every restriction, whatever the
families (`grounds_eq_of_future_iff`).  For upward-closed families and minimal-ground complete stocks the converse holds
(`future_iff_grounds_eq`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal

variable {α : Type} {U₁ U₂ : Set (Set α)} {C₁ C₂ : Set α}

theorem grounds_eq_of_future_iff (h : ∀ E, C₁ ∩ E ∈ U₁ ↔ C₂ ∩ E ∈ U₂) : Grounds U₁ C₁ = Grounds U₂ C₂ := by
  have key {U₁ U₂ : Set (Set α)} {C₁ C₂ : Set α} (h : ∀ E, C₁ ∩ E ∈ U₁ ↔ C₂ ∩ E ∈ U₂) :
      Grounds U₁ C₁ ⊆ Grounds U₂ C₂ := by
    rintro S ⟨hSC, hS, hmin⟩
    have h₂ : C₂ ∩ S ∈ U₂ := (h S).1 (by rwa [Set.inter_eq_right.2 hSC])
    have hS₂ : S ⊆ C₂ := by
      by_contra hn
      refine hmin (C₂ ∩ S) ⟨Set.inter_subset_right, fun k => hn (k.trans Set.inter_subset_left)⟩ ?_
      rw [← Set.inter_eq_right.2 (Set.inter_subset_right.trans hSC : C₂ ∩ S ⊆ C₁), h]
      rwa [← Set.inter_assoc, Set.inter_self]
    refine ⟨hS₂, by rwa [← Set.inter_eq_right.2 hS₂], fun T hT hTU => hmin T hT ?_⟩
    rw [← Set.inter_eq_right.2 (hT.subset.trans hSC), h]
    rwa [Set.inter_eq_right.2 (hT.subset.trans hS₂)]
  exact (key h).antisymm (key fun E => (h E).symm)

theorem future_iff_grounds_eq (hU₁ : IsUpperSet U₁) (hU₂ : IsUpperSet U₂) (h₁ : MinComplete U₁ C₁)
    (h₂ : MinComplete U₂ C₂) : (∀ E, C₁ ∩ E ∈ U₁ ↔ C₂ ∩ E ∈ U₂) ↔ Grounds U₁ C₁ = Grounds U₂ C₂ := by
  refine ⟨grounds_eq_of_future_iff, fun h E => ?_⟩
  have key {U : Set (Set α)} {C : Set α} (hU : IsUpperSet U) (hc : MinComplete U C) :
      C ∩ E ∈ U ↔ ∃ S ∈ Grounds U C, S ⊆ E := by
    rw [mem_iff_ground_sub hU hc Set.inter_subset_left]
    exact exists_congr fun S => and_congr_right fun hS => by simp [hS.1]
  rw [key hU₁ h₁, key hU₂ h₂, h]

end Cascade.Withdrawal
