import CascadeMemory.Contact.Tilings.Density

/-!
# Which laws explain contact on the line

On sorted configurations of a dense order the gap pattern and contact determine each other
(`restates_sorted_gapPattern`), so the gap pattern is the coarsest observation that resolves contact there
(`Observation.restates_iff_coarsest`).  `WarrantsNontrivially` separates a law that fixes a relation from one that
says it again.  Covering is a law of the second kind relative to the sorted configurations
(`Sorted.covers_iff_contact_eq_adj`); sortedness is of the first kind relative to all configurations
(`sorted_warrantsNontrivially`).
-/

set_option autoImplicit false

namespace Cascade.Contact.Tilings

open Set Cascade.Observation Density

theorem restates_sorted_gapPattern {α : Type} [LinearOrder α] [DenselyOrdered α] {n : ℕ} :
    Restates (GammaSorted α n) gapPattern fun c => Meets c.1 c.2 := by
  refine ⟨resolves_sorted_gapPattern, fun c hc c' hc' he => funext₂ fun i j => propext (and_congr_right fun h => ?_)⟩
  rw [← Sorted.consecutive_meets_iff hc h, ← Sorted.consecutive_meets_iff hc' h]
  exact iff_of_eq (congrFun₂ he i j)

/-- Relative to the family `Γ`, the law `L` fixes the claim `R` (a relation having a given value, say) without being
equivalent to it: some member satisfies `L`, every such member satisfies `R`, and some member satisfies `R` and not
`L`.  A law equivalent to `R` on `Γ` encodes the claim and does not explain it.  Since `L` implies `R`, being
inequivalent is all the independence there can be. -/
def WarrantsNontrivially {M : Type*} (Γ : Set M) (L R : M → Prop) : Prop :=
  (∃ m ∈ Γ, L m) ∧ (∀ m ∈ Γ, L m → R m) ∧ ∃ m ∈ Γ, R m ∧ ¬ L m

/-- Witnesses: `[0,1]`, `[2,3]`, `[4,5]`, and the same listed from right to left. -/
theorem sorted_warrantsNontrivially : WarrantsNontrivially (univ : Set (Config ℝ 2))
    (fun c => Sorted c.1 c.2) fun c => ∀ i j, Meets c.1 c.2 i j → Adj i j := by
  refine ⟨⟨(![0, 2, 4], ![1, 3, 5]), trivial, ?_, ?_, ?_⟩, fun c _ h i j => h.adj_of_meets,
    (![4, 2, 0], ![5, 3, 1]), trivial, ?_, fun h => ?_⟩
  · intro i; fin_cases i <;> norm_num
  · refine Fin.monotone_iff_le_succ.mpr fun i => ?_
    fin_cases i <;> norm_num
  · intro i j h
    refine disjoint_left.mpr fun x hi hj => ?_
    fin_cases i <;> fin_cases j <;> simp at h hi hj <;> linarith
  · rintro i j ⟨x, hi, hj⟩
    fin_cases i <;> fin_cases j <;> simp [Adj] at hi hj ⊢ <;> linarith
  · have := h.mono (show (0 : Fin 3) ≤ 1 by decide)
    norm_num at this

end Cascade.Contact.Tilings
