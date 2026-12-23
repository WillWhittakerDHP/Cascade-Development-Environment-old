import CascadeMemory.Language.PatternSummaries.Congruences

/-!
# What tests see after deletions, for any family of tests

For any family of tests on patterns, two descriptions answer alike after every word of deletions exactly when they have
equal multiplicity at each pattern that satisfies some test.  These multiplicities are therefore the least that must be
kept to answer after later deletions.  Asking for up to `r` instances, `0 < r`, changes nothing.  They are the full
multiset exactly when each pattern, the empty one included, satisfies some test.
-/

set_option autoImplicit false

namespace Cascade.Language.PatternSummaries.Congruence

variable {F : Type} [Fintype F] [DecidableEq F]

theorem exists_delWord_iff (Φ : Set (Finset F → Prop)) (M N : Multiset (Finset F)) :
    (∀ w, ∀ φ ∈ Φ, (∃ U ∈ delWord w M, φ U) ↔ ∃ U ∈ delWord w N, φ U) ↔
      ∀ T, (∃ φ ∈ Φ, φ T) → M.count T = N.count T := by
  constructor
  · rintro h T ⟨φ, hφ, hT⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt <;> obtain ⟨w, h0, hw⟩ := separating_word hlt
    · simpa [h0] using (h w φ hφ).2 ⟨T, hw, hT⟩
    · simpa [h0] using (h w φ hφ).1 ⟨T, hw, hT⟩
  · intro h w φ hφ
    refine exists_congr fun U => and_congr_left fun hU => ?_
    rw [delWord_eq_sub, delWord_eq_sub, ← Multiset.count_pos, ← Multiset.count_pos, Multiset.count_sub,
      Multiset.count_sub, h U ⟨φ, hφ, hU⟩]

open Classical in
theorem threshold_delWord_iff (Φ : Set (Finset F → Prop)) {r : ℕ} (hr : 0 < r) (M N : Multiset (Finset F)) :
    (∀ w, ∀ φ ∈ Φ, ∀ j ≤ r, j ≤ (delWord w M).countP φ ↔ j ≤ (delWord w N).countP φ) ↔
      ∀ T, (∃ φ ∈ Φ, φ T) → M.count T = N.count T := by
  constructor
  · intro h
    refine (exists_delWord_iff Φ M N).1 fun w φ hφ => ?_
    simpa only [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Multiset.countP_pos] using h w φ hφ 1 hr
  · intro h w φ hφ j _
    suffices (delWord w M).filter φ = (delWord w N).filter φ by
      rw [Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter, this]
    ext T
    rw [Multiset.count_filter, Multiset.count_filter]
    split_ifs with hT
    · rw [delWord_eq_sub, delWord_eq_sub, Multiset.count_sub, Multiset.count_sub, h T ⟨φ, hφ, hT⟩]
    · rfl

end Cascade.Language.PatternSummaries.Congruence
