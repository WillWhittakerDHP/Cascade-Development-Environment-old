import CascadeMemory.Assembly.Ports.Translation

/-!
# What a passive partner can test

Against passive partners admitting `(0, 0)`, the hold set of a passive member that admits it decides zero total flow
(`SeriesParallel.passive_parallel_hold`).  A passive partner without `(0, 0)` can separate passive members with equal hold
sets (`passive_partner_separates`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

open SeriesParallel

theorem passive_partner_separates :
    let L : SeriesParallel.Law := fun v i => v = 0 ∨ i = v
    let S : SeriesParallel.Law := fun v i => v = 0 ∧ i = 1
    (passive L1 ∧ passive L ∧ passive S) ∧ {v | L1 v 0} = {0} ∧ {v | L v 0} = {0} ∧
      (¬ ∃ i, L1 0 i ∧ S 0 (-i)) ∧ ∃ i, L 0 i ∧ S 0 (-i) := by
  refine ⟨⟨L1_passive, ?_, ?_⟩, ?_, ?_, ?_, -1, .inl rfl, rfl, by norm_num⟩
  · rintro v i (rfl | rfl)
    · simp
    · exact mul_self_nonneg _
  · rintro v i ⟨rfl, -⟩
    simp
  · ext v; simp [L1, eq_comm]
  · ext v; simp [eq_comm]
  · rintro ⟨i, rfl : i = 0, -, h⟩
    norm_num at h

end Cascade.Assembly.Ports
