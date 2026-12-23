import CascadeMemory.Family.Expansion.Limits

/-!
# Determination can be lost along descending chains

Each tail of the coordinates determines whether a sequence is eventually false; what the tails have in common, which
is nothing, does not.  So descending need not reach a minimal determining set when there are infinitely many
coordinates, and here there is none (`evZero_no_minDet`).
Completions are coarsened instead along ascending chains of kernels, which keep completing
(`Cascade.Family.Expansion.Refinement.exists_coarsest_completion`).
-/

set_option autoImplicit false

namespace Cascade.Family.Expansion.Limits

open Cascade.Support.Relevance

theorem evZero_tails :
    (∀ N, Determines Set.univ evZero {n | N ≤ n}) ∧ ¬ Determines Set.univ evZero (⋂ N, {n | N ≤ n}) := by
  refine ⟨fun N x _ y _ h => propext ?_, fun h => ?_⟩
  · have key {x y : ℕ → Bool} (h : ∀ n, N ≤ n → x n = y n) : evZero x → evZero y := fun ⟨K, hK⟩ =>
      ⟨max N K, fun n hn => h n (by omega) ▸ hK n (by omega)⟩
    exact ⟨key h, key fun n hn => (h n hn).symm⟩
  · have e := h (fun _ => false) trivial (fun _ => true) trivial fun i hi =>
      absurd (Set.mem_iInter.1 hi (i + 1)) (by simp)
    obtain ⟨N, hN⟩ := e.mp ⟨0, fun _ _ => rfl⟩
    exact Bool.noConfusion (hN N le_rfl)

end Cascade.Family.Expansion.Limits
