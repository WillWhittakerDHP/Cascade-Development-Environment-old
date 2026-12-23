import CascadeMemory.Inquiry.Menus.CoarsestPartitions
import CascadeMemory.Settling.Remedies.CoarsestReport

/-!
# The criterion for a coarsest sufficient report needs finitely many cases

Let the cases be the natural numbers and let a response be acceptable at the cases up to it.  With finitely many outcomes
to each test, the settleable sets are the bounded ones, whatever the tests, access and allowance (`settleable_le_iff`).  So
every single case is settleable and there is no maximal settleable set, which makes the maximal ones disjoint vacuously, yet
no sufficient report is coarsest (`no_coarsest_le`).  Finiteness of the family therefore cannot be dropped from
`exists_coarsest_iff`, nor from the same criterion for groupings by a common move
(`Inquiry.Menus.SufficientPartitions.exists_coarsest_iff` with `unionClosed_iff_maximal_disjoint`).
-/

set_option autoImplicit false

namespace Cascade.Settling.Remedies

variable {ι O : Type} [Finite O] {t : ι → ℕ → O} {A : Set ι} {n : ℕ}

theorem settleable_le_iff {S : Set ℕ} : Settleable (· ≤ ·) t A n S ↔ BddAbove S := by
  refine ⟨?_, fun ⟨y, hy⟩ => ⟨.stop y, trivial, fun _ hx => hy hx⟩⟩
  rintro ⟨σ, -, hs⟩
  induction σ generalizing S with
  | stop y => exact ⟨y, fun _ hx => hs _ hx⟩
  | ask i k ih =>
    exact (Set.finite_univ.bddAbove_biUnion.2 fun o _ => ih o (hs o)).mono
      fun x hx => Set.mem_biUnion (Set.mem_univ (t i x)) (show x ∈ cell t S i _ from ⟨hx, rfl⟩)

theorem no_coarsest_le :
    (∀ x, Settleable (· ≤ ·) t A n {x}) ∧ (∀ M, ¬ MaxSettleable (· ≤ ·) t A n Set.univ M) ∧
      ¬ ∃ (β : Type) (L : ℕ → β), CoarsestSufficient (· ≤ ·) t A n Set.univ L := by
  simp only [MaxSettleable, CoarsestSufficient, ReportSuffices, settleable_le_iff, Set.subset_univ, true_and]
  refine ⟨fun x => bddAbove_singleton, fun M hM => ?_, fun ⟨β, L, hL, hc⟩ => ?_⟩
  · obtain ⟨b, hb⟩ := hM.1
    have := hb (hM.2 (hM.1.insert (b + 1)) (Set.subset_insert _ _) (Set.mem_insert _ _))
    omega
  · have h0 (m : ℕ) : L m = L 0 := hc ℕ (fun x => if x = m then 0 else x)
      (fun b => ⟨max b m, fun x hx => by have := hx.2; dsimp only at this; split_ifs at this <;> simp_all⟩)
      m trivial 0 trivial (by simp)
    obtain ⟨b, hb⟩ := hL (L 0)
    have := hb (show b + 1 ∈ _ from ⟨trivial, h0 _⟩)
    omega

end Cascade.Settling.Remedies
