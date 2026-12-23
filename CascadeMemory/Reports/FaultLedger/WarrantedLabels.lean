import Mathlib

/-!
# When labels say which reports can fail together

The fault ledger charges failed reports once for each label among them.  Whether the labels may be taken from the
delivery, say from the run in which a report came, is a question about the faults: each fault has a cost and a set of
reports, among finitely many, that it can spoil.  The charge is the least cost of faults that account for the failed reports, whichever
reports failed, exactly when all reports with one label can be spoiled together for at most the price of the label, and
no fault costs less than the labels it reaches together (`label_price_iff`).

So a delivery fact is evidence when it bounds what faults can reach together.  Labels by source alone are wrong if
spoiling all the reports of a source takes faults that cost more than its price, as when each fault reaches only one
run; then the runs must be told apart.  The answers do not enter.
-/

set_option autoImplicit false

namespace Cascade.Reports.FaultLedger

variable {R Φ σ : Type*} [DecidableEq σ]

theorem sum_biUnion_le {ι : Type*} (D : Finset ι) (f : ι → Finset σ) (g : σ → ℕ) :
    ∑ s ∈ D.biUnion f, g s ≤ ∑ i ∈ D, ∑ s ∈ f i, g s := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert i D hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (Finset.sum_union_inter (f := g) ▸ Nat.le_add_right _ _).trans (Nat.add_le_add_left ih _)

theorem label_price_iff [Fintype R] (lab : R → σ) (price : σ → ℕ) (reach : Φ → Finset R) (cost : Φ → ℕ) :
    (∀ V : Finset R, IsLeast {n | ∃ D : Finset Φ, (∀ r ∈ V, ∃ φ ∈ D, r ∈ reach φ) ∧ ∑ φ ∈ D, cost φ = n}
        (∑ s ∈ V.image lab, price s)) ↔
      (∀ r, ∃ D : Finset Φ, (∀ r', lab r' = lab r → ∃ φ ∈ D, r' ∈ reach φ) ∧ ∑ φ ∈ D, cost φ ≤ price (lab r)) ∧
        ∀ φ, ∑ s ∈ (reach φ).image lab, price s ≤ cost φ := by
  classical
  constructor
  · refine fun h => ⟨fun r => ?_, fun φ => (h (reach φ)).2 ⟨{φ}, by simp, by simp⟩⟩
    obtain ⟨D, hD, e⟩ := (h {r' | lab r' = lab r}).1
    refine ⟨D, by simpa using hD, e.le.trans_eq ?_⟩
    rw [show ({r' | lab r' = lab r} : Finset R).image lab = {lab r} by
      ext s; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun e => ⟨r, rfl, e.symm⟩⟩, Finset.sum_singleton]
  · rintro ⟨h₁, h₂⟩ V
    have low (D : Finset Φ) (hD : ∀ r ∈ V, ∃ φ ∈ D, r ∈ reach φ) : ∑ s ∈ V.image lab, price s ≤ ∑ φ ∈ D, cost φ := by
      refine (Finset.sum_le_sum_of_subset fun s hs => ?_).trans
        ((sum_biUnion_le D (fun φ => (reach φ).image lab) price).trans (Finset.sum_le_sum fun φ _ => h₂ φ))
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨φ, hφ, h⟩ := hD r hr
      exact Finset.mem_biUnion.2 ⟨φ, hφ, Finset.mem_image_of_mem _ h⟩
    have h₁' (s : σ) : ∃ D : Finset Φ, s ∈ V.image lab →
        (∀ r, lab r = s → ∃ φ ∈ D, r ∈ reach φ) ∧ ∑ φ ∈ D, cost φ ≤ price s := by
      by_cases hs : s ∈ V.image lab
      · obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hs
        exact (h₁ r).imp fun _ h _ => h
      · exact ⟨∅, fun h => absurd h hs⟩
    choose D hD using h₁'
    have cov : ∀ r ∈ V, ∃ φ ∈ (V.image lab).biUnion D, r ∈ reach φ := fun r hr => by
      obtain ⟨φ, hφ, h⟩ := (hD _ (Finset.mem_image_of_mem lab hr)).1 r rfl
      exact ⟨φ, Finset.mem_biUnion.2 ⟨_, Finset.mem_image_of_mem lab hr, hφ⟩, h⟩
    refine ⟨⟨_, cov, le_antisymm ?_ (low _ cov)⟩, fun n ⟨E, hE, e⟩ => e ▸ low E hE⟩
    exact (sum_biUnion_le _ _ _).trans (Finset.sum_le_sum fun s hs => (hD s hs).2)

end Cascade.Reports.FaultLedger
