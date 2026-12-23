import CascadeMemory.DutyAssignment.Contribution.ButFor
import CascadeMemory.Form.Splits.Closure.Groupings

/-!
# Limits of splitting

* **A. Relative splitting.**  The two groupings of `Examples.CorrelatedFamily.no_meet`, along which a criterion splits
  relative to `Γ` though not along their common refinement, are not groupings along which `Γ` splits
  (`Correlated.Γ_not_splits_g₁`, `Correlated.Γ_not_splits_g₂`), as `Cascade.Form.Splits.Closure.relSplits_meet`
  requires.
* **B. Infinitely many coordinates.**  On `ℕ → Bool`, the finitely supported configurations split along every grouping
  with finitely many blocks (`Infinite.splits_of_finite`) and have no finest splitting grouping (`Infinite.no_finest`).
* **C. Conjunctive atoms.**  The series route `¬t ∨ ¬v` and the parity `t ≠ v` do not split as conjunctions of unary
  conditions (`Atoms.route_atom`, `Atoms.parity_atom`).  The route is a disjunction of unary conditions
  (`Atoms.route_compl_splits`), and parity is not (`Atoms.parity_compl_not_splits`).
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.Closure.Counterexamples

open Cascade.Form.Splits (Splits SplitsS glue)

/-! ## A. Groupings that cut the correlation of the admitted family -/

namespace Correlated

open Examples.CorrelatedFamily (Γ g₁ g₂)

theorem Γ_not_splits_g₁ : ¬ Splits g₁ Γ := by
  intro h
  have := h (fun k => if k then ![true, true, true] else ![false, false, false]) (by
    intro k; cases k <;> simp [Γ])
  simp [Γ, glue, g₁] at this

theorem Γ_not_splits_g₂ : ¬ Splits g₂ Γ := by
  intro h
  have := h (fun k => if k then ![true, true, true] else ![false, false, false]) (by
    intro k; cases k <;> simp [Γ])
  simp [Γ, glue, g₂] at this

end Correlated

/-! ## B. Without finitely many coordinates there need be no finest splitting -/

namespace Infinite

abbrev Cfg := ℕ → Bool

/-! `C` is the set of finitely supported configurations, `Form.Splits.Examples.FiniteSupport.C`. -/

open Form.Splits.Examples.FiniteSupport (C)

theorem splits_of_finite {κ : Type} [Finite κ] (blk : ℕ → κ) : Splits blk C := by
  intro y hy
  refine (Set.finite_iUnion hy).subset ?_
  intro i hi
  exact Set.mem_iUnion.2 ⟨blk i, hi⟩

open Classical in
theorem not_splits_of_discrete (r : Setoid ℕ) (hr : ∀ {i j}, r i j → i = j) :
    ¬ SplitsS r C := by
  intro h
  have := h (fun q i => decide (Quotient.mk r i = q)) (by
    intro q
    refine Set.Subsingleton.finite ?_
    intro i hi j hj
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hi hj
    exact hr (Quotient.exact (hi.trans hj.symm)))
  apply Set.infinite_univ (α := ℕ)
  refine this.subset fun i _ => ?_
  simp [glue]

theorem no_finest : ¬ ∃ r : Setoid ℕ, SplitsS r C ∧ ∀ s : Setoid ℕ, SplitsS s C → r ≤ s := by
  rintro ⟨r, hr, hmin⟩
  apply not_splits_of_discrete r _ hr
  intro i j hij
  let f : ℕ → Bool := fun k => decide (k = i)
  have : Finite (Quotient (Setoid.ker f)) := Finite.of_injective _ (Setoid.kerLift_injective f)
  have hs : SplitsS (Setoid.ker f) C := splits_of_finite _
  have := Setoid.le_def.1 (hmin _ hs) hij
  rw [Setoid.ker_def] at this
  simp only [f, decide_true] at this
  exact (of_decide_eq_true this.symm).symm

end Infinite

/-! ## C. Conjunctive atoms -/

namespace Atoms

open DutyAssignment.Contribution.Examples.OverlappingDisjuncts (Cfg C)

/-! `C` is the series route of two interrupters (`false` = interrupts): "the route is interrupted". -/

/-- Exactly one of the two bits holds. -/
def parity : Set Cfg := {x | x 0 ≠ x 1}

theorem route_atom : ¬ Splits (id : Fin 2 → Fin 2) C := by
  intro h
  have := h (fun k => if k = 0 then ![true, false] else ![false, true]) (by
    intro k; fin_cases k <;> simp [C])
  simp [C, glue] at this

theorem parity_atom : ¬ Splits (id : Fin 2 → Fin 2) parity := by
  intro h
  have := h (fun k => if k = 0 then ![true, false] else ![false, true]) (by
    intro k; fin_cases k <;> simp [parity])
  simp [parity, glue] at this

theorem route_compl_splits : Splits (id : Fin 2 → Fin 2) Cᶜ := by
  intro y hy
  have h0 := hy 0
  have h1 := hy 1
  simp only [C, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, Bool.not_eq_false] at h0 h1 ⊢
  exact ⟨h0.1, h1.2⟩

theorem parity_compl_not_splits : ¬ Splits (id : Fin 2 → Fin 2) parityᶜ := by
  intro h
  have := h (fun k => if k = 0 then ![true, true] else ![false, false]) (by
    intro k; fin_cases k <;> simp [parity])
  simp [parity, glue] at this

end Atoms

end Cascade.Form.Splits.Closure.Counterexamples
