import CascadeMemory.Causation.DifferenceHypergraph.Basic
import CascadeMemory.Causation.HalpernPearl.FlatModel

/-!
# Joint modified causes in the flat root-copy model

For a set of roots, the modified contingency clause is `JointButFor` on the full cube.  Over
finitely many roots, with inclusion-minimality (AC3), the modified causes are the `MinimalCause` sets, hence by
`DifferenceHypergraph.minimalCause_iff` the minimal difference sets.
-/

set_option autoImplicit false

namespace Cascade.Causation.HalpernPearl

open DutyAssignment.Contribution (JointButFor)

variable {ι : Type} [DecidableEq ι]

/-- Modified HP (AC1, AC2(aᵐ)) for the set of roots `S`: `S` is set to `v` while a disjoint `W` is held at its actual
values.  Minimality (AC3) is not included. -/
def JointModHP (C : (ι → Bool) → Bool) (a : ι → Bool) (S : Finset ι) : Prop :=
  C a = true ∧ ∃ W : Finset ι, Disjoint S W ∧ ∃ v : ι → Bool, C (S.piecewise v (W.piecewise a a)) = false

theorem jointModHP_iff_jointButFor (C : (ι → Bool) → Bool) (a : ι → Bool) (S : Finset ι) :
    JointModHP C a S ↔ JointButFor Set.univ (toSet C) S a := by
  simp only [JointModHP, Finset.piecewise_same]
  constructor
  · rintro ⟨ha, -, -, v, hv⟩
    exact ⟨trivial, ha, _, trivial, fun j hj => (S.piecewise_eq_of_notMem v a hj).symm, by simp [toSet, hv]⟩
  · rintro ⟨-, ha, y, -, hy, hC⟩
    have e : S.piecewise y a = y := by
      funext j; by_cases hj : j ∈ S
      · simp [hj]
      · simpa [hj] using hy j hj
    exact ⟨ha, ∅, by simp, y, by simpa [e, toSet] using hC⟩

theorem minimal_jointModHP_iff_minimalCause [Finite ι] (C : (ι → Bool) → Bool) (a : ι → Bool) (S : Finset ι) :
    Minimal (JointModHP C a) S ↔ DifferenceHypergraph.MinimalCause Set.univ (toSet C) S a := by
  simp only [minimal_iff_forall_lt, jointModHP_iff_jointButFor, DifferenceHypergraph.MinimalCause]
  refine and_congr_right fun _ => ⟨fun h S' hS => ?_, fun h S' hS => h _ (Finset.coe_ssubset.2 hS)⟩
  lift S' to Finset ι using Set.toFinite S'
  exact h (Finset.coe_ssubset.1 hS)

end Cascade.Causation.HalpernPearl
