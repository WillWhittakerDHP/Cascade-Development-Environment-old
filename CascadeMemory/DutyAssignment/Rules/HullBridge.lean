import CascadeMemory.DutyAssignment.Rules.TwoComponents
import CascadeMemory.Form.Splits.Hull.LocalHull
import Organization.Occurrence

/-!
# Bridges from the duty-assignment library to existing results (B056)

* The release theorem `Organization.Occurrence.factors_iff` is a case of
  `Cascade.DutyAssignment.exact_rule_exists_iff` (take `L = univ`, `V = P × P`, `G = {o | Φ o}`);
  the `example` displays its statement.  So `exact_rule_exists_iff` generalizes `factors_iff` in two
  ways: any codomain `V`, and relative to existing duties `L`.  Nothing in the release is used in
  the proof.
* `hull2_eq_H`, `separable_iff_relLocal` : for histories `∀ i, X i` and two windows
  `u : Bool → Set ι`, the two-component hull `Cascade.DutyAssignment.hull2 Γ C a b` with `a`, `b`
  the window restrictions is the local hull `Cascade.Form.Splits.LocalHull.H u (C ∩ Γ)` of card
  am6vc59s, and `Cascade.DutyAssignment.separable_iff_eq` becomes
  `Cascade.Form.Splits.LocalHull.relLocal_iff` with `J = Bool`.
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Bridges

open DutyAssignment


/-- The release theorem, for comparison with `exact_rule_exists_iff` at `L = univ`. -/
example {O P : Type} (ends : O → P × P) (Φ : O → Prop) :
    ((∃ φ : P × P → Prop, ∀ o, Φ o ↔ φ (ends o)) ↔ ∀ o o', ends o = ends o' → (Φ o ↔ Φ o')) :=
  Organization.Occurrence.factors_iff ends Φ

section LocalHull

open Form.Splits.LocalHull

variable {ι : Type} {X : ι → Type} (u : Bool → Set ι)

/-- With the two window restrictions as the components' facts, `hull2` is the local hull. -/
theorem hull2_eq_H (Γ C : Set (∀ i, X i)) :
    hull2 Γ C (Form.Glue.Windows.JoinDependency.res (u false)) (Form.Glue.Windows.JoinDependency.res (u true)) = H u (C ∩ Γ) := by
  ext x
  constructor
  · rintro ⟨⟨d₁, hd₁, e₁⟩, ⟨d₂, hd₂, e₂⟩⟩ j
    cases j
    · exact ⟨d₁, ⟨hd₁.2, hd₁.1⟩, (proj_eq_iff _ _ _).1 e₁.symm⟩
    · exact ⟨d₂, ⟨hd₂.2, hd₂.1⟩, (proj_eq_iff _ _ _).1 e₂.symm⟩
  · intro hx
    obtain ⟨d₁, hd₁, e₁⟩ := hx false
    obtain ⟨d₂, hd₂, e₂⟩ := hx true
    exact ⟨⟨d₁, ⟨hd₁.2, hd₁.1⟩, ((proj_eq_iff _ _ _).2 e₁).symm⟩,
      ⟨d₂, ⟨hd₂.2, hd₂.1⟩, ((proj_eq_iff _ _ _).2 e₂).symm⟩⟩

/-- Item 2's separability criterion is am6vc59s's relative presentation test for two windows. -/
theorem separable_iff_relLocal (Γ C : Set (∀ i, X i)) :
    (∃ SA SB, JointlyExact Γ C (Form.Glue.Windows.JoinDependency.res (u false)) (Form.Glue.Windows.JoinDependency.res (u true)) SA SB) ↔
      ∃ P : Bool → (∀ i, X i) → Prop, (∀ j, ReadsOnly (u j) (P j)) ∧
        ∀ x ∈ Γ, x ∈ C ↔ ∀ j, P j x := by
  rw [separable_iff_eq, relLocal_iff, hull2_eq_H, Set.inter_comm C Γ]

end LocalHull

end Cascade.DutyAssignment.Bridges
