import Cascade.Assembly

/-!
# When a compatibility with pairs is difunctional

An inside part `x` that admits the values related to it by `A` and may be reported as those related to it by `K` is
compatible with a pair when both relations hold.  This compatibility is difunctional iff any two inside parts that share
a value in both relations have the same values in both.  So a failure of `K` to be difunctional shows only at
inside parts whose admitted values meet: if no two share one, every `K` gives a difunctional compatibility.

Difunctionality is the criterion because one single-valued interface serves every listed pair iff the compatibility is
difunctional on the listed parts (`Cascade.Assembly.serves_points_iff_difunctional`, with pairs as outside parts).  For
the records these pairs stand for, see `Cascade.Organization.ElementField.field_relationFamily` and `single_valued_iff`
there.
-/

set_option autoImplicit false

namespace Cascade.Assembly.Surgery

theorem difunctional_prod_iff {X V Z : Type} (A : X → V → Prop) (K : X → Z → Prop) :
    (Difunctional fun x (p : V × Z) => A x p.1 ∧ K x p.2) ↔
      ∀ x x', (∃ a, A x a ∧ A x' a) → (∃ z, K x z ∧ K x' z) →
        (∀ a, A x a ↔ A x' a) ∧ ∀ z, K x z ↔ K x' z := by
  constructor
  · rintro h x x' ⟨a, ha, ha'⟩ ⟨z, hz, hz'⟩
    have k (b w) : A x b ∧ K x w ↔ A x' b ∧ K x' w :=
      ⟨h x' x (a, z) (b, w) ⟨ha', hz'⟩ ⟨ha, hz⟩, h x x' (a, z) (b, w) ⟨ha, hz⟩ ⟨ha', hz'⟩⟩
    exact ⟨fun b => by simpa [hz, hz'] using k b z, fun w => by simpa [ha, ha'] using k a w⟩
  · intro h x x' y y' h₁ h₂ h₃
    obtain ⟨e, e'⟩ := h x x' ⟨_, h₁.1, h₂.1⟩ ⟨_, h₁.2, h₂.2⟩
    exact ⟨(e _).2 h₃.1, (e' _).2 h₃.2⟩

end Cascade.Assembly.Surgery
