import CascadeMemory.Organization.Occurrence.PairwiseShadow
import Mathlib.Order.Closure

/-!
# The pairwise shadow and the join are adjoint

A relation has its shadow inside a triple exactly when it lies inside the triple's join.  So `join ∘ shadow` is a
closure operator on ternary relations, and a triple is the shadow of some relation exactly when it is the shadow of its
join.
-/

set_option autoImplicit false

namespace Cascade.Organization.Occurrence.PairwiseShadow

variable {A B C : Type}

theorem shadow_le_iff {R : A → B → C → Prop} {T : Triple A B C} : (shadow R).Le T ↔ R ≤ join T :=
  ⟨fun h _ _ _ hR => join_mono h (le_join_shadow R hR), fun h =>
    ⟨fun a b ⟨c, hR⟩ => (h a b c hR).1, fun a c ⟨b, hR⟩ => (h a b c hR).2.1, fun b c ⟨a, hR⟩ => (h a b c hR).2.2⟩⟩

/-- `join ∘ shadow` as a closure operator.  Its closed relations are the `Decomposable` ones. -/
def joinShadow : ClosureOperator (A → B → C → Prop) :=
  .mk' (fun R => join (shadow R))
    (fun _ R' h _ _ _ => join_mono (shadow_le_iff.2 (le_trans h fun _ _ _ => le_join_shadow R')))
    (fun R _ _ _ => le_join_shadow R) (fun R => (join_shadow_decomposable R).le)

theorem exists_shadow_eq_iff {T : Triple A B C} : (∃ R, shadow R = T) ↔ shadow (join T) = T :=
  ⟨fun ⟨R, h⟩ => h ▸ shadow_join_shadow R, fun h => ⟨_, h⟩⟩

end Cascade.Organization.Occurrence.PairwiseShadow
