import Cascade.Observation
import Mathlib.Tactic.Abel

/-!
# What a relative position and a unit add

A quantity `p` borne by each bearer gives the relative positions `p b - p a`. These answer exactly the questions that do
not change when every bearer's quantity is shifted by the same amount. So whether one bearer lies between two others can
be asked of either, and whether a bearer reaches a stipulated level needs the quantity.

A unit is the map from numbers to the values they report. When distinct numbers name distinct values in one of two
reports, equality of numbers stands for equality of values, whatever the numbers, exactly when both reports use one map.
-/

set_option autoImplicit false

namespace Cascade.Quantities

theorem relativePosition_resolves_iff {B G A : Type} [Nonempty B] [AddCommGroup G] (q : (B → G) → A) :
    Observation.Resolves Set.univ (fun (p : B → G) a b => p b - p a) q ↔ ∀ p c, q (fun a => p a + c) = q p := by
  refine ⟨fun h p c => h _ trivial _ trivial (by funext a b; simp), fun h p _ p' _ e => ?_⟩
  obtain ⟨o⟩ := ‹Nonempty B›
  rw [← h p' (p o - p' o)]
  congr 1
  funext b
  have : p b - p o = p' b - p' o := congrFun (congrFun e o) b
  rw [← sub_add_cancel (p b) (p o), this]
  abel

theorem numbers_compare_iff_same_unit {N V : Type*} {u v : N → V} (hu : Function.Injective u) :
    (∀ a b, u a = v b ↔ a = b) ↔ u = v :=
  ⟨fun h => funext fun a => (h a a).2 rfl, fun h _ _ => h ▸ hu.eq_iff⟩

end Cascade.Quantities
