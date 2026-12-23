import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Data.Finset.Order
import Mathlib.Order.Compare
import Mathlib.Tactic.Linarith

/-!
# Which uses of a ratio are carried by named comparison facts

The named facts compare two readings, `x` and a positive `y`, with finitely many stipulated proportions: `x` is below,
at or above `c * y`. A query about the ratio is carried by them exactly when it answers alike for ratios that compare
alike with every stipulated proportion. The value of the ratio is not such a query. Whether the uses of ratios met in
practice all fall in this class is not decided here.

This concerns one pair of readings. Facts about several pairs are not independent: `x = c * y` and `y = d * z` force
`x = c * d * z`. Which laws suffice for the facts about several pairs is not settled here.
-/

set_option autoImplicit false

namespace Cascade.Quantities

variable {K A : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem ratio_query_named_iff (S : Finset K) (g : K → A) :
    (∃ q : (S → Ordering) → A, ∀ x y, 0 < y → g (x / y) = q fun c => cmp (c * y) x) ↔
      ∀ r r', (∀ c ∈ S, cmp c r = cmp c r') → g r = g r' := by
  constructor
  · rintro ⟨q, h⟩ r r' hr
    have h1 := h r 1 one_pos
    have h2 := h r' 1 one_pos
    simp only [div_one, mul_one] at h1 h2
    rw [h1, h2]
    exact congrArg q (funext fun c => hr c c.2)
  · intro h
    have : Nonempty A := ⟨g 0⟩
    obtain ⟨q, hq⟩ := (Function.factorsThrough_iff (f := fun r (c : S) => cmp (c : K) r) g).1
      fun r r' hr => h r r' fun c hc => congrFun hr ⟨c, hc⟩
    refine ⟨q, fun x y hy => (congrFun hq (x / y)).trans (congrArg q (funext fun c => ?_))⟩
    simpa only [div_mul_cancel₀ x hy.ne'] using (cmp_mul_pos_right hy (c : K) (x / y)).symm

theorem ratio_value_not_named (S : Finset K) :
    ¬ ∃ q : (S → Ordering) → K, ∀ x y, 0 < y → x / y = q fun c => cmp ((c : K) * y) x := by
  rw [ratio_query_named_iff S (fun r => r)]
  intro h
  obtain ⟨M, hM⟩ := S.exists_le
  have := h (M + 1) (M + 2) fun c hc => by
    have := hM c hc
    rw [cmp_eq_lt_iff _ _ |>.2 (by linarith), cmp_eq_lt_iff _ _ |>.2 (by linarith)]
  linarith

end Cascade.Quantities
