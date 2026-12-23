import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Series accumulation and parallel combination

Along a path a matrix product multiplies, and over the middle witnesses it adds.  For a quantity that adds in series, a
semiring with this product needs addition to distribute over the parallel rule.  If that rule does not depend on the unit
of measurement, combining a value with itself must then return it (`combine_self_of_distrib`).

The least-total rule `min` satisfies both hypotheses.  Its semiring is `MinTropical (WithTop ℝ)`, whose matrix product
takes the least total over the middle witnesses; the infinite value is the total when there is none.  Resistance, with
parallel rule `r * s / (r + s)`, is excluded (`1/2 ≠ 1`), and so are impedances, which include the resistances; so is a
flow of heat, which adds in parallel (`2 ≠ 1`).  A drop common to the parallel paths is defined only where they agree.
-/

set_option autoImplicit false

namespace Cascade.Organization.Occurrence.SeriesAccumulation

theorem combine_self_of_distrib (par : ℝ → ℝ → ℝ)
    (scale : ∀ t a b, 0 < t → 0 < a → 0 < b → par (t * a) (t * b) = t * par a b)
    (distrib : ∀ a b c, 0 < a → 0 < b → 0 < c → a + par b c = par (a + b) (a + c)) {a : ℝ} (ha : 0 < a) :
    par a a = a := by
  have h := distrib 1 1 1 one_pos one_pos one_pos
  have h2 := scale (1 + 1) 1 1 (by norm_num) one_pos one_pos
  have h3 := scale a 1 1 ha one_pos one_pos
  rw [mul_one] at h2 h3
  rw [h2] at h
  rw [h3, show par 1 1 = 1 by linarith, mul_one]

end Cascade.Organization.Occurrence.SeriesAccumulation
