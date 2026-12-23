import Cascade.Observation
import Cascade.Abstraction
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A local rank condition does not supply exact recovery on a family

The state is `x ∈ ℝ` with `ẋ = 0`, and the reading is `h x = x²`.

* At every `x ≠ 0` the observability rank condition of Hermann and Krener (1977) holds, `h' x = 2 x ≠ 0`
  (`rank_condition_off_zero`), and the gradient of the target `x` lies in the span of that of `h`
  (`gradient_span_off_zero`), the condition of Montanari, Freitas, Proverbio and Gonçalves (2022), Eq. 18.  At `0` the
  span condition fails (`gradient_span_fails_at_zero`).
* The reading does not resolve `x` on `ℝ ∖ {0}`, since `1` and `-1` read alike (`state_not_resolved_off_zero`,
  `sign_nonidentifiable`).  On `x > 0` it does (`resolved_on_positive`).
* It resolves whether `x² ≤ 1` on the whole line (`tolerance_resolved`).
-/

namespace Cascade.Observation.Recovery.LocalRankLimit

open Cascade.Observation

/-- The reading. -/
noncomputable def h (x : ℝ) : ℝ := x ^ 2

theorem rank_condition_off_zero (x : ℝ) (hx : x ≠ 0) :
    HasDerivAt h (2 * x) x ∧ 2 * x ≠ 0 := by
  refine ⟨?_, mul_ne_zero two_ne_zero hx⟩
  have := hasDerivAt_pow 2 x
  have e : (fun x : ℝ => x ^ 2) = h := rfl
  rw [e] at this
  simpa using this

theorem gradient_span_off_zero (x : ℝ) (hx : x ≠ 0) : ∃ c : ℝ, (1 : ℝ) = c * (2 * x) :=
  ⟨(2 * x)⁻¹, by field_simp⟩

theorem gradient_span_fails_at_zero : ¬ ∃ c : ℝ, (1 : ℝ) = c * (2 * 0) := by
  rintro ⟨c, hc⟩; simp at hc

theorem state_not_resolved_off_zero : ¬ Resolves {x : ℝ | x ≠ 0} h id := by
  intro hr
  have := hr 1 (by norm_num) (-1) (by norm_num) (by simp [h])
  norm_num at this

theorem sign_nonidentifiable :
    ¬ ∃ f : ℝ → Bool, f (h 1) = decide ((1 : ℝ) > 0) ∧ f (h (-1)) = decide ((-1 : ℝ) > 0) :=
  Cascade.Abstraction.nonidentifiable h (fun x => decide (x > 0)) (by simp [h]) (by norm_num)

theorem resolved_on_positive : Resolves {x : ℝ | 0 < x} h id := by
  intro x hx x' hx' hxx
  simp only [h] at hxx
  exact (pow_left_inj₀ (le_of_lt hx) (le_of_lt hx') two_ne_zero).1 hxx

theorem tolerance_resolved : Resolves Set.univ h (fun x => decide (x ^ 2 ≤ 1)) := by
  intro x _ x' _ hxx
  simp only [h] at hxx
  simp only [hxx]

end Cascade.Observation.Recovery.LocalRankLimit
