import CascadeMemory.Balance.Meter.Basic

/-!
# What a known input shows of the rate and the constant

If a known pulse is the only input, four readings fix the rate, when it is not `1`, and the constant
(`eq_of_pulse`). If unknown inputs of total at most `4` are added, then for every known input and every horizon some
record leaves both open (`known_input_leaves_open`).

Neither statement holds without its limits.  At rate `1` a shift from the branch to the constant changes no reading, so
a record with `s 0 > 0` leaves the constant open whatever the known input.  And with unknown inputs some records still
fix both: with no known input, `0, 4, 4 * a` forces the constant `0`, the inputs `4, 0` and the rate `a`.
-/

set_option autoImplicit false

open Finset

namespace Cascade.Balance.Meter

theorem eq_of_pulse {a a' q q' : ℝ} {s b b' v : ℕ → ℝ} (ha : a ≠ 1) (ha' : a' ≠ 1) (h0 : v 0 ≠ 0) (h1 : v 1 = 0)
    (h2 : v 2 = 0) (h : Produces a q s b v 3) (h' : Produces a' q' s b' v 3) : a = a' ∧ q = q' := by
  have key {a q : ℝ} {b : ℕ → ℝ} (ha : a ≠ 1) (h : Produces a q s b v 3) :
      s 1 = (1 - a) * q + a * s 0 + v 0 ∧ s 2 = (1 - a) * q + a * s 1 ∧ s 3 = (1 - a) * q + a * s 2 ∧
        (s 1 = s 2 → q = s 1) := by
    obtain ⟨hs, hb⟩ := h
    have := hs 0 (by lia); have := hs 1 (by lia); have := hs 2 (by lia); have := hs 3 (by lia)
    have := hb 0 (by lia); have := hb 1 (by lia); have := hb 2 (by lia)
    have e : s 2 = (1 - a) * q + a * s 1 := by simp_all; ring
    refine ⟨by simp_all; ring, e, by simp_all; ring, fun h12 => ?_⟩
    exact mul_left_cancel₀ (sub_ne_zero.2 ha.symm) (by linarith)
  obtain ⟨h01, h12, h23, hq⟩ := key ha h
  obtain ⟨h01', h12', h23', hq'⟩ := key ha' h'
  by_cases hs : s 1 = s 2
  · have e : q = q' := (hq hs).trans (hq' hs).symm
    subst e
    have hm : (a - a') * (s 0 - q) = 0 := by linarith
    refine ⟨sub_eq_zero.1 ((mul_eq_zero.1 hm).resolve_right fun h => h0 ?_), rfl⟩
    rw [sub_eq_zero.1 h, ← hq hs] at h01
    linarith
  · have hm : (a - a') * (s 1 - s 2) = 0 := by linarith
    obtain rfl := sub_eq_zero.1 ((mul_eq_zero.1 hm).resolve_right (sub_ne_zero.2 hs))
    exact ⟨rfl, mul_left_cancel₀ (sub_ne_zero.2 ha.symm) (by linarith)⟩

/-- The readings `s 0, …, s t` are produced by the constant `q ≥ 0` at rate `a` from the known inputs `v` and some
unknown inputs `u k ≥ 0` of total at most `4`. With `v = 0` this is `Consistent`. -/
def ConsistentWith (v : ℕ → ℝ) (a : ℝ) (s : ℕ → ℝ) (t : ℕ) (q : ℝ) : Prop :=
  0 ≤ q ∧ ∃ b u : ℕ → ℝ, 0 ≤ b 0 ∧ (∀ k < t, 0 ≤ u k) ∧ (∑ k ∈ range t, u k ≤ 4) ∧
    Produces a q s b (fun k => v k + u k) t

theorem known_input_leaves_open (v : ℕ → ℝ) (t : ℕ) {a q : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hq : 0 ≤ q) :
    ∃ s, ConsistentWith v a s t q ∧ (∃ q' ≠ q, ConsistentWith v a s t q') ∧
      ∃ a' ∈ Set.Ico 0 1, a' ≠ a ∧ ConsistentWith v a' s t q := by
  obtain ⟨c, hc, hct⟩ : ∃ c : ℝ, 0 < c ∧ t * (2 * c) ≤ 4 :=
    ⟨2 / (t + 1), by positivity, by rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]; linarith⟩
  have total {u : ℕ → ℝ} (hu : ∀ k < t, u k ≤ 2 * c) : ∑ k ∈ range t, u k ≤ 4 :=
    (sum_le_card_nsmul _ _ _ fun k hk => hu k (mem_range.1 hk)).trans (by simpa using hct)
  let b : ℕ → ℝ := fun n => n.rec c fun k x => a * x + (v k + c)
  have hb (k) : b (k + 1) = a * b k + (v k + c) := rfl
  let S := 1 + ∑ k ∈ range t, |b k|
  have hS : 0 < S := by positivity
  let ε := min ((1 - a) / 2) (c / S)
  have hε : 0 < ε := lt_min (by linarith) (by positivity)
  have hε1 : ε ≤ (1 - a) / 2 := min_le_left ..
  have small (k) (hk : k < t) : |ε * b k| ≤ c := by
    rw [abs_mul, abs_of_pos hε]
    have : |b k| ≤ S := (single_le_sum (fun i _ => abs_nonneg (b i)) (mem_range.2 hk)).trans (by simp [S])
    calc ε * |b k| ≤ c / S * S := mul_le_mul (min_le_right ..) this (abs_nonneg _) (by positivity)
      _ = c := div_mul_cancel₀ _ hS.ne'
  refine ⟨fun k => q + b k, ⟨hq, b, fun _ => c, hc.le, fun _ _ => hc.le, total fun _ _ => by linarith,
      fun _ _ => rfl, fun k _ => hb k⟩,
    ⟨q + c, by linarith, by linarith, fun k => b k - c, fun _ => a * c, (sub_self c).ge, fun _ _ => by positivity,
      total fun _ _ => by nlinarith, fun k _ => by ring, fun k _ => by simp only [hb]; ring⟩,
    a + ε, ⟨by linarith, by linarith⟩, by linarith, hq, b, fun k => c - ε * b k, hc.le, fun k hk => ?_,
    total fun k hk => ?_, fun _ _ => rfl, fun k _ => by simp only [hb]; ring⟩
  · linarith [(abs_le.1 (small k hk)).2]
  · linarith [(abs_le.1 (small k hk)).1]

end Cascade.Balance.Meter
