import CascadeMemory.Settling.Obstructions.Inseparability

/-!
# Obstructions to settling with noisy tests

A test now gives each outcome with a chance that depends on the case, and repeated readings are independent.  With finitely
many cases and outcomes, strategies using the accessible tests can make the chance of an unacceptable response as small as
one likes in every case iff every nonempty set of cases on which the accessible tests have the same chances has a common
acceptable response (`exists_error_le_iff`).  So the certificate that a line of inquiry is at its limit is still an
obstruction, for the chances instead of the outcomes, but what it is measured against is an error: in general no allowance
brings the error to `0`, and how many readings are needed depends on the error allowed.
-/

set_option autoImplicit false

namespace Cascade.Settling

open _root_.Inquiry.Resolution Finset

variable {X Y ι O : Type} [Fintype O] {R : X → Y → Prop} {K : ι → X → O → ℝ} {A : Set ι}

open Classical in
/-- The chance that `σ` ends in a response unacceptable at `x`, when test `i` gives outcome `o` with chance `K i x o`,
independently at each reading. -/
noncomputable def Strat.error (R : X → Y → Prop) (K : ι → X → O → ℝ) : Strat ι O Y → X → ℝ
  | .stop y, x => if R x y then 0 else 1
  | .ask i k, x => ∑ o, K i x o * (k o).error R K x

theorem Strat.error_nonneg (h0 : ∀ i x o, 0 ≤ K i x o) (x : X) : ∀ σ : Strat ι O Y, 0 ≤ σ.error R K x
  | .stop y => by rw [error]; split_ifs <;> simp
  | .ask i k => sum_nonneg fun o _ => mul_nonneg (h0 i x o) (error_nonneg h0 x (k o))

theorem one_le_sum_error (h0 : ∀ i x o, 0 ≤ K i x o) (h1 : ∀ i x, ∑ o, K i x o = 1) {Δ : Finset X} (hne : Δ.Nonempty)
    (hsep : Inseparable K A Δ) (hno : (Δ : Set X) ∉ mentionSome R) :
    ∀ (σ : Strat ι O Y) (n : ℕ), σ.Within A n → 1 ≤ ∑ x ∈ Δ, σ.error R K x
  | .stop y, _, _ => by
    obtain ⟨x, hx, hy⟩ : ∃ x ∈ Δ, ¬ R x y := by
      by_contra! h
      exact hno ⟨y, h⟩
    calc (1 : ℝ) = (Strat.stop y : Strat ι O Y).error R K x := by simp [Strat.error, hy]
      _ ≤ _ := single_le_sum (fun x _ => Strat.error_nonneg h0 x _) hx
  | .ask i k, 0, hw => hw.elim
  | .ask i k, n + 1, hw => by
    obtain ⟨d, hd⟩ := hne
    calc (1 : ℝ) = ∑ o, K i d o * 1 := by simp [h1]
      _ ≤ ∑ o, K i d o * ∑ x ∈ Δ, (k o).error R K x := sum_le_sum fun o _ =>
        mul_le_mul_of_nonneg_left (one_le_sum_error h0 h1 ⟨d, hd⟩ hsep hno (k o) n (hw.2 o)) (h0 i d o)
      _ = _ := by
        simp only [mul_sum, Strat.error]
        rw [sum_comm]
        exact sum_congr rfl fun x hx => sum_congr rfl fun o _ => by rw [hsep i hw.1 d hd x hx]

/-- The affinity of the chances test `i` has at two cases. -/
noncomputable def affinity (K : ι → X → O → ℝ) (x x' : X) (i : ι) : ℝ := ∑ o, √(K i x o) * √(K i x' o)

theorem affinity_nonneg (x x' : X) (i : ι) : 0 ≤ affinity K x x' i := sum_nonneg fun _ _ => by positivity

theorem affinity_le_one (h0 : ∀ i x o, 0 ≤ K i x o) (h1 : ∀ i x, ∑ o, K i x o = 1) (x x' : X) (i : ι) :
    affinity K x x' i ≤ 1 ∧ (affinity K x x' i = 1 → K i x = K i x') := by
  have h : ∑ o, (√(K i x o) - √(K i x' o)) ^ 2 = 2 - 2 * affinity K x x' i := by
    simp only [sub_sq, Real.sq_sqrt (h0 _ _ _), sum_add_distrib, sum_sub_distrib, h1, affinity, mul_sum]
    ring_nf
  have hn := sum_nonneg fun o (_ : o ∈ univ) => sq_nonneg (√(K i x o) - √(K i x' o))
  refine ⟨by linarith, fun ha => funext fun o => ?_⟩
  have := (sum_eq_zero_iff_of_nonneg fun o _ => sq_nonneg _).1 (h.trans (by rw [ha]; ring)) o (mem_univ o)
  exact (Real.sqrt_inj (h0 _ _ _) (h0 _ _ _)).1 (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))

/- Read the tests of a list and respond for a case of greatest likelihood. -/
theorem exists_sum_error_le [Fintype X] [Nonempty X] (h0 : ∀ i x o, 0 ≤ K i x o) {c : X → X → ℝ} (hc : ∀ x x', 0 ≤ c x x')
    {y : X → Y} (hy : ∀ x x', ¬ R x (y x') → c x x' = 1) : ∀ (l : List ι), (∀ i ∈ l, i ∈ A) → ∀ w : X → ℝ, (∀ x, 0 ≤ w x) →
      ∃ σ : Strat ι O Y, σ.Within A l.length ∧
        ∑ x, w x * σ.error R K x ≤ ∑ x, ∑ x', c x x' * (√(w x) * √(w x')) * (l.map (affinity K x x')).prod
  | [], _, w, hw => by
    obtain ⟨m, hm⟩ := Finite.exists_max w
    refine ⟨.stop (y m), trivial, sum_le_sum fun x _ => le_trans ?_ (single_le_sum (fun x' _ => ?_) (mem_univ m))⟩
    · by_cases h : R x (y m)
      · simpa [Strat.error, h] using mul_nonneg (hc x m) (by positivity)
      · simpa [Strat.error, h, hy x m h] using
          (Real.mul_self_sqrt (hw x)).symm.le.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hm x)) (Real.sqrt_nonneg _))
    · simpa using mul_nonneg (hc x x') (by positivity)
  | i :: l, hl, w, hw => by
    choose k hk hs using fun o => exists_sum_error_le h0 hc hy l (fun j hj => hl j (by simp [hj])) (fun x => w x * K i x o)
      fun x => mul_nonneg (hw x) (h0 i x o)
    refine ⟨.ask i k, ⟨hl i (by simp), hk⟩, ?_⟩
    calc _ = ∑ o, ∑ x, w x * K i x o * (k o).error R K x := by
          rw [sum_comm]; simp only [Strat.error, mul_sum, mul_assoc]
      _ ≤ _ := sum_le_sum fun o _ => hs o
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun x' _ => ?_
        simp only [Real.sqrt_mul (hw _), List.map_cons, List.prod_cons]
        rw [affinity, sum_mul, mul_sum]
        exact sum_congr rfl fun o _ => by ring

theorem exists_error_le_iff [Finite X] [Nonempty Y] (h0 : ∀ i x o, 0 ≤ K i x o) (h1 : ∀ i x, ∑ o, K i x o = 1) :
    (∀ δ > 0, ∃ (σ : Strat ι O Y) (n : ℕ), σ.Within A n ∧ ∀ x, σ.error R K x ≤ δ) ↔
      ∀ Δ : Set X, Δ.Nonempty → Inseparable K A Δ → Δ ∈ mentionSome R := by
  classical
  have := Fintype.ofFinite X
  refine ⟨fun h Δ hne hsep => ?_, fun h δ hδ => ?_⟩
  · by_contra hno
    obtain ⟨σ, n, hw, hs⟩ := h (1 / (Fintype.card X + 1)) (by positivity)
    have h2 := one_le_sum_error (Δ := Δ.toFinset) h0 h1 (by simpa) (by simpa) (by simpa) σ n hw
    have h3 := h2.trans ((sum_le_univ_sum_of_nonneg fun x => Strat.error_nonneg h0 x σ).trans (sum_le_sum fun x _ => hs x))
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, le_div_iff₀ (by positivity)] at h3
    linarith
  · obtain hX | hX := isEmpty_or_nonempty X
    · exact ⟨.stop (Classical.arbitrary Y), 0, trivial, fun x => hX.elim x⟩
    choose y hy using fun x : X => h {x' | ∀ i ∈ A, K i x' = K i x} ⟨x, fun _ _ => rfl⟩
      fun i hi a ha b hb => (ha i hi).trans (hb i hi).symm
    let c : X → X → ℝ := fun x x' => if ∀ i ∈ A, K i x = K i x' then 0 else 1
    choose f hfA hf using fun p : {p : X × X // ¬ ∀ i ∈ A, K i p.1 = K i p.2} => by simpa using p.2
    let l := univ.toList.map f
    have hP (x x' : X) : Filter.Tendsto (fun m : ℕ => c x x' * (l.map (affinity K x x')).prod ^ m) .atTop (nhds 0) := by
      by_cases hx : ∀ i ∈ A, K i x = K i x'
      · simp [c, if_pos hx]
      · rw [← mul_zero (c x x')]
        refine (tendsto_pow_atTop_nhds_zero_of_lt_one (List.prod_nonneg ?_) ?_).const_mul _
        · simp only [List.mem_map]; rintro _ ⟨i, -, rfl⟩; exact affinity_nonneg x x' i
        · have := (affinity_le_one h0 h1 x x' (f ⟨(x, x'), hx⟩))
          simp only [l, List.map_map, prod_map_toList]
          rw [← mul_prod_erase _ _ (mem_univ ⟨(x, x'), hx⟩)]
          exact mul_lt_one_of_nonneg_of_lt_one_left (affinity_nonneg ..) (this.1.lt_of_ne fun e => hf _ (this.2 e))
            (prod_le_one₀ (fun _ _ => affinity_nonneg ..) fun _ _ => (affinity_le_one h0 h1 ..).1)
    have := tendsto_finsetSum univ fun x _ => tendsto_finsetSum univ fun x' _ => hP x x'
    simp only [sum_const_zero] at this
    obtain ⟨m, hm⟩ := (this.eventually_lt_const hδ).exists
    obtain ⟨σ, hw, hs⟩ := exists_sum_error_le (A := A) (R := R) (y := y) h0 (c := c)
      (fun x x' => by dsimp only [c]; split_ifs <;> simp) (fun x x' hR => if_neg fun hx => hR (hy x' x hx))
      (List.replicate m l).flatten (by simp only [List.mem_flatten, List.mem_replicate, l]; rintro i ⟨_, ⟨-, rfl⟩, hi⟩
                                       obtain ⟨p, -, rfl⟩ := List.mem_map.1 hi; exact hfA p) (fun _ => 1) (by simp)
    refine ⟨σ, _, hw, fun x => ?_⟩
    simp only [one_mul, Real.sqrt_one, mul_one, List.map_flatten, List.map_replicate, List.prod_flatten,
      List.prod_replicate] at hs
    exact (single_le_sum (fun x _ => Strat.error_nonneg h0 x σ) (mem_univ x)).trans (hs.trans hm.le)

end Cascade.Settling
