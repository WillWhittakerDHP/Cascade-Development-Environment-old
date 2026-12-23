import CascadeMemory.Assembly.Ports.UnilateralContacts
import CascadeMemory.Histories.Time.BoundedRates
import CascadeMemory.Histories.Time.RampDurations
import CascadeMemory.Histories.Time.ReadoutLifting

/-!
# Levels settled by a load, and which constitutions can follow the same load

A constitution `b` responds to the level `s` by `F b s`, an increasing bijection of the line, and the level settles
where the response equals the load.  Along a segment the constitution is kept, the load changes at most at the rate `Λ`
and the level at most at the rate `ρ` (`settledLaw`).  An operation changes the constitution and keeps the load, and the
level settles anew (`editAtLoad`).

* Every load that changes at most at the rate `Λ > 0` gives a level that changes at most at the rate `ρ` exactly when
  `Λ * (t - s) ≤ ρ * (F t - F s)` for `s ≤ t` (`settled_rate_iff`).
* Let `g` read the constitution, and let each value that `g` takes be taken at a constitution with this property.  Every
  history can be repeated, with its loads and its readings of `g` at every instant, from every start with the same load
  and the same reading exactly when all constitutions have the property and the reading before an operation determines
  the one after it (`hist_replay_load_iff`).
* Consider the operations between levels at most `θ`.  If one is possible from some such level, it is from every such
  level of the same constitution, exactly when no operation lowers the response at `θ` (`stepLifts_upper_iff`).  Between
  levels at least `θ` the condition is that none raises it (`stepLifts_lower_iff`).
* One-sided contacts with stiffnesses `k i ≥ 0` and gaps `g i`, which together respond by `pooled k g`, beside a linear
  member with stiffness `C > 0` (`unilateral`), have the property for `ρ ≥ 0` exactly when `Λ ≤ ρ * C`
  (`unilateral_rate_iff`).  Two such responses are equal exactly when the linear members have the same stiffness and the
  contacts the same total stiffness at each gap (`unilateral_eq_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set
open Assembly.Ports (pooled pooled_ext_iff contactLoad_of_ge)
open Balance.RecordedDifferences (slopeLaw)

variable {B O K : Type*} {Λ ρ θ : ℝ}

theorem settled_rate_iff (F : ℝ ≃o ℝ) (hΛ : 0 < Λ) :
    (∀ a c u, a ≤ c → (rateAtMost Λ).Adm a c u → (rateAtMost ρ).Adm a c fun t => F.symm (u t)) ↔
      ∀ s t, s ≤ t → Λ * (t - s) ≤ ρ * (F t - F s) := by
  rcases lt_or_ge ρ 0 with hρ | hρ
  · refine ⟨fun H => ?_, fun H => ?_⟩
    · have := rate_adm_iff.1 (H 0 1 (fun _ => 0) zero_le_one (rate_adm_iff.2 fun s _ t _ hst => by
        simpa using mul_nonneg hΛ.le (sub_nonneg.2 hst))) 0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one
      simp only [sub_self, abs_zero, sub_zero, mul_one] at this
      exact absurd hρ this.not_gt
    · nlinarith [H 0 1 zero_le_one, F.strictMono (zero_lt_one (α := ℝ))]
  have key := rate_on_iff (S := univ) (f := F.symm) (neg_le_self hΛ.le) hρ
  rw [abs_neg, max_self, abs_of_pos hΛ] at key
  simp only [mem_univ, implies_true, subset_univ, true_imp_iff] at key
  rw [key]
  constructor
  · intro H s t hst
    have := H _ _ (F.monotone hst)
    rwa [F.symm_apply_apply, F.symm_apply_apply, abs_of_nonneg (sub_nonneg.2 hst)] at this
  · intro H s t hst
    have h := F.symm.monotone hst
    have := H _ _ h
    rwa [F.apply_symm_apply, F.apply_symm_apply, ← abs_of_nonneg (sub_nonneg.2 h)] at this

section System
variable (F : B → ℝ ≃o ℝ)

/-- The load at which the constitution `x.1` settles at the level `x.2`. -/
def load (x : B × ℝ) : ℝ := F x.1 x.2

/-- Along a segment the constitution is kept, the load changes at most at the rate `Λ`, and the level at most at the
rate `ρ`. -/
noncomputable def settledLaw (Λ ρ : ℝ) : SegmentLaw ℝ (B × ℝ) :=
  .ofFormed (fun _ => True)
    ((IntervalLaw.const Prod.fst).inf ((slopeLaw (load F) (fun _ => -Λ) fun _ => Λ).inf
      (slopeLaw Prod.snd (fun _ => -ρ) fun _ => ρ))) fun a _ _ =>
    ⟨fun _ _ _ => rfl, slopeLaw_instant _ _ _ a _, slopeLaw_instant _ _ _ a _⟩

/-- The operation `o` takes the constitution `b` to `upd o b` and keeps the load. -/
def editAtLoad (upd : O → B → B) (o : O) (x y : B × ℝ) : Prop := y.1 = upd o x.1 ∧ load F y = load F x

variable {F}

theorem settledLaw_adm_iff {a c : ℝ} {p : ℝ → B × ℝ} :
    (settledLaw F Λ ρ).L.Adm a c p ↔ (∀ t, a ≤ t → t ≤ c → (p t).1 = (p a).1) ∧
      (rateAtMost Λ).Adm a c (fun t => load F (p t)) ∧ (rateAtMost ρ).Adm a c fun t => (p t).2 :=
  and_iff_right fun _ _ _ => trivial

theorem segLifts_load_iff {g : B → K} (hΛ : 0 < Λ)
    (hg : ∀ b, ∃ b₀, g b₀ = g b ∧ ∀ s t, s ≤ t → Λ * (t - s) ≤ ρ * (F b₀ t - F b₀ s)) :
    SegLifts (settledLaw F Λ ρ).Φ (settledLaw F Λ ρ).L.Adm (fun x => (g x.1, load F x)) ↔
      ∀ b s t, s ≤ t → Λ * (t - s) ≤ ρ * (F b t - F b s) := by
  constructor
  · intro H b
    refine (settled_rate_iff (F b) hΛ).1 fun a c u hac hu => ?_
    obtain ⟨b₀, hb, h₀⟩ := hg b
    have e τ : load F (b₀, (F b₀).symm (u τ)) = u τ := (F b₀).apply_symm_apply _
    obtain ⟨p, hp, h0, hπ⟩ := H (p := fun τ => (b₀, (F b₀).symm (u τ))) hac
      (settledLaw_adm_iff.2 ⟨fun _ _ _ => rfl, by simpa only [e] using hu, (settled_rate_iff _ hΛ).2 h₀ a c u hac hu⟩)
      (b, (F b).symm (u a)) trivial (Prod.ext hb.symm (by simp [load]))
    obtain ⟨h1, -, h3⟩ := settledLaw_adm_iff.1 hp
    refine (rateAtMost ρ).ext (fun τ h4 h5 => ?_) h3
    have h6 : F (p τ).1 (p τ).2 = u τ := (congrArg Prod.snd (hπ τ h4 h5)).trans (e τ)
    rw [← h6, h1 τ h4 h5, h0, (F b).symm_apply_apply]
  · intro H a c p hac hp x' _ hx
    obtain ⟨h1, h2, -⟩ := settledLaw_adm_iff.1 hp
    have e t : load F (x'.1, (F x'.1).symm (load F (p t))) = load F (p t) := (F x'.1).apply_symm_apply _
    refine ⟨fun t => (x'.1, (F x'.1).symm (load F (p t))), settledLaw_adm_iff.2 ⟨fun _ _ _ => rfl, ?_,
      (settled_rate_iff _ hΛ).2 (H x'.1) a c _ hac h2⟩, Prod.ext rfl ?_, fun t h3 h4 => Prod.ext ?_ (e t)⟩
    · simpa only [e] using h2
    · exact (F x'.1).symm_apply_eq.2 (congrArg Prod.snd hx).symm
    · exact (congrArg Prod.fst hx).trans (congrArg g (h1 t h3 h4)).symm

theorem stepLifts_editAtLoad_iff {g : B → K} {upd : O → B → B} {o : O} :
    StepLifts (fun _ => True) (editAtLoad F upd o) (fun x => (g x.1, load F x)) ↔
      ∀ b b', g b = g b' → g (upd o b) = g (upd o b') := by
  have e (b : B) (u : ℝ) : load F (b, (F b).symm u) = u := (F b).apply_symm_apply u
  constructor
  · intro H b b' h
    obtain ⟨y, ⟨hy, -⟩, -, hk⟩ := H (x := (b, (F b).symm 0)) (y := (upd o b, (F (upd o b)).symm 0))
      ⟨rfl, by rw [e, e]⟩ (b', (F b').symm 0) trivial (by simp only [e, h])
    rw [← hy]
    exact (congrArg Prod.fst hk).symm
  · rintro H x y ⟨h1, h2⟩ x' - hx
    refine ⟨(upd o x'.1, (F (upd o x'.1)).symm (load F x')), ⟨rfl, e _ _⟩, trivial, Prod.ext ?_ ?_⟩
    · exact (H _ _ (congrArg Prod.fst hx)).trans (congrArg g h1).symm
    · exact ((e _ _).trans (congrArg Prod.snd hx)).trans h2.symm

theorem hist_replay_load_iff {g : B → K} {upd : O → B → B} (hΛ : 0 < Λ)
    (hg : ∀ b, ∃ b₀, g b₀ = g b ∧ ∀ s t, s ≤ t → Λ * (t - s) ≤ ρ * (F b₀ t - F b₀ s)) :
    let π (x : B × ℝ) : K × ℝ := (g x.1, load F x)
    (∀ (a c : ℝ) (x y : B × ℝ) (h : Hist (settledLaw F Λ ρ) (editAtLoad F upd) a c x y) (x' : B × ℝ), π x' = π x →
      ∃ y', ∃ h' : Hist (settledLaw F Λ ρ) (editAtLoad F upd) a c x' y',
        h'.stepList.map (Step.map π) = h.stepList.map (Step.map π) ∧
        (∀ t k, (∃ v, h'.Visits t v ∧ π v = k) ↔ ∃ v, h.Visits t v ∧ π v = k) ∧ π y' = π y) ↔
      (∀ b s t, s ≤ t → Λ * (t - s) ≤ ρ * (F b t - F b s)) ∧
        ∀ o b b', g b = g b' → g (upd o b) = g (upd o b') := by
  intro π
  have key := hist_replay_iff_lifts (D := settledLaw F Λ ρ) (Ev := editAtLoad F upd) (π := π) fun _ _ _ _ => trivial
  rw [segLifts_load_iff hΛ hg] at key
  exact ⟨fun H => (key.1 fun a c x y h x' _ => H a c x y h x').imp_right fun h o => stepLifts_editAtLoad_iff.1 (h o),
    fun H a c x y h x' => key.2 (H.imp_right fun h o => stepLifts_editAtLoad_iff.2 (h o)) a c x y h x' trivial⟩

theorem stepLifts_upper_iff {upd : O → B → B} {o : O} :
    StepLifts (fun x => x.2 ≤ θ) (fun x y => x.2 ≤ θ ∧ y.2 ≤ θ ∧ editAtLoad F upd o x y) Prod.fst ↔
      ∀ b, F b θ ≤ F (upd o b) θ := by
  constructor
  · intro H b
    obtain ⟨y, ⟨-, hy, h1, h2⟩, -⟩ := H (x := (b, min θ ((F b).symm (F (upd o b) θ))))
      (y := (upd o b, (F (upd o b)).symm (F b (min θ ((F b).symm (F (upd o b) θ))))))
      ⟨min_le_left _ _, (F (upd o b)).symm_apply_le.2 (((F b).monotone (min_le_right _ _)).trans_eq
        ((F b).apply_symm_apply _)), rfl, (F (upd o b)).apply_symm_apply _⟩ (b, θ) le_rfl rfl
    have h3 : F y.1 y.2 = F b θ := h2
    rw [h1] at h3
    exact h3 ▸ (F (upd o b)).monotone hy
  · rintro H x y ⟨-, -, h1, -⟩ x' hx' hx
    have h2 : (F (upd o x'.1)).symm (load F x') ≤ θ :=
      (F _).symm_apply_le.2 (((F x'.1).monotone hx').trans (H x'.1))
    exact ⟨(upd o x'.1, (F (upd o x'.1)).symm (load F x')), ⟨hx', h2, rfl, (F _).apply_symm_apply _⟩, h2,
      (congrArg (upd o) hx).trans h1.symm⟩

theorem stepLifts_lower_iff {upd : O → B → B} {o : O} :
    StepLifts (fun x => θ ≤ x.2) (fun x y => θ ≤ x.2 ∧ θ ≤ y.2 ∧ editAtLoad F upd o x y) Prod.fst ↔
      ∀ b, F (upd o b) θ ≤ F b θ := by
  constructor
  · intro H b
    obtain ⟨y, ⟨-, hy, h1, h2⟩, -⟩ := H (x := (b, max θ ((F b).symm (F (upd o b) θ))))
      (y := (upd o b, (F (upd o b)).symm (F b (max θ ((F b).symm (F (upd o b) θ))))))
      ⟨le_max_left _ _, (F (upd o b)).le_symm_apply.2 (((F b).apply_symm_apply _).symm.trans_le
        ((F b).monotone (le_max_right _ _))), rfl, (F (upd o b)).apply_symm_apply _⟩ (b, θ) le_rfl rfl
    have h3 : F y.1 y.2 = F b θ := h2
    rw [h1] at h3
    exact h3 ▸ (F (upd o b)).monotone hy
  · rintro H x y ⟨-, -, h1, -⟩ x' hx' hx
    have h2 : θ ≤ (F (upd o x'.1)).symm (load F x') :=
      (F _).le_symm_apply.2 ((H x'.1).trans ((F x'.1).monotone hx'))
    exact ⟨(upd o x'.1, (F (upd o x'.1)).symm (load F x')), ⟨hx', h2, rfl, (F _).apply_symm_apply _⟩, h2,
      (congrArg (upd o) hx).trans h1.symm⟩

end System

section Unilateral
variable {ι : Type*} [Fintype ι] {C : ℝ} {k : ι → ℝ}

theorem unilateral_slope (hk : ∀ i, 0 ≤ k i) (g : ι → ℝ) {s t : ℝ} (hst : s ≤ t) :
    C * (t - s) ≤ (C * t + pooled k g t) - (C * s + pooled k g s) := by
  have : pooled k g s ≤ pooled k g t := Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right hst _) le_rfl) (hk i)
  linarith

/-- A linear member of stiffness `C` beside members that respond only above their gaps `g i`, with stiffness `k i`. -/
noncomputable def unilateral (hC : 0 < C) (hk : ∀ i, 0 ≤ k i) (g : ι → ℝ) : ℝ ≃o ℝ :=
  have h : Feedback.Balance.SlopeAgg (fun s => C * s + pooled k g s) C :=
    ⟨hC, by unfold pooled Assembly.Ports.contactLoad; fun_prop, fun _ _ => unilateral_slope hk g⟩
  h.strictMono.orderIsoOfSurjective _ h.surjective

theorem unilateral_apply (hC : 0 < C) (hk : ∀ i, 0 ≤ k i) (g : ι → ℝ) (s : ℝ) :
    unilateral hC hk g s = C * s + pooled k g s := rfl

theorem unilateral_eq_iff {κ : Type*} [Fintype κ] {C' : ℝ} {k' : κ → ℝ} (hC : 0 < C) (hk : ∀ i, 0 ≤ k i)
    (g : ι → ℝ) (hC' : 0 < C') (hk' : ∀ j, 0 ≤ k' j)
    (g' : κ → ℝ) : unilateral hC hk g = unilateral hC' hk' g' ↔
      C = C' ∧ ∀ r, ∑ i with g i = r, k i = ∑ j with g' j = r, k' j := by
  rw [← pooled_ext_iff]
  constructor
  · intro h
    have h s : C * s + pooled k g s = C' * s + pooled k' g' s := DFunLike.congr_fun h s
    obtain ⟨m, hm⟩ := ((finite_range g).union (finite_range g')).bddBelow
    have hs : min m (-1) < 0 := (min_le_right _ _).trans_lt (by norm_num)
    have e := h (min m (-1))
    rw [pooled, pooled, Finset.sum_eq_zero fun i _ => contactLoad_of_ge ((min_le_left _ _).trans (hm (.inl ⟨i, rfl⟩))),
      Finset.sum_eq_zero fun j _ => contactLoad_of_ge ((min_le_left _ _).trans (hm (.inr ⟨j, rfl⟩))), add_zero,
      add_zero] at e
    obtain rfl := mul_right_cancel₀ hs.ne e
    exact ⟨rfl, funext fun s => add_left_cancel (h s)⟩
  · rintro ⟨rfl, h⟩
    exact DFunLike.ext _ _ fun s => by rw [unilateral_apply, unilateral_apply, h]

theorem unilateral_rate_iff (hC : 0 < C) (hk : ∀ i, 0 ≤ k i) (g : ι → ℝ) (hρ : 0 ≤ ρ) :
    (∀ s t, s ≤ t → Λ * (t - s) ≤ ρ * (unilateral hC hk g t - unilateral hC hk g s)) ↔ Λ ≤ ρ * C := by
  constructor
  · intro H
    obtain ⟨m, hm⟩ := (finite_range g).bddBelow
    have hz s (hs : s ≤ m) : unilateral hC hk g s = C * s := by
      rw [unilateral_apply, add_eq_left]
      exact Finset.sum_eq_zero fun i _ => contactLoad_of_ge (hs.trans (hm ⟨i, rfl⟩))
    have := H (m - 1) m (by linarith)
    rw [hz _ le_rfl, hz _ (by linarith)] at this
    linarith
  · intro H s t hst
    exact (mul_le_mul_of_nonneg_right H (sub_nonneg.2 hst)).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (unilateral_slope hk g hst) hρ))

end Unilateral

end Cascade.Histories.Time
