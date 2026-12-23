import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Durations above a level: from other levels, and from one value

On a window of nonzero length, the times above finitely many levels fix the time above every level, for all profiles
with values in `V`, exactly when `V` is finite (`finite_levels_iff`).  The value at one date shows that a positive time is spent above a level if the profile is
continuous from the right there (`duration_pos_of_value`), and otherwise need not (`value_without_duration`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time.Durations

open MeasureTheory Set

/-- `μ` is the length of time on the window, not zero.  Constant profiles suffice for the necessity of `V.Finite`. -/
theorem finite_levels_iff {T R : Type*} [MeasurableSpace T] [LinearOrder R] {μ : Measure T} (hμ : μ univ ≠ 0)
    (V : Set R) : (∃ C : Finset R, ∀ x y : T → R, (∀ t, x t ∈ V) → (∀ t, y t ∈ V) →
      (∀ c ∈ C, μ {t | c < x t} = μ {t | c < y t}) → ∀ c, μ {t | c < x t} = μ {t | c < y t}) ↔ V.Finite := by
  constructor
  · rintro ⟨C, hC⟩
    have key : ∀ v ∈ V, ∀ w ∈ V, {c ∈ C | c < v} = {c ∈ C | c < w} → ¬ v < w := fun v hv w hw e h => hμ <| by
      have := hC (fun _ => v) (fun _ => w) (fun _ => hv) (fun _ => hw) (fun c hc => ?_) v
      · simpa [h] using this.symm
      · have := Finset.ext_iff.1 e c
        simp only [Finset.mem_filter, hc, true_and] at this
        simp only [this]
    refine Finite.of_finite_image (C.powerset.finite_toSet.subset ?_) (f := fun v => {c ∈ C | c < v})
      fun v hv w hw e => le_antisymm (not_lt.1 (key w hw v hv e.symm)) (not_lt.1 (key v hv w hw e))
    rintro _ ⟨v, -, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _))
  · intro hV
    refine ⟨hV.toFinset, fun x y hx hy h c => ?_⟩
    rcases (V ∩ Iic c).eq_empty_or_nonempty with he | hne
    · have : ∀ z : T → R, (∀ t, z t ∈ V) → {t | c < z t} = univ := fun z hz => eq_univ_of_forall fun t =>
        not_le.1 fun hc => (he ▸ (⟨hz t, hc⟩ : z t ∈ V ∩ Iic c) : z t ∈ (∅ : Set R))
      rw [this x hx, this y hy]
    · obtain ⟨v, ⟨hv, hvc⟩, hm⟩ := (hV.inter_of_left _).exists_maximal hne
      have : ∀ z : T → R, (∀ t, z t ∈ V) → {t | c < z t} = {t | v < z t} := fun z hz => Set.ext fun t =>
        ⟨fun h => lt_of_le_of_lt hvc h, fun h => not_le.1 fun hc => (hm ⟨hz t, hc⟩ h.le).not_gt h⟩
      rw [this x hx, this y hy]
      exact h v (by simpa using hv)

theorem duration_pos_of_value {x : ℝ → ℝ} {t c : ℝ} (hx : ContinuousWithinAt x (Ici t) t) (h : c < x t) :
    0 < volume {s | c < x s} := by
  obtain ⟨u, hu, hs⟩ := (mem_nhdsGE_iff_exists_Ico_subset' (lt_add_one t)).1 (hx.eventually (lt_mem_nhds h))
  exact lt_of_lt_of_le (by simpa using hu) (measure_mono hs)

theorem value_without_duration : ∃ x : ℝ → ℝ, 0 < x 0 ∧ volume {s | 0 < x s} = 0 :=
  ⟨fun s => if s = 0 then 1 else 0, by simp, measure_mono_null (t := {0}) (fun s hs => by
    by_contra h; simp [show s ≠ 0 from h] at hs) (by simp)⟩

end Cascade.Histories.Time.Durations
