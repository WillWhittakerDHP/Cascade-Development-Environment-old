import CascadeMemory.DutyAssignment.Services.WarrantedComparison
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# What a ground about one of the four readings settles

Let the four readings vary freely over at least two values.  A ground that fixes one of them settles that one and leaves
every other open, so its value and date do not say what it settles: it must say which reading it is about
(`ground_settles_iff`).  Agreement of two readings in a case
is not a law on the family (`agreement_not_licence`), and a discrepancy between declaration and indication can come from
any one link of the chain alone (`discrepancy_any_link`).  With error bounds in place of equality, the bounds of two
licences add, and no smaller bound holds in general (`licensesWithin_chain_iff`).

What grounds the last link, calibration, and when a control read on one occasion speaks for another, are treated in
`Observation/Calibration`.
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.WarrantedComparison

open Cascade.Answer

/-- The reading a ground is about.  What an instrument, a set-point display or a fault code shows is about `indication`.
It is placed at `physical`, as a measurement, only where the passage from the indication to the value is already
licensed (calibration); a display of set points is placed at `setting` under the same proviso.  So the placement says
both which quantity is reported and whether the ground is an indication or a measurement of it, with no separate
field. -/
inductive Which | declared | setting | physical | indication
  deriving DecidableEq

variable {X : Type}

def Readings.value (w : Readings X) : Which → X
  | .declared => w.declared
  | .setting => w.setting
  | .physical => w.physical
  | .indication => w.indication

theorem ground_settles_iff [Nontrivial X] (k l : Which) (x : X) :
    (Field.Determined {w : Readings X | w.value k = x} (·.value l) x ↔ k = l) ∧
      (Field.Underdetermined {w : Readings X | w.value k = x} (·.value l) ↔ k ≠ l) := by
  have open_ (h : k ≠ l) : Field.Underdetermined {w : Readings X | w.value k = x} (·.value l) := by
    obtain ⟨y, hy⟩ := exists_ne x
    let r (f : Which → X) : Readings X := ⟨f .declared, f .setting, f .physical, f .indication⟩
    have hr (f k) : (r f).value k = f k := by cases k <;> rfl
    exact ⟨r fun _ => x, by simp [hr], r (Function.update (fun _ => x) l y), by simp [hr, h], by simp [hr, hy.symm]⟩
  have det (h : k = l) : Field.Determined {w : Readings X | w.value k = x} (·.value l) x :=
    ⟨⟨⟨x, x, x, x⟩, by cases k <;> rfl⟩, fun _ hw => h ▸ hw⟩
  exact ⟨⟨fun h => by_contra fun hn => Field.determined_not_underdetermined h (open_ hn), det⟩,
    fun h e => Field.determined_not_underdetermined (det e) h, open_⟩

theorem agreement_not_licence [Nontrivial X] {k l : Which} (h : k ≠ l) (x : X) :
    ∃ Γ : Set (Readings X), (∃ w ∈ Γ, w.value k = w.value l) ∧ ¬ Licenses Γ (·.value k) (·.value l) :=
  ⟨{w | w.value k = x}, ⟨⟨x, x, x, x⟩, by cases k <;> rfl, by cases k <;> cases l <;> rfl⟩, fun hl =>
    h ((ground_settles_iff k l x).1.1 ⟨⟨⟨x, x, x, x⟩, by cases k <;> rfl⟩, fun w hw => (hl w hw).trans hw⟩)⟩

/-- Link `j` leads from reading `j` to reading `j + 1`: configuration, control, calibration. -/
theorem discrepancy_any_link [Nontrivial X] (i : Fin 3) :
    ∃ w : Readings X, w.indication ≠ w.declared ∧
      ∀ j : Fin 3, (![w.setting, w.physical, w.indication] j ≠ ![w.declared, w.setting, w.physical] j ↔ j = i) := by
  obtain ⟨a, b, h⟩ := exists_pair_ne X
  fin_cases i
  · exact ⟨⟨a, b, b, b⟩, h.symm, by simp [Fin.forall_fin_succ, h.symm]⟩
  · exact ⟨⟨a, a, b, b⟩, h.symm, by simp [Fin.forall_fin_succ, h.symm]⟩
  · exact ⟨⟨a, a, a, b⟩, h.symm, by simp [Fin.forall_fin_succ, h.symm]⟩

/-- In every admitted case `b` is within `e` of `a`.  In a metric space `e = 0` gives `Licenses`. -/
def LicensesWithin [PseudoMetricSpace X] (Γ : Set (Readings X)) (e : ℝ) (a b : Readings X → X) : Prop :=
  ∀ w ∈ Γ, dist (a w) (b w) ≤ e

theorem LicensesWithin.trans [PseudoMetricSpace X] {Γ : Set (Readings X)} {d e : ℝ} {a b c : Readings X → X}
    (hab : LicensesWithin Γ d a b) (hbc : LicensesWithin Γ e b c) : LicensesWithin Γ (d + e) a c :=
  fun w hw => (dist_triangle _ (b w) _).trans (add_le_add (hab w hw) (hbc w hw))

theorem licensesWithin_chain_iff {d e f : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) :
    (∀ (Γ : Set (Readings ℝ)) (a b c : Readings ℝ → ℝ),
      LicensesWithin Γ d a b → LicensesWithin Γ e b c → LicensesWithin Γ f a c) ↔ d + e ≤ f := by
  refine ⟨fun h => ?_, fun h Γ a b c hab hbc w hw => (hab.trans hbc w hw).trans h⟩
  have := h {⟨0, d, d + e, 0⟩} Readings.declared Readings.setting Readings.physical
    (by simp [LicensesWithin, Real.dist_eq, abs_of_nonneg hd])
    (by simp [LicensesWithin, Real.dist_eq, abs_of_nonneg he]) _ rfl
  rwa [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (add_nonneg hd he)] at this

end Cascade.DutyAssignment.Services.WarrantedComparison
