import CascadeMemory.DutyAssignment.Services.GroundedReadings
import CascadeMemory.Observation.Filtering.PosteriorLaws
import Mathlib.MeasureTheory.Measure.Basic

/-!
# Comparisons made through readings that sometimes err

A reading may stay within a bound except in some cases, whose measure `μ` says how unreliable it is.  Along a chain of
readings the bounds add, as for `LicensesWithin`, and so do the measures of the exceptions, whether or not the errors
are independent (`exceptions_chain_le`).

A reading that every value can give with positive chance excludes no value, so it settles nothing that was open
(`Observation.Filtering.update_never_settles_iff`).  One can still treat the values within `e` of
the reading as the compatible ones.  The cases in which that yields a violation although the pair is permitted are then
among those in which the reading is off by more than `e` (`false_violation_le`).  This bounds how often permitted pairs
are reported as violations, among all cases; how likely a given report is to be false depends also on how often pairs
are permitted.  The measure of the exceptions is supplied; what can ground it is treated in `Observation/Calibration`.
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.WarrantedComparison

open MeasureTheory

theorem exceptions_chain_le {Ω X : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [PseudoMetricSpace X] (a b c : Ω → X)
    (d e : ℝ) :
    μ {w | d + e < dist (a w) (c w)} ≤ μ {w | d < dist (a w) (b w)} + μ {w | e < dist (b w) (c w)} := by
  refine (measure_mono fun w hw => ?_).trans (measure_union_le _ _)
  by_contra h
  simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at h hw
  linarith [dist_triangle (a w) (b w) (c w)]

theorem false_violation_le {Ω S I : Type} [MeasurableSpace Ω] (μ : Measure Ω) [PseudoMetricSpace I] (C : Set (S × I))
    (s : Ω → S) (actual reading : Ω → I) (e : ℝ) :
    μ {w | (s w, actual w) ∈ C ∧ WarrantedViolation {p | p.1 = s w ∧ dist p.2 (reading w) ≤ e} C} ≤
      μ {w | e < dist (actual w) (reading w)} :=
  measure_mono fun w ⟨hC, _, h⟩ => not_le.1 fun hle =>
    Set.eq_empty_iff_forall_notMem.1 h (s w, actual w) ⟨⟨rfl, hle⟩, hC⟩

end Cascade.DutyAssignment.Services.WarrantedComparison
