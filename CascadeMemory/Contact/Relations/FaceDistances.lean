import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Which face of a separating element meets which region

Distances between regions are symmetric and do not tell the two sides of an element apart.  Distances from
the points of a face to a region do: for a compact face they settle whether it meets the closure of the
region.
-/

set_option autoImplicit false

namespace Cascade.Contact.Relations

theorem face_meets_iff {X : Type*} [PseudoEMetricSpace X] {F : Set X} (hF : IsCompact F) (V : Set X) :
    (F ∩ closure V).Nonempty ↔ ⨅ x ∈ F, Metric.infEDist x V = 0 := by
  refine ⟨fun ⟨x, hF, hV⟩ => ?_, fun h => ?_⟩
  · exact le_zero_iff.1 ((iInf₂_le x hF).trans (Metric.mem_closure_iff_infEDist_zero.1 hV).le)
  · rcases F.eq_empty_or_nonempty with rfl | hne
    · simp at h
    obtain ⟨x, hx, hmin⟩ := hF.exists_isMinOn hne (Metric.continuous_infEDist (s := V)).continuousOn
    exact ⟨x, hx, Metric.mem_closure_iff_infEDist_zero.2 (le_zero_iff.1 (h ▸ le_iInf₂ fun y hy => hmin hy))⟩

end Cascade.Contact.Relations
