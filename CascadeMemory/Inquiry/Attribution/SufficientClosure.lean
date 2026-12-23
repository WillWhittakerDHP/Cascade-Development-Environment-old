import CascadeMemory.Causation.Actual.ProductionVariables

/-!
# A sufficient closure is not an arrest

A barrier is closed exactly when its own setting makes the cart stop whatever the other does (`closed_iff_stops`), and
with both closed only one arrests the cart; the stopped-at variables name it
(`Causation.Actual.BarrierPreemption.vals_none`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Attribution.InterventionEquivalence

/-- On a normative reading the right side is what a duty to maintain an independent closure asks of barrier `k`; a duty
to arrest a particular cart asks for `arrester o s = some k`, which the closure does not give. -/
theorem closed_iff_stops (o : Order) (s : Settings) (k : Fin 2) :
    s k = true ↔ ∀ s' : Settings, s' k = s k → stops o s' = true := by
  refine ⟨fun h s' hs => ?_, fun h => by_contra fun hk => ?_⟩
  · rw [h] at hs
    cases o <;> fin_cases k <;> simp_all [stops]
  · have := h (fun _ => false) (by simpa using hk)
    cases o <;> simp [stops] at this

end Cascade.Inquiry.Attribution.InterventionEquivalence
