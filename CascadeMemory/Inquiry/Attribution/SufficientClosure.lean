import CascadeMemory.Causation.Actual.ProductionAccounts
import CascadeMemory.Causation.Actual.ProductionVariables

/-!
# A sufficient closure is not an arrest

A barrier is closed exactly when its own setting makes the cart stop whatever the other does (`closed_iff_stops`), and with
both closed only one arrests the cart; the stopped-at variables name it (`Causation.Actual.BarrierPreemption.vals_none`).
The same stop profile also admits the account on which every active component produces, as when two circulators both deliver
and either would be enough (`overdetermination_and_preemption`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Attribution.InterventionEquivalence

open Causation.Actual

/-- On a normative reading the right side is what a duty to maintain an independent closure asks of barrier `k`; a duty to
arrest a particular cart asks for `arrester o s = some k`, which the closure does not give. -/
theorem closed_iff_stops (o : Order) (s : Settings) (k : Fin 2) :
    s k = true ↔ ∀ s' : Settings, s' k = s k → stops o s' = true := by
  refine ⟨fun h s' hs => ?_, fun h => by_contra fun hk => ?_⟩
  · rw [h] at hs
    cases o <;> fin_cases k <;> simp_all [stops]
  · have := h (fun _ => false) (by simpa using hk)
    cases o <;> simp [stops] at this

open Classical in
/-- Symmetric overdetermination (first account) and preemption (second), with one outcome law and in either order. -/
theorem overdetermination_and_preemption (o : Order) :
    let closed (s : Set (Fin 2)) : Settings := fun k => decide (k ∈ s)
    let f (s : Set (Fin 2)) : Prop := stops o (closed s) = true
    let arrests (s : Set (Fin 2)) : Set (Fin 2) := {k | arrester o (closed s) = some k}
    ProductionAccount f id ∧ ProductionAccount f arrests ∧ ∃ k, arrests Set.univ = {k} := by
  refine ⟨fun s => ⟨subset_rfl, id, fun h => ?_⟩, fun s => ?_, ?_⟩
  · ext k
    cases o <;> fin_cases k <;> simp_all [stops]
  · by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s <;> cases o <;>
      simp [stops, arrester, h0, h1, Set.subset_def]
  · cases o
    · exact ⟨0, by ext k; simp [arrester, eq_comm]⟩
    · exact ⟨1, by ext k; simp [arrester, eq_comm]⟩

end Cascade.Inquiry.Attribution.InterventionEquivalence
