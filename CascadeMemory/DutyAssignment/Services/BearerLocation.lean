import CascadeMemory.DutyAssignment.Services.Division

/-!
# Who owes delivery is visible to location

Moving the duty to pass the call on, `s → r`, from the channel to the thermostat changes nothing that depends only on
the conjunction of the duties, such as soundness; it shows in the location of evidence.

* `thermoOwes` : the thermostat (controller) bears `m → s` and `s → r`; the pump bears `r → d`.
* `same_conjunction` : the histories that meet every duty are those of the channel assignment `chain`.
* For the evidence `E = {1100, 1000}` (high water, no delivery; the call was sent and lost, or never sent):
  `thermo_located` locates it to the controller alone, and `chain_not_located_single` says that under `chain` it is
  located to no single bearer.

So `LocatedTo` separates the two assignments, and not by a renaming of indices: one locates the evidence to a single
bearer, the other does not.
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.BearerLocation

open Division

/-- Thermostat owes delivery: controller bears `m → s` and `s → r`; pump bears `r → d`. -/
def thermoOwes : Two → Set Hist
  | .controller => imp .m .s ∩ imp .s .r
  | .pump => imp .r .d

theorem same_conjunction : (⋂ j, thermoOwes j) = ⋂ j, chain j := by
  ext x
  simp only [Set.mem_iInter]
  constructor
  · intro h j
    cases j
    · exact (h .controller).1
    · exact (h .controller).2
    · exact h .pump
  · intro h j
    cases j
    · exact ⟨h .controller, h .channel⟩
    · exact h .pump

/-- High water, no delivery: sent but not received, or not sent. -/
def E : Set Hist := {mk true true false false, mk true false false false}

theorem thermo_located : LocatedTo E thermoOwes {Two.controller} := by
  rintro v (rfl | rfl)
  · exact ⟨.controller, rfl, fun h => by simpa [imp] using h.2⟩
  · exact ⟨.controller, rfl, fun h => by simpa [imp] using h.1⟩

theorem chain_not_located_single (j : Three) : ¬ LocatedTo E chain {j} := by
  intro h
  cases j
  · obtain ⟨k, hk, hv⟩ := h (mk true true false false) (Or.inl rfl)
    rw [Set.mem_singleton_iff] at hk; subst hk
    exact hv (by simp [chain, imp])
  · obtain ⟨k, hk, hv⟩ := h (mk true false false false) (Or.inr rfl)
    rw [Set.mem_singleton_iff] at hk; subst hk
    exact hv (by simp [chain, imp])
  · obtain ⟨k, hk, hv⟩ := h (mk true true false false) (Or.inl rfl)
    rw [Set.mem_singleton_iff] at hk; subst hk
    exact hv (by simp [chain, imp])

end Cascade.DutyAssignment.Services.BearerLocation
