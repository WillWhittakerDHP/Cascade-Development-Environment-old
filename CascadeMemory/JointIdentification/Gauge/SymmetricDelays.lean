import CascadeMemory.JointIdentification.Gauge.OffsetDelay

/-!
# Equal delays in both directions

Under the convention that the delays of the two directions are equal, a two-way experiment determines the parameters up
to the gauge transformations by elements `c` with `c + c = 0` (`obs_eq_iff_of_symmetric`).  So it determines the offset
exactly when `c + c = 0` only for `c = 0` (`delta_determined_iff`).  On a cyclic clock of even period, half the period is
left open.
-/

set_option autoImplicit false

namespace Cascade.JointIdentification.Gauge

variable {G : Type*} [AddCommGroup G] {EA EB : Set G}

theorem obs_eq_iff_of_symmetric {θ θ' : Params G} (hA : EA.Nonempty) (hB : EB.Nonempty) (hs : θ.τ = θ.τ') :
    θ'.τ = θ'.τ' ∧ obs θ EA EB = obs θ' EA EB ↔ ∃ c, c + c = 0 ∧ θ' = gauge c θ := by
  rw [obs_eq_iff_gauge hA hB]
  have h (c : G) : (gauge c θ).τ = (gauge c θ).τ' ↔ c + c = 0 := by
    simp only [gauge, hs, sub_eq_iff_eq_add, add_assoc, left_eq_add]
  constructor
  · rintro ⟨hs', c, rfl⟩
    exact ⟨c, (h c).1 hs', rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨(h c).2 hc, c, rfl⟩

theorem delta_determined_iff (hA : EA.Nonempty) (hB : EB.Nonempty) :
    (∀ θ θ' : Params G, θ.τ = θ.τ' → θ'.τ = θ'.τ' → obs θ EA EB = obs θ' EA EB → θ.δ = θ'.δ) ↔
      ∀ c : G, c + c = 0 → c = 0 := by
  constructor
  · intro H c hc
    obtain ⟨hs, h⟩ := (obs_eq_iff_of_symmetric (θ := ⟨0, 0, 0⟩) hA hB rfl).2 ⟨c, hc, rfl⟩
    simpa [gauge] using (H _ _ rfl hs h).symm
  · intro H θ θ' hs hs' h
    obtain ⟨c, hc, rfl⟩ := (obs_eq_iff_of_symmetric hA hB hs).1 ⟨hs', h⟩
    simp [gauge, H c hc]

end Cascade.JointIdentification.Gauge
