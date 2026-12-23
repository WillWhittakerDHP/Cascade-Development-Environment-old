import CascadeMemory.DutyAssignment.Services.Selection

/-!
# Why the part that cannot tell must act

Suppose a part cannot tell the present circumstance from an owed one in which, whatever the others do to serve it, the
part's present conduct would be possible and would fail.  Then its present conduct complies with no adequate division.
So a part that alone can serve in some owed circumstance must act wherever its window does not rule that circumstance
out: having less information, it has the duty with fewer exceptions.
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.Selection

open Form.Splits.LocalHull Division

/-- `z` joins what the part `A` sees in `x` to what the others see in `y`. -/
theorem not_compliant_of_untold {ι J Cir : Type} {X : ι → Type} {u : J → Set ι} {Γ W : Set (∀ i, X i)}
    {circ : (∀ i, X i) → Cir} {Owed : Set Cir} {D : J → Set (∀ i, X i)} (hD : Adequate u Γ W circ Owed D) {A : J}
    {x : ∀ i, X i} {c : Cir} (hc : c ∈ Owed)
    (h : ∀ y ∈ Γ ∩ W, circ y = c → ∃ z ∈ Γ \ W, AgreeOn (u A) z x ∧ ∀ j ≠ A, AgreeOn (u j) z y) :
    x ∉ ⋂ j, D j := by
  intro hx
  obtain ⟨y, hy, hyc⟩ := hD.2.2 c hc
  obtain ⟨z, hz, hzx, hzy⟩ := h y ⟨hy.1, hD.2.1 hy⟩ hyc
  refine hz.2 (hD.2.1 ⟨hz.1, mem_iInter_of_agree u hD.1 fun j => ?_⟩)
  by_cases hj : j = A
  · exact ⟨x, hx, hj ▸ hzx⟩
  · exact ⟨y, hy.2, hzy j hj⟩

/-- On the asymmetric windows A must deliver whenever ready, also when both may deliver (`adequate_mono` gives the case
of `Exactly`). -/
theorem Examples.TwoPumps.atLeast_asym_forced {D : Pump → Set Hist} (hD : Adequate asym Γ AtLeast circ Owed D)
    {x : Hist} (hx : x ∈ ⋂ j, D j) (hr : x .rA = true) : x .dA = true := by
  by_contra hd
  rw [Bool.not_eq_true] at hd
  refine not_compliant_of_untold (A := .A) hD (c := (true, false)) (by simp [Owed]) (fun y hy hyc => ?_) hx
  have hB : y .dB = false := by
    have hr' : y .rB = false := congrArg Prod.snd hyc
    simpa [hr'] using hy.1.2.2
  refine ⟨mk true false false false, ⟨by simp [Γ], by simp [AtLeast]⟩, ?_, ?_⟩
  · intro i hi; cases i <;> simp_all [asym]
  · rintro (_ | _) hj
    · exact absurd rfl hj
    · have h1 : y .rA = true := congrArg Prod.fst hyc
      have h2 : y .rB = false := congrArg Prod.snd hyc
      intro i hi; cases i <;> simp_all [asym]

end Cascade.DutyAssignment.Services.Selection
