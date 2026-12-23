import CascadeMemory.Observation.Calibration.Shift

/-!
# Misread all along, or changed at a date

An instrument now has error `b`.  Either it always had, or its error was another, `a`, before `τ` and `b` from `τ` on
(`changedAt τ a b`).  The accounts re-read the record made at `t` differently exactly when `t < τ`
(`reread_eq_iff`), so the first revises every earlier record and the second only those from `τ` on.

Controls of known value, read at the dates in `C`, separate these two accounts iff one of them is before `τ`
(`fits_present_law_iff`): a control from `τ` on serves only to establish the present error.  When neither error is given,
showing a change at `τ` takes a control on each side of it (`fits_constant_law_iff`).  What a control shows holds at
other dates only by the premise that the error was constant between them and it, which `changedAt` has built in.
-/

set_option autoImplicit false

namespace Cascade.Observation.Calibration.Shift

variable {T G : Type*} [LinearOrder T] [AddCommGroup G] {τ : T} {a b : G}

/-- The error is `a` before `τ` and `b` from `τ` on. -/
def changedAt (τ : T) (a b : G) (t : T) : G := if t < τ then a else b

theorem reread_eq_iff (hab : a ≠ b) (w : T → G) (t : T) : w t - changedAt τ a b t = w t - b ↔ τ ≤ t := by
  simp [changedAt, hab]

theorem fits_present_law_iff (hab : a ≠ b) (z : T → G) (C : Set T) :
    Set.EqOn (reading z (changedAt τ a b)) (reading z fun _ => b) C ↔ ∀ t ∈ C, τ ≤ t := by
  simp [Set.EqOn, reading, changedAt, hab]

theorem fits_constant_law_iff (hab : a ≠ b) (z : T → G) (C : Set T) :
    (∃ c, Set.EqOn (reading z (changedAt τ a b)) (reading z fun _ => c) C) ↔
      (∀ t ∈ C, t < τ) ∨ ∀ t ∈ C, τ ≤ t := by
  simp only [Set.EqOn, reading, add_right_inj, changedAt]
  constructor
  · rintro ⟨c, h⟩
    by_contra! hn
    obtain ⟨⟨t, ht, h₁⟩, s, hs, h₂⟩ := hn
    exact hab (by rw [← if_pos (c := s < τ) (t := a) (e := b) h₂, h hs, ← h ht, if_neg h₁.not_gt])
  · rintro (h | h)
    · exact ⟨a, fun t ht => if_pos (h t ht)⟩
    · exact ⟨b, fun t ht => if_neg (h t ht).not_gt⟩

end Cascade.Observation.Calibration.Shift
