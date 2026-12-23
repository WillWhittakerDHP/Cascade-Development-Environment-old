import Mathlib
import CascadeMemory.Assembly.Ports.AffineWriterReader

open Cascade.Assembly.Ports.AffineWriterReader (Cons Rd St W rport wport)

/-!
# Value preservation versus port-state preservation for an affine writer

`AffineWriterReader.preserved_iff` is about the assembled *value* `v`: it equals the unloaded value `E` iff `R g = 0`.
If the writer's operating point is read as its port state `(v, i)`, the unloaded operating point is `(E, 0)` and the
assembly preserves it iff `g = 0` (`portState_preserved_iff`).  For an ideal writer `R = 0` with `g = 1` the value is
preserved and the port state is not (`ideal_writer_value_not_portState`).
-/

namespace Cascade.Assembly.Ports.AffineWriterReader

variable {K : Type} [Field K]

variable [LinearOrder K] [IsStrictOrderedRing K]

theorem portState_preserved_iff {E R g : K} (hR : 0 ≤ R) (hg : 0 ≤ g) (hE : E ≠ 0) :
    (∀ m ∈ Cons E R g, wport m = (E, 0)) ↔ g = 0 := by
  have hpos : 0 < 1 + R * g := by have := mul_nonneg hR hg; linarith
  have hne : 1 + R * g ≠ 0 := hpos.ne'
  constructor
  · intro h
    set v := E / (1 + R * g) with hv
    have hmem : ((v, g * v, g * v) : St K) ∈ Cons E R g := by
      refine ⟨?_, ?_, rfl⟩
      · show v = E - R * (g * v)
        rw [hv]; field_simp; ring
      · show g * v = g * v
        rfl
    have := h _ hmem
    simp only [wport, Prod.mk.injEq] at this
    have hv0 : v ≠ 0 := by rw [hv]; exact div_ne_zero hE hne
    rcases mul_eq_zero.mp this.2 with h0 | h0
    · exact h0
    · exact absurd h0 hv0
  · rintro rfl m ⟨h1, h2, h3⟩
    obtain ⟨v, i, j⟩ := m
    simp only [wport, rport, W, Rd, Set.mem_ofPred_eq, zero_mul] at h1 h2 h3 ⊢
    subst h2
    subst h3
    simp only [mul_zero, sub_zero] at h1
    rw [h1]

theorem ideal_writer_value_not_portState {E : K} (hE : E ≠ 0) :
    (∀ m ∈ Cons E 0 1, m.1 = E) ∧ ¬ ∀ m ∈ Cons E 0 1, wport m = (E, 0) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨v, i, j⟩ ⟨h1, -, -⟩
    simpa [wport, W] using h1
  · intro h
    have := (portState_preserved_iff (E := E) le_rfl zero_le_one hE).mp h
    exact one_ne_zero this

end Cascade.Assembly.Ports.AffineWriterReader
