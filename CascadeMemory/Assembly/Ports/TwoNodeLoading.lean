import CascadeMemory.Assembly.Ports.AffineLoads
import CascadeMemory.Quantities.MeasuredQuantities

/-!
# Two conducting nodes as an affine writer and its reader

A node held by a source conductance and a sink, joined by a path to a second node with its own sink, is an affine
writer.  The path and the second sink, in series, are its proportional reader (`balanced_iff_mem_Cons`), and the
unloaded value is the readout value (`readoutWriter_iff`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports.AffineWriterReader

open Quantities

variable {K : Type} [Field K] {gs G1 g G2 R T1 T2 : K}

theorem balanced_iff_mem_Cons (hs : gs + G1 ≠ 0) (hg : g + G2 ≠ 0) :
    Balanced gs G1 g G2 R T1 T2 ↔
      (T1, g * (T1 - T2), g * (T1 - T2)) ∈ Cons (gs * R / (gs + G1)) (1 / (gs + G1)) (g * G2 / (g + G2)) ∧
        T2 = g * T1 / (g + G2) := by
  simp only [Quantities.Balanced, mem_Cons, and_true]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> field_simp
    · linear_combination -h1
    · linear_combination g * h2
    · linear_combination -h2
  · rintro ⟨⟨h1, -⟩, h3⟩
    field_simp at h1 h3
    exact ⟨by linear_combination -h1, by linear_combination -h3⟩

theorem readoutWriter_iff (hs : gs + G1 ≠ 0) : ReadoutWriter gs G1 R T1 ↔ T1 = gs * R / (gs + G1) := by
  rw [ReadoutWriter, eq_div_iff hs]
  constructor <;> intro h <;> linear_combination -h

end Cascade.Assembly.Ports.AffineWriterReader
