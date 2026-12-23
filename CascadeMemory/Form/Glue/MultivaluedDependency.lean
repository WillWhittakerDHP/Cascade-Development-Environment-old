import CascadeMemory.Form.Glue.JoinInterface

/-!
# Multivalued dependency over a declared interface, and permutability

Let `ω` be any setoid coarser than both kernels, such as the kernel of the coordinate overlap of two windows.  Any two
`ω`-related points can be recombined iff the two kernels permute and `ω` is their join (`mvd_iff_permute_and_join_eq`).
-/

namespace Cascade.Form.Glue.MultivaluedDependency

open JoinInterface Setoid

variable {S : Type}

theorem mvd_iff_permute_and_join_eq (θi θj ω : Setoid S) (hi : θi ≤ ω) (hj : θj ≤ ω) :
    (∀ s t, ω s t → ∃ u, θi s u ∧ θj u t) ↔ (Permute θi θj ∧ θi ⊔ θj = ω) := by
  constructor
  · intro H
    have hle : ω ≤ θi ⊔ θj := Setoid.le_def.mpr fun {s t} h => by
      obtain ⟨u, h1, h2⟩ := H s t h
      exact (θi ⊔ θj).trans' (Setoid.le_def.mp le_sup_left h1) (Setoid.le_def.mp le_sup_right h2)
    have heq : θi ⊔ θj = ω := le_antisymm (sup_le hi hj) hle
    refine ⟨?_, heq⟩
    rw [permute_iff]
    intro s u
    constructor
    · rintro ⟨t, h1, h2⟩
      have hsu : ω s u := ω.trans' (Setoid.le_def.mp hi h1) (Setoid.le_def.mp hj h2)
      obtain ⟨w, hw1, hw2⟩ := H u s (ω.symm' hsu)
      exact ⟨w, θj.symm' hw2, θi.symm' hw1⟩
    · rintro ⟨t, h1, h2⟩
      have hsu : ω s u := ω.trans' (Setoid.le_def.mp hj h1) (Setoid.le_def.mp hi h2)
      exact H s u hsu
  · rintro ⟨hp, heq⟩ s t h
    rw [← heq] at h
    exact (sup_rel_iff_of_permute hp).mp h

end Cascade.Form.Glue.MultivaluedDependency
