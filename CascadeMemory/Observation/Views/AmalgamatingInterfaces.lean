import CascadeMemory.Observation.Filtering.Counterexamples

/-!
# One component without an amalgamating interface

The three realized pairs of `ell` form one component, which the one-point interface determines
(`Filtering.Counterexamples.ell_zigzag`), but no compatible interface on them amalgamates.
-/

set_option autoImplicit false

namespace Cascade.Observation.Views

open Cascade.Assembly Filtering.Counterexamples

theorem ell_no_amalgamating_interface {I : Type} (S : PreSurgery ell Bool Bool I) (hi : S.ins = Prod.fst)
    (ho : S.out = Prod.snd) : ¬ Amalg S := by
  intro hA
  have hc := fun m hm => S.compat m hm
  have hA' := hA (false, false) (by simp [ell]) (true, true) (by simp [ell])
  simp only [hi, ho] at hc hA'
  obtain ⟨⟨a, b⟩, hm, rfl, rfl⟩ := hA' (((hc (false, false) (by simp [ell])).trans
    (hc (true, false) (by simp [ell])).symm).trans (hc (true, true) (by simp [ell])))
  simp [ell] at hm

end Cascade.Observation.Views
