import CascadeMemory.Dynamics.Reactions.OrthogonalSteps

/-!
# Reactions whose emissions are sensed one step later

Sensing the previous step's emissions, a composite always has exactly one next step, whether or not it has a
consistent same-step response: the composite of `¬a / b` and `b / a` runs through a cycle of four and never settles
(`Compose.delayed_cycle`).  Such a coupling can lack a successor only when a joint admissibility condition excludes
the one it has.  If a monotone reaction under constant external events, starting from no emissions, does come to
rest, it rests at the least consistent step (`iterate_eq_lfp_of_rest`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Reactions

theorem Compose.delayed_cycle :
    let next := stepMap (par P Q) ∅
    next ∅ = {true} ∧ next {true} = {false, true} ∧ next {false, true} = {false} ∧ next {false} = ∅ := by
  simp [stepMap, par, P, Q, Set.pair_comm]

theorem iterate_eq_lfp_of_rest {Ev : Type} {F : Set Ev → Set Ev} (hF : Monotone F) (E : Set Ev) {n : ℕ}
    (h : Consistent F E ((stepMap F E)^[n] ∅)) : (stepMap F E)^[n] ∅ = OrderHom.lfp (stepHom F hF E) := by
  refine Set.Subset.antisymm ?_ (lfp_least F hF E h)
  clear h
  induction n with
  | zero => exact Set.empty_subset _
  | succ n ih => rw [Function.iterate_succ_apply']; exact OrderHom.map_le_lfp (stepHom F hF E) ih

end Cascade.Dynamics.Reactions
