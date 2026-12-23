import CascadeMemory.Organization.Occupancy.TargetTraces

open Cascade.Organization.Occupancy.Replacement (Config repair)
open Cascade.Organization.Occupancy.Replacement.Examples (TwoRoles.shared)

/-!
# Nontrivial conditions, and occupancy at the time of a role repair

That equal final conditions, for every initial condition, mean equal last writes
(`final_cond_all_eq_iff`) needs at least two conditions (`final_cond_all_eq_iff_needs_nontrivial`).  The
results on target traces need no hypothesis on `V`: when `V` is empty a configuration exists only if `K`, and
hence `R`, is empty.

Recording the whole occupancy just before each role repair keeps more than the target trace
(`occ_snapshot_finer`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.TargetTraces.Hypotheses

open TargetTraces Letter

theorem final_cond_all_eq_iff_needs_nontrivial :
    (∀ c : Fin 2 → Unit,
        (run [role () ()] (⟨fun _ => 0, c⟩ : Config Unit (Fin 2) Unit)).cond =
        (run [role () ()] (⟨fun _ => 1, c⟩ : Config Unit (Fin 2) Unit)).cond) ∧
      lastWrite ([role () ()] : List (Letter Unit (Fin 2) Unit)) (fun _ => 0) ≠
        lastWrite [role () ()] (fun _ => 1) := by
  refine ⟨fun c => funext fun _ => rfl, fun h => ?_⟩
  have := congrFun h 1
  simp [lastWrite, lastWriteAux] at this

theorem occ_snapshot_finer :
    targetTrace ([role true true] : List (Letter Bool (Fin 2) Bool)) Replacement.Examples.TwoRoles.shared =
        targetTrace [role true true] Replacement.Examples.TwoRoles.swapped ∧
      Replacement.Examples.TwoRoles.shared.occ ≠ Replacement.Examples.TwoRoles.swapped.occ := by
  refine ⟨rfl, fun h => ?_⟩
  have := congrFun h false
  simp [Replacement.Examples.TwoRoles.shared, Replacement.Examples.TwoRoles.swapped] at this

end Cascade.Organization.Occupancy.TargetTraces.Hypotheses
