import CascadeMemory.Organization.Occupancy.OperationClasses

/-!
# When a letter's read of the occupancy costs nothing

If every constituent can be repaired, then beside any other letters repairs addressed to a role add nothing to what must
be kept.  With at least two conditions, configurations that the constituent repairs do not tell apart have the same
occupants, so each repair of a role can be readdressed to the constituent; with fewer nothing is ever told apart.
With installations as the other letters the records of the constituent repairs and of the installations suffice together (`fut_rep_ins_iff`).  Without the constituent repairs the read can matter
(`Examples.RoleWitness.strict`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.OperationClasses

open Replacement

variable {R K V A : Type} [DecidableEq K]

theorem fut_rep_union_rr_iff (f : A → Config R K V → Config R K V) (σ σ' : Config R K V) :
    Fut (Sum.elim (Sum.elim repAct f) rrAct) σ σ' ↔ Fut (Sum.elim repAct f) σ σ' := by
  refine ⟨fun h => (fut_union_le _ _ σ σ' h).1, fun h => ?_⟩
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact fut_trivial _ (.inr hV) σ σ'
  · refine fut_of_invariant _ (Fut (Sum.elim repAct f)) (fun _ _ h => h []) ?_ σ σ' h
    rintro (a | ⟨r, v⟩) σ σ' h
    · exact fun w => h (a :: w)
    · have hr := congrFun (occ_eq_of_fut_rep σ σ' (fut_union_le _ _ σ σ' h).1) r
      show Fut _ (repair (σ.occ r) v σ) (repair (σ'.occ r) v σ')
      exact hr ▸ fun w => h (.inl (σ.occ r, v) :: w)

end Cascade.Organization.Occupancy.OperationClasses
