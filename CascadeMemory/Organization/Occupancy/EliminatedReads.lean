import CascadeMemory.Organization.Occupancy.OperationClasses

/-!
# Role repairs beside constituent repairs

Adding role repairs to constituent repairs and any other letters leaves the future equivalence unchanged
(`fut_rep_union_rr_iff`).  With at least two conditions, configurations that the constituent repairs do not tell apart
have the same occupants, so each role repair acts on both as a repair of one constituent; with fewer conditions every
future equivalence is total.  With installations as the other letters, the joint relation is the intersection of those
of the constituent repairs and of the installations (`fut_rep_ins_iff`).  Without the constituent repairs, role repairs
and installations together can tell apart what neither does alone (`Examples.RoleWitness.strict`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.OperationClasses

open Replacement
open Withdrawal.Ledgers

variable {R K V A : Type} [DecidableEq K]

theorem fut_rep_union_rr_iff (f : A → Config R K V → Config R K V) (σ σ' : Config R K V) :
    Fut (Sum.elim (Sum.elim repAct f) rrAct) σ σ' ↔ Fut (Sum.elim repAct f) σ σ' := by
  refine ⟨fun h => (fut_union_le _ _ σ σ' h).1, fun h => ?_⟩
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact fut_trivial _ (.inr hV) σ σ'
  · refine EntryLedger.le_fut (Fut (Sum.elim repAct f)) (fun _ _ h => h [] (by simp)) ?_ h
    rintro σ σ' (a | ⟨r, v⟩) _ h
    · exact fun w _ => h (a :: w) (by simp)
    · have hr := congrFun (occ_eq_of_fut_rep σ σ' (fut_union_le _ _ σ σ' h).1) r
      show Fut _ (repair (σ.occ r) v σ) (repair (σ'.occ r) v σ')
      exact hr ▸ fun w _ => h (.inl (σ.occ r, v) :: w) (by simp)

end Cascade.Organization.Occupancy.OperationClasses
