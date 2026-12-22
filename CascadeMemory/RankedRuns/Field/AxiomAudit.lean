import CascadeMemory.RankedRuns.Field.Basic
import CascadeMemory.RankedRuns.Field.Modalities
import CascadeMemory.RankedRuns.Field.TwoReport
import CascadeMemory.RankedRuns.Field.SharedFaults
import CascadeMemory.RankedRuns.Field.Parsimony

/-! Axiom audit of the headline declarations of Cascade.RankedRuns.Field. -/

open Cascade.RankedRuns.Field

#print axioms mem_field_iff
#print axioms best_nonempty_iff
#print axioms settled_iff
#print axioms field_eq_of_projCost_eq
#print axioms projCost_comp
#print axioms projCost_add_comp
#print axioms projCost_add_comp_self
#print axioms field_add_eq_of_joint
#print axioms Examples.ThreeValveRuns.projection_not_sufficient
#print axioms iUnion_field_eq_image
#print axioms forall_best_iff
#print axioms robust_not_settled
#print axioms feasibleNecessary_iff_forall_bestNecessary
#print axioms Examples.ModalitySeparations.i_not_ii
#print axioms Examples.ModalitySeparations.ii_not_iv
#print axioms Examples.ModalitySeparations.iv_not_v
#print axioms Examples.ModalitySeparations.v_not_iii
#print axioms Examples.ModalitySeparations.allTop
#print axioms TwoReport.projCost_present_shut
#print axioms TwoReport.projCost_present_open
#print axioms TwoReport.settled_shut_iff
#print axioms TwoReport.settled_open_iff
#print axioms TwoReport.field_present_eq_univ_iff
#print axioms TwoReport.cause_given_shut
#print axioms TwoReport.present_settled_of_cause_settled
#print axioms TwoReport.witness_a
#print axioms TwoReport.witness_b
#print axioms DropCost.projCost_run
#print axioms DropCost.field_run_comp
#print axioms DropCost.projCost_run_additive
#print axioms DropCost.reversal_earlier_pair
#print axioms DropCost.reversal_present_pair
#print axioms Readdress.projCost_A
#print axioms Readdress.field_A_eq
#print axioms Readdress.reject_vs_readdress_A
#print axioms Readdress.B_question_separates
#print axioms Parsimony.iUnion_field_additive
#print axioms Parsimony.forall_best_additive_iff
#print axioms Parsimony.librarian_witness
