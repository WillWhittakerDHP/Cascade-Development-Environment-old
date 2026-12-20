import CascadeMemory.Representatives.Verdicts.Basic
import CascadeMemory.Representatives.Verdicts.Examples.Separations
import CascadeMemory.Representatives.Verdicts.Instances.DisjointUnion
import CascadeMemory.Representatives.Verdicts.Instances.ExcursionPooling

/-! Axiom report for the main declarations of the Representatives library. -/

open Cascade.Representatives

#print axioms decides_of_certifiedLe_jointUpTo
#print axioms decides_of_certified_joint
#print axioms decides_iff_sound_certifiedLe_self
#print axioms empty_family_boundary
#print axioms pairDirected_of_decides
#print axioms nonempty_of_decides
#print axioms jointList_of_pairDirected
#print axioms joint_of_pairDirected
#print axioms member_decides_iff
#print axioms exists_greatest_profile
#print axioms exists_member_decides_iff
#print axioms decides_insert_iff
#print axioms poss_of_decides
#print axioms poss_inter_iff
#print axioms member_decides_inter
#print axioms Examples.NaturalThresholds.member_vs_constructed
#print axioms Examples.NaturalThresholds.true_decides
#print axioms Examples.NaturalThresholds.true_certifiedLe_one
#print axioms Examples.Subsets.continuation_not_determined
#print axioms Instances.DisjointUnion.union_certified
#print axioms Instances.ExcursionPooling.edges_of_csteps
#print axioms Instances.ExcursionPooling.pool_exact_of_jointUpTo
#print axioms Instances.ExcursionPooling.pool_exact_of_directed
#print axioms Instances.ExcursionPooling.pool_exact_routeW_of_directed
#print axioms Instances.ExcursionPooling.same_walk_of_le_one
#print axioms Instances.ExcursionPooling.Through.pooled_walk
#print axioms Instances.ExcursionPooling.Through.no_member_has_pooled_walk
#print axioms Instances.ExcursionPooling.Through.member_walk
#print axioms Instances.ExcursionPooling.Through.endpoint_decided
#print axioms Instances.ExcursionPooling.Through.viaU_not_decided
