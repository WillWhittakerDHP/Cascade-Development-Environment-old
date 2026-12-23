import Cascade.Answer.Field

/-!
# A participant left out of a description is not thereby excluded

A description decides membership for the participants it covers and says nothing of the others.
-/

set_option autoImplicit false

namespace Cascade.Organization.Incidence.DescribedParticipants
open Cascade.Answer

/-- The occurrences compatible with a description that covers the participants `L` and finds exactly `K` of them
present: a covered participant outside `K` is excluded, and one outside `L` may be present or absent. -/
theorem covered_or_open {P : Type} {K L : Set P} (hK : K ⊆ L) (p : P) :
    (p ∈ L → Field.Determined {X : Set P | X ∩ L = K} (p ∈ ·) (p ∈ K)) ∧
      (p ∉ L → Field.Underdetermined {X : Set P | X ∩ L = K} (p ∈ ·)) := by
  have hmem : K ∈ {X : Set P | X ∩ L = K} := Set.inter_eq_left.2 hK
  refine ⟨fun hp => ⟨⟨K, hmem⟩, fun X hX => propext ?_⟩, fun hp => ⟨K, hmem, insert p K, ?_, ?_⟩⟩
  · rw [← (hX : X ∩ L = K)]; exact ⟨fun h => ⟨h, hp⟩, And.left⟩
  · exact (Set.insert_inter_of_notMem hp).trans hmem
  · exact fun h => hp (hK ((iff_of_eq h).2 (Set.mem_insert p K)))

end Cascade.Organization.Incidence.DescribedParticipants
