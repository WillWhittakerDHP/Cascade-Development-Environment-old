import CascadeMemory.Inquiry.Acceptance.Tests

/-!
# Grants signed without authority

The grant `K` is valid in the cases `V`, so it relieves those in `K ∩ V`.  No correction is owed on `J` exactly when
none is owed on the cases of `J` where the grant is valid and no other case of `J` is a breach (`no_owed_valid_iff`).
Cases `J'` that all lie outside `V` and include a breach are then not all in `J` (`not_subset_of_void`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Acceptance

variable {α : Type*} {J J' D K V : Set α}

theorem no_owed_valid_iff :
    (∀ c ∈ J, ¬ owed D (K ∩ V) c) ↔ (∀ c ∈ J ∩ V, ¬ owed D K c) ∧ (J \ V) ∩ D = ∅ := by
  simp only [owed, Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff, Set.mem_sdiff]
  exact ⟨fun h => ⟨fun c hc => by have := h c hc.1; tauto, fun c hc => by have := h c hc.1.1; tauto⟩,
    fun h c hc => by have := h.1 c; have := h.2 c; tauto⟩

theorem not_subset_of_void (h : ∀ c ∈ J, ¬ owed D (K ∩ V) c) (hV : Disjoint J' V) (hD : (J' ∩ D).Nonempty) :
    ¬ J' ⊆ J := fun hJ =>
  let ⟨c, hc, hcD⟩ := hD
  h c (hJ hc) ⟨hcD, fun hK => Set.disjoint_left.1 hV hc hK.2⟩

end Cascade.Inquiry.Acceptance
