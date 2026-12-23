import CascadeMemory.Inquiry.Acceptance.Tests

/-!
# Discovering that the signer had no authority

The grant `K` is valid in the cases `V`, so it relieves those in `K ∩ V`.  Leaving the work in place is warranted
on `J` exactly when it is warranted on the cases of `J` where the grant is valid and no other case of `J` is a
breach (`no_owed_valid_iff`).  A discovery that the authority was lacking admits only cases outside `V`, where every
breach is owed.  If one is still possible then, not all the cases admitted are among those on which leaving was
warranted (`not_subset_of_void`): that warrant assumed validity, and the evidence for it is revised, not narrowed.
What was warranted on the earlier cases stays so, as it does not mention the later ones.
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
