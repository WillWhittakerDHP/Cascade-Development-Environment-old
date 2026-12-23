import CascadeMemory.Inquiry.Issues.ObstructionBreaking
import CascadeMemory.MinimalFailure.Fit.MentionSome

/-!
# Bounds on minimal failures are witness sizes

A minimal failure is an obstruction of the issue whose responses are the pairs of a hypothesis and a parameter.  So a
bound `N` on the minimal failures is the size to which non-fitting finite records can be cut down, and over finitely
many rounds it is the witness size of that issue.  An infinite record can fail to fit while every finite part of it
fits (`iocC_no_finite_witness`).
-/

set_option autoImplicit false

namespace Cascade.MinimalFailure

open _root_.Inquiry.Resolution Inquiry.Issues.MentionSome Inquiry.Issues.ObstructionBreaking

variable {ι P X : Type} [DecidableEq ι] {C : P → ι → Set X}

theorem minFail_iff_isObstruction (S : Finset ι) : MinFail C S ↔ IsObstruction (mentionSome (fitR C)) (S : Set ι) := by
  rw [minFail_iff_mentionSome]
  refine and_congr_right fun _ => ⟨fun h T hT => ?_, fun h r hr => h _ (Finset.coe_ssubset.2 (Finset.erase_ssubset hr))⟩
  obtain ⟨r, hr, hrT⟩ := Set.exists_of_ssubset hT
  exact mentionSome_down _ _ T (fun x hx => Finset.mem_erase.2 ⟨by rintro rfl; exact hrT hx, hT.1 hx⟩) (h r hr)

theorem minFail_card_le_iff (N : ℕ) :
    (∀ S, MinFail C S → S.card ≤ N) ↔ ∀ S, ¬ Fits C S → ∃ T ⊆ S, T.card ≤ N ∧ ¬ Fits C T := by
  constructor
  · intro h S hS
    obtain ⟨T, hTS, hT⟩ := exists_obstruction_of_not_mem S.finite_toSet ((fits_iff_mem_mentionSome C S).not.1 hS)
    lift T to Finset ι using S.finite_toSet.subset hTS
    have := (minFail_iff_isObstruction T).2 hT
    exact ⟨T, Finset.coe_subset.1 hTS, h T this, this.1⟩
  · intro h S hS
    obtain ⟨T, hTS, hT, hf⟩ := h S hS.1
    obtain rfl | hss := hTS.eq_or_ssubset
    · exact hT
    · exact (hf ((fits_iff_mem_mentionSome C T).2
        (((minFail_iff_isObstruction S).1 hS).2 _ (Finset.coe_ssubset.2 hss)))).elim

theorem kWitnessed_fitR_iff [Finite ι] (N : ℕ) :
    KWitnessed N (mentionSome (fitR C)) ↔ ∀ S, MinFail C S → S.card ≤ N := by
  rw [kWitnessed_iff]
  refine ⟨fun h S hS => by simpa using h _ ((minFail_iff_isObstruction S).1 hS), fun h S hS => ?_⟩
  lift S to Finset ι using S.toFinite
  simpa using h S ((minFail_iff_isObstruction S).2 hS)

end Cascade.MinimalFailure
