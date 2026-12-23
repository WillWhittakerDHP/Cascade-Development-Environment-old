import CascadeMemory.Support.Resolution.ObstructionCatalogue

/-!
# For fixed premises, hitting can be exact without completeness

Obstruction-completeness of the base is necessary for "resolving is hitting every obstruction" to hold for *every*
choice of premises (`Cascade.Support.Resolution.Limits.ObstructionCatalogue.obsComplete_of_forall_iff`).  For *fixed*
premises it is not: here is a base that is not obstruction-complete, with one premise, on which the equivalence holds
for every `S`.  The premise is true everywhere, so both sides are false for every `S`; in
`Cascade.Support.Resolution.Limits.PremisePresentations.resolving_presentation_iff_not_complete` the premise resolves
and the empty set of premises does not.
-/

namespace Cascade.Support.Resolution.Limits.FixedPresentation

open _root_.Inquiry.Resolution Cascade.Support Inquiry.Issues.MentionSome Inquiry.RestrictionFutures

/-- `none` accepts nothing; `some n` accepts the upper bounds of `n`. -/
def Ro : Option ℕ → ℕ → Prop
  | none, _ => False
  | some n, k => n ≤ k

/-- One premise, true everywhere. -/
def premT : Unit → Option ℕ → Prop := fun _ _ => True

theorem none_obstruction : IsObstruction (mentionSome Ro) {none} := by
  refine ⟨fun ⟨a, ha⟩ => ha none rfl, fun T hT => ?_⟩
  have hTe : T = ∅ := by
    ext m
    refine ⟨fun hm => ?_, fun h => h.elim⟩
    have hmn : m = none := hT.subset hm
    subst hmn
    exact (Set.ssubset_iff_subset_ne.1 hT).2
      (Set.Subset.antisymm hT.subset (Set.singleton_subset_iff.2 hm))
  subst hTe
  exact ⟨0, fun _ h => h.elim⟩

theorem some_range_not_complete : ¬ ObsComplete (mentionSome Ro) Set.univ := by
  intro hc
  have hT : {m : Option ℕ | m ≠ none} ∉ mentionSome Ro := by
    rintro ⟨a, ha⟩
    have := ha (some (a + 1)) (by simp)
    simp [Ro] at this
  obtain ⟨O, hOT, hO⟩ := hc _ (Set.subset_univ _) hT
  rcases O.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact hO.1 ⟨0, fun _ h => h.elim⟩
  · obtain ⟨b, hb⟩ := hO.2 _ (Set.sdiff_singleton_ssubset.2 hx)
    obtain ⟨n, rfl⟩ := Option.ne_none_iff_exists'.1 (hOT hx)
    apply hO.1
    refine ⟨max b n, fun m hm => ?_⟩
    by_cases hmx : m = some n
    · subst hmx; exact le_max_right _ _
    · obtain ⟨k, rfl⟩ := Option.ne_none_iff_exists'.1 (hOT hm)
      exact (show k ≤ b from hb (some k) ⟨hm, hmx⟩).trans (le_max_left _ _)

theorem fixed_presentation_iff_not_complete :
    (∀ S : Set Unit, fam Set.univ premT S ∈ mentionSome Ro ↔
        ∀ O, O ⊆ Set.univ → IsObstruction (mentionSome Ro) O → ∃ m ∈ O, ∃ p ∈ S, ¬ premT p m) ∧
      ¬ ObsComplete (mentionSome Ro) Set.univ := by
  refine ⟨fun S => ⟨fun ⟨a, ha⟩ => ?_, fun h => ?_⟩, some_range_not_complete⟩
  · exact (ha none ⟨trivial, fun _ _ => trivial⟩).elim
  · obtain ⟨m, -, p, -, hp⟩ := h {none} (Set.subset_univ _) none_obstruction
    exact (hp trivial).elim

end Cascade.Support.Resolution.Limits.FixedPresentation
