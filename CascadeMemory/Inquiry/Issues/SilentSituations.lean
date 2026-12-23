import CascadeMemory.Inquiry.Issues.MentionSome

/-!
# Situations no outcome addresses, for any issue

A schema predicts outcome `c` in the situations `P c`, and completes an issue on `Γ` when every `Γ ∩ P c` resolves.
Accepting an outcome then leaves out the situations that predict nothing: silence is a failed presupposition of the
schema, and an obstruction that contains a silent situation lies in no `P c`, so it counts as broken although no
outcome addresses that situation.  If the silent situations stay possible, they have to resolve as well.  That adds
them as one more cell (`cells_and_silent_resolve_iff`), a stronger demand which still counts as broken an obstruction
with silent and predicting members (`silent_limits`).  For the partition issue of an answer this is
`Inquiry.Schema.Bridge.Rel.allResolve_withSilence_iff`.  Predicting sets may overlap, so one obstruction can lie in
several.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Issues.SilentSituations

open _root_.Inquiry.Resolution MentionSome

theorem cells_and_silent_resolve_iff {W C : Type} [Finite W] {I : Issue W} (hdown : ∀ s t, t ⊆ s → s ∈ I → t ∈ I)
    (P : C → Set W) (Γ : Set W) :
    ((∀ c, Γ ∩ P c ∈ I) ∧ Γ ∩ (⋃ c, P c)ᶜ ∈ I) ↔
      ¬ ∃ S ⊆ Γ, IsObstruction I S ∧ ((∃ c, S ⊆ P c) ∨ S ⊆ (⋃ c, P c)ᶜ) := by
  have := cells_resolve_iff hdown (fun c : Option C => c.elim (⋃ c, P c)ᶜ P) Γ
  simpa only [Option.forall, Option.exists, Option.elim, and_comm, or_comm] using this

/-- Two situations with different answers form an obstruction.  If neither predicts anything, every outcome resolves and
the silent situations do not.  If just one predicts the only outcome, the outcome and the silent situation both
resolve, and the obstruction stands in neither. -/
theorem silent_limits :
    let I := partIssue (id : Bool → Bool)
    IsObstruction I Set.univ ∧
      (let P : Unit → Set Bool := fun _ => ∅;
        (∀ c, Set.univ ∩ P c ∈ I) ∧ Set.univ ∩ (⋃ c, P c)ᶜ ∉ I) ∧
      (let P : Unit → Set Bool := fun _ => {true};
        (∀ c, Set.univ ∩ P c ∈ I) ∧ Set.univ ∩ (⋃ c, P c)ᶜ ∈ I) := by
  have h : IsObstruction (partIssue (id : Bool → Bool)) Set.univ := by
    simpa [Set.pair_comm] using partIssue_pair_obstruction (id : Bool → Bool) (x := true) (y := false) (by decide)
  refine ⟨h, ⟨fun _ => ⟨true, by simp⟩, by simpa using h.1⟩, fun _ => ⟨true, by simp⟩, false, by simp⟩

end Cascade.Inquiry.Issues.SilentSituations
