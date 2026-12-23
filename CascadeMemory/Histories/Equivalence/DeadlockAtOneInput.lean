import CascadeMemory.Histories.Equivalence.SamePresent

/-!
# Conservative over all inputs, not at each

Reading configurations on the presents formed at some input or other can keep every admissible configuration although
at one input none is left, also when successors must be admissible.  So `formedAt_conservative_iff` has to be asked of
each input.
-/

set_option autoImplicit false

namespace Cascade.Histories.Equivalence

open ChoiceSystem.Viability.FormedPresents (Sys)

/-- Only `false` is admissible; it stays where it is at input `true` and has no step at input `false`. -/
theorem formedAdm_conservative_not_at_each_input :
    let F : Sys Bool Bool := ⟨{false}, fun x i y => x = false ∧ i = true ∧ y = false⟩
    Supply.Conservative F.adm (formedAdm F) (fun e => e.1) ∧
      ¬ Supply.Conservative F.adm {e | e ∈ formedAdm F ∧ e.2.1 = false} (fun e => e.1) := by
  intro F
  refine ⟨?_, fun h => (formedAt_conservative_iff F false).1 h false rfl ⟨rfl, by simp [F]⟩⟩
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨e, he, rfl⟩; exact he.1
  · rintro _ rfl; exact ⟨(false, true, false), ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩

end Cascade.Histories.Equivalence
