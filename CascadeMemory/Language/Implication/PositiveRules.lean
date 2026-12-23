import CascadeMemory.Language.Implication.RuleEmbedding

/-!
# The meet-closure hypotheses of implications and of rules

`Rule.polInf_mem` assumes every symbol of every rule positive along `pol` (`Rule.Positive`);
`Implication.polInf_mem` assumes only that no implication leads from `pol = false` to `pol = true`
(`Implication.Upward (!pol)`).  On one-premise rules the first implies the second
(`upward_of_positive`) and not conversely: with every symbol negative, any nonempty set of
implications satisfies the second and not the first (`positive_fails_upward_holds`).  So the
implication theorem is not an instance of the rule theorem.
-/

set_option autoImplicit false

namespace Cascade.Language.Implication.RuleEmbedding
open Cascade.Language

variable {σ : Signature} {E : Type}

theorem upward_of_positive {pol : σ.rel → Bool} {K : Set (Implication σ E)}
    (h : Rule.Positive pol (toRule '' K)) : Implication.Upward (fun r => !pol r) K := by
  intro i hi hp
  have := (h (toRule i) ⟨i, hi, rfl⟩).2 i.prem (by simp [toRule])
  simp [this] at hp

theorem positive_fails_upward_holds {K : Set (Implication σ E)} (hK : K.Nonempty) :
    Implication.Upward (fun r => !(fun _ : σ.rel => false) r) K ∧
      ¬ Rule.Positive (fun _ : σ.rel => false) (toRule '' K) := by
  obtain ⟨i, hi⟩ := hK
  exact ⟨fun _ _ _ => rfl, fun h => by simpa using (h (toRule i) ⟨i, hi, rfl⟩).1⟩

end Cascade.Language.Implication.RuleEmbedding
