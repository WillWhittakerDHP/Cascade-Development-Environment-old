import Cascade.Support
import Cascade.Supply

/-!
# Conservative supply on yes/no questions, and the case of a unique support

* `conservative_iff_polar`: a supply is conservative (`Cascade.Supply.Conservative`) as soon as it changes the set of
  possible answers of no yes/no question.
* `support_unique_of_essential_excludes`: when the essential premises of a finite catalogue already exclude, they are
  its only support.
-/

namespace Cascade.Support.Resolution
open Cascade.Answer Cascade.Supply Cascade.Support

theorem conservative_iff_polar {M M' : Type} {Γ : Set M} {Γ' : Set M'} {π : M' → M} :
    Conservative Γ Γ' π ↔ ∀ q : M → Prop, Field Γ' (q ∘ π) = Field Γ q := by
  constructor
  · intro h q; exact (conservative_iff.1 h) Prop q
  · intro h
    unfold Conservative
    ext m
    constructor
    · rintro ⟨m', hm', rfl⟩
      have h1 : True ∈ Field Γ' ((fun x => x = π m') ∘ π) := ⟨m', hm', by simp⟩
      rw [h] at h1
      obtain ⟨m0, hm0, he⟩ := h1
      have : m0 = π m' := by simpa using he
      exact this ▸ hm0
    · intro hm
      have h1 : True ∈ Field Γ (fun x => x = m) := ⟨m, hm, by simp⟩
      rw [← h] at h1
      obtain ⟨m', hm', he⟩ := h1
      have : π m' = m := by simpa using he
      exact ⟨m', hm', this⟩

theorem support_unique_of_essential_excludes {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A}
    {X : Set A} [DecidableEq P] (C : Finset P) (hC : Excludes base prem q X ↑C)
    (hE : Excludes base prem q X {p | Essential base prem q X ↑C p})
    {S : Set P} (hS : IsSupport base prem q X ↑C S) : S = {p | Essential base prem q X ↑C p} := by
  have hsub : {p | Essential base prem q X ↑C p} ⊆ S :=
    fun p hp => ((essential_iff_forall_support C hC).1 hp).2 S hS
  by_contra hne
  exact hS.2.2 _ ⟨hsub, fun h => hne (Set.Subset.antisymm h hsub)⟩ hE

end Cascade.Support.Resolution
