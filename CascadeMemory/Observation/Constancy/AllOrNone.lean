import Cascade.Family
import Cascade.Observation

/-!
# Records stated through an observation that is constant on a family

A record stated through an observation restricts a family to the situations whose outcome satisfies a predicate
(`Cascade.Family.restrict Γ (p ∘ obs)`).

* `constant_iff_all_or_none` — the observation takes one value on the family iff every record stated through it keeps
  the whole family or empties it.
* `discriminates_iff` — the observation is not constant on the family iff some record stated through it removes some
  situations and keeps others.
* `resolves_of_constant_iff` — a constant observation resolves a question iff the question is already
  constant on the family.

"The observation is constant on the family" is written `Resolves Γ (fun _ => ()) obs`: the observation that sees nothing
already resolves it.
-/

namespace Cascade.Observation.Constancy
open Cascade.Family Cascade.Observation

variable {M O A : Type} {Γ : Set M} {obs : M → O}


theorem constant_iff_all_or_none :
    Resolves Γ (fun _ => ()) obs ↔ ∀ p : O → Prop, restrict Γ (p ∘ obs) = Γ ∨ restrict Γ (p ∘ obs) = ∅ := by
  refine ⟨fun hc p => ?_, fun h m hm m' hm' _ => ?_⟩
  · by_cases h : ∃ m ∈ Γ, p (obs m)
    · obtain ⟨m₀, hm₀, hp⟩ := h
      left
      ext m
      exact ⟨fun hm => hm.1, fun hm => ⟨hm, by show p (obs m); rw [hc m hm m₀ hm₀ rfl]; exact hp⟩⟩
    · right
      ext m
      simp only [restrict, Set.mem_ofPred_eq, Function.comp, Set.mem_empty_iff_false, iff_false]
      exact fun hm => h ⟨m, hm.1, hm.2⟩
  rcases h (fun o => o = obs m) with hall | hnone
  · have : m' ∈ restrict Γ ((fun o => o = obs m) ∘ obs) := by rw [hall]; exact hm'
    exact this.2.symm
  · have : m ∈ restrict Γ ((fun o => o = obs m) ∘ obs) := ⟨hm, rfl⟩
    rw [hnone] at this
    exact absurd this (Set.notMem_empty m)

theorem discriminates_iff :
    ¬ Resolves Γ (fun _ => ()) obs ↔ ∃ p : O → Prop, restrict Γ (p ∘ obs) ≠ Γ ∧ restrict Γ (p ∘ obs) ≠ ∅ := by
  rw [constant_iff_all_or_none]
  constructor
  · intro h
    by_contra hne
    exact h fun p => by
      by_contra hp
      exact hne ⟨p, fun h1 => hp (Or.inl h1), fun h2 => hp (Or.inr h2)⟩
  · rintro ⟨p, h1, h2⟩ h
    rcases h p with h' | h'
    · exact h1 h'
    · exact h2 h'

theorem resolves_of_constant_iff (hc : Resolves Γ (fun _ => ()) obs) (q : M → A) :
    Resolves Γ obs q ↔ Resolves Γ (fun _ => ()) q :=
  ⟨fun h m hm m' hm' _ => h m hm m' hm' (hc m hm m' hm' rfl), fun h m hm m' hm' _ => h m hm m' hm' rfl⟩

end Cascade.Observation.Constancy
