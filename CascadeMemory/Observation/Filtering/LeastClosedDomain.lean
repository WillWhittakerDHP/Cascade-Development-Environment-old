import CascadeMemory.Observation.Filtering.Counterexamples
import CascadeMemory.Observation.Retention.InformationStates

/-!
# Filtering a view along every finite run

A view of the possible states can be updated exactly along every finite run from every part of a domain closed under the
steps conditioned on a reading exactly when any two states of the domain with one view have, for each reading, successors
compatible with it that show the same views (`exists_run_filter_iff`).  The least closed domain containing `D₀` is what
the conditioned steps reach from `D₀` (`isLeast_reached`).  On a finite carrier of `n` states with `r` readings the
domain is found by a graph search in about `r * n ^ 2` lookups.  For the condition, build for each reading and state the
set of views of the compatible successors, in one pass over the `n` states, and compare it with the set at one chosen
state of the same view, which suffices because equality is transitive.  This also takes about `r * n ^ 2` lookups and
comparisons.
-/

set_option autoImplicit false

namespace Cascade.Observation.Filtering

open Cascade.Family Retention

variable {M O V : Type} {R : M → M → Prop} {Obs : M → O → Prop}

/-- The states reached from `D₀` by steps that end in a state compatible with some reading. -/
def reached (R : M → M → Prop) (Obs : M → O → Prop) (D₀ : Set M) : Set M :=
  {m' | ∃ m ∈ D₀, Relation.ReflTransGen (fun a b => R a b ∧ ∃ y, Obs b y) m m'}

theorem isLeast_reached (D₀ : Set M) :
    IsLeast {D | D₀ ⊆ D ∧ ∀ y, condUpdate R Obs y D ⊆ D} (reached R Obs D₀) := by
  refine ⟨⟨fun m hm => ⟨m, hm, .refl⟩, ?_⟩, ?_⟩
  · rintro y m' ⟨⟨m, ⟨m₀, h₀, h⟩, hr⟩, ho⟩
    exact ⟨m₀, h₀, h.tail ⟨hr, y, ho⟩⟩
  · rintro D ⟨h₀, hD⟩ m' ⟨m, hm, h⟩
    induction h with
    | refl => exact h₀ hm
    | tail _ h ih => obtain ⟨hr, y, ho⟩ := h; exact hD y ⟨⟨_, ih, hr⟩, ho⟩

theorem exists_run_filter_iff {D : Set M} (hD : ∀ y, condUpdate R Obs y D ⊆ D) (α : M → V) :
    (∃ Ψ : O → Set V → Set V, ∀ Γ ⊆ D, ∀ ys : List O,
        ys.foldl (fun s y => Ψ y s) (α '' Γ) = α '' ys.foldl (fun Γ y => condUpdate R Obs y Γ) Γ) ↔
      ∀ y, ∀ m ∈ D, ∀ m' ∈ D, α m = α m' →
        ∀ n, R m n → Obs n y → ∃ n', R m' n' ∧ Obs n' y ∧ α n' = α n := by
  have hone : (∃ Ψ : Set V → O → Set V, ∀ Γ ⊆ D, ∀ y, Ψ (α '' Γ) y = α '' condUpdate R Obs y Γ) ↔
      ∀ y, ∀ m ∈ D, ∀ m' ∈ D, α m = α m' →
        ∀ n, R m n → Obs n y → ∃ n', R m' n' ∧ Obs n' y ∧ α n' = α n := by
    refine (Counterexamples.view_filter_iff D R Obs α).trans ⟨fun h y m hm m' hm' e n hr ho => ?_,
      fun h y m hm m' hm' e => ?_⟩
    · obtain ⟨n', ⟨⟨_, rfl, hr'⟩, ho'⟩, e'⟩ :=
        (h y m hm m' hm' e).subset ⟨n, ⟨⟨m, rfl, hr⟩, ho⟩, rfl⟩
      exact ⟨n', hr', ho', e'⟩
    · have key : ∀ m ∈ D, ∀ m' ∈ D, α m = α m' →
          α '' restrict (post R {m}) (Obs · y) ⊆ α '' restrict (post R {m'}) (Obs · y) := by
        rintro m hm m' hm' e _ ⟨n, ⟨⟨_, rfl, hr⟩, ho⟩, rfl⟩
        obtain ⟨n', hr', ho', e'⟩ := h y _ hm m' hm' e n hr ho
        exact ⟨n', ⟨⟨m', rfl, hr'⟩, ho'⟩, e'⟩
      exact (key m hm m' hm' e).antisymm (key m' hm' m hm e.symm)
  rw [← hone]
  constructor
  · rintro ⟨Ψ, h⟩
    exact ⟨fun s y => Ψ y s, fun Γ hΓ y => h Γ hΓ [y]⟩
  · rintro ⟨Ψ, h⟩
    refine ⟨fun y s => Ψ s y, fun Γ hΓ ys => summary_filter_iter {Γ | Γ ⊆ D} (condUpdate R Obs) (α '' ·)
      (fun y s => Ψ s y) (fun y Γ hΓ m hm => hD y ?_) (fun y Γ hΓ => h Γ hΓ y) ys Γ hΓ⟩
    exact ⟨post_mono R hΓ hm.1, hm.2⟩

end Cascade.Observation.Filtering
