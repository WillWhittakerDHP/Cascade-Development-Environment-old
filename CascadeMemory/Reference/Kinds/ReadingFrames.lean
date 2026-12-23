import Cascade.Answer.Field
import Cascade.Family
import CascadeMemory.Reference.Kinds.DegreesOfFreedom

/-!
# Intended, installed, observable and accepted readings of one bearer

Maps on a common family of cases give what was intended (a plan), what is installed and what is observed; accepting a
report restricts the family to the cases in which it is true.

1. If every observation factors through the plan and the installation varies within each plan fibre, no restriction by
   observation outcomes determines the installation (`plan_observation_never_settles`).  A conformance law together
   with an observation that separates plans settles it (`conformance_law_settles`); the exact condition is
   `Cascade.Observation.resolves_iff_outcomes`.
2. As a question, conformance is determined *no* by consistent evidence that excludes it.  Used to admit cases, it
   leaves no answer but *yes*, and the same evidence empties the family (`criterion_as_admission`).
3. If the target's value varies among the accepted cases in which a report concerns another candidate, the target stays
   underdetermined (`misdesignation_leaves_target_open`).  Where the report concerns the target, the target is
   determined (`anchored_report_settles`); `two_valves` is an instance of both.
4. Accepting a conformance law makes the installation derivable from the plan (`law_creates_derivation`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Kinds.ReadingFrames

open Cascade.Answer Cascade.Family

section Frame
variable {M P X O : Type}

theorem plan_observation_never_settles (Γ : Set M) (plan : M → P) (inst : M → X) (obs : M → O) (g : P → O)
    (hobs : ∀ m ∈ Γ, obs m = g (plan m))
    (hfree : ∀ m ∈ Γ, ∃ m' ∈ Γ, plan m' = plan m ∧ inst m' ≠ inst m) (U : Set O)
    (hne : (restrict Γ fun m => obs m ∈ U).Nonempty) :
    Field.Underdetermined (restrict Γ fun m => obs m ∈ U) inst := by
  obtain ⟨m, hm, hU⟩ := hne
  obtain ⟨m', hm', ep, ne⟩ := hfree m hm
  refine ⟨m, ⟨hm, hU⟩, m', ⟨hm', ?_⟩, ne.symm⟩
  show obs m' ∈ U
  rw [hobs m' hm', ep, ← hobs m hm]; exact hU

theorem conformance_law_settles (Γ : Set M) (plan : M → P) (inst : M → X) (obs : M → O) (h : P → X)
    (hlaw : ∀ m ∈ Γ, inst m = h (plan m)) (hsep : ∀ m ∈ Γ, ∀ m' ∈ Γ, obs m = obs m' → plan m = plan m')
    (o : O) (hne : (restrict Γ fun m => obs m = o).Nonempty) :
    ∃ x, Field.Determined (restrict Γ fun m => obs m = o) inst x := by
  obtain ⟨m, hm, ho⟩ := hne
  refine ⟨inst m, ⟨⟨m, hm, ho⟩, fun m' ⟨hm', ho'⟩ => ?_⟩⟩
  rw [hlaw m' hm', hlaw m hm, hsep m' hm' m hm (ho'.trans ho.symm)]

end Frame

/-! ## Criterion as question, criterion as admission -/

section Criterion
variable {M : Type}

theorem criterion_as_admission (Γ : Set M) (κ : M → Bool) (E : M → Prop)
    (hE : ∀ m ∈ Γ, E m → κ m = false) (hne : (restrict Γ E).Nonempty) :
    Field (restrict Γ E) κ = {false} ∧ Field (restrict Γ fun m => κ m = true) κ ⊆ {true} ∧
      restrict (restrict Γ fun m => κ m = true) E = ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · ext b
    constructor
    · rintro ⟨m, ⟨hm, he⟩, rfl⟩; exact hE m hm he
    · intro hb
      rw [Set.mem_singleton_iff] at hb; subst hb
      obtain ⟨m, hm, he⟩ := hne
      exact ⟨m, ⟨hm, he⟩, hE m hm he⟩
  · rintro _ ⟨m, ⟨-, hk⟩, rfl⟩; exact hk
  · ext m
    constructor
    · rintro ⟨⟨hm, hk⟩, he⟩
      rw [hE m hm he] at hk
      exact absurd hk (by decide)
    · intro h; exact h.elim

end Criterion

/-! ## Accurate reports and their subjects -/

section Report
variable {M C : Type}

/-- The cases in which the candidate `about m` that a report concerns has the reported value `v`. -/
def acceptAbout (Γ : Set M) (about : M → C) (val : M → C → Bool) (v : Bool) : Set M :=
  restrict Γ fun m => val m (about m) = v

theorem misdesignation_leaves_target_open (Γ : Set M) (about : M → C) (val : M → C → Bool) (v : Bool) (t : C)
    (h : Field.Underdetermined (restrict (acceptAbout Γ about val v) fun m => about m ≠ t) fun m => val m t) :
    Field.Underdetermined (acceptAbout Γ about val v) fun m => val m t := by
  obtain ⟨m₁, h₁, m₂, h₂, ne⟩ := h
  exact ⟨m₁, h₁.1, m₂, h₂.1, ne⟩

theorem anchored_report_settles (Γ : Set M) (about : M → C) (val : M → C → Bool) (v : Bool) (t : C)
    (hne : (restrict (acceptAbout Γ about val v) fun m => about m = t).Nonempty) :
    Field.Determined (restrict (acceptAbout Γ about val v) fun m => about m = t) (fun m => val m t) v :=
  ⟨hne, fun m ⟨⟨_, hv⟩, ha⟩ => by rw [← ha]; exact hv⟩

/-- All cases of a report and two valves: `m.1` is the valve the report concerns, and `m.2 i` says whether valve `i` is
open. -/
def valveCases : Set (Fin 2 × (Fin 2 → Bool)) := Set.univ

theorem two_valves :
    Field.Underdetermined (acceptAbout valveCases Prod.fst (fun m => m.2) true) (fun m => m.2 0) ∧
      Field.Determined (restrict (acceptAbout valveCases Prod.fst (fun m => m.2) true) fun m => m.1 = 0)
        (fun m => m.2 0) true ∧
      Field.Underdetermined (restrict (acceptAbout valveCases Prod.fst (fun m => m.2) true) fun m => m.1 = 1)
        (fun m => m.2 0) := by
  refine ⟨⟨(1, fun _ => true), ⟨trivial, rfl⟩, (1, fun i => i == 1), ⟨trivial, rfl⟩, by decide⟩,
    anchored_report_settles _ _ _ _ _ ⟨(0, fun _ => true), ⟨trivial, rfl⟩, rfl⟩,
    ⟨(1, fun _ => true), ⟨⟨trivial, rfl⟩, rfl⟩, (1, fun i => i == 1), ⟨⟨trivial, rfl⟩, rfl⟩, by decide⟩⟩

end Report

/-! ## Intended and installed as attributions -/

section Kinds
variable {M P X : Type}

theorem law_creates_derivation (Γ : Set M) (plan : M → P) (inst : M → X) (h : P → X) :
    Cascade.Observation.Resolves (restrict Γ fun m => inst m = h (plan m)) plan inst :=
  fun m hm m' hm' e => by rw [hm.2, hm'.2, e]

end Kinds

end Cascade.Reference.Kinds.ReadingFrames
