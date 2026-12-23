import CascadeMemory.Organization.ElementField.FieldFormula
import Cascade.Substitution

/-!
# Indispensability of a perspective over sets that need not be products

A value is a pair: what the remaining perspectives say (`V₁`, which may itself be a tuple) and what the deleted
one says (`V₂`).  After the deletion a record `R₁` and sets `B₁` on `V₁` remain, each implied by what was
there.  If the full family is nonempty and the grammar contains the fact "every first coordinate lies in the
projection of its bearer's set", the deleted perspective is indispensable iff the licensed reach set of the
projections under `R₁` has two points, whatever `B₁` is (`indispensable_iff_projected_reach`).
-/

set_option autoImplicit false

namespace Cascade.Organization.ElementField.PerspectiveDeletion
open Cascade.Answer Cascade.Substitution

variable {X V₁ V₂ : Type} {A : X → Set (V₁ × V₂)} {Lic : X → Prop} {R : V₁ × V₂ → Prop} {R₁ : V₁ → Prop}
  {B₁ : X → Set V₁}

theorem projected_reach_subset_field (hB : ∀ x, Prod.fst '' A x ⊆ B₁ x) (hR : ∀ a, R a → R₁ a.1)
    (hne : (elementFamily A Lic R).Nonempty) {φ : (X → V₁) → Prop}
    (hφ : ∀ p ∈ elementFamily A Lic R, φ fun x => (p.2 x).1) :
    {x | Lic x ∧ x ∈ reachSet (fun x => Prod.fst '' A x) R₁} ⊆
      Field (withFact (elementFamily (V := V₁ × V₂) (fun x => Prod.fst ⁻¹' B₁ x) Lic fun a => R₁ a.1)
        (fun p x => (p.2 x).1) φ) Prod.fst := by
  classical
  obtain ⟨⟨l, u⟩, hl, hr, hu⟩ := hne
  rintro x ⟨hx, _, ⟨a, ha, rfl⟩, hra⟩
  by_cases e : l = x
  · subst e
    exact ⟨(l, u), ⟨⟨hl, hR _ hr, fun y => hB y ⟨_, hu y, rfl⟩⟩, hφ (l, u) ⟨hl, hr, hu⟩⟩, rfl⟩
  · have hu' : ∀ y, Function.update u x a y ∈ A y := fun y => by
      by_cases h : y = x
      · subst h; simpa using ha
      · simpa [h] using hu y
    refine ⟨(x, Function.update u x a), ⟨⟨hx, by simpa using hra, fun y => hB y ⟨_, hu' y, rfl⟩⟩, ?_⟩, rfl⟩
    exact hφ (l, Function.update u x a) ⟨hl, by simpa [e] using hr, hu'⟩

theorem indispensable_iff_projected_reach (hB : ∀ x, Prod.fst '' A x ⊆ B₁ x) (hR : ∀ a, R a → R₁ a.1)
    (hne : (elementFamily A Lic R).Nonempty) {G : Set ((X → V₁) → Prop)}
    (hG : (fun w => ∀ x, w x ∈ Prod.fst '' A x) ∈ G) :
    Indispensable G (elementFamily A Lic R) (elementFamily (fun x => Prod.fst ⁻¹' B₁ x) Lic fun a => R₁ a.1)
        (fun p x => (p.2 x).1) Prod.fst ↔
      {x | Lic x ∧ x ∈ reachSet (fun x => Prod.fst '' A x) R₁}.Nontrivial := by
  have hsub : elementFamily A Lic R ⊆ elementFamily (fun x => Prod.fst ⁻¹' B₁ x) Lic fun a => R₁ a.1 :=
    fun p hp => ⟨hp.1, hR _ hp.2.1, fun x => hB x ⟨_, hp.2.2 x, rfl⟩⟩
  constructor
  · rintro ⟨-, -, h⟩
    by_contra hn
    have hs := Set.not_nontrivial_iff.1 hn
    have hφ : ∀ p ∈ elementFamily A Lic R, ∀ x, (p.2 x).1 ∈ Prod.fst '' A x := fun p hp x => ⟨_, hp.2.2 x, rfl⟩
    obtain ⟨p, hp⟩ := hne
    refine h ⟨_, ⟨hG, hφ⟩, p.1, ⟨p, hsub hp, hφ p hp⟩, fun s hs' => ?_⟩
    exact hs ⟨hs'.1.1, _, hs'.2 s.1, hs'.1.2.1⟩ ⟨hp.1, _, hφ p hp p.1, hR _ hp.2.1⟩
  · rintro ⟨x, hx, y, hy, hxy⟩
    refine ⟨hsub, hne, fun ⟨φ, hφ, a, ha⟩ => hxy ?_⟩
    have h := projected_reach_subset_field hB hR hne hφ.2
    obtain ⟨s, hs, rfl⟩ := h hx
    obtain ⟨t, ht, rfl⟩ := h hy
    exact (ha.2 s hs).trans (ha.2 t ht).symm

end Cascade.Organization.ElementField.PerspectiveDeletion
