import CascadeMemory.Assembly.Compatibility.BeckChevalley
import CascadeMemory.Correspondence.Transfer.FamilyTransfer

/-!
# What agreement of answers does and does not say about a correspondence

Two families with the same realized answers always have a correspondence that transports every restriction in both
directions, so agreement cannot be the ground for admitting one.  The largest relation between admitted cases that
respects the answers relates those with equal answers, and it alone satisfies the Beck–Chevalley condition for the
square of the two questions.  Transport asks for less: cover and agreement of related pairs, not an exchange of images
and preimages.
-/

set_option autoImplicit false

namespace Cascade.Correspondence.Transfer.PresentationTransport

open Cascade.Answer Assembly.Compatibility.BeckChevalley FamilyTransfer

variable {M N A : Type}

theorem exists_transport_iff (Γ : Set M) (Δ : Set N) (p : M → A) (q : N → A) :
    (∃ ρ : M → N → Prop, (∀ S ⊆ Γ, Field S p = Field (post ρ Δ S) q) ∧
      ∀ T ⊆ Δ, Field T q = Field (post (flip ρ) Γ T) p) ↔ Field Γ p = Field Δ q := by
  simp only [transport_iff]
  constructor
  · rintro ⟨ρ, ⟨hc, hr⟩, hc', -⟩
    exact field_eq_of_related hc hc' hr
  · refine fun h => ⟨fun x y => p x = q y, ⟨fun x hx => ?_, fun _ _ _ _ e => e⟩, fun y hy => ?_,
      fun _ _ _ _ e => e.symm⟩
    · obtain ⟨y, hy, e⟩ := h.subset ⟨x, hx, rfl⟩
      exact ⟨y, hy, e.symm⟩
    · obtain ⟨x, hx, e⟩ := h.superset ⟨y, hy, rfl⟩
      exact ⟨x, hx, e⟩

theorem beckChevalley_iff (ρ : M → N → Prop) (Γ : Set M) (Δ : Set N) (p : M → A) (q : N → A) :
    BeckChevalley (fun e : span ρ Γ Δ => (⟨e.1.1, e.2.1⟩ : Γ)) (fun e => (⟨e.1.2, e.2.2.1⟩ : Δ))
      (fun x => p x) (fun y => q y) ↔ ∀ x ∈ Γ, ∀ y ∈ Δ, ρ x y ↔ p x = q y := by
  rw [bc_iff_weakPullback]
  constructor
  · rintro ⟨h, h'⟩ x hx y hy
    refine ⟨fun r => h ⟨(x, y), hx, hy, r⟩, fun e => ?_⟩
    obtain ⟨⟨⟨_, _⟩, _, _, r⟩, h1, h2⟩ := h' ⟨x, hx⟩ ⟨y, hy⟩ e
    cases h1; cases h2; exact r
  · exact fun h => ⟨fun e => (h _ e.2.1 _ e.2.2.1).1 e.2.2.2,
      fun x y e => ⟨⟨(x, y), x.2, y.2, (h x x.2 y y.2).2 e⟩, rfl, rfl⟩⟩

/-- Through a middle case that is not admitted, transporting correspondences can relate cases with different answers. -/
theorem respects_comp_unadmitted_middle : ∃ (ρ σ : Bool → Bool → Prop) (Δ : Set Bool),
    (Organization.Lift.Cov ρ {true} Δ ∧ Respects ρ {true} Δ id id) ∧
      (Organization.Lift.Cov σ Δ Set.univ ∧ Respects σ Δ Set.univ id id) ∧
        ¬ Respects (Relational.comp ρ σ) {true} Set.univ id id := by
  refine ⟨fun x _ => x = true, Eq, {true}, ?_⟩
  simp [Organization.Lift.Cov, Respects, Relational.comp]

/-- Whole meanings supplied separately for two presentations are compared only at the whole values both realize. -/
theorem fibre_respects_iff {M' W : Type} (v : M → W) (v' : M' → W) (Γ : Set M) (Γ' : Set M') (qw qw' : W → A) :
    Respects (fibre v v') Γ Γ' (qw ∘ v) (qw' ∘ v') ↔ Set.EqOn qw qw' (v '' Γ ∩ v' '' Γ') := by
  constructor
  · rintro h _ ⟨⟨x, hx, rfl⟩, y, hy, e⟩
    simpa [e] using h x hx y hy e.symm
  · intro h x hx y hy e
    simpa [show v x = v' y from e] using h ⟨⟨x, hx, rfl⟩, y, hy, e.symm⟩

end Cascade.Correspondence.Transfer.PresentationTransport
