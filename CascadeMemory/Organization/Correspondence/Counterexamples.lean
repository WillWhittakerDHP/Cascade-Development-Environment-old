import Organization.Correspondence
import Organization.Indispensable
import Organization.Integrated
import Cascade.Assembly
import Organization.Incidence
import CascadeMemory.Organization.Correspondence.AssemblyOrder
import CascadeMemory.Organization.Correspondence.CoParticipation

open Cascade.Organization.Correspondence.AssemblyOrder (BinX Exact3 push2 tH Δ)
open Cascade.Organization.Correspondence.CoParticipation (Trans' trans_of_difunctional)


/-!
# Co-participation in overlapping zones, and assembly orders that disagree

* `SeamZones.shareW_K_eq`, `zoneK_shareW_not_trans`: for the landing compatibilities of
  `Organization.Indispensable.OverlappingZones` and of `Organization.Integrated`, co-participation is not transitive,
  so neither is difunctional.
* `Exact3NotBinary.exact3_not_binX_nondeg`: three-factor exactness without exactness at the first junction, with both
  families and the composite nonempty.
* `DiagonalTransport.tH_diag`: the transport of a family's diagonal is overlap of coarse elements, which is a diagonal
  for every family iff the correspondence is functional (`DiagonalTransport.tH_diag_eq_iff_functional`).
-/

namespace Cascade.Organization.Correspondence.Counterexamples
open Cascade.Relational _root_.Organization.Incidence _root_.Organization.Correspondence Cascade.Assembly


/-! ## The compatibility `K` and `inZone` have the same co-participation -/
namespace SeamZones
open Organization.Indispensable.OverlappingZones

theorem shareW_K_eq (a a' : Por) :
    ShareW K a a' ↔ ShareW (fun x z => inZone x z = true) a a' := by
  constructor
  · rintro ⟨⟨z₁, z₂⟩, ⟨h1, _⟩, ⟨h1', _⟩⟩; exact ⟨z₁, h1, h1'⟩
  · rintro ⟨z, h, h'⟩; exact ⟨(z, z), ⟨h, h⟩, ⟨h', h'⟩⟩

/-- `Organization.Indispensable.OverlappingZones.not_difunctional` from the co-participation of `inZone`, which is not
transitive. -/
example : ¬ Difunctional K := by
  intro hd
  have ht := trans_of_difunctional hd
  have h01 : ShareW K 0 1 := (shareW_K_eq 0 1).2 ⟨0, by decide, by decide⟩
  have h12 : ShareW K 1 2 := (shareW_K_eq 1 2).2 ⟨1, by decide, by decide⟩
  obtain ⟨z, h1, h2⟩ := (shareW_K_eq 0 2).1 (ht _ _ _ h01 h12)
  revert z h1 h2; decide

end SeamZones

theorem zoneK_shareW_not_trans : ¬ Trans' (ShareW Organization.Integrated.zoneK) := by
  intro ht
  have h01 : ShareW Organization.Integrated.zoneK 0 1 :=
    ⟨0, Or.inl ⟨rfl, Or.inl rfl⟩, Or.inl ⟨rfl, Or.inr rfl⟩⟩
  have h12 : ShareW Organization.Integrated.zoneK 1 2 :=
    ⟨1, Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩), Or.inr (Or.inl ⟨rfl, Or.inr (by decide)⟩)⟩
  obtain ⟨z, h1, h2⟩ := ht _ _ _ h01 h12
  simp [Organization.Integrated.zoneK] at h1 h2
  omega

/-! ## Three-factor exactness without binary exactness, with nonempty families -/
namespace Exact3NotBinary


def f : Bool → Unit := fun _ => ()
def g : Bool → Bool := id
def Γ₁ : Set Bool := {false}
def Γ₂ : Set Bool := {false}
def K : Bool → Bool → Prop := fun x y => x = y

theorem exact3_not_binX_nondeg :
    Exact3 f g Γ₁ Γ₂ K ∧ ¬ BinX f g Γ₁ K ∧
      comp (comp (push2 f f (Δ Γ₁)) (push2 f g K)) (push2 g g (Δ Γ₂)) () «false» := by
  refine ⟨?_, ?_, ?_⟩
  · intro x' y' hc
    obtain ⟨m, -, hS⟩ := hc
    obtain ⟨c, d, hc, hd, hcΓ, hcd⟩ := hS
    have hc0 : c = «false» := hcΓ
    have hy' : y' = «false» := by
      rw [← hd, ← hcd, hc0]; rfl
    subst hy'
    exact ⟨false, false, rfl, rfl, false, ⟨false, ⟨rfl, rfl⟩, rfl⟩, ⟨rfl, rfl⟩⟩
  · intro h
    obtain ⟨a, b, -, hb, hcomp⟩ :=
      h () true ⟨(), ⟨false, false, rfl, rfl, rfl, rfl⟩, ⟨true, true, rfl, rfl, rfl⟩⟩
    obtain ⟨n, ⟨hn, e⟩, hk⟩ := hcomp
    have hn' : a = «false» := hn
    have hb' : b = «true» := hb
    have hk' : n = b := hk
    rw [← e, hn'] at hk'
    rw [hb'] at hk'
    exact absurd hk' (by decide)
  · exact ⟨false, ⟨(), ⟨false, false, rfl, rfl, rfl, rfl⟩, ⟨false, false, rfl, rfl, rfl⟩⟩,
      ⟨false, false, rfl, rfl, rfl, rfl⟩⟩

end Exact3NotBinary

/-! ## Transport of a diagonal is overlap, not a diagonal -/
namespace DiagonalTransport


theorem tH_diag {X X' : Type} (C : X → X' → Prop) (Γ : Set X) (a b : X') :
    tH C C (Δ Γ) a b ↔ ∃ x ∈ Γ, C x a ∧ C x b := by
  constructor
  · rintro ⟨x, _, ha, hb, hx, rfl⟩; exact ⟨x, hx, ha, hb⟩
  · rintro ⟨x, hx, ha, hb⟩; exact ⟨x, x, ha, hb, hx, rfl⟩

theorem tH_diag_eq_iff_functional {X X' : Type} (C : X → X' → Prop) :
    (∀ Γ : Set X, ∀ a b, tH C C (Δ Γ) a b ↔ Δ (Organization.Incidence.exImg C Γ) a b) ↔
      ∀ x a b, C x a → C x b → a = b := by
  constructor
  · intro h x a b ha hb
    exact ((h {x} a b).1 ⟨x, x, ha, hb, rfl, rfl⟩).2
  · intro hf Γ a b
    rw [tH_diag]
    constructor
    · rintro ⟨x, hx, ha, hb⟩; exact ⟨⟨x, hx, ha⟩, hf x a b ha hb⟩
    · rintro ⟨⟨x, hx, ha⟩, rfl⟩; exact ⟨x, hx, ha, ha⟩

end DiagonalTransport

end Cascade.Organization.Correspondence.Counterexamples
