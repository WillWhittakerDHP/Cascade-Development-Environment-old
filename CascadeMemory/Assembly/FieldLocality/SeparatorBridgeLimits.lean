import CascadeMemory.Assembly.FieldLocality.SeparatorBridge

/-!
# What the interface values of a join do and do not give

The conclusion of `SeparatorBridge.iface_of_join` does not give amalgamation: on the diagonal of `Bool × Bool` over a
one-point interface the values realized by the family are those realized on both sides (`CutImage.Diag.separation`).
Conversely amalgamation, and with it `FieldEq` for all evidences, holds for the empty family even when two side families
share an interface value (`CutImage.Empty.separation`), so it does not supply the gluing direction of the separator;
that needs the identification of the side families in `Tree.cut_image`.

`iface_of_join_general` is the conclusion for an arbitrary compatibility `K`, which covers the edges of a tree.
-/

open Cascade.Assembly

namespace Cascade.Assembly.FieldLocality.SeparatorBridgeLimits

theorem iface_of_join_general {M X Y I : Type} {Γ : Set M} (ins : M → X) (out : M → Y)
    (ι : X → I) (Γ₁ : Set X) (Γ₂ : Set Y) (K : X → Y → Prop)
    (h : (fun m => (ins m, out m)) '' Γ = join Γ₁ Γ₂ K) (v : I) :
    v ∈ (fun m => ι (ins m)) '' Γ ↔ ∃ x ∈ Γ₁, ∃ y ∈ Γ₂, K x y ∧ ι x = v := by
  constructor
  · rintro ⟨m, hm, rfl⟩
    have hj : (ins m, out m) ∈ join Γ₁ Γ₂ K := h ▸ ⟨m, hm, rfl⟩
    exact ⟨ins m, hj.1, out m, hj.2.1, hj.2.2, rfl⟩
  · rintro ⟨x, hx, y, hy, hk, rfl⟩
    have hj : (x, y) ∈ join Γ₁ Γ₂ K := ⟨hx, hy, hk⟩
    rw [← h] at hj
    obtain ⟨m, hm, he⟩ := hj
    exact ⟨m, hm, by simp only [Prod.mk.injEq] at he; simp [he.1]⟩

end Cascade.Assembly.FieldLocality.SeparatorBridgeLimits
