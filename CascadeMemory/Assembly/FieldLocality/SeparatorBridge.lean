import Cascade.Assembly.JoinTree
import Cascade.TreeFamily

/-!
# Interface values of a join, and feasible root values at a tree cut

* `iface_of_join_general`: if the image of a family under two readouts is the join of two side families along a
  compatibility `K`, the interface values it realizes are those of the compatible pairs.
* `iface_of_join`: when `K` is equality of interface values, they are the values realized on both sides.  A join of this
  kind also gives amalgamation (`CutImage.amalg_of_image_eq_join`), and so the field equations at a tree cut
  (`TreeCut.fieldEq_cut_of_cut_image`).
* `feasible_append_of_cut_image`: the root projection of `Tree.cut_image`.  `Reroot.sep_fits_peel` proves
  the statement of `Tree.separator_fits` from the cut, one subtree at a time.

The conclusion of `iface_of_join` does not give amalgamation: on the diagonal of `Bool × Bool` over a one-point
interface the values realized by the family are those realized on both sides (`CutImage.Diag.separation`).  Conversely
amalgamation, and with it `FieldEq` for all evidences, holds for the empty family even when two side families share an
interface value (`CutImage.Empty.separation`).
-/

namespace Cascade.Assembly.FieldLocality.SeparatorBridge
open Cascade.TreeFamily Cascade.Assembly

variable {α : Type}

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

theorem iface_of_join {M X Y I : Type} {Γ : Set M} (ins : M → X) (out : M → Y) (ι : X → I)
    (κ : Y → I) (Γ₁ : Set X) (Γ₂ : Set Y)
    (h : (fun m => (ins m, out m)) '' Γ = join Γ₁ Γ₂ (fun x y => ι x = κ y)) (v : I) :
    v ∈ (fun m => ι (ins m)) '' Γ ↔ v ∈ ι '' Γ₁ ∧ v ∈ κ '' Γ₂ := by
  rw [iface_of_join_general ins out ι Γ₁ Γ₂ _ h v]
  constructor
  · rintro ⟨x, hx, y, hy, e, rfl⟩; exact ⟨⟨x, hx, rfl⟩, y, hy, e.symm⟩
  · rintro ⟨⟨x, hx, rfl⟩, y, hy, e⟩; exact ⟨x, hx, y, hy, e.symm, rfl⟩

theorem feasible_append_of_cut_image (vals : List α) (F G : Forest α) (a : α) :
    a ∈ (⟨vals, F.append G⟩ : Tree α).feasible ↔
      a ∈ (⟨vals, F⟩ : Tree α).feasible ∧ a ∈ (⟨vals, G⟩ : Tree α).feasible := by
  have hc := Tree.cut_image vals F G
  have key := iface_of_join (Γ := {s | (⟨vals, F.append G⟩ : Tree α).Fits s})
    (Tree.cut ⟨vals, F.append G⟩ F.len).ins (Tree.cut ⟨vals, F.append G⟩ F.len).out
    Prod.fst Prod.fst _ _ hc a
  have e0 : ∀ (T : Tree α), a ∈ T.feasible ↔ a ∈ Prod.fst '' {s | T.Fits s} := by
    intro T
    rw [Tree.mem_feasible]
    constructor
    · rintro ⟨l, hl⟩; exact ⟨(a, l), hl, rfl⟩
    · rintro ⟨⟨a', l⟩, hl, rfl⟩; exact ⟨l, hl⟩
  rw [e0, e0, e0, ← key]
  rfl

end Cascade.Assembly.FieldLocality.SeparatorBridge
