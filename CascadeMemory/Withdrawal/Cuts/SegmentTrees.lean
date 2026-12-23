import CascadeMemory.Withdrawal.Cuts.Composition
import Mathlib.Data.Set.Finite.Lattice

/-!
# Admission on trees of cuts

A whole on a tree of segments is a choice of one witness at every node that matches along the edges, and it violates what
its witnesses violate. The withdrawals admitting a value at the root are computed node by node from those of the
subtrees (`mem_message_node`), so a branch acts on the rest only through one family of withdrawals for each value at its
attachment. When every withdrawal admitting a value at the root of a subtree contains a minimal one, the minimal
withdrawals are computed from those of the subtrees too (`minSet_message_node`). This holds when every whole violates
finitely many requirements (`exists_minSet_message_of_finite`), for instance when each node has finitely many children
and each witness finitely many violations (`finite_wholes_node`, applied node by node). With infinitely many children,
finite violations at each witness do not suffice. Paths are treated in `pathMat_eq_chainMat`.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Cuts.Composition

open Set

/-- A tree of segments. A witness `x` at a node has the value `inp x` toward the parent, the value `out i x` toward the
`i`-th child and the violations `viol x`. A requirement on an edge is placed at the child, whose witnesses can record the
parent's value in `inp`. -/
inductive SegmentTree (T C : Type) : Type 1
  | node {X ι : Type} (inp : X → T) (viol : X → Set C) (out : ι → X → T) (kids : ι → SegmentTree T C) : SegmentTree T C

namespace SegmentTree

variable {T C : Type}

/-- The wholes of a tree, as a side: families of witnesses that match along every edge, with the value toward the
parent of the root and the union of the violations. -/
def wholes : SegmentTree T C → Σ W : Type, (W → T) × (W → Set C)
  | node (X := X) inp viol out kids =>
    ⟨{w : X × ∀ i, (wholes (kids i)).1 // ∀ i, out i w.1 = (wholes (kids i)).2.1 (w.2 i)},
      fun w => inp w.1.1, fun w => viol w.1.1 ∪ ⋃ i, (wholes (kids i)).2.2 (w.1.2 i)⟩

/-- The withdrawals under which some whole on the tree has the value `t` at the root. -/
def message (S : SegmentTree T C) (t : T) : Set (Set C) :=
  {D | AdmS S.wholes.2.1 (fun _ => ()) S.wholes.2.2 t () D}

variable {X ι : Type} {inp : X → T} {viol : X → Set C} {out : ι → X → T} {kids : ι → SegmentTree T C}

theorem mem_message_node {t : T} {D : Set C} :
    D ∈ (node inp viol out kids).message t ↔
      ∃ x, inp x = t ∧ viol x ⊆ D ∧ ∀ i, D ∈ (kids i).message (out i x) := by
  constructor
  · rintro ⟨⟨⟨x, w⟩, hw⟩, ht, -, hD⟩
    exact ⟨x, ht, subset_union_left.trans hD, fun i =>
      ⟨w i, (hw i).symm, rfl, (subset_iUnion _ i).trans (subset_union_right.trans hD)⟩⟩
  · rintro ⟨x, ht, hx, h⟩
    choose w hw _ hD using h
    exact ⟨⟨⟨x, w⟩, fun i => (hw i).symm⟩, ht, rfl, union_subset hx (iUnion_subset hD)⟩

theorem finite_wholes_node [Finite ι] (hv : ∀ x, (viol x).Finite) (hk : ∀ i w, ((kids i).wholes.2.2 w).Finite)
    (w : (node inp viol out kids).wholes.1) : ((node inp viol out kids).wholes.2.2 w).Finite :=
  (hv _).union (finite_iUnion fun i => hk i _)

theorem exists_minSet_message_of_finite {S : SegmentTree T C} (h : ∀ w, (S.wholes.2.2 w).Finite) {t : T} {D : Set C}
    (hD : D ∈ S.message t) : ∃ B ∈ minSet (S.message t), B ⊆ D := by
  obtain ⟨w, hw, -, hwD⟩ := hD
  obtain ⟨B, hB, h⟩ := exists_minSet_subset (F := S.message t) ⟨w, hw, rfl, subset_rfl⟩ (h w)
  exact ⟨B, hB, h.trans hwD⟩

theorem minSet_message_node (t : T)
    (h : ∀ i s, ∀ D ∈ (kids i).message s, ∃ B ∈ minSet ((kids i).message s), B ⊆ D) :
    minSet ((node inp viol out kids).message t) =
      minSet {D | ∃ x, inp x = t ∧ ∃ B : ι → Set C, (∀ i, B i ∈ minSet ((kids i).message (out i x))) ∧
        viol x ∪ ⋃ i, B i = D} := by
  rw [← minSet_generated {D | ∃ x, _}]
  congr 1
  ext D
  rw [mem_message_node]
  constructor
  · rintro ⟨x, ht, hx, hk⟩
    choose B hB hBD using fun i => h i _ D (hk i)
    exact ⟨_, ⟨x, ht, B, hB, rfl⟩, union_subset hx (iUnion_subset hBD)⟩
  · rintro ⟨_, ⟨x, ht, B, hB, rfl⟩, hD⟩
    exact ⟨x, ht, subset_union_left.trans hD, fun i =>
      admS_mono _ _ _ _ _ ((subset_iUnion B i).trans (subset_union_right.trans hD)) (hB i).1⟩

end SegmentTree

end Cascade.Withdrawal.Cuts.Composition
