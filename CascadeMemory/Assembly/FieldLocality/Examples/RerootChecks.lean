import CascadeMemory.Assembly.FieldLocality.Reroot

/-!
# Rerooting a small tree

The relabelling of `Reroot` computed at an inner node, at a leaf below it and at a leaf below the root, and what the
proofs of `Reroot` rest on.
-/

namespace Cascade.Assembly.Reroot.Examples.SmallTree
open Cascade.Assembly Cascade.TreeFamily Assembly CutImage TreeCut Reroot

/-- Root `{0,1}`; child A `{0,1,2}` with `root ≤ A`, which has a leaf child B `{0,1,2}` with `B ≤ A`;
leaf child C `{0,1}` with `root ≠ C`. -/
def B : Forest ℕ := .cons (fun p a => decide (a ≤ p)) [0, 1, 2] .nil .nil
def kidsT : Forest ℕ :=
  .cons (fun p a => decide (p ≤ a)) [0, 1, 2] B (.cons (fun p a => p != a) [0, 1] .nil .nil)
def T : Tree ℕ := ⟨[0, 1], kidsT⟩

theorem sub0 : T.sub [0] = some ⟨[0, 1, 2], B⟩ := rfl
theorem sub00 : T.sub [0, 0] = some ⟨[0, 1, 2], .nil⟩ := rfl
theorem sub1 : T.sub [1] = some ⟨[0, 1], .nil⟩ := rfl

#eval T.joint.length
#eval (T.reroot [0]).joint.length
#eval T.joint.map (rerootAsg [0, 0])

/-- At the inner node A the relabelling round-trips through `Tree.unreroot` on every
assignment, lands in the rerooted family, the two families have equal size, and `asgAt s [0]` is the
inside half. -/
theorem check0 :
    T.joint.all (fun s => T.unreroot [0] (rerootAsg [0] s) == s &&
        (T.reroot [0]).joint.contains (rerootAsg [0] s) &&
        asgAt s [0] == some (((T.reroot [0]).cut 1).ins (rerootAsg [0] s))) = true ∧
      T.joint.length = (T.reroot [0]).joint.length ∧ T.joint.length = 11 := by
  decide

/-- The same at the leaf B of depth 2, cut after no subtree. -/
theorem check00 :
    T.joint.all (fun s => T.unreroot [0, 0] (rerootAsg [0, 0] s) == s &&
        (T.reroot [0, 0]).joint.contains (rerootAsg [0, 0] s) &&
        asgAt s [0, 0] == some (((T.reroot [0, 0]).cut 0).ins (rerootAsg [0, 0] s))) = true ∧
      T.joint.length = (T.reroot [0, 0]).joint.length := by
  decide

/-- The same at the leaf C of depth 1. -/
theorem check1 :
    T.joint.all (fun s => T.unreroot [1] (rerootAsg [1] s) == s &&
        (T.reroot [1]).joint.contains (rerootAsg [1] s) &&
        asgAt s [1] == some (((T.reroot [1]).cut 0).ins (rerootAsg [1] s))) = true ∧
      T.joint.length = (T.reroot [1]).joint.length := by
  decide

/-- At A, the node cut of `T`'s own family is the fibre product. -/
example : ∃ (c' : ℕ → ℕ → Bool) (t' : Tree ℕ),
    (T.reroot [0]).kids = B.append (.cons c' t'.vals t'.kids .nil) ∧
    (fun s => (((T.reroot [0]).cut 1).ins (rerootAsg [0] s),
        ((T.reroot [0]).cut 1).out (rerootAsg [0] s))) '' {s | T.Fits s} =
      join {x | (⟨[0, 1, 2], B⟩ : Tree ℕ).Fits x}
        {y | (⟨[0, 1, 2], .cons c' t'.vals t'.kids .nil⟩ : Tree ℕ).Fits y} (fun x y => x.1 = y.1) :=
  node_cut_image T sub0 (List.cons_ne_nil _ _)

/-- C has no values, so both families are empty. -/
def T₀ : Tree ℕ :=
  ⟨[0, 1], .cons (fun p a => decide (p ≤ a)) [0, 1, 2] B (.cons (fun _ _ => true) [] .nil .nil)⟩

theorem check_empty : T₀.joint = [] ∧ (T₀.reroot [0]).joint = [] := by decide

theorem feasible_T : T.feasible = [0, 1] := by decide

end Cascade.Assembly.Reroot.Examples.SmallTree

/-! ## What the proofs of `Reroot` rest on -/

#avoids Cascade.Assembly.Reroot.sep_fits_peel Cascade.TreeFamily.Tree.separator
  Cascade.TreeFamily.Forest.msgs_eq_trees Cascade.TreeFamily.Forest.admits_msgs_iff
  Cascade.TreeFamily.Tree.mem_feasible Cascade.TreeFamily.Tree.separator_fits
  Cascade.TreeFamily.Forest.exists_fits_iff
#avoids Cascade.Assembly.Reroot.amalg_own Cascade.TreeFamily.Tree.amalg_cut Cascade.TreeFamily.Tree.amalg_at
  Cascade.TreeFamily.Tree.fieldEq_cut
#rests_on Cascade.Assembly.Reroot.amalg_own Cascade.TreeFamily.Tree.cut_image Cascade.Assembly.TreeCut.cut_image_at
#avoids Cascade.Assembly.Reroot.node_cut_image Cascade.TreeFamily.Tree.amalg_cut Cascade.TreeFamily.Tree.amalg_at
#rests_on Cascade.TreeFamily.Tree.separator Cascade.TreeFamily.Forest.msgs_eq_trees
#rests_on Cascade.TreeFamily.Tree.mem_feasible Cascade.TreeFamily.Forest.admits_msgs_iff

#print axioms Cascade.Assembly.Reroot.rerootEquiv
#print axioms Cascade.Assembly.Reroot.image_rerootAsg
#print axioms Cascade.Assembly.Reroot.asgAt_rerootAsg
#print axioms Cascade.Assembly.Reroot.valAt_rerootAsg
#print axioms Cascade.Assembly.Reroot.node_cut_image
#print axioms Cascade.Assembly.Reroot.amalg_own
#print axioms Cascade.Assembly.Reroot.amalg_own_plain
#print axioms Cascade.Assembly.Reroot.sep_fits_peel
#print axioms Cascade.TreeFamily.Tree.separator
#print axioms Cascade.Assembly.Reroot.edge_cut_iff_node_cut
#print axioms Cascade.Assembly.Reroot.node_pair_is_cut
#print axioms Cascade.Assembly.Reroot.Examples.SmallTree.check0
