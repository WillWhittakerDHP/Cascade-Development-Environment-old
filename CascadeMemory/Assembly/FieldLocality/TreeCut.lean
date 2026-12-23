import Cascade.Assembly.JoinTree
import CascadeMemory.Assembly.FieldLocality.CutImage

/-!
# Realized halves and independently feasible halves at a tree cut

* `amalg_cut_of_cut_image`, `fieldEq_cut_of_cut_image`: the statements of `Tree.amalg_cut` and `Tree.fieldEq_cut` from
  `Tree.cut_image` through `CutImage`, without `Tree.amalg_cut` or `Tree.fieldEq_cut` (`#avoids`, at the end of the
  file).
* `ins_image_cut`, `out_image_cut`: the realized halves are the feasible halves that the other side admits, from
  `Forest.fits_append` alone.  With `amalg_cut`, `CutImage.image_eq_join_iff` gives `Tree.cut_image` back from them.
* `cut_image_at`: the fibre product at any non-root node after `Tree.reroot`; `amalg_at_of_cut_image_at`,
  `ins_image_at`.
-/

namespace Cascade.Assembly.TreeCut
open Cascade.Assembly Cascade.TreeFamily

variable {α : Type}

/-! ## Amalgamation and the field equation from the fibre product -/

theorem amalg_cut_of_cut_image (vals : List α) (F G : Forest α) :
    Amalg (Tree.cut ⟨vals, F.append G⟩ F.len) :=
  CutImage.amalg_of_image_eq_join _ {x | (⟨vals, F⟩ : Tree α).Fits x} {y | (⟨vals, G⟩ : Tree α).Fits y}
    (Tree.cut_image vals F G)

theorem fieldEq_cut_of_cut_image (vals : List α) (F G : Forest α) (i o : α × Labels α → Prop) :
    FieldEq (Tree.cut ⟨vals, F.append G⟩ F.len) i o :=
  (fieldEq_iff_amalg _).2 (amalg_cut_of_cut_image vals F G) i o

/-! ## The realized halves, from `Forest.fits_append` -/

theorem ins_image_cut (vals : List α) (F G : Forest α) :
    (Tree.cut ⟨vals, F.append G⟩ F.len).ins '' {s | (⟨vals, F.append G⟩ : Tree α).Fits s} =
      {x | x ∈ {x | (⟨vals, F⟩ : Tree α).Fits x} ∧
        ∃ y ∈ {y | (⟨vals, G⟩ : Tree α).Fits y}, x.1 = y.1} := by
  ext ⟨a, l₁⟩
  constructor
  · rintro ⟨⟨a', L⟩, ⟨ha, hL⟩, e⟩
    simp only [Tree.cut, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨h₁, h₂, -⟩ := Forest.fits_append_split hL
    exact ⟨⟨ha, h₁⟩, (a', (L.splitAt F.len).2), ⟨ha, h₂⟩, rfl⟩
  · rintro ⟨⟨ha, h₁⟩, ⟨b, l₂⟩, ⟨-, h₂⟩, e⟩
    change a = b at e
    subst e
    refine ⟨(a, l₁.append l₂), ⟨ha, (Forest.fits_append _ _ _ _).2 ⟨l₁, l₂, rfl, h₁, h₂⟩⟩, ?_⟩
    show (a, ((l₁.append l₂).splitAt F.len).1) = (a, l₁)
    rw [← Forest.len_of_fits _ _ _ h₁, Labels.splitAt_append]

theorem out_image_cut (vals : List α) (F G : Forest α) :
    (Tree.cut ⟨vals, F.append G⟩ F.len).out '' {s | (⟨vals, F.append G⟩ : Tree α).Fits s} =
      {y | y ∈ {y | (⟨vals, G⟩ : Tree α).Fits y} ∧
        ∃ x ∈ {x | (⟨vals, F⟩ : Tree α).Fits x}, x.1 = y.1} := by
  ext ⟨b, l₂⟩
  constructor
  · rintro ⟨⟨a', L⟩, ⟨ha, hL⟩, e⟩
    simp only [Tree.cut, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨h₁, h₂, -⟩ := Forest.fits_append_split hL
    exact ⟨⟨ha, h₂⟩, (a', (L.splitAt F.len).1), ⟨ha, h₁⟩, rfl⟩
  · rintro ⟨⟨hb, h₂⟩, ⟨a, l₁⟩, ⟨-, h₁⟩, e⟩
    change a = b at e
    subst e
    refine ⟨(a, l₁.append l₂), ⟨hb, (Forest.fits_append _ _ _ _).2 ⟨l₁, l₂, rfl, h₁, h₂⟩⟩, ?_⟩
    show (a, ((l₁.append l₂).splitAt F.len).2) = (a, l₂)
    rw [← Forest.len_of_fits _ _ _ h₁, Labels.splitAt_append]

theorem ins_image_cut_iff (vals : List α) (F G : Forest α) (x : α × Labels α) :
    x ∈ (Tree.cut ⟨vals, F.append G⟩ F.len).ins '' {s | (⟨vals, F.append G⟩ : Tree α).Fits s} ↔
      (⟨vals, F⟩ : Tree α).Fits x ∧ ∃ l₂, G.Fits x.1 l₂ := by
  rw [ins_image_cut]
  constructor
  · rintro ⟨hx, y, ⟨-, hy⟩, e⟩; exact ⟨hx, y.2, e ▸ hy⟩
  · rintro ⟨hx, l₂, h₂⟩; exact ⟨hx, (x.1, l₂), ⟨hx.1, h₂⟩, rfl⟩


/-! ## The fibre product at a non-root node -/

/-- Rerooted at a node `u` other than the root, the family's
image under the cut at `u`'s own subtrees is the join, over the node's value, of `u`'s own subtree
family and the family of "the rest of the tree seen from `u`" (a tree with `u`'s values at its root
and one subtree). -/
theorem cut_image_at (T : Tree α) {p : List ℕ} {u : Tree α} (hp : T.sub p = some u) (hne : p ≠ []) :
    ∃ (c' : α → α → Bool) (t' : Tree α),
      (T.reroot p).kids = u.kids.append (.cons c' t'.vals t'.kids .nil) ∧
      (fun s => (((T.reroot p).cut u.kids.len).ins s, ((T.reroot p).cut u.kids.len).out s)) ''
          {s | (T.reroot p).Fits s} =
        join {x | u.Fits x} {y | (⟨u.vals, .cons c' t'.vals t'.kids .nil⟩ : Tree α).Fits y}
          (fun x y => x.1 = y.1) := by
  obtain ⟨c', t', h⟩ := Tree.reroot_kids p T u hne hp
  have hv := Tree.reroot_vals p T u hp
  refine ⟨c', t', h, ?_⟩
  generalize T.reroot p = R at h hv ⊢
  obtain ⟨vals, kids⟩ := R
  simp only at h hv
  subst h; subst hv
  exact Tree.cut_image u.vals u.kids _

/-- `Tree.amalg_at`, without `Tree.amalg_cut`. -/
theorem amalg_at_of_cut_image_at (T : Tree α) {p : List ℕ} {u : Tree α} (hp : T.sub p = some u)
    (hne : p ≠ []) : Amalg ((T.reroot p).cut u.kids.len) := by
  obtain ⟨c', t', -, h⟩ := cut_image_at T hp hne
  exact CutImage.amalg_of_image_eq_join _ _ _ h

/-- The realized inside halves at `u` are the assignments of `u`'s
own subtree whose value at `u` the rest of the tree admits. -/
theorem ins_image_at (T : Tree α) {p : List ℕ} {u : Tree α} (hp : T.sub p = some u) (hne : p ≠ []) :
    ∃ (c' : α → α → Bool) (t' : Tree α),
      (T.reroot p).kids = u.kids.append (.cons c' t'.vals t'.kids .nil) ∧
      ((T.reroot p).cut u.kids.len).ins '' {s | (T.reroot p).Fits s} =
        {x | x ∈ {x | u.Fits x} ∧
          ∃ y ∈ {y | (⟨u.vals, .cons c' t'.vals t'.kids .nil⟩ : Tree α).Fits y}, x.1 = y.1} := by
  obtain ⟨c', t', hk, h⟩ := cut_image_at T hp hne
  exact ⟨c', t', hk, CutImage.ins_image_of_image_eq_join _ _ _ h⟩

/-! ## Tests -/

/-- Realized inside halves, read from the explicit enumeration `Tree.joint` (ties evaluation to the
semantic set through `Tree.mem_joint`). -/
theorem ins_image_eq_joint (T : Tree α) (n : ℕ) :
    (T.cut n).ins '' {s | T.Fits s} = {x | x ∈ T.joint.map (T.cut n).ins} := by
  ext x
  simp only [Set.mem_image, List.mem_map, Tree.mem_joint]
  rfl

namespace Examples.RealizedHalves

/-- Root values `0, 1, 2`; first subtree: one child equal to the root, values `0, 1`; second
subtree: one child equal to the root, values `1, 2`. -/
def F : Forest ℕ := .cons (fun p a => p == a) [0, 1] .nil .nil
def G : Forest ℕ := .cons (fun p a => p == a) [1, 2] .nil .nil
def vals : List ℕ := [0, 1, 2]

theorem inside_feasible :
    (⟨vals, F⟩ : Tree ℕ).joint = [(0, .cons 0 .nil .nil), (1, .cons 1 .nil .nil)] := by
  decide

/-- The outside admits only the root values `1` and `2`. -/
theorem realized_eval :
    (⟨vals, F.append RealizedHalves.G⟩ : Tree ℕ).joint.map
        (Tree.cut ⟨vals, F.append RealizedHalves.G⟩ F.len).ins =
      [(1, .cons 1 .nil .nil)] := by
  decide

theorem realized :
    (Tree.cut ⟨vals, F.append RealizedHalves.G⟩ F.len).ins ''
        {s | (⟨vals, F.append RealizedHalves.G⟩ : Tree ℕ).Fits s} =
      {(1, .cons 1 .nil .nil)} := by
  rw [ins_image_eq_joint, realized_eval]
  ext x; simp

/-- An inside-feasible half need not be realized. -/
theorem feasible_not_realized :
    (⟨vals, F⟩ : Tree ℕ).Fits (0, .cons 0 .nil .nil) ∧
      (0, .cons 0 .nil .nil) ∉
        (Tree.cut ⟨vals, F.append RealizedHalves.G⟩ F.len).ins ''
          {s | (⟨vals, F.append RealizedHalves.G⟩ : Tree ℕ).Fits s} := by
  refine ⟨(Tree.mem_joint _ _).1 (by decide), ?_⟩
  rw [realized]; simp

/-- An outside forest that admits no root value, because its only child has no values: nothing is realized although
the inside is feasible, and the fibre product is empty. -/
def G₀ : Forest ℕ := .cons (fun _ _ => true) [] .nil .nil

theorem boundary_empty :
    (Tree.cut ⟨vals, F.append G₀⟩ F.len).ins '' {s | (⟨vals, F.append G₀⟩ : Tree ℕ).Fits s} = ∅ ∧
      (⟨vals, F⟩ : Tree ℕ).Fits (0, .cons 0 .nil .nil) := by
  refine ⟨?_, (Tree.mem_joint _ _).1 (by decide)⟩
  rw [ins_image_eq_joint]
  have : (⟨vals, F.append G₀⟩ : Tree ℕ).joint = [] := by decide
  rw [this]; ext x; simp

/-- With an empty outside forest every inside-feasible half is realized. -/
theorem boundary_nil (vals' : List α) (F' : Forest α) (x : α × Labels α) :
    x ∈ (Tree.cut ⟨vals', F'.append .nil⟩ F'.len).ins '' {s | (⟨vals', F'.append .nil⟩ : Tree α).Fits s} ↔
      (⟨vals', F'⟩ : Tree α).Fits x := by
  rw [ins_image_cut_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, .nil, trivial⟩⟩

end Examples.RealizedHalves

end Cascade.Assembly.TreeCut

/-! ## What the proofs rest on -/

open Lean in
/-- Every constant reachable from `root` through statements and proof terms. -/
def Cascade.Assembly.TreeCut.reach (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some ci := env.find? n then
      for c in ci.getUsedConstantsAsSet.toList do
        unless seen.contains c do todo := todo.push c
  return seen

open Lean Elab Command in
/-- Checks that neither the statement nor the proof of `root` rests on any of the targets. -/
elab "#avoids " root:ident targets:ident* : command => do
  let r := Cascade.Assembly.TreeCut.reach (← getEnv) root.getId
  for t in targets do
    if (← getEnv).find? t.getId |>.isNone then throwError "unknown constant {t.getId}"
    if r.contains t.getId then throwError "{root.getId} rests on {t.getId}"

open Lean Elab Command in
/-- Checks that `root` rests on each of the targets. -/
elab "#rests_on " root:ident targets:ident* : command => do
  let r := Cascade.Assembly.TreeCut.reach (← getEnv) root.getId
  for t in targets do
    unless r.contains t.getId do throwError "{root.getId} does not rest on {t.getId}"

#avoids Cascade.Assembly.TreeCut.amalg_cut_of_cut_image Cascade.TreeFamily.Tree.amalg_cut
  Cascade.TreeFamily.Tree.fieldEq_cut Cascade.TreeFamily.Tree.amalg_at
#avoids Cascade.Assembly.TreeCut.fieldEq_cut_of_cut_image Cascade.TreeFamily.Tree.amalg_cut
  Cascade.TreeFamily.Tree.fieldEq_cut Cascade.TreeFamily.Tree.amalg_at
#avoids Cascade.Assembly.TreeCut.amalg_at_of_cut_image_at Cascade.TreeFamily.Tree.amalg_cut
  Cascade.TreeFamily.Tree.fieldEq_cut Cascade.TreeFamily.Tree.amalg_at
#avoids Cascade.Assembly.TreeCut.ins_image_cut Cascade.TreeFamily.Tree.amalg_cut Cascade.TreeFamily.Tree.cut_image
#avoids Cascade.TreeFamily.Tree.cut_image Cascade.TreeFamily.Tree.amalg_cut Cascade.TreeFamily.Tree.amalg_at
#rests_on Cascade.TreeFamily.Tree.fieldEq_cut Cascade.TreeFamily.Tree.amalg_cut
#rests_on Cascade.Assembly.TreeCut.amalg_cut_of_cut_image Cascade.TreeFamily.Tree.cut_image

#print axioms Cascade.Assembly.TreeCut.amalg_cut_of_cut_image
#print axioms Cascade.Assembly.TreeCut.fieldEq_cut_of_cut_image
#print axioms Cascade.Assembly.TreeCut.cut_image_at
