import CascadeMemory.Organization.Redescription.MultiSection
import Organization.Redescription.WithoutSection

/-!
# Joint conservativity without a section choosing one holder: the bipartite split

Coarse: one open, settled holder `2`, the presentation `Form.Pres.OneHolder.P`.  Fine `Pf`: `2`
becomes a closed whole of two open parts `5`, `6` (existence unsettled), with the exclusions `(5,5)`
and `(6,6)`: no connection runs inside a part, and only connections across the parts are licensed at `2`'s
leaves (`lic_table`).

* `K` is a coarsening.
* It has no `MultiSection` with one holder for each coarse one (`no_single`), hence no section (`no_section`): such a
  choice picks one fine holder for `2` and licenses a connection between it and itself.
* It has one that chooses both `5` and `6` for `2` (`multiSection`), so it is jointly conservative
  (`jointConservative`).
* The *bipartite double cover* of a structure (`cover`) has the leaves `2a` and `2a+1` for each leaf `a` and the
  connections `(2a, 2c+1)` and `(2a+1, 2c)` for each connection `(a,c)`.  It answers every route question as the
  structure does, for any presentation (`ans_cover`).
* The lift of the coarse triangle `Gtri` agrees with it on every route question (`triangle_lifts`).
-/

namespace Cascade.Organization.Redescription.BipartiteSplit
open _root_.Form _root_.Form.Pres Organization.Redescription.Gen Organization.Redescription.Joint
open Cascade.Agreement
open _root_.Organization.Redescription (cmap)

/-! The redescription on referents, `5, 6 ↦ 2`, is `Organization.Redescription.cmap`. -/

/-- Fine: `2` is a closed whole of the open parts `5`, `6`; no connection inside a part. -/
def Pf : Pres := ⟨[2, 5, 6], [(5, 2), (6, 2)], [5, 6], [], [5, 6], [], [], [(5, 5), (6, 6)]⟩

theorem wd : OneHolder.P.wellDeclared = true ∧ Pf.wellDeclared = «true» := by decide

def K : Coarsening Pf OneHolder.P := Coarsening.ofCheck cmap (by decide)

theorem Pf_holder {o : Nat} (h : Pf.isHolder o = true) : o = 5 ∨ o = 6 := by
  have hm := Pf.mem_refs_of_isHolder h
  simp only [Pf, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact absurd h (by decide)
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem lic_table : Pf.lic (some 5) (some 5) = false ∧ Pf.lic (some 6) (some 6) = false ∧
    Pf.lic (some 5) (some 6) = true ∧ Pf.lic (some 6) (some 5) = true ∧
    OneHolder.P.lic (some 2) (some 2) = «true» := by decide

/-! ## No section with one holder for each -/

theorem no_single (sec : Nat → Nat) (extras : List Nat) : ¬ MultiSection K (fun o => [sec o]) extras := fun M => by
  have h := (M.chosen 2 (by decide)).2 (sec 2) (by simp)
  have l := M.lic (some 2) (by decide) (some 2) (by decide) (by decide) (some (sec 2)) (by simp [over])
  rcases Pf_holder h.1 with e | e <;>
    simp only [over, List.map_cons, List.map_nil, List.mem_singleton, exists_eq_left, e] at l <;>
    exact absurd l (by decide)

theorem no_section : Section K → False := fun S => no_single _ _ (.ofSection S)

/-! ## The bipartite double cover -/

/-- The bipartite double cover of a structure (owners read at `b / 2`). -/
def cover (G : Comp) : Comp :=
  ⟨G.leaves.flatMap (fun a => [2 * a, 2 * a + 1]), fun b => G.owner (b / 2),
    G.E.flatMap (fun e => [(2 * e.1, 2 * e.2 + 1), (2 * e.1 + 1, 2 * e.2)])⟩

theorem mem_cover_leaves {G : Comp} {b : Nat} : b ∈ (cover G).leaves ↔ b / 2 ∈ G.leaves := by
  simp only [cover, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨a, ha, h | h⟩ <;> (subst h; rwa [show _ / 2 = a by omega])
  · intro h
    refine ⟨b / 2, h, ?_⟩
    omega

theorem cover_edges {G : Comp} (hE : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) :
    ∀ f ∈ (cover G).E, f.1 ∈ (cover G).leaves ∧ f.2 ∈ (cover G).leaves := by
  intro f hf
  simp only [cover, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hf
  obtain ⟨e, he, h | h⟩ := hf <;> subst h <;>
    exact ⟨mem_cover_leaves.2 (by rw [show _ / 2 = e.1 by omega]; exact (hE e he).1),
      mem_cover_leaves.2 (by rw [show _ / 2 = e.2 by omega]; exact (hE e he).2)⟩

theorem cover_proj {G : Comp} {f : Edge} (hf : f ∈ (cover G).E) : (f.1 / 2, f.2 / 2) ∈ G.E := by
  simp only [cover, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hf
  obtain ⟨e, he, h | h⟩ := hf <;> subst h
  · show (2 * e.1 / 2, (2 * e.2 + 1) / 2) ∈ G.E
    rw [show 2 * e.1 / 2 = e.1 by omega, show (2 * e.2 + 1) / 2 = e.2 by omega]; exact he
  · show ((2 * e.1 + 1) / 2, 2 * e.2 / 2) ∈ G.E
    rw [show 2 * e.2 / 2 = e.2 by omega, show (2 * e.1 + 1) / 2 = e.1 by omega]; exact he

theorem walk_lift {G : Comp} : ∀ {k a c : Nat}, Walk G.E k a c →
    ∀ i, i < 2 → ∃ j, j < 2 ∧ Walk (cover G).E k (2 * a + i) (2 * c + j) := by
  intro k a c w
  induction w with
  | nil a => intro i hi; exact ⟨i, hi, .nil _⟩
  | @cons k a m c he _ ih =>
    intro i hi
    obtain ⟨j, hj, w'⟩ := ih (1 - i) (by omega)
    refine ⟨j, hj, .cons ?_ w'⟩
    simp only [cover, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨(a, m), he, ?_⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · left; simp
    · right; simp

theorem ans_cover (P : Pres) (G : Comp) (S T : List Nat) (ℓ : Nat) :
    P.Ans (cover G) S T ℓ ↔ P.Ans G S T ℓ := by
  refine ans_iff_of_walk_lift P (· / 2) (fun e he => cover_proj he) (fun _ _ => ⟨rfl, rfl⟩) (fun k a c _ w => ?_) S T ℓ
  obtain ⟨j, hj, w'⟩ := walk_lift w 0 (by omega)
  exact ⟨2 * a + 0, 2 * c + j, by omega, by omega, w'⟩

/-! ## Joint conservativity -/

theorem multiSection : MultiSection K (fun _ => [5, 6]) [] := by decide

theorem jointConservative : JointConservative K := multiSection.jointConservative

theorem joint_without_single :
    JointConservative K ∧ ∀ (sec : Nat → Nat) (extras : List Nat), ¬ MultiSection K (fun o => [sec o]) extras :=
  ⟨jointConservative, no_single⟩

/-! ## A triangle -/

/-- A coarse triangle inside `2`. -/
def Gtri : Comp :=
  ⟨[1, 2, 3], fun a => if a = 1 ∨ a = 2 ∨ a = 3 then some 2 else none, [(1, 2), (2, 3), (3, 1)]⟩

theorem Gtri_completes : OneHolder.P.Completes Gtri :=
  (OneHolder.P.completesB_iff Gtri).1 (by decide)

theorem triangle_lifts :
    Agree (routeObs OneHolder.P) (K.coarsen (MultiSection.lift Pf (fun _ => [5, 6]) [] Gtri)) Gtri :=
  multiSection.lift_agree Gtri_completes

end Cascade.Organization.Redescription.BipartiteSplit
