import CascadeMemory.Reorganization.Refinement.Directional

/-!
# Examples for the premises on refinements, and composition

Examples in which one of `KeepsChildren`, `KeepsPartitioned`, `KeepsLabels` and `NoNewEdges` fails, the others that the
conclusion uses hold, and an organizational atom about an old bearer changes (`E2_does_work`, `E3_does_work`,
`E4_does_work`, `E5_does_work`; for `NoNewOrthogonality` see `furnace_only_E1_fails`), an instance in which every
premise holds (`furnace_plain_all`), and composition of `ConstituencyCorrespondence` and, for an acyclic source, of
`Refines` (`Refines.comp`).  In `E4_does_work` the labels are shifted by an injective map and a component atom is lost;
with the label in the atom shifted too it is kept (`inComponent_iff_of_relabel`).  Merging the two components of `OC`
into one leaves no bearer in any component, and makes bearer 0 a member (`merge_inComponent_degenerates`).
-/

namespace Cascade.Reorganization.Refinement
open FinHigraph

/-! ## Without `KeepsPartitioned` or `KeepsLabels`: collapsed and shifted labels -/

/-- A partitioned place `0` with atomic components `1` (bearer 0) and `2` (bearer 1). -/
def OC : Org := ⟨3, FinHigraph.mk' 3 [[1, 2], [], []] [[0, 0, 1]] [],
  fun x => match x.val with | 1 => [0] | 2 => [1] | _ => []⟩

/-- The same with one component everywhere (`FinHigraph.collapse`). -/
def OD : Org := ⟨OC.n, OC.H.collapse, OC.μ⟩

/-- The same with component labels shifted by 5 (still partitioned). -/
def OE : Org := ⟨OC.n, { OC.H with comp := fun x y => OC.H.comp x y + 5 }, OC.μ⟩

theorem hcC : OC.H.acyclicCheck = «true» := by decide
theorem hcD : OD.H.acyclicCheck = «true» := by decide
theorem hcE : OE.H.acyclicCheck = «true» := by decide

theorem oldBearer_OC_0 : OldBearer OC 0 := ⟨⟨1, by decide⟩, (OC.mem_constSet hcC _ 0).mp (by decide)⟩

theorem E3_does_work : Refines OC OD id ∧
    NoNewOrthogonality OC OD id (fun _ h => h) ∧ KeepsChildren OC OD id (fun _ h => h) ∧
    ¬ KeepsPartitioned OC OD id (fun _ h => h) ∧ ¬ MemberCorrespondence OC OD id (OldBearer OC) := by
  obtain ⟨hR, h1, h2⟩ := sameParts_premises OC OC.H.collapse rfl
  refine ⟨hR, h1, h2, ?_, ?_⟩
  · intro h
    have := h ⟨0, by decide⟩ (by decide)
    revert this; decide
  · intro h
    have mD : OrdMeans OD.H OD.μ ⟨0, by decide⟩ (.atom 0) := (OD.memAtom_iff hcD _ 0).mp (by decide)
    obtain ⟨_, hm⟩ := (h 0 0 oldBearer_OC_0).mp ⟨by decide, mD⟩
    have := (OC.memAtom_iff hcC ⟨0, by decide⟩ 0).mpr hm
    revert this; decide

theorem E4_does_work : Refines OC OE id ∧
    NoNewOrthogonality OC OE id (fun _ h => h) ∧ KeepsChildren OC OE id (fun _ h => h) ∧
    KeepsPartitioned OC OE id (fun _ h => h) ∧ ¬ KeepsLabels OC OE id (fun _ h => h) ∧
    MemberCorrespondence OC OE id (OldBearer OC) ∧
    ¬ InComponentCorrespondence OC OE id (OldBearer OC) := by
  obtain ⟨hR, h1, h2⟩ := sameParts_premises OC { OC.H with comp := fun x y => OC.H.comp x y + 5 } rfl
  have h3 : KeepsPartitioned OC OE id (fun _ h => h) := by
    intro X hX; fin_cases X
    · decide
    · exact absurd (by decide) hX
    · exact absurd (by decide) hX
  refine ⟨hR, h1, h2, h3, ?_, hR.memberCorrespondence h1 h2 h3, ?_⟩
  · intro h
    have := h ⟨0, by decide⟩ (by decide) ⟨1, by decide⟩ (by decide)
    revert this; decide
  · intro h
    obtain ⟨hp, y, hy, hcy⟩ := (OC.compMember_iff hcC ⟨0, by decide⟩ 0 0).mp (by decide)
    obtain ⟨_, hp', y', hy', hcy'⟩ := (h 0 0 0 oldBearer_OC_0).mpr ⟨by decide, hp, y, hy, hcy⟩
    have := (OE.compMember_iff hcE ⟨0, by decide⟩ 0 0).mpr ⟨hp', y', hy', hcy'⟩
    revert this; decide

theorem merge_inComponent_degenerates :
    OC.compMember ⟨0, by decide⟩ 0 0 = true ∧
    (∀ c b, OD.compMember ⟨0, by decide⟩ c b = false) ∧
    OD.memAtom ⟨0, by decide⟩ 0 = true ∧ OC.memAtom ⟨0, by decide⟩ 0 = «false» := by
  refine ⟨by decide, fun c b => ?_, by decide, by decide⟩
  have hp : OD.H.partitioned ⟨0, by decide⟩ = «false» := by decide
  simp [Org.compMember, hp]

/-! ## Without `NoNewEdges`: a new edge -/

/-- Two atomic places, bearer 0 at place 0 and bearer 1 at place 1, no edges. -/
def OF : Org := ⟨2, FinHigraph.mk' 2 [[], []] [] [], fun x => match x.val with | 0 => [0] | 1 => [1] | _ => []⟩

/-- The same with an edge from place 0 to place 1. -/
def OG : Org := ⟨OF.n, { OF.H with edge := [(⟨0, by decide⟩, ⟨1, by decide⟩)] }, OF.μ⟩

theorem examples_wellFormed : OC.wellFormed = true ∧ OD.wellFormed = true ∧ OE.wellFormed = true ∧
    OF.wellFormed = true ∧ OG.wellFormed = «true» := by decide

theorem hcF : OF.H.acyclicCheck = «true» := by decide
theorem hcG : OG.H.acyclicCheck = «true» := by decide

theorem E5_does_work : Refines OF OG id ∧
    NoNewOrthogonality OF OG id (fun _ h => h) ∧ KeepsChildren OF OG id (fun _ h => h) ∧
    KeepsLabels OF OG id (fun _ h => h) ∧ ¬ NoNewEdges OF OG id (fun _ h => h) ∧
    MemberCorrespondence OF OG id (OldBearer OF) ∧
    InComponentCorrespondence OF OG id (OldBearer OF) ∧
    ¬ ReachCorrespondence OF OG id (OldBearer OF) := by
  obtain ⟨hR, h1, h2⟩ := sameParts_premises OF { OF.H with edge := [(⟨0, by decide⟩, ⟨1, by decide⟩)] } rfl
  have h4 : KeepsLabels OF OG id (fun _ h => h) := by
    intro X hX; fin_cases X <;> exact absurd (by decide) hX
  have hb : OldBearer OF 0 := ⟨⟨0, by decide⟩, (OF.mem_constSet hcF _ 0).mp (by decide)⟩
  refine ⟨hR, h1, h2, h4, ?_, hR.memberCorrespondence h1 h2 (keepsPartitioned_of_keeps h2 h4),
    inComponentCorrespondence_of hR.const hR.out h1 h2 h4, ?_⟩
  · intro h
    obtain ⟨x, y, hxy, _⟩ := (h ⟨0, by decide⟩ ⟨1, by decide⟩).mp (by decide)
    cases hxy
  · intro h
    have r' := (OG.mem_reachSet hcG ⟨1, by decide⟩ 1 0).mp (by decide)
    obtain ⟨_, r⟩ := (h 1 1 0 hb).mp ⟨by decide, r'⟩
    have := (OF.mem_reachSet hcF ⟨1, by decide⟩ 1 0).mpr r
    revert this; decide

/-! ## Without `KeepsChildren`: a new child of an old compound place -/

/-- Place `0` contains a partitioned place `1` with components `2` (bearer 0) and `3` (bearer 1). -/
def OA : Org := ⟨4, FinHigraph.mk' 4 [[1], [2, 3], [], []] [[], [0, 0, 0, 1]] [],
  fun x => match x.val with | 2 => [0] | 3 => [1] | _ => []⟩

/-- `OA` with a new blob `4` that holds bearer 0 and is a part of both the old atomic place `2` and the old compound
place `0`. -/
def OB : Org := ⟨5, FinHigraph.mk' 5 [[1, 4], [2, 3], [4], [], []] [[], [0, 0, 0, 1]] [],
  fun x => match x.val with | 3 => [1] | 4 => [0] | _ => []⟩

theorem hcA : OA.H.acyclicCheck = «true» := by decide
theorem hcB : OB.H.acyclicCheck = «true» := by decide
theorem wfAB : OA.wellFormed = true ∧ OB.wellFormed = «true» := by decide

theorem rangeAB : ∀ X, X < OA.n → keepBlobs 4 5 X < OB.n := by
  intro X hX
  have : X < 4 := hX
  show keepBlobs 4 5 X < 5
  simp [keepBlobs, this]; omega

theorem refinesAB : Refines OA OB (keepBlobs 4 5) := by
  have hout : ∀ X, OA.n ≤ X → OB.n ≤ keepBlobs 4 5 X := by
    intro X hX
    have : 4 ≤ X := hX
    show 5 ≤ keepBlobs 4 5 X
    simp only [keepBlobs, show ¬ X < 4 by omega, ite_false]; omega
  refine ⟨rangeAB, hout, ?_, contain_of_check hcA hcB (by decide),
    cc_of_check (hr := rangeAB) hcA hcB hout [0, 1] (fun b hb => oldBearer_mem hcA [0, 1] (by decide) hb)
      (by decide), ?_⟩
  · intro X Y hX hY h
    have hX' : X < 4 := hX
    have hY' : Y < 4 := hY
    simpa [keepBlobs, hX', hY'] using h
  · intro Y hY
    fin_cases Y
    · exact absurd rfl (hY ⟨0, by decide⟩)
    · exact absurd rfl (hY ⟨1, by decide⟩)
    · exact absurd rfl (hY ⟨2, by decide⟩)
    · exact absurd rfl (hY ⟨3, by decide⟩)
    · exact ⟨⟨2, by decide⟩, by decide, Relation.TransGen.single (by unfold FinHigraph.SubRel gF; decide)⟩

theorem E2_does_work :
    NoNewOrthogonality OA OB (keepBlobs 4 5) rangeAB ∧ KeepsPartitioned OA OB (keepBlobs 4 5) rangeAB ∧
    ¬ KeepsChildren OA OB (keepBlobs 4 5) rangeAB ∧
    ¬ MemberCorrespondence OA OB (keepBlobs 4 5) (OldBearer OA) := by
  refine ⟨noNewOrth_of_check hcB (by decide), ?_, ?_, ?_⟩
  · intro X hX; fin_cases X <;> decide
  · intro h
    have := h ⟨0, by decide⟩ (by decide)
    revert this; decide
  · intro h
    have hb : OldBearer OA 0 := ⟨⟨2, by decide⟩, (OA.mem_constSet hcA _ 0).mp (by decide)⟩
    have mB : OrdMeans OB.H OB.μ ⟨0, by decide⟩ (.atom 0) := (OB.memAtom_iff hcB _ 0).mp (by decide)
    obtain ⟨_, hm⟩ := (h 0 0 hb).mp ⟨by decide, mB⟩
    have := (OA.memAtom_iff hcA ⟨0, by decide⟩ 0).mpr hm
    revert this; decide

/-! ## An instance of every premise: the parts of the furnace without orthogonality -/

theorem keepBlobs_range2 : ∀ X, X < O1.n → keepBlobs 2 6 X < O2.n := by
  intro X hX
  have : X < 2 := hX
  simp [keepBlobs, this, O2]; omega

theorem furnace_plain_all :
    Refines O1 O2 (keepBlobs 2 6) ∧
      NoNewOrthogonality O1 O2 (keepBlobs 2 6) keepBlobs_range2 ∧
      KeepsChildren O1 O2 (keepBlobs 2 6) keepBlobs_range2 ∧
      KeepsLabels O1 O2 (keepBlobs 2 6) keepBlobs_range2 ∧
      NoNewEdges O1 O2 (keepBlobs 2 6) keepBlobs_range2 := by
  have hc1 := O1.acyclic_of_wellFormed furnace_checks.1
  have hc2 := O2.acyclic_of_wellFormed furnace_checks.2.1
  have hout : ∀ X, O1.n ≤ X → O2.n ≤ keepBlobs 2 6 X := by
    intro X hX
    have : 2 ≤ X := hX
    show 6 ≤ keepBlobs 2 6 X
    simp only [keepBlobs, show ¬ X < 2 by omega, ite_false]; omega
  have hR : Refines O1 O2 (keepBlobs 2 6) := by
    refine ⟨keepBlobs_range2, hout, ?_, contain_of_check hc1 hc2 (by decide),
      cc_of_check (hr := keepBlobs_range2) hc1 hc2 hout [0]
        (fun b hb => oldBearer_mem hc1 [0] (by decide) hb) (by decide), ?_⟩
    · intro X Y hX hY h
      have hX' : X < 2 := hX
      have hY' : Y < 2 := hY
      simpa [keepBlobs, hX', hY'] using h
    · intro Y hY
      refine ⟨⟨1, by decide⟩, by decide, ?_⟩
      fin_cases Y
      · exact absurd rfl (hY ⟨0, by decide⟩)
      · exact absurd rfl (hY ⟨1, by decide⟩)
      all_goals exact Relation.TransGen.single (by unfold FinHigraph.SubRel gF; decide)
  refine ⟨hR, noNewOrth_of_check hc2 (by decide), ?_, ?_, ?_⟩
  · intro X hX; fin_cases X
    · decide
    · exact absurd (by decide) hX
  · intro X hX Y hY; fin_cases X
    · fin_cases Y <;> decide
    · exact absurd (by decide) hX
  · intro u v
    constructor
    · intro h; cases h
    · rintro ⟨x, y, h, _⟩; cases h

/-! ## Composition -/

theorem cc_comp {O O' O'' : Org} {g g' : Nat → Nat} {bs : Nat → Prop}
    (h : ConstituencyCorrespondence O O' g bs) (h' : ConstituencyCorrespondence O' O'' g' bs) :
    ConstituencyCorrespondence O O'' (g' ∘ g) bs :=
  fun X b hb => (h' (g X) b hb).trans (h X b hb)

theorem cc_mono {O O' : Org} {g : Nat → Nat} {bs bs' : Nat → Prop}
    (h : ConstituencyCorrespondence O O' g bs) (hs : ∀ b, bs' b → bs b) :
    ConstituencyCorrespondence O O' g bs' :=
  fun X b hb => h X b (hs b hb)

theorem Refines.oldBearer {O O' : Org} {g : Nat → Nat} (hR : Refines O O' g) {b : Nat}
    (hb : OldBearer O b) : OldBearer O' b := by
  obtain ⟨X, hX⟩ := id hb
  exact ⟨gF g hR.range X, (cc_fin hR.const X hb).mpr hX⟩

theorem Refines.comp {O O' O'' : Org} {g g' : Nat → Nat} (hacyc : O.H.acyclicCheck = true)
    (hR : Refines O O' g) (hR' : Refines O' O'' g') : Refines O O'' (g' ∘ g) := by
  have hrange : ∀ X, X < O.n → (g' ∘ g) X < O''.n := fun X h => hR'.range _ (hR.range X h)
  have hgF : ∀ X : Fin O.n, gF (g' ∘ g) hrange X = gF g' hR'.range (gF g hR.range X) := fun _ => rfl
  refine ⟨hrange, fun X h => hR'.out _ (hR.out X h), fun X Y hX hY h =>
    hR.inj X Y hX hY (hR'.inj _ _ (hR.range X hX) (hR.range Y hY) h), fun X Y => ?_,
    cc_comp hR.const (cc_mono hR'.const fun b hb => hR.oldBearer hb), ?_⟩
  · rw [hgF, hgF]
    exact (hR.contain X Y).trans (hR'.contain _ _)
  · intro Y hY
    by_cases hZ : ∃ Z : Fin O'.n, g' Z = Y.val
    · obtain ⟨Z, hZY⟩ := hZ
      have hZnew : ∀ X : Fin O.n, g X ≠ Z.val := fun X hX => hY X (by simp [hX, hZY])
      obtain ⟨X0, hX0, hsub⟩ := hR.newBeneath Z hZnew
      refine ⟨X0, hX0, ?_⟩
      have hstar := (hR'.contain _ _).mp (Relation.TransGen.to_reflTransGen hsub)
      have hYe : Y = gF g' hR'.range Z := Fin.ext hZY.symm
      rw [hgF, hYe]
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hstar with he | ht
      · exfalso
        have := hR'.inj _ _ Z.2 (hR.range X0 X0.2) (congrArg Fin.val he)
        exact hZnew X0 this.symm
      · exact ht
    · have hYnew : ∀ W : Fin O'.n, g' W ≠ Y.val := fun W hW => hZ ⟨W, hW⟩
      obtain ⟨W, hW, hsub⟩ := hR'.newBeneath Y hYnew
      by_cases hWim : ∃ X : Fin O.n, g X = W.val
      · obtain ⟨X, hXW⟩ := hWim
        have hWe : W = gF g hR.range X := Fin.ext hXW.symm
        subst hWe
        refine ⟨X, ?_, by rw [hgF]; exact hsub⟩
        by_contra hne
        obtain ⟨X1, hX1⟩ := List.exists_mem_of_ne_nil _ hne
        have hst : O'.H.SubStar (gF g hR.range X) (gF g hR.range X1) :=
          (hR.contain X X1).mp (Relation.ReflTransGen.single hX1)
        have he := subStar_atomic hW hst
        have hX1X : X1 = X := Fin.ext (hR.inj _ _ X1.2 X.2 (congrArg Fin.val he))
        subst hX1X
        exact O.H.acyclic_of_check hacyc X1 (Relation.TransGen.single hX1)
      · have hWnew : ∀ X : Fin O.n, g X ≠ W.val := fun X hX => hWim ⟨X, hX⟩
        obtain ⟨X0, hX0, hsub0⟩ := hR.newBeneath W hWnew
        refine ⟨X0, hX0, ?_⟩
        rw [hgF]
        exact Relation.TransGen.trans_right
          ((hR'.contain _ _).mp (Relation.TransGen.to_reflTransGen hsub0)) hsub

end Cascade.Reorganization.Refinement
