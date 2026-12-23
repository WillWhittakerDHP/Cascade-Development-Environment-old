import Organization.Supplier

/-!
# Descendants and organization queries on cyclic presentations

A fuelled search over `n` blobs finds nothing more after `n` rounds.  So the computed descendant list is the transitive
closure of containment on every presentation, cyclic or not (`mem_desc`), the decider of every organization decides its
supplier (`Cascade.FinHigraph.Descendants.decider_decides`), and a verdict of the search stage is the semantic verdict
(`runPolar_sound`).  The acyclicity hypothesis of `Cascade.FinHigraph.mem_desc_iff` and `Cascade.Org.decider_decides`
is sufficient, not necessary.
-/

set_option autoImplicit false

namespace Cascade.FinHigraph.Descendants
open Cascade.Reference

theorem fuel_of_card_le {V : Type*} [Fintype V] {f : ℕ → V → Prop} {base : V → Prop} {r : V → V → Prop}
    (h0 : ∀ x, ¬ f 0 x) (hs : ∀ k x, f (k + 1) x ↔ base x ∨ ∃ y, r x y ∧ f k y) {k m : ℕ} {x : V}
    (h : f k x) (hm : Fintype.card V ≤ m) : f m x := by
  classical
  let S k := Finset.univ.filter (f k)
  have step k : S k ⊆ S (k + 1) := by
    induction k with
    | zero => simp [S, Finset.subset_iff, h0]
    | succ k ih =>
      simp only [S, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and] at ih ⊢
      exact fun x hx => (hs _ x).2 (((hs _ x).1 hx).imp_right fun ⟨y, hy, h⟩ => ⟨y, hy, ih h⟩)
  have mono := monotone_nat_of_le_succ step
  have stab m (e : (S m).card = (S (m + 1)).card) : (S (m + 1)).card = (S (m + 2)).card := by
    have e := Finset.eq_of_subset_of_card_le (step m) e.ge
    congr 1; ext x
    have this y : f m y ↔ f (m + 1) y := by simpa [S] using Finset.ext_iff.1 e y
    simp only [S, Finset.mem_filter, hs (m + 1) x, ← this, ← hs m x]
  have e := Nat.stabilises_of_monotone (fun _ _ h => Finset.card_le_card (mono h)) (fun m => (S m).card_le_univ) stab
    (le_max_right k _)
  have hx := mono (le_max_left k (Fintype.card V)) (show x ∈ S k by simpa [S] using h)
  rw [← Finset.eq_of_subset_of_card_le (mono (le_max_right k _)) e.le] at hx
  simpa [S] using mono hm hx

variable {n : ℕ} (H : FinHigraph n)

theorem mem_desc {x y : Fin n} : y ∈ H.desc x ↔ H.SubPlus x y := by
  refine ⟨H.subPlus_of_mem_descF n, fun h => ?_⟩
  suffices ∃ k, y ∈ H.descF k x by
    obtain ⟨k, hk⟩ := this
    exact fuel_of_card_le (f := fun k x => y ∈ H.descF k x) (base := fun x => H.SubRel x y) (r := H.SubRel)
      (by simp [descF]) (by simp [descF, SubRel]) hk (Fintype.card_fin n).le
  induction h using Relation.TransGen.head_induction_on with
  | single h => exact ⟨1, by simpa [descF] using show y ∈ H.sub _ from h⟩
  | head h _ ih => exact ih.imp' (· + 1) fun k hk => by simpa [descF] using .inr ⟨_, h, hk⟩

theorem mem_cons_desc {x y : Fin n} : y ∈ x :: H.desc x ↔ H.SubStar x y := by
  rw [List.mem_cons, mem_desc, SubStar, Relation.reflTransGen_iff_eq_or_transGen, SubPlus]

variable (O : Org)

theorem mem_constSet {x : Fin O.n} {b : ℕ} : b ∈ O.constSet x ↔ ConstituentOf O.H O.μ x b := by
  simp only [Org.constSet, List.mem_flatMap, List.mem_filter, mem_cons_desc, List.isEmpty_iff, ConstituentOf, and_assoc]

theorem memAtom_iff {x : Fin O.n} {b : ℕ} : O.memAtom x b = true ↔ OrdMeans O.H O.μ x (.atom b) := by
  have hs k x : O.memAtomF (k + 1) x b = true ↔ (O.H.sub x = [] ∧ b ∈ O.μ x) ∨
      ∃ y, (O.H.sub x ≠ [] ∧ O.H.partitioned x = false ∧ y ∈ O.H.sub x) ∧ O.memAtomF k y b = true := by
    by_cases h : O.H.sub x = [] <;> cases hp : O.H.partitioned x <;> simp [Org.memAtomF, h, hp]
  have sound k : ∀ x, O.memAtomF k x b = true → OrdMeans O.H O.μ x (.atom b) := by
    induction k with
    | zero => simp [Org.memAtomF]
    | succ k ih =>
      intro x h
      obtain ⟨h, hb⟩ | ⟨y, ⟨h, hp, hy⟩, hb⟩ := (hs k x).1 h
      exacts [.atom h hb, .union h hp hy (ih y hb)]
  have complete : ∀ {x v}, OrdMeans O.H O.μ x v → v = .atom b → ∃ k, O.memAtomF k x b = true := by
    intro x v h
    induction h using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
    | atom h hb => rintro ⟨⟩; exact ⟨1, (hs 0 _).2 (.inl ⟨h, hb⟩)⟩
    | union h hp hy _ ih => exact fun e => (ih e).imp' (· + 1) fun k hk => (hs k _).2 (.inr ⟨_, ⟨h, hp, hy⟩, hk⟩)
    | prod => rintro ⟨⟩
    | nil | cons => trivial
  refine ⟨sound _ x, fun h => ?_⟩
  obtain ⟨k, hk⟩ := complete h rfl
  exact fuel_of_card_le (f := fun k x => O.memAtomF k x b = true) (by simp [Org.memAtomF]) hs hk (by simp)

theorem mem_reachSet {Y : Fin O.n} {ℓ b : ℕ} : b ∈ O.reachSet Y ℓ ↔ ∃ y a : Fin O.n, O.H.sub y = [] ∧ b ∈ O.μ y ∧
    O.H.SubStar a y ∧ ∃ k ≤ ℓ, O.H.Walk k a Y := by
  simp only [Org.reachSet, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, List.isEmpty_iff,
    reachWithin_iff, mem_cons_desc]
  exact exists_congr fun y => ⟨fun ⟨⟨⟨a, hr, hs⟩, hy⟩, hb⟩ => ⟨a, hy, hb, hs, hr⟩,
    fun ⟨a, hy, hb, hs, hr⟩ => ⟨⟨⟨a, hr, hs⟩, hy⟩, hb⟩⟩

theorem decider_decides : O.decider.Decides O.atoms := by
  rintro (X | X | ⟨X, c⟩ | ⟨X, l⟩) b <;> by_cases hX : X < O.n <;>
    simp [Org.decider, Org.atoms, Atoms.holds, Org.blob?, Org.compMember, hX, mem_constSet, memAtom_iff,
      mem_reachSet]

theorem runPolar_sound {I : Input} {q : Question} {budget : Option ℕ} {v : Verdict}
    (h : (Reference.runPolar I q budget).1 = .verdict v) : v = semanticAnswer I q := by
  rw [Organization.Supplier.runPolar_eq] at h
  exact (Supplied.runPolar_sound _ _ (decider_decides I.org) q budget v h).trans
    (Organization.Atoms.semanticAnswer_eq I q).symm

end Cascade.FinHigraph.Descendants
