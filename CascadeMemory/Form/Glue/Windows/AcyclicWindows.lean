import CascadeMemory.Agreement.Rejoining.RealizationCriteria
import CascadeMemory.Histories.JointReturns.PrefixClosedRecords

/-!
# Finitely many windows on the full product glue exactly when they are acyclic

Take the full product of values, with at least two values at every place.  Finitely many windows glue exactly when
they can be ordered with running intersection (`glue_univ_iff`).  The full product satisfies the join dependency for
any windows, so without such an order it is a class with the join dependency that does not glue.  Two values at each
place are enough, whichever they are.  A smaller class can glue without the order
(`JoinDependency.Examples.NoRunningIntersection.diag_glue`).  Running intersection does not make a class determined by
its windows: that is the join dependency, a condition on the class.  For the labellings of a tree and the two halves of
a cut at a node, `TreeFamily.Tree.cut_image` supplies it.

For the converse mark one value at each place of a `Ring`, and forbid each window that sees what `o k` sees of it to
have its only mark at `c k`.  Such readings agree on overlaps, but one with its only mark at `c t` comes from no whole.
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.AcyclicWindows

open JoinDependency Histories.JointReturns.PossibleRecords

variable {P ι : Type} {V : P → Type} {U : ι → Set P}

theorem not_glue_of_ring [∀ p, Nontrivial (V p)] {K : Type} {c : K → P} {o : K → ι} {s t : K}
    (hr : Ring (fun i p => p ∈ U i) c o s t) : ¬ Glue (V := V) Set.univ U := by
  classical
  intro hglue
  choose mark blank hmb using fun p => exists_pair_ne (V p)
  let C : K → ι → Prop := fun k i => Covers (fun i p => p ∈ U i) c (o k) i
  let e : ∀ i, Set (∀ p : U i, V p) := fun i =>
    {x | ∀ k, C k i → ¬ ∀ r (h : c r ∈ U i), x ⟨c r, h⟩ = mark (c r) ↔ r = k}
  have attain : LocallyAttainable Set.univ U e := fun i x _ =>
    ⟨fun p => if h : p ∈ U i then x ⟨p, h⟩ else blank p, trivial, funext fun p => by simp [res, p.2]⟩
  have compat : PairwiseCompatible U e := by
    refine Agreement.Rejoining.Factorization.pairwiseCompatible_of_agree fun i j x hx => ?_
    -- keep the reading on `U i` and mark the places of `E` elsewhere
    let y : Set P → ∀ p : U j, V p := fun E p =>
      if h : p.1 ∈ U i then x ⟨p, h⟩ else if p.1 ∈ E then mark p else blank p
    by_cases hb : ∃ k, C k j ∧ c k ∈ U i ∧
        ∀ r (h : c r ∈ U i), c r ∈ U j → (x ⟨c r, h⟩ = mark (c r) ↔ r = k)
    · obtain ⟨k, hk, hki, hm⟩ := hb
      have hi : ¬ C k i := fun hi => hx k hi fun r h => hm r h (hk r (hr.maximal hi r h))
      obtain ⟨r, hjr, hir, hrk, -⟩ := hr.exists_extra hk hki hi
      refine ⟨y {c r}, fun l hl h => hrk ?_, fun p hp _ => by simp [y, hp]⟩
      rw [hr.unique hk hl]
      exact (h r hjr).1 (by simp [y, hir])
    · refine ⟨y ∅, fun k hk h => hb ⟨k, hk, ?_, fun r hir hjr => ?_⟩, fun p hp _ => by simp [y, hp]⟩
      · by_contra hki
        exact hmb (c k) (by simpa [y, hki, eq_comm] using (h k (hk k (hr.sees k))).2 rfl)
      · simpa [y, hir] using h r hjr
  obtain ⟨G, -, hG⟩ := hglue e attain compat
  obtain ⟨g, hg, hgs⟩ : (fun p => if p.1 = c t then mark p else blank p : ∀ p : U (o s), V p) ∈ _ :=
    (hG (o s)).superset fun k hk h => hr.ne (((h t hr.watched).1 (by simp)).trans (hr.distinct hk))
  refine hr.stuck {r | g (c r) = mark (c r)} (fun r hgr => ?_) fun r hor => ?_
  · by_contra hno
    push Not at hno
    exact (hG (o r)).subset ⟨g, hg, rfl⟩ r (fun _ h => h) fun r' h' =>
      ⟨fun h => by_contra fun hne => hno r' h hne h', fun h => h ▸ hgr⟩
  · have := congrFun hgs ⟨c r, hor⟩
    simp only [res] at this
    simp only [Set.mem_ofPred_eq, this]
    by_cases h : r = t
    · simp [h]
    · simp [h, hr.injective.ne h, (hmb (c r)).symm]

theorem glue_univ_iff [Finite ι] [∀ p, Nontrivial (V p)] : Glue (V := V) Set.univ U ↔
    ∃ (n : ℕ) (σ : Fin n ≃ ι), RunningIntersection fun k => U (σ k) := by
  refine ⟨fun h => by_contra fun hno => ?_, fun ⟨n, σ, hσ⟩ e hA hc => ?_⟩
  · obtain ⟨K, c, o, s, t, hr⟩ := exists_ring (A := fun i p => p ∈ U i) hno
    exact not_glue_of_ring hr h
  · obtain ⟨-, h⟩ := realized_canon_univ hσ (fun k => e (σ k)) (fun k => hA (σ k)) fun j k => hc (σ j) (σ k)
    exact ⟨_, Set.subset_univ _, σ.surjective.forall.2 h⟩

end Cascade.Form.Glue.Windows.AcyclicWindows
