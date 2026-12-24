import CascadeMemory.Agreement.Rejoining.RealizationCriteria
import CascadeMemory.Form.Glue.Windows.WeightedReports
import CascadeMemory.Histories.JointReturns.PrefixClosedRecords

/-!
# Finitely many windows on the full product glue exactly when they are acyclic

Take the full product of values, with at least two values at every place.  Finitely many windows glue exactly when
they can be ordered with running intersection (`glue_univ_iff`).  The full product satisfies the join dependency for
any windows, so without such an order it is a class with the join dependency that does not glue.  A smaller class can
glue without the order (`JoinDependency.Examples.NoRunningIntersection.diag_glue`).

**Weights.**  Let the weights come from a commutative monoid, not trivial, in which only `0 + 0` is `0`.  If finitely
supported weights on the windows have a common whole whenever each two of them have one, the windows can be ordered with
running intersection (`exists_order_of_weights`).  Two values at each place are enough.  The converse fails for some of
these monoids and holds for the ordered cancellative ones, such as the natural numbers and the nonnegative rationals or
reals, already when marginals agree on overlaps (`weightsGlue_univ_iff`).

**Sources.**  `Cascade.Form.Glue.Windows.AcyclicWindows.exists_order_of_weights` is Theorem 2 of A. Atserias and P. G.
Kolaitis, *Consistency of Relations over Monoids* (SRC-0325, arXiv 2312.02023v1, p. 9), with values fixed in advance
where the paper lets the attributes take any values.  The paper concludes that the windows are acyclic, which by (a) and
(c) of its Theorem 1 (pp. 8-9) says that they have a running-intersection order.  A monoid without the converse is in
its Proposition 1 (p. 14).  By its Theorem 3 (p. 18), not proved here, the converse holds exactly for the monoids with
the transportation property: any two nonempty finite lists with the same sum are the row sums and the column sums of
some matrix.

`Cascade.Form.Glue.Windows.AcyclicWindows.glue_univ_iff` is the equivalence of (c) and (e) in Theorem 1 of SRC-0176
(arXiv 2012.12126v1, pp. 10-11), with values fixed in advance and local sets of any size.  For natural numbers as
weights `Cascade.Form.Glue.Windows.AcyclicWindows.weightsGlue_univ_iff` is the equivalence of (c) and (e) in Theorem 2
there (p. 11), again with values fixed in advance.

In Theorem 3 of SRC-0186 (arXiv 2009.09488v1, p. 27) the weights come from any commutative semiring without zero
divisors in which only `0 + 0` is `0`, and an order is always enough.  Weights are compared there only up to nonzero
factors (p. 8), here exactly.
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.AcyclicWindows

open JoinDependency WeightedReports Histories.JointReturns.PossibleRecords

variable {P ι : Type} {V : P → Type} {U : ι → Set P}

theorem not_glue_of_ring [∀ p, Nontrivial (V p)] {K : Type} {c : K → P} {o : K → ι} {s t : K}
    (hr : Ring (fun i p => p ∈ U i) c o s t) : ¬ Glue (V := V) Set.univ U := by
  -- Mark one value at each place, and forbid each window that sees what `o k` sees to have its only mark at `c k`.
  -- These readings agree on overlaps, but one with its only mark at `c t` comes from no whole.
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

/-! ## Weights -/

section Weights

variable {M : Type} [AddCommMonoid M] [Nontrivial M] [Subsingleton (AddUnits M)]

-- Each window misses one of the parts `B a`.  Weigh on it the marks of every other part.  Any two windows have a common
-- whole, and a common whole of all marks the places so that each window sees the marks of just one of these parts.
private theorem exists_marks [Finite ι] [Nonempty ι] [∀ p, Nontrivial (V p)] {K : Type} [Finite K] [Nontrivial K]
    {B : K → Set P} {miss : ι → K} (hB : ∀ i, ∀ p ∈ U i, p ∉ B (miss i))
    (h : ∀ w : ∀ i, (∀ p : U i, V p) →₀ M,
      (∀ i j, ∃ W : (∀ p, V p) →₀ M, W.mapDomain (res (U i)) = w i ∧ W.mapDomain (res (U j)) = w j) →
      ∃ W : (∀ p, V p) →₀ M, ∀ i, W.mapDomain (res (U i)) = w i) :
    ∃ T : Set P, ∀ i, ∃ a ≠ miss i, ∀ p ∈ U i, p ∈ T ↔ p ∈ B a := by
  classical
  have := Fintype.ofFinite K
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  choose mark blank hmb using fun p => exists_pair_ne (V p)
  let r : Set P → ∀ p, V p := fun T p => if p ∈ T then mark p else blank p
  have hr {T T' : Set P} {i} (h : ∀ p ∈ U i, p ∈ T ↔ p ∈ T') : res (U i) (r T) = res (U i) (r T') :=
    funext fun p => by simp [res, r, h p p.2]
  -- window `i` gives weight `m` to the marks of each part but the one it misses
  let w i : (∀ p : U i, V p) →₀ M := ∑ a ∈ Finset.univ.erase (miss i), .single (res (U i) (r (B a))) m
  obtain ⟨W, hW⟩ := h w fun i j => by
    by_cases hij : miss i = miss j
    · refine ⟨∑ a ∈ Finset.univ.erase (miss i), .single (r (B a)) m, ?_, ?_⟩ <;>
        simp [w, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, hij]
    -- the parts missed by `i` and by `j` are marked together
    · let R := (Finset.univ.erase (miss i)).erase (miss j)
      refine ⟨.single (r (B (miss i) ∪ B (miss j))) m + ∑ a ∈ R, .single (r (B a)) m, ?_, ?_⟩ <;>
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_finsetSum]
      · rw [show w i = _ from
          (Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ (miss j)⟩)).symm]
        simp only [Finsupp.mapDomain_single, R]
        rw [hr (T' := B (miss j)) fun p hp => by simp [hB i p hp]]
      · rw [show w j = _ from
          (Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij, Finset.mem_univ (miss i)⟩)).symm]
        simp only [Finsupp.mapDomain_single, R]
        rw [hr (T' := B (miss i)) fun p hp => by simp [hB j p hp], Finset.erase_right_comm]
  have hw i {x} (hx : x ∈ (w i).support) : ∃ a ≠ miss i, x = res (U i) (r (B a)) := by
    obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hx)
    exact ⟨a, Finset.ne_of_mem_erase ha, by simpa using Finsupp.support_single_subset hx⟩
  obtain ⟨g, hg⟩ : W.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    rintro rfl
    obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨a, ha⟩ := exists_ne (miss i)
    have h0 := DFunLike.congr_fun (hW i) (res (U i) (r (B a)))
    simp only [Finsupp.mapDomain_zero, Finsupp.coe_zero, Pi.zero_apply, w, Finsupp.finsetSum_apply] at h0
    exact hm (by simpa using Finset.sum_eq_zero_iff.1 h0.symm a (Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩))
  refine ⟨{p | g p = mark p}, fun i => ?_⟩
  obtain ⟨a, ha, hga⟩ := hw i (by
    rw [← hW i, Finsupp.mapDomain_support_of_subsingletonAddUnits]; exact Finset.mem_image_of_mem _ hg)
  refine ⟨a, ha, fun p hp => ?_⟩
  have : g p = r (B a) p := congrFun hga ⟨p, hp⟩
  by_cases hpa : p ∈ B a <;> simp [this, r, hpa, (hmb p).symm]

theorem exists_order_of_weights [Finite ι] [∀ p, Nontrivial (V p)]
    (h : ∀ w : ∀ i, (∀ p : U i, V p) →₀ M,
      (∀ i j, ∃ W : (∀ p, V p) →₀ M, W.mapDomain (res (U i)) = w i ∧ W.mapDomain (res (U j)) = w j) →
      ∃ W : (∀ p, V p) →₀ M, ∀ i, W.mapDomain (res (U i)) = w i) :
    ∃ (n : ℕ) (σ : Fin n ≃ ι), RunningIntersection fun k => U (σ k) := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, Equiv.equivOfIsEmpty _ _, fun k => k.elim0⟩
  refine (exists_order_iff_cliques (A := fun i p => p ∈ U i)).2 ⟨fun n hn => ⟨fun φ => ?_⟩, fun K hK hcl => ?_⟩
  -- on an induced cycle the parts are its first place, its second and all the others
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    let c : ℕ → P := fun t => φ (Fin.ofNat _ t)
    have adj {s t} (hs : s < t) (ht : t < n + 4) :
        (Histories.JointReturns.CommonHistory.Together fun i p => p ∈ U i).Adj (c s) (c t) ↔
          t = s + 1 ∨ s = 0 ∧ t = n + 3 := by
      simp only [c, φ.map_adj_iff, SimpleGraph.cycleGraph_adj', Fin.sub_def, Fin.ofNat, Fin.val_mk]
      rw [Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (hs.trans ht),
        Nat.mod_eq_of_lt (show n + 4 - t + s < n + 4 by omega),
        show n + 4 - s + t = t - s + (n + 4) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    have ne {s t} (hs : s < t) (ht : t < n + 4) : c s ≠ c t := fun e => by
      have := congrArg Fin.val (φ.injective e)
      simp only [Fin.ofNat, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (hs.trans ht)] at this
      omega
    let B : Fin 3 → Set P := ![{c 0}, {c 1}, {p | ∃ t, 2 ≤ t ∧ t < n + 4 ∧ p = c t}]
    have hB i : ∃ a, ∀ p ∈ U i, p ∉ B a := by
      by_contra hno
      push Not at hno
      obtain ⟨_, h0, rfl⟩ := hno 0
      obtain ⟨_, h1, rfl⟩ := hno 1
      obtain ⟨_, h2, t, ht, ht', rfl⟩ := hno 2
      have e0 := (adj (by omega) ht').1 ⟨ne (by omega) ht', i, h0, h2⟩
      have e1 := (adj (by omega) ht').1 ⟨ne (by omega) ht', i, h1, h2⟩
      omega
    choose miss hmiss using hB
    obtain ⟨T, hT⟩ := exists_marks hmiss h
    have b0 {t} (ht : t < n + 4) : c t ∈ B 0 ↔ t = 0 :=
      ⟨fun e => by_contra fun h => ne (Nat.pos_of_ne_zero h) ht (Eq.symm e), by rintro rfl; rfl⟩
    have b1 {t} (ht : t < n + 4) : c t ∈ B 1 ↔ t = 1 := by
      refine ⟨fun e => by_contra fun h => ?_, by rintro rfl; rfl⟩
      rcases lt_or_gt_of_ne h with h | h
      exacts [ne h (by omega) e, ne h ht (Eq.symm e)]
    have b2 {t} (ht : t < n + 4) : c t ∈ B 2 ↔ 2 ≤ t := by
      refine ⟨fun ⟨s, hs, hs', e⟩ => by_contra fun h => ne (by omega) hs' e, fun h => ⟨t, h, ht, rfl⟩⟩
    have edge {s t} (hs : s < t) (ht : t < n + 4) (h : t = s + 1 ∨ s = 0 ∧ t = n + 3) :
        (c s ∈ T ↔ c t ∈ T) ↔ 2 ≤ s := by
      obtain ⟨-, i, his, hit⟩ := (adj hs ht).2 h
      obtain ⟨a, ha, hT⟩ := hT i
      have h1 := hmiss i _ his
      have h2 := hmiss i _ hit
      rw [hT _ his, hT _ hit]
      generalize miss i = k at *
      have hs' := hs.trans ht
      fin_cases a <;> fin_cases k <;> simp [b0, b1, b2, ht, hs'] at ha h1 h2 ⊢ <;> omega
    have rest t (h2 : 2 ≤ t) : t < n + 4 → (c 2 ∈ T ↔ c t ∈ T) := by
      induction t, h2 using Nat.le_induction with
      | base => exact fun _ => Iff.rfl
      | succ t h2 ih => exact fun ht => (ih (by omega)).trans ((edge (by omega) ht (.inl rfl)).2 h2)
    have h01 := edge (s := 0) (t := 1) (by omega) (by omega) (by omega)
    have h12 := edge (s := 1) (t := 2) (by omega) (by omega) (by omega)
    have h30 := edge (s := 0) (t := n + 3) (by omega) (by omega) (by omega)
    have := rest (n + 3) (by omega) (by omega)
    norm_num at h01 h12 h30
    tauto
  -- on a clique in no window the parts are the places of a smallest such clique
  · by_contra hno
    obtain ⟨S, -, hc, hS, hone⟩ := exists_minimal_unwatched hK hcl hno
    choose miss hmiss hmiss' using hS
    have : Nontrivial S := Set.Nontrivial.coe_sort (Finset.one_lt_card_iff_nontrivial.1 (by omega))
    obtain ⟨T, hT⟩ := exists_marks (B := fun a : S => {a.1}) (miss := fun i => ⟨miss i, hmiss i⟩)
      (fun i p hp e => hmiss' i ((show p = miss i from e) ▸ hp)) h
    -- without any one place, exactly one is marked
    have one x (hx : x ∈ S) : ∃ a ∈ S, a ≠ x ∧ ∀ y ∈ S, y ≠ x → (y ∈ T ↔ y = a) := by
      obtain ⟨i, hi⟩ := hone x hx
      obtain ⟨⟨a, ha⟩, hax, h⟩ := hT i
      have e : miss i = x := by_contra fun e => hmiss' i (hi _ (hmiss i) e)
      exact ⟨a, ha, fun h => hax (Subtype.ext (h.trans e.symm)), fun y hy hyx => h y (hi y hy hyx)⟩
    obtain ⟨x, hx⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨a, ha, hax, h1⟩ := one x hx
    obtain ⟨b, hb, hba, h2⟩ := one a ha
    obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({a, b} : Finset P).card < S.card from (Finset.card_le_two).trans_lt (by omega))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz'
    obtain ⟨d, -, -, h3⟩ := one z hz
    exact hba (((h3 b hb (Ne.symm hz'.2)).1 ((h2 b hb hba).2 rfl)).trans
      ((h3 a ha (Ne.symm hz'.1)).1 ((h1 a ha hax).2 rfl)).symm)

end Weights

theorem weightsGlue_univ_iff {M : Type} [AddCommMonoid M] [Nontrivial M] [LinearOrder M] [CanonicallyOrderedAdd M]
    [IsOrderedCancelAddMonoid M] [Finite ι] [∀ p, Nontrivial (V p)] :
    WeightsGlue (V := V) M Set.univ U ↔
      ∃ (n : ℕ) (σ : Fin n ≃ ι), RunningIntersection fun k => U (σ k) := by
  classical
  refine ⟨fun h => exists_order_of_weights (V := V) (M := M) fun w hw => ?_,
    fun h => weightsGlue_of_glue (glue_univ_iff.2 h)⟩
  refine (h w (fun i x _ => ?_) fun i j => ?_).imp fun _ => And.right
  · obtain ⟨g⟩ : Nonempty (∀ p, V p) := inferInstance
    exact ⟨fun p => if h : p ∈ U i then x ⟨p, h⟩ else g p, trivial, funext fun p => dite_eq_left p.2⟩
  · obtain ⟨W, hi, hj⟩ := hw i j
    rw [← hi, ← hj, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    rfl

end Cascade.Form.Glue.Windows.AcyclicWindows
