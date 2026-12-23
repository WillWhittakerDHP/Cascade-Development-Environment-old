import CascadeMemory.Agreement.Rejoining.RealizationCriteria
import Mathlib.Data.Finsupp.Order

/-!
# Reports that weigh the local conditions

Give the conditions on each window weights instead of a set of allowed ones, finitely many of them not zero, and ask
that marginals agree on overlaps.  The weights are nonnegative reals, natural numbers, or elements of any other
linearly ordered cancellative monoid, not trivial, in which `a ≤ b` iff `b` is `a` plus something.  If a carrier glues
sets of local conditions over finitely many windows, then it glues weights (`weightsGlue_of_glue`), so every sufficient
condition for gluing carries over.  Over at least one window gluing weights still needs the join dependency
(`jd_of_weightsGlue`); on a nonempty running-intersection order the join dependency decides both.  In general gluing
weights and gluing sets differ: weights that agree on overlaps have supports that agree there, but compatible sets need
not be the supports of such weights, and a carrier can glue all weights and not all sets (`weightsGlue_without_glue`).

For any nonempty family of windows, finite or not, gluing weights splits as gluing sets does for a cover: into the join
dependency and the claim that the same weights glue when every combination of values is allowed
(`weightsGlue_iff_jd_and_free`).

That compatible weights are those with equal marginals is an assumption here, not a result.  It suits weights that add
up, such as probabilities and counts.  Grades that combine by maximum are not covered, since maximum has no
cancellation, and neither are reports whose totals differ.
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.WeightedReports

open Cascade.Answer JoinDependency
open Agreement.Rejoining.Factorization (pairwiseCompatible_of_agree)
open FiniteLocalSets (exists_agree)

variable {P ι : Type} {V : P → Type} {S : Set (∀ p, V p)} {U : ι → Set P}
variable {M : Type} [AddCommMonoid M]

/-- The weights of any two windows have the same marginal on the overlap. -/
def MarginalsAgree (U : ι → Set P) (w : ∀ i, (∀ p : U i, V p) →₀ M) : Prop :=
  ∀ i j, (w i).mapDomain (resSub (Set.inter_subset_left : U i ∩ U j ⊆ U i)) =
    (w j).mapDomain (resSub (Set.inter_subset_right : U i ∩ U j ⊆ U j))

variable (M) in
/-- Finitely supported weights on local conditions attainable in `S`, with agreeing marginals, are the marginals of
weights on `S`.  With `M = ℝ≥0` these are probabilities up to scale, with `M = ℕ` they are counts. -/
def WeightsGlue (S : Set (∀ p, V p)) (U : ι → Set P) : Prop :=
  ∀ w : ∀ i, (∀ p : U i, V p) →₀ M, LocallyAttainable S U (fun i => (w i).support) → MarginalsAgree U w →
    ∃ W : (∀ p, V p) →₀ M, ↑W.support ⊆ S ∧ ∀ i, W.mapDomain (res (U i)) = w i

variable [LinearOrder M] [CanonicallyOrderedAdd M] [IsOrderedCancelAddMonoid M] [Sub M] [OrderedSub M]

theorem support_mapDomain {α β : Type} [DecidableEq β] (f : α → β) (x : α →₀ M) :
    (x.mapDomain f).support = x.support.image f := by
  refine Finsupp.mapDomain_support.antisymm fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  rw [Finsupp.mem_support_iff] at ha ⊢
  intro h0
  have : Finsupp.single a (x a) ≤ x := Finsupp.single_le_iff.2 le_rfl
  obtain ⟨y, hy⟩ := le_iff_exists_add.1 this
  rw [hy, Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.add_apply, Finsupp.single_eq_same] at h0
  exact ha (add_eq_zero.1 h0).1

theorem compatible_support {w : ∀ i, (∀ p : U i, V p) →₀ M} (h : MarginalsAgree U w) :
    PairwiseCompatible U fun i => ((w i).support : Set (∀ p : U i, V p)) := fun i j => by
  classical
  have := congrArg (fun x : (∀ p : ↥(U i ∩ U j), V p) →₀ M => (x.support : Set (∀ p : ↥(U i ∩ U j), V p))) (h i j)
  simp only [support_mapDomain, Finset.coe_image] at this
  exact this

theorem jd_of_weightsGlue [Nontrivial M] [Nonempty ι] (h : WeightsGlue M S U) : JD S U := by
  classical
  intro g hg
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have single {i x} (hx : x ∈ (Finsupp.single (res (U i) g) m).support) : x = res (U i) g := by
    simpa using Finsupp.support_single_subset hx
  obtain ⟨W, hW, hw⟩ := h (fun i => .single (res (U i) g) m) (fun i x hx => single hx ▸ hg i)
    fun i j => by simp only [Finsupp.mapDomain_single, resSub_res]
  have hr i {s} (hs : s ∈ W.support) : res (U i) s = res (U i) g :=
    single (by rw [← hw i, support_mapDomain]; exact Finset.mem_image_of_mem _ hs)
  obtain ⟨s, hs⟩ : W.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    rintro rfl
    exact hm (Finsupp.single_eq_zero.1 (hw (Classical.arbitrary ι)).symm)
  exact ⟨s, hW hs, fun p ⟨i, hi⟩ => congrFun (hr i hs) ⟨p, hi⟩⟩

theorem weightsGlue_iff_jd_and_free [Nontrivial M] [Nonempty ι] : WeightsGlue M S U ↔ JD S U ∧
    ∀ w : ∀ i, (∀ p : U i, V p) →₀ M, LocallyAttainable S U (fun i => (w i).support) → MarginalsAgree U w →
      ∃ W : (∀ p, V p) →₀ M, ∀ i, W.mapDomain (res (U i)) = w i := by
  classical
  refine ⟨fun h => ⟨jd_of_weightsGlue h, fun w hA hc => (h w hA hc).imp fun _ => And.right⟩,
    fun ⟨hj, hf⟩ w hA hc => ?_⟩
  obtain ⟨W, hW⟩ := hf w hA hc
  -- move the weight of each `g` to a member of `S` with the same readings
  have key : ∀ g, ∃ s, g ∈ W.support → s ∈ S ∧ ∀ i, res (U i) s = res (U i) g := fun g => by
    by_cases hg : g ∈ W.support
    · obtain ⟨s, hs, h⟩ := hj g fun i => hA i (show _ ∈ (w i).support by
        rw [← hW i, support_mapDomain]; exact Finset.mem_image_of_mem _ hg)
      exact ⟨s, fun _ => ⟨hs, fun i => funext fun p => h p ⟨i, p.2⟩⟩⟩
    · exact ⟨g, fun h => absurd h hg⟩
  choose f hf using key
  refine ⟨W.mapDomain f, fun s hs => ?_, fun i => ?_⟩
  · rw [support_mapDomain] at hs
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hs
    exact (hf g hg).1
  · rw [← Finsupp.mapDomain_comp, ← hW i]
    exact Finsupp.mapDomain_congr fun g hg => (hf g hg).2 i

theorem weightsGlue_of_whole [Finite ι] (h : ∀ e, LocallyAttainable S U e → PairwiseCompatible U e →
    (∃ i, (e i).Nonempty) → (canon S U e).Nonempty) : WeightsGlue M S U := by
  classical
  have := Fintype.ofFinite ι
  intro w
  induction hn : ∑ i, (w i).support.card using Nat.strong_induction_on generalizing w with
  | _ n ih =>
  subst hn
  intro hA hc
  by_cases h0 : ∀ i, w i = 0
  · exact ⟨0, by simp, fun i => by simp [h0 i]⟩
  push Not at h0
  obtain ⟨i₀, h0⟩ := h0
  obtain ⟨g, hg, hgw⟩ := h _ hA (compatible_support hc) ⟨i₀, by simpa using h0⟩
  -- take away from every window the least weight that a reading of `g` has
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun i => w i (res (U i) g)) ⟨i₀, Finset.mem_univ _⟩
  set m := w k (res (U k) g)
  let w' i := w i - .single (res (U i) g) m
  have hw i : w' i + .single (res (U i) g) m = w i :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (hk i (Finset.mem_univ _)))
  have hs i : (w' i).support ⊆ (w i).support := fun x hx => by
    rw [Finsupp.mem_support_iff] at hx ⊢
    intro h
    exact hx (by simp [w', h])
  obtain ⟨W, hW, hWw⟩ := ih _ (Finset.sum_lt_sum (fun i _ => Finset.card_le_card (hs i)) ⟨k, Finset.mem_univ _,
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset (hs k)).2 ⟨_, hgw k, by simp [w', m]⟩)⟩) w' rfl
    (fun i => subset_trans (hs i) (hA i)) fun i j => by
      have := hc i j
      rw [← hw i, ← hw j, Finsupp.mapDomain_add, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single] at this
      exact add_right_cancel this
  refine ⟨W + .single g m, fun s hs => ?_, fun i => ?_⟩
  · rcases Finset.mem_union.1 (Finsupp.support_add hs) with h | h
    · exact hW h
    · obtain rfl : s = g := by simpa using Finsupp.support_single_subset h
      exact hg
  · rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, hWw, hw]

theorem weightsGlue_of_glue [Finite ι] (h : Glue S U) : WeightsGlue M S U :=
  weightsGlue_of_whole fun e hA hc ⟨i, _, hx⟩ => by
    obtain ⟨G, hGS, hG⟩ := h e hA hc
    obtain ⟨s, hs, -⟩ := (hG i).superset hx
    exact ⟨s, hGS hs, fun j => (hG j).subset ⟨s, hs, rfl⟩⟩

open JoinDependency.Examples.NoRunningIntersection (B) in
theorem weightsGlue_without_glue :
    let U := JoinDependency.Examples.NoRunningIntersection.U
    let S : Set (Fin 3 → Bool) :=
      Set.range ![![false, false, false], ![false, true, true], ![true, false, false]]
    WeightsGlue (V := B) M S U ∧ ¬ Glue (V := B) S U := by
  intro U S
  let s : Fin 3 → Fin 3 → Bool := ![![false, false, false], ![false, true, true], ![true, false, false]]
  constructor
  · refine weightsGlue_of_whole fun e hA hc ⟨i, x, hx⟩ => ?_
    classical
    have key : ∀ A : Fin 3 → Fin 3 → Bool, (∃ i a, A i a) →
        (∀ i j a, A i a → ∃ b, A j b ∧ ∀ p, p ≠ i → p ≠ j → s b p = s a p) → ∃ a, ∀ i, ∃ b, A i b ∧
          ∀ p, p ≠ i → s b p = s a p := by decide +kernel
    obtain ⟨a, rfl⟩ : ∃ a, res (V := B) (U i) (s a) = x := by
      obtain ⟨_, ⟨a, rfl⟩, h⟩ := hA i hx
      exact ⟨a, h⟩
    obtain ⟨a, ha⟩ := key (fun i a => decide (res (V := B) (U i) (s a) ∈ e i)) ⟨i, a, by simpa⟩ fun i j a ha => by
      obtain ⟨y, hy, hya⟩ := exists_agree hc j i (of_decide_eq_true ha)
      obtain ⟨_, ⟨b, rfl⟩, rfl⟩ := hA j hy
      exact ⟨b, decide_eq_true hy, fun p hi hj => hya p hj hi⟩
    refine ⟨s a, ⟨a, rfl⟩, fun i => ?_⟩
    obtain ⟨b, hb, h⟩ := ha i
    exact (funext fun p => h p p.2 : res (V := B) (U i) (s b) = res (U i) (s a)) ▸ of_decide_eq_true hb
  · -- only on the window `{0, 1}` are the values of the first point left out
    intro h
    obtain ⟨G, hGS, hG⟩ := h (fun i => {x | ∃ a, (i = 2 → a ≠ 0) ∧ res (U i) (s a) = x})
      (fun i x ⟨a, _, h⟩ => ⟨s a, ⟨a, rfl⟩, h⟩) (pairwiseCompatible_of_agree fun i j => by
        rintro _ ⟨a, ha, rfl⟩
        obtain ⟨b, hb, h⟩ : ∃ b, (j = 2 → b ≠ 0) ∧ ∀ p, p ≠ i → p ≠ j → s b p = s a p := by
          revert i j a; decide
        exact ⟨_, ⟨b, hb, rfl⟩, fun p hi hj => h p hi hj⟩)
    obtain ⟨_, hg, h0⟩ := (hG 1).superset ⟨0, by decide, rfl⟩
    obtain ⟨a, rfl⟩ := hGS hg
    obtain ⟨b, hb, h1⟩ := (hG 2).subset ⟨_, hg, rfl⟩
    have key : ∀ a b, (∀ p, p ≠ 1 → s a p = s 0 p) → b ≠ 0 → ¬ ∀ p, p ≠ 2 → s b p = s a p := by decide
    exact key a b (fun p hp => congrFun h0 ⟨p, hp⟩) (hb rfl) fun p hp => congrFun h1 ⟨p, hp⟩

end Cascade.Form.Glue.Windows.WeightedReports
