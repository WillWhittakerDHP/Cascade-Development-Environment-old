import CascadeMemory.Choice.Transversal.SufficientChoiceSize
import Mathlib.Topology.Compactification.StoneCech

/-!
# When a finite part of a choice is sufficient

For a downward-closed issue, some finite part of `J` is sufficient exactly when `J` breaks every obstruction in the
limit: for each ultrafilter on the obstructions, one test of `J` breaks almost all of them
(`exists_finite_sufficient_iff_ultrafilter`).  No compactness or finiteness is assumed; the principal ultrafilters give
back the condition that `J` be sufficient.

If the closure of the profile image is compact, in particular if tests have finitely many outcomes, it is enough to
look at the limit profiles, those in the closure: each needs a finite certificate, whether or not a case has that
profile (`exists_finite_sufficient_iff_closure`).  For the tests "is it `i`?" on `ℕ` the closure adds one profile,
false throughout, and it has no certificate (`nat_closure_profile`).  With infinitely many outcomes certificates at all
limit profiles need not be enough: in `Examples.NamedBit` over an infinite type the profile image is closed and two
tests certify each case, yet no finite choice is sufficient.

A finite choice of tests with finitely many outcomes settles only questions with finitely many answers on the family
(`finite_answers_of_sufficient`).  So if it settles which profile a case has, the profile image is finite, hence
closed.  The converse fails for all Boolean sequences.  For other issues closure is not even necessary: an issue that
every state resolves needs no test, whatever the profiles.

If the family is finite, a sufficient choice has a sufficient part with at most one test for each minimal obstruction,
thus for a single-valued demand at most one for each pair of cases with different answers.
-/

set_option autoImplicit false

namespace Cascade.Choice.Transversal.Compactness

open _root_.Inquiry.Resolution Inquiry.Issues.MentionSome BoundaryWitnesses

variable {X ι O : Type} {I : Issue X} {t : ι → X → O} {J : Set ι} {Γ : Set X}

theorem exists_finite_sufficient_iff_ultrafilter (hI : DownClosed I) :
    (∃ K : Finset ι, ↑K ⊆ J ∧ Sufficient I t K Γ) ↔
      ∀ 𝒰 : Ultrafilter (Set X), (∀ᶠ S in 𝒰, Obstruction I t ∅ Γ S) → ∃ i ∈ J, ∀ᶠ S in 𝒰, Breaks t i S := by
  constructor
  · rintro ⟨K, hK, hs⟩ 𝒰 h𝒰
    have : ⋃ i ∈ (K : Set ι), {S | Breaks t i S} ∈ 𝒰 := h𝒰.mono fun S hS => by
      simpa using (sufficient_iff_hits' hI).1 hs S hS
    obtain ⟨i, hi, h⟩ := (Ultrafilter.finite_biUnion_mem_iff K.finite_toSet).1 this
    exact ⟨i, hK hi, h⟩
  · intro h
    obtain ⟨T, hT⟩ := (ultrafilter_isClosed_basic {S | Obstruction I t ∅ Γ S}).isCompact.elim_finite_subcover
      (fun i : J => {𝒰 : Ultrafilter (Set X) | {S | Breaks t i S} ∈ 𝒰}) (fun i => ultrafilter_isOpen_basic _)
      fun 𝒰 h𝒰 => let ⟨i, hi, hb⟩ := h 𝒰 h𝒰; Set.mem_iUnion.2 ⟨⟨i, hi⟩, hb⟩
    refine ⟨T.map (Function.Embedding.subtype _), by simp, (sufficient_iff_hits' hI).2 fun S hS => ?_⟩
    obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.1 (hT (show pure S ∈ _ from hS))
    exact ⟨i, by simpa using hi, h⟩

section Closure

variable [TopologicalSpace O] [DiscreteTopology O]

theorem mem_closure_profile_iff {p : ι → O} :
    p ∈ closure ((fun x i => t i x) '' Γ) ↔ ∀ F : Finset ι, ∃ x ∈ Γ, ∀ i ∈ F, t i x = p i := by
  rw [mem_closure_iff]
  constructor
  · intro h F
    obtain ⟨_, hp, x, hx, rfl⟩ := h ((F : Set ι).pi fun i => {p i})
      (isOpen_set_pi F.finite_toSet fun _ _ => isOpen_discrete _) fun _ _ => rfl
    exact ⟨x, hx, hp⟩
  · intro h U hU hp
    obtain ⟨F, u, hu, hF⟩ := isOpen_pi_iff.1 hU p hp
    obtain ⟨x, hx, hxp⟩ := h F
    exact ⟨_, hF fun i hi => by simpa only [hxp i hi] using (hu i hi).2, x, hx, rfl⟩

theorem certificate_of_mem_closure {K : Finset ι} (hK : ↑K ⊆ J) (h : Sufficient I t K Γ) {p : J → O}
    (hp : p ∈ closure ((fun x (i : J) => t i x) '' Γ)) : ∃ F : Finset J, {y ∈ Γ | ∀ i ∈ F, t i y = p i} ∈ I := by
  classical
  obtain ⟨x, hx, hxp⟩ := mem_closure_profile_iff.1 hp (K.subtype (· ∈ J))
  refine ⟨K.subtype (· ∈ J), ?_⟩
  convert h x hx using 1
  ext y
  simp only [Finset.mem_subtype, Subtype.forall] at hxp ⊢
  exact and_congr_right fun _ => ⟨fun hy i hi => (hy i (hK hi) hi).trans (hxp i (hK hi) hi).symm,
    fun hy i _ hi => (hy i hi).trans (hxp i _ hi)⟩

theorem exists_finite_sufficient_iff_closure (hI : DownClosed I)
    (hc : IsCompact (closure ((fun x (i : J) => t i x) '' Γ))) :
    (∃ K : Finset ι, ↑K ⊆ J ∧ Sufficient I t K Γ) ↔ ∀ p ∈ closure ((fun x (i : J) => t i x) '' Γ),
      ∃ F : Finset J, {y ∈ Γ | ∀ i ∈ F, t i y = p i} ∈ I := by
  classical
  refine ⟨fun ⟨K, hK, h⟩ p hp => certificate_of_mem_closure hK h hp, fun h => ?_⟩
  choose! F hF using h
  obtain ⟨T, hTc, hT⟩ := hc.elim_nhds_subcover (fun p => (F p : Set J).pi fun i => {p i}) fun p _ =>
    set_pi_mem_nhds (F p).finite_toSet fun _ _ => mem_nhds_discrete.2 rfl
  refine ⟨(T.biUnion F).map (Function.Embedding.subtype _), by simp, fun x hx => ?_⟩
  obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 (hT (subset_closure ⟨x, hx, rfl⟩))
  refine hI {y ∈ Γ | ∀ i ∈ F p, t i y = p i} _ (fun y hy => ⟨hy.1, fun i hi => ?_⟩) (hF p (hTc p hp))
  exact (hy.2 i (by simpa using ⟨p, hp, hi⟩)).trans (hxp i hi)

end Closure

theorem nat_closure_profile :
    closure (Set.range fun x i => nT i x) = insert (fun _ => false) (Set.range fun x i => nT i x) ∧
      ∀ F : Finset ℕ, {y | ∀ i ∈ F, nT i y = false} ∉ mentionSome fun x y : ℕ => x = y := by
  have key (F : Finset ℕ) : ∃ m ∉ F, ∀ i ∈ F, nT i m = false := by
    obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset F
    exact ⟨m, hm, fun i hi => by simpa [nT] using fun e : m = i => hm (e ▸ hi)⟩
  constructor
  · ext p
    rw [← Set.image_univ, mem_closure_profile_iff]
    constructor
    · intro h
      by_cases hp : ∃ i, p i = true
      · obtain ⟨i, hi⟩ := hp
        refine .inr ⟨i, trivial, funext fun j => ?_⟩
        obtain ⟨x, -, hx⟩ := h {i, j}
        obtain rfl : x = i := by simpa [nT, hi] using hx i (by simp)
        exact hx j (by simp)
      · exact .inl (funext fun i => by simpa using fun h => hp ⟨i, h⟩)
    · rintro (rfl | ⟨x, hx, rfl⟩) F
      · exact (key F).imp fun m hm => ⟨trivial, hm.2⟩
      · exact ⟨x, hx, fun _ _ => rfl⟩
  · rintro F ⟨y, hy⟩
    obtain ⟨m, hm, h⟩ := key (insert y F)
    exact hm (Finset.mem_insert.2 (.inl (hy m fun i hi => h i (Finset.mem_insert_of_mem hi))))

theorem _root_.Cascade.Choice.Transversal.Examples.NamedBit.isClosed_profile {α : Type} [DecidableEq α]
    [TopologicalSpace (α ⊕ Bool)] [DiscreteTopology (α ⊕ Bool)] :
    IsClosed ((fun x i => Examples.NamedBit.t (α := α) i x) '' Set.univ) := by
  refine isClosed_of_closure_subset fun p hp => ?_
  rw [mem_closure_profile_iff] at hp
  obtain ⟨⟨a, _⟩, -, ha⟩ := hp {none}
  obtain ⟨⟨a', b⟩, -, hb⟩ := hp {none, some a}
  refine ⟨(a', b), trivial, funext fun i => ?_⟩
  obtain ⟨⟨a'', b'⟩, -, hb'⟩ := hp {none, some a, i}
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at ha hb hb'
  simp only [Examples.NamedBit.t] at ha hb hb' ⊢
  obtain rfl : a = a' := by simpa using ha.trans hb.1.symm
  obtain rfl : a = a'' := by simpa using ha.trans hb'.1.symm
  obtain rfl : b = b' := by simpa using hb.2.trans hb'.2.1.symm
  exact hb'.2.2

theorem finite_answers_of_sufficient [Finite O] {A : Type} {q : X → A} {K : Finset ι}
    (h : Sufficient (partIssue q) t K Γ) : (q '' Γ).Finite := by
  obtain rfl | ⟨x, -⟩ := Γ.eq_empty_or_nonempty
  · simp
  have : Nonempty A := ⟨q x⟩
  have hf : (fun x : Γ => q x).FactorsThrough fun x (i : K) => t i x := fun x y hxy => by
    obtain ⟨a, ha⟩ := h x x.2
    exact (ha x ⟨x.2, fun _ _ => rfl⟩).trans (ha y ⟨y.2, fun i hi => (congrFun hxy ⟨i, hi⟩).symm⟩).symm
  obtain ⟨e, he⟩ := (Function.factorsThrough_iff _).1 hf
  refine (Set.finite_range e).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, (congrFun he ⟨x, hx⟩).symm⟩

theorem exists_sufficient_card_le_obstructions (hI : DownClosed I) (hΓ : Γ.Finite) (h : Sufficient I t J Γ) :
    ∃ K : Finset ι, ↑K ⊆ J ∧ K.card ≤ {S | S ⊆ Γ ∧ IsObstruction I S}.ncard ∧ Sufficient I t K Γ := by
  classical
  obtain rfl | ⟨x, hx⟩ := Γ.eq_empty_or_nonempty
  · exact ⟨∅, by simp, by simp, fun _ h => h.elim⟩
  have h0 : ∅ ∈ I := hI _ _ (Set.empty_subset _) (h x hx)
  have hfin : {S | S ⊆ Γ ∧ IsObstruction I S}.Finite := hΓ.finite_subsets.subset fun _ h => h.1
  have hne {S : Set X} (hS : IsObstruction I S) : S.Nonempty := Set.nonempty_iff_ne_empty.2 fun e => hS.1 (e ▸ h0)
  choose f hfJ hf using fun S (hS : S ⊆ Γ ∧ IsObstruction I S) =>
    (sufficient_iff_hits hI).1 h S hS.1 (hne hS.2) hS.2.1
  have hmem (S : hfin.toFinset) := hfin.mem_toFinset.1 S.2
  refine ⟨Finset.univ.image fun S => f _ (hmem S), ?_, ?_, (sufficient_iff_hits hI).2 fun S hS _ hSI => ?_⟩
  · rintro _ hi
    obtain ⟨S, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hi)
    exact hfJ S (hmem S)
  · exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_coe, Set.ncard_eq_toFinset_card _ hfin])
  · obtain ⟨T, hT, hob⟩ := exists_obstruction_of_not_mem (hΓ.subset hS) hSI
    exact ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨T, by simpa using ⟨hT.trans hS, hob⟩⟩)),
      (hf T ⟨hT.trans hS, hob⟩).mono hT⟩

end Cascade.Choice.Transversal.Compactness
