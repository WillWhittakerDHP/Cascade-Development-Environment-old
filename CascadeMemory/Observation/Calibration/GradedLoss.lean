import CascadeMemory.Observation.Calibration.Limits

/-!
# Calibrations compared by loss

* Worst case.  `R` refines `R'` iff, for every loss with values in a given nontrivial complete lattice, the best
  guaranteed loss from the outcome of `R` is at most that from the outcome of `R'` (`refines_iff_forall_minimax_le`).
* Average.  A finite noisy calibration is a matrix `P m o` of probabilities, and `Garbles P P'` says that `P'` is `P`
  followed by a random transformation of its outcome.  For finitely many modes this holds iff for every loss the best
  average from `P` is at most that from `P'` (`garbles_iff_forall_loss`, Blackwell's theorem); weights on the modes are
  part of the loss.
* In the three-mode example, whatever strategy is chosen from the outcome of a common garbling of `P1` and `P2`, its
  probabilities of winning in mode `0` and in mode `2` add to at most `1` (`no_weakest_garbling`).  For
  `δ < 1/2`, no calibration is weakest in the garbling order among those from which some strategy fails with probability
  at most `δ` in every mode (`no_weakest_of_failure_le`).
* Two noisy calibrations need not have a strongest common garbling (`garbling_not_lattice`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Calibration

universe u v w

theorem refines_iff_forall_minimax_le {M : Type u} {O : Type v} {O' : Type w} {L : Type*} [CompleteLattice L]
    [Nontrivial L] (R : M → O → Prop) (R' : M → O' → Prop) :
    Refines R R' ↔ ∀ (S : Type u) (l : S → M → L),
      ⨅ σ : O → S, ⨆ (m) (o) (_ : R m o), l (σ o) m ≤ ⨅ σ : O' → S, ⨆ (m) (o) (_ : R' m o), l (σ o) m := by
  classical
  constructor
  · rintro ⟨g, hg⟩ S l
    exact le_iInf fun σ => iInf_le_of_le (σ ∘ g) <| iSup_le fun m => iSup₂_le fun o ho =>
      le_iSup_of_le m <| le_iSup₂_of_le (g o) (hg m o ho) le_rfl
  · refine fun h => (Limits.refines_iff_forall_sufficient_modeUniv R R').2 fun S wins ⟨σ', h'⟩ => ?_
    by_contra hn
    have hle := h S fun s m => if wins s m then ⊥ else ⊤
    refine bot_ne_top (α := L) (le_bot_iff.1 ((le_iInf fun σ => ?_).trans (hle.trans (iInf_le_of_le σ' ?_)))).symm
    · simp only [Sufficient, not_exists, not_forall] at hn
      obtain ⟨m, o, ho, hw⟩ := hn σ
      exact le_iSup_of_le m (le_iSup₂_of_le o ho (by simp [hw]))
    · exact iSup_le fun m => iSup₂_le fun o ho => by simp [h' m o ho]

section
variable {M O O' : Type*} [Fintype O] [Fintype O']

/-- `P'` is `P` followed by a random transformation of its outcome. -/
def Garbles (P : Matrix M O ℝ) (P' : Matrix M O' ℝ) : Prop :=
  ∃ G : Matrix O O' ℝ, (∀ o, G o ∈ stdSimplex ℝ O') ∧ P * G = P'

theorem garbles_iff_forall_loss [Fintype M] {O' : Type v} [Fintype O'] (P : Matrix M O ℝ) (P' : Matrix M O' ℝ) :
    Garbles P P' ↔ ∀ (S : Type v) (l : S → M → ℝ) (σ' : O' → S), ∃ σ : O → S,
      ∑ m, ∑ o, P m o * l (σ o) m ≤ ∑ m, ∑ o, P' m o * l (σ' o) m := by
  classical
  constructor
  · rintro ⟨G, hG, rfl⟩ S l σ'
    have key (o : O) : ∃ o', ∑ m, P m o * l (σ' o') m ≤ ∑ q, G o q * ∑ m, P m o * l (σ' q) m := by
      by_contra! h
      have hne : (Finset.univ : Finset O').Nonempty := Finset.nonempty_of_sum_ne_zero ((hG o).2.trans_ne one_ne_zero)
      obtain ⟨q, -, hq⟩ := Finset.exists_min_image _ (fun q => ∑ m, P m o * l (σ' q) m) hne
      refine (h q).not_ge ?_
      rw [← one_mul (∑ m, _), ← (hG o).2, Finset.sum_mul]
      exact Finset.sum_le_sum fun q' _ => mul_le_mul_of_nonneg_left (hq q' (Finset.mem_univ _)) ((hG o).1 q')
    choose g hg using key
    refine ⟨σ' ∘ g, ?_⟩
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun o _ => hg o).trans_eq ?_
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · intro h
    let K : Set (M → O' → ℝ) := (fun G : Matrix O O' ℝ => P * G) '' Set.univ.pi fun _ : O => stdSimplex ℝ O'
    have hK : Convex ℝ K := by
      rintro _ ⟨G, hG, rfl⟩ _ ⟨G', hG', rfl⟩ a b ha hb hab
      exact ⟨a • G + b • G', convex_pi (fun _ _ => convex_stdSimplex ℝ O') hG hG' ha hb hab,
        (Matrix.mul_add P (a • G) (b • G')).trans (congrArg₂ _ (Matrix.mul_smul ..) (Matrix.mul_smul ..))⟩
    have hc : IsCompact K :=
      (isCompact_univ_pi fun _ => isCompact_stdSimplex ℝ O').image (continuous_const.matrix_mul continuous_id)
    by_contra hn
    obtain ⟨f, u, hu, hf⟩ := geometric_hahn_banach_point_closed (E := M → O' → ℝ) hK hc.isClosed (x := P')
      fun ⟨G, hG, e⟩ => hn ⟨G, fun o => hG o trivial, e⟩
    let φ : Matrix M O' ℝ →ₗ[ℝ] ℝ := (f : (M → O' → ℝ) →ₗ[ℝ] ℝ)
    have hsum (A : Matrix M O' ℝ) : φ A = ∑ m, ∑ o, A m o * φ (Matrix.single m o 1) := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single A]
      simp only [map_sum, ← smul_eq_mul, ← map_smul, Matrix.smul_single]
      simp
    obtain ⟨σ, hσ⟩ := h O' (fun o m => φ (Matrix.single m o 1)) id
    let G : Matrix O O' ℝ := .of fun o => Pi.single (σ o) 1
    have : u < φ (P * G) := hf _ ⟨G, fun o _ => single_mem_stdSimplex ℝ (σ o), rfl⟩
    refine ((show φ P' < u from hu).trans this).not_ge ?_
    rw [hsum, hsum]
    refine (Finset.sum_le_sum fun m _ => ?_).trans hσ
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp [G, Pi.single_apply]

end

theorem no_weakest_garbling {O : Type*} {W : Fin 3 → PMF O} {G₁ G₂ : Bool → PMF O}
    (h₁ : ∀ m, W m = (PMF.pure (P1 m)).bind G₁) (h₂ : ∀ m, W m = (PMF.pure (P2 m)).bind G₂) (σ : O → Strat) :
    (W 0).toOuterMeasure {o | wins3 (σ o) 0} + (W 2).toOuterMeasure {o | wins3 (σ o) 2} ≤ 1 := by
  have e : W 0 = W 2 := ((h₁ 0).trans (h₁ 1).symm).trans ((h₂ 1).trans (h₂ 2).symm)
  rw [e, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add, ← (W 2).tsum_coe]
  refine ENNReal.tsum_le_tsum fun o => ?_
  by_cases h0 : wins3 (σ o) 0
  · have h2 : ¬ wins3 (σ o) 2 := fun h2 => no_joint_0_2 _ ⟨h0, h2⟩
    simp [h0, h2]
  · simpa [h0] using Set.indicator_le_self _ _ _

theorem no_weakest_of_failure_le {δ : ENNReal} (hδ : δ < 1 / 2) :
    ¬ ∃ (O : Type) (W : Fin 3 → PMF O),
      (∃ σ : O → Strat, ∀ m, (W m).toOuterMeasure {o | ¬ wins3 (σ o) m} ≤ δ) ∧
      ∀ (O' : Type) (W' : Fin 3 → PMF O'),
        (∃ σ : O' → Strat, ∀ m, (W' m).toOuterMeasure {o | ¬ wins3 (σ o) m} ≤ δ) →
          ∃ G : O' → PMF O, ∀ m, W m = (W' m).bind G := by
  rintro ⟨O, W, ⟨σ, hσ⟩, h⟩
  have key : ∀ (f : Fin 3 → Bool), Sufficient wins3 (graph f) →
      ∃ G : Bool → PMF O, ∀ m, W m = (PMF.pure (f m)).bind G := by
    rintro f ⟨s, hs⟩
    refine h Bool (fun m => PMF.pure (f m)) ⟨s, fun m => ?_⟩
    rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2]
    · exact zero_le
    · rw [PMF.support_pure, Set.disjoint_singleton_left]
      exact fun hn => hn (hs m _ rfl)
  obtain ⟨G₁, h₁⟩ := key P1 P1_sufficient
  obtain ⟨G₂, h₂⟩ := key P2 P2_sufficient
  have e : W 0 = W 2 := ((h₁ 0).trans (h₁ 1).symm).trans ((h₂ 1).trans (h₂ 2).symm)
  have hu : (1 : ENNReal) ≤ δ + δ := by
    calc (1 : ENNReal) = (W 2).toOuterMeasure Set.univ :=
          ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)).symm
      _ ≤ (W 2).toOuterMeasure ({o | ¬ wins3 (σ o) 0} ∪ {o | ¬ wins3 (σ o) 2}) :=
          (W 2).toOuterMeasure.mono fun o _ => not_and_or.1 (no_joint_0_2 (σ o))
      _ ≤ _ := MeasureTheory.measure_union_le _ _
      _ ≤ δ + δ := add_le_add (e ▸ hσ 0) (hσ 2)
  have := ENNReal.add_lt_add hδ hδ
  rw [ENNReal.add_halves] at this
  exact absurd hu (not_le.2 this)

theorem garbling_not_lattice :
    ∃ (P : Matrix (Fin 4) (Fin 3) ℝ) (Q : Matrix (Fin 4) (Fin 4) ℝ) (A B : Matrix (Fin 4) (Fin 2) ℝ),
      (∀ m, P m ∈ stdSimplex ℝ _) ∧ (∀ m, Q m ∈ stdSimplex ℝ _) ∧
      Garbles P A ∧ Garbles Q A ∧ Garbles P B ∧ Garbles Q B ∧
      ∀ (O : Type) [Fintype O] (C : Matrix (Fin 4) O ℝ),
        Garbles P C → Garbles Q C → Garbles C A → ¬ Garbles C B := by
  refine ⟨!![1, 0, 0; 1, 0, 0; 0, 1, 0; 0, 0, 1], !![1/2, 1/2, 0, 0; 0, 0, 1/2, 1/2; 1, 0, 0, 0; 0, 0, 1, 0],
    !![1/2, 1/2; 1/2, 1/2; 1, 0; 1, 0], !![1/2, 1/2; 1/2, 1/2; 1, 0; 0, 1], ?_, ?_,
    ⟨!![1/2, 1/2; 1, 0; 1, 0], ?_, ?_⟩, ⟨!![1, 0; 0, 1; 1, 0; 0, 1], ?_, ?_⟩,
    ⟨!![1/2, 1/2; 1, 0; 0, 1], ?_, ?_⟩, ⟨!![1, 0; 0, 1; 0, 1; 1, 0], ?_, ?_⟩, ?_⟩
  case refine_11 =>
    rintro O _ C ⟨J, -, hJ⟩ ⟨G, hG, hC⟩ ⟨H, hH, hA⟩ ⟨K, hK, hB⟩
    have c (o) : C 0 o = C 1 o := by simp [← hJ]
    have e (o) : C 0 o = 1/2 * G 0 o + 1/2 * G 1 o ∧ C 1 o = 1/2 * G 2 o + 1/2 * G 3 o ∧ C 2 o = G 0 o ∧
        C 3 o = G 2 o := by simp [← hC, Matrix.vecMul, dotProduct, Fin.sum_univ_succ]
    have hA' (m) := congrFun (congrFun hA m) 0
    have hB' (m) := congrFun (congrFun hB m) 0
    have a1 := hA' 1; have a2 := hA' 2; have a3 := hA' 3; have b2 := hB' 2; have b3 := hB' 3
    simp [Matrix.mul_apply] at a1 a2 a3 b2 b3
    have hle (o) : C 2 o * H o 0 + C 2 o * K o 0 - G 0 o ≤ C 3 o * K o 0 + (2 * (C 1 o * H o 0) - C 3 o * H o 0) := by
      obtain ⟨e0, e1, e2, e3⟩ := e o
      have h1 := (hH o).2; have k1 := (hK o).2
      simp only [Fin.sum_univ_two] at h1 k1
      have := (hH o).1 0; have := (hH o).1 1; have := (hK o).1 0; have := (hK o).1 1
      have := (hG 0).1 o; have := (hG 1).1 o; have := (hG 2).1 o; have := (hG 3).1 o; have := c o
      rw [e1, e2, e3]
      rcases le_total (H o 0 + K o 0) 1 <;> nlinarith
    have := Finset.sum_le_sum fun o (_ : o ∈ Finset.univ) => hle o
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, a1, a2, a3, b2, b3, (hG 0).2] at this
    norm_num at this
  all_goals first
    | (intro i; fin_cases i <;> simp [stdSimplex, Fin.forall_fin_succ, Fin.sum_univ_succ] <;> norm_num)
    | (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ])

theorem certain_success_iff {M O S : Type*} {wins : S → M → Prop} (W : M → PMF O) :
    (∃ σ : O → S, ∀ m, (W m).toOuterMeasure {o | wins (σ o) m} = 1) ↔
      Sufficient wins fun m o => o ∈ (W m).support :=
  exists_congr fun _ => forall_congr' fun _ => PMF.toOuterMeasure_apply_eq_one_iff _ _

theorem no_weakest_of_average_failure_le {δ : ENNReal} (hδ : δ < 1 / 2) :
    ¬ ∃ (O : Type) (W : Fin 3 → PMF O),
      (∃ σ : O → Strat, ((W 0).toOuterMeasure {o | ¬ wins3 (σ o) 0} +
        (W 2).toOuterMeasure {o | ¬ wins3 (σ o) 2}) / 2 ≤ δ) ∧
      ∀ (O' : Type) (W' : Fin 3 → PMF O'),
        (∃ σ : O' → Strat, ((W' 0).toOuterMeasure {o | ¬ wins3 (σ o) 0} +
          (W' 2).toOuterMeasure {o | ¬ wins3 (σ o) 2}) / 2 ≤ δ) →
          ∃ G : O' → PMF O, ∀ m, W m = (W' m).bind G := by
  rintro ⟨O, W, ⟨σ, hσ⟩, h⟩
  have key : ∀ (f : Fin 3 → Bool), Sufficient wins3 (graph f) →
      ∃ G : Bool → PMF O, ∀ m, W m = (PMF.pure (f m)).bind G := by
    rintro f ⟨s, hs⟩
    have h0 (m) : (PMF.pure (f m)).toOuterMeasure {o | ¬ wins3 (s o) m} = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, PMF.support_pure, Set.disjoint_singleton_left]
      exact fun hn => hn (hs m _ rfl)
    exact h Bool (fun m => PMF.pure (f m)) ⟨s, by simp [h0]⟩
  obtain ⟨G₁, h₁⟩ := key P1 P1_sufficient
  obtain ⟨G₂, h₂⟩ := key P2 P2_sufficient
  have e : W 0 = W 2 := ((h₁ 0).trans (h₁ 1).symm).trans ((h₂ 1).trans (h₂ 2).symm)
  have hu : (1 : ENNReal) ≤ (W 0).toOuterMeasure {o | ¬ wins3 (σ o) 0} +
      (W 2).toOuterMeasure {o | ¬ wins3 (σ o) 2} := by
    rw [e, ← (PMF.toOuterMeasure_apply_eq_one_iff (W 2) Set.univ).2 (Set.subset_univ _)]
    exact (MeasureTheory.measure_mono (μ := (W 2).toOuterMeasure)
      fun o _ => not_and_or.1 (no_joint_0_2 (σ o))).trans (MeasureTheory.measure_union_le _ _)
  exact absurd ((ENNReal.div_le_div_right hu 2).trans hσ) (not_le.2 hδ)

end Cascade.Observation.Calibration
