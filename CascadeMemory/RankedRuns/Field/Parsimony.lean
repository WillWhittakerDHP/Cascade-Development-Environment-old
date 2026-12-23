import CascadeMemory.RankedRuns.Field.Basic

/-!
# Best explanations under positive additive rankings

An additive ranking (`addRank`) has a feasible set `F` and charges a feasible explanation `h` the sum of the weights of
its violated reports `V h`. Over all strictly positive natural weights, the best explanations are together the
parsimonious ones (Reiter): the feasible ones whose `V h` is inclusion-minimal among feasible ones,
`MinimalFor (· ∈ F) V h` (`iUnion_field_additive`, `forall_best_additive_iff`). A feasible explanation can be best under
some ranking with the same feasible set and under no positive additive one (`exists_best_not_best_additive`). Graded law
costs are treated in `CascadeMemory.RankedRuns.Field.GradedLaw`.
-/

set_option linter.unusedSectionVars false

namespace Cascade.RankedRuns.Field

namespace Parsimony

open Set

variable {H J α : Type*} [Fintype J] [DecidableEq J]

open Classical in
/-- Additive ranking over a hard law: on `F`, the sum of the weights of the violated reports
`V h`; off `F`, `⊤`. -/
noncomputable def addRank (F : Set H) (V : H → Finset J) (w : J → ℕ) (h : H) : ℕ∞ :=
  if h ∈ F then ((∑ j ∈ V h, w j : ℕ) : ℕ∞) else ⊤

lemma feasible_addRank (F : Set H) (V : H → Finset J) (w : J → ℕ) :
    Feasible (addRank F V w) = F := by
  ext h; by_cases hh : h ∈ F <;> simp [Feasible, addRank, hh]

theorem minimal_of_mem_best {F : Set H} {V : H → Finset J} {w : J → ℕ} (hw : ∀ j, 0 < w j)
    {h : H} (hb : h ∈ Best (addRank F V w)) : MinimalFor (· ∈ F) V h := by
  have hF : h ∈ F := by
    have := hb.1; rwa [feasible_addRank] at this
  refine ⟨hF, fun h' hF' hsub => ?_⟩
  by_contra hne
  obtain ⟨j, hjh, hjh'⟩ := Finset.exists_of_ssubset ⟨hsub, hne⟩
  have hlt : ∑ i ∈ V h', w i < ∑ i ∈ V h, w i :=
    Finset.sum_lt_sum_of_subset hsub hjh hjh' (hw j) (fun _ _ _ => Nat.zero_le _)
  have hle := hb.2 h'
  simp only [addRank, hF, hF', if_true, Nat.cast_le] at hle
  omega

/-- Weight 1 on `h`'s violated reports, `card J + 1` elsewhere. -/
def sepWeight (V : H → Finset J) (h : H) (j : J) : ℕ :=
  if j ∈ V h then 1 else Fintype.card J + 1

lemma sepWeight_pos (V : H → Finset J) (h : H) (j : J) : 0 < sepWeight V h j := by
  unfold sepWeight; split_ifs <;> omega

theorem mem_best_of_minimal {F : Set H} {V : H → Finset J} {h : H} (hm : MinimalFor (· ∈ F) V h) :
    h ∈ Best (addRank F V (sepWeight V h)) := by
  refine ⟨by rw [feasible_addRank]; exact hm.1, fun h' => ?_⟩
  by_cases hF' : h' ∈ F
  · simp only [addRank, hm.1, hF', if_true, Nat.cast_le]
    have hself : ∑ j ∈ V h, sepWeight V h j = (V h).card := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun j hj => by simp [sepWeight, hj]
    by_cases hsub : V h' ⊆ V h
    · rw [hsub.antisymm (hm.2 hF' hsub)]
    · obtain ⟨j, hj', hj⟩ := Finset.not_subset.1 hsub
      have h1 : sepWeight V h j ≤ ∑ i ∈ V h', sepWeight V h i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj'
      have h2 : (V h).card ≤ Fintype.card J := Finset.card_le_univ _
      have hj1 : sepWeight V h j = Fintype.card J + 1 := by simp [sepWeight, hj]
      rw [hj1] at h1
      rw [hself]; omega
  · simp [addRank, hF']

theorem iUnion_field_additive (F : Set H) (V : H → Finset J) (q : H → α) :
    (⋃ w ∈ {w : J → ℕ | ∀ j, 0 < w j}, field (addRank F V w) q) = q '' {h | MinimalFor (· ∈ F) V h} := by
  ext a
  simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨w, hw, h, hb, rfl⟩; exact ⟨h, minimal_of_mem_best hw hb, rfl⟩
  · rintro ⟨h, hm, rfl⟩
    exact ⟨sepWeight V h, sepWeight_pos V h, h, mem_best_of_minimal hm, rfl⟩

theorem forall_best_additive_iff (F : Set H) (V : H → Finset J) (P : H → Prop) :
    (∀ w : J → ℕ, (∀ j, 0 < w j) → ∀ h ∈ Best (addRank F V w), P h) ↔
      ∀ h, MinimalFor (· ∈ F) V h → P h := by
  constructor
  · intro hP h hm; exact hP _ (sepWeight_pos V h) h (mem_best_of_minimal hm)
  · intro hP w hw h hb; exact hP h (minimal_of_mem_best hw hb)

/-! ### An explanation that no positive additive ranking selects -/

/-- The states are `0, 1, 2`; report `0` says "state `0`" and report `1` says "state `1`". -/
def Vw (h : Fin 3) : Finset (Fin 2) := Finset.univ.filter fun j => (h : ℕ) ≠ j

theorem exists_best_not_best_additive :
    (2 : Fin 3) ∈ Feasible (addRank univ Vw (fun _ => 1)) ∧
    (∀ w : Fin 2 → ℕ, (∀ j, 0 < w j) → (2 : Fin 3) ∉ Best (addRank univ Vw w)) ∧
    (∃ θ : Fin 3 → ℕ∞, Feasible θ = univ ∧ (2 : Fin 3) ∈ Best θ) := by
  refine ⟨by rw [feasible_addRank]; trivial, fun w hw hb => ?_,
    ⟨pick univ 2, feasible_pick (mem_univ _), mem_best_pick _ _⟩⟩
  have hm := minimal_of_mem_best hw hb
  have := hm.2 (mem_univ 0) (by decide)
  exact absurd this (by decide)

end Parsimony

end Cascade.RankedRuns.Field
