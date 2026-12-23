import CascadeMemory.Settling.Obstructions.AccessWitnessBound

open Cascade.Inquiry.Issues.ObstructionBreaking (KWitnessed)


/-!
# The impossibility / identity duality for a down-closed issue

`obstruction_certificates` instantiates both certificates on one down-closed issue `I` over a finite situation set:

* the obstructions of `I` are the minimal non-members of `I`;
* **one verdict** (impossibility): a state fails to resolve iff it contains an obstruction, and when `I` is
  `k`-witnessed that obstruction can be taken with at most `k` elements; `k = |W|` always serves
  (`kWitnessed_natCard`);
* **whole family** (identity): a set `D` of labelled states singles `I` out among down-closed issues iff `D` contains
  every obstruction and every maximal resolving state.
-/

namespace Cascade.Family.UpperSets.ObstructionDuality

open _root_.Inquiry.Resolution Inquiry.Issues.ObstructionBreaking Inquiry.Issues.MentionSome Boundary
  Settling.Obstructions.AccessWitness

variable {W : Type}

/-- Over finite `W` every issue is `|W|`-witnessed. -/
theorem kWitnessed_natCard [Finite W] (I : Issue W) : KWitnessed (Nat.card W) I := by
  rw [kWitnessed_iff]
  intro S _
  calc S.ncard ≤ (Set.univ : Set W).ncard := Set.ncard_le_ncard (Set.subset_univ S)
    _ = Nat.card W := Set.ncard_univ W

/-- **Both certificates on one issue.** For a down-closed issue `I` over finitely many situations
that is `k`-witnessed:
1. the obstructions of `I` are exactly the minimal non-members of `I`;
2. (one verdict) a state `Γ` fails to resolve iff it contains an obstruction with at most `k`
   elements;
3. (whole family) a set `D` of states determines `I` among down-closed issues iff `D` contains
   every obstruction of `I` and every maximal resolving state of `I`. -/
theorem obstruction_certificates [Finite W] {I : Issue W} (hI : IsLowerSet (I : Set (Set W)))
    {k : ℕ} (hk : KWitnessed k I) :
    (∀ S, IsObstruction I S ↔ S ∈ minimals (I : Set (Set W))ᶜ) ∧
    (∀ Γ : Set W, Γ ∉ I ↔ ∃ S ⊆ Γ, IsObstruction I S ∧ S.ncard ≤ k) ∧
    (∀ D : Set (Set W),
      (∀ J : Issue W, IsLowerSet (J : Set (Set W)) → J ∩ D = I ∩ D → J = I) ↔
        {S | IsObstruction I S} ∪ {S | Maximal (· ∈ I) S} ⊆ D) := by
  refine ⟨isObstruction_iff_mem_minimals_compl I, fun Γ => ⟨fun hΓ => ?_, ?_⟩,
    determines_lowerIssue_iff hI⟩
  · obtain ⟨S, hSΓ, hS⟩ := exists_obstruction_of_not_mem (Set.toFinite Γ) hΓ
    exact ⟨S, hSΓ, hS, (kWitnessed_iff k I).1 hk S hS⟩
  · rintro ⟨S, hSΓ, hS, -⟩ hΓ
    exact hS.1 (hI hSΓ hΓ)

/-- Small example: the triangle `mentionSome Tri` on three situations is 3-witnessed; the whole
family does not resolve, so it contains an obstruction with at most 3 elements. -/
example : ∃ S ⊆ (Set.univ : Set (Fin 3)), IsObstruction (mentionSome Tri) S ∧ S.ncard ≤ 3 := by
  have hk : KWitnessed 3 (mentionSome Tri) := by
    have := kWitnessed_natCard (W := Fin 3) (mentionSome Tri)
    simpa using this
  exact ((obstruction_certificates (isLowerSet_mentionSome Tri) hk).2.1 Set.univ).1
    Tri_univ_not_mem

/-- Boundary case: finiteness is needed for the one-verdict certificate. The finite subsets of `ℕ`
form a down-closed issue at which `univ` fails, yet `univ` contains no obstruction. -/
theorem one_verdict_needs_finite :
    IsLowerSet ({s : Set ℕ | s.Finite} : Set (Set ℕ)) ∧
      ¬ ∀ Γ : Set ℕ, Γ ∉ ({s : Set ℕ | s.Finite} : Issue ℕ) ↔
        ∃ S ⊆ Γ, IsObstruction ({s : Set ℕ | s.Finite} : Issue ℕ) S := by
  obtain ⟨hdown, huniv, hno⟩ := finiteSets_no_obstruction
  refine ⟨fun a b hba ha => hdown a b hba ha, fun h => ?_⟩
  obtain ⟨S, -, hS⟩ := (h Set.univ).1 huniv
  exact hno ⟨S, hS⟩

end Cascade.Family.UpperSets.ObstructionDuality
