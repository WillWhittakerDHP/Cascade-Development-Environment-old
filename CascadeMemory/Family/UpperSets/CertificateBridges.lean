import CascadeMemory.Family.UpperSets.Certificates
import CascadeMemory.Support.Comparisons.Menus
import CascadeMemory.Inquiry.RestrictionFutures.MeetFutures

open Cascade.Support.Comparisons (Determined Fits agree_iff_fits)
open Cascade.Support.Comparisons (Agree Settles)
open Cascade.Withdrawal (IsGround)
open Cascade.Inquiry.RestrictionFutures.MeetFutures (IsMaxOut)
open Cascade.Family.UpperSets.Boundary (boundary)

/-!
# Upper-set certificates, duality of minimal members and maximal non-members, and comparisons

Duality.  An upper set of finsets is determined by its minimal members and also by its maximal non-members
(`finset_min_eq_iff_maxOut_eq`).  Transport along `Finset α → Set α` gives a second derivation of
`Cascade.Inquiry.RestrictionFutures.MeetFutures.min_eq_iff_maxOut_eq` from
`Cascade.Family.UpperSets.Certificates.eq_of_agree_on_boundary`; it is kept as an `example`.  Minimal members are there
`Cascade.Withdrawal.IsGround`, and maximal non-members `MeetFutures.IsMaxOut`.

Comparisons.  `Boundary.determines_iff` says that the menu `T` identifies the upper set `U` among upper sets iff it
contains the boundary of `U` (`teaches_iff_agree`).  Equivalently every comparison's answer is determined by the results
of `U` on `T` (`teaches_iff_forall_determined`), or every `K₀` lies in
`upperClosure (T ∩ U) ∪ lowerClosure (T \ U)` (`boundary_subset_iff_up_down`; pointwise, for consistent results, this
is `Cascade.Support.Comparisons.determined_iff`).

To settle the identity of the family is to settle every membership bit (`settles_id_iff_forall_settles_mem`).  A menu
settles "`K₀ ∈ U`" over all upper sets iff `K₀` is on it (`Cascade.Support.Comparisons.settles_upper_mem_iff`), so the
identity is settled over all upper sets at once only by the whole carrier.
-/

namespace Cascade.Family.UpperSets.Certificates.Bridges

open Certificates

set_option linter.unusedSectionVars false

/-! ## Duality -/

section Duality

section FinsetLevel

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Two upper sets of finsets with the same minimal members are equal; a corollary of
`eq_of_agree_on_boundary`. -/
theorem eq_of_minimal_iff {U V : Set (Finset α)} (hU : IsUpperSet U) (hV : IsUpperSet V)
    (h : ∀ S, Minimal (· ∈ U) S ↔ Minimal (· ∈ V) S) : U = V := by
  refine eq_of_agree_on_boundary hV (fun m hm => ((h m).1 hm).prop) (fun M hM hMV => ?_)
  obtain ⟨m, hmM, hm⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ V) _ hMV
  exact hM.prop (hU hmM ((h m).2 hm).prop)

/-- Two upper sets of finsets with the same maximal non-members are equal; a corollary of
`eq_of_agree_on_boundary`. -/
theorem eq_of_maximal_iff {U V : Set (Finset α)} (hU : IsUpperSet U) (hV : IsUpperSet V)
    (h : ∀ M, Maximal (· ∉ U) M ↔ Maximal (· ∉ V) M) : U = V := by
  refine eq_of_agree_on_boundary hV (fun m hm => ?_) (fun M hM => ((h M).1 hM).prop)
  by_contra hmV
  obtain ⟨M, hmM, hM⟩ := exists_maximal_ge_of_wellFoundedGT (· ∉ V) _ hmV
  exact ((h M).2 hM).prop (hU hmM hm.prop)

theorem finset_min_eq_iff_maxOut_eq {U V : Set (Finset α)} (hU : IsUpperSet U)
    (hV : IsUpperSet V) :
    ((∀ S, Minimal (· ∈ U) S ↔ Minimal (· ∈ V) S) ↔ U = V) ∧
      ((∀ M, Maximal (· ∉ U) M ↔ Maximal (· ∉ V) M) ↔ U = V) :=
  ⟨⟨eq_of_minimal_iff hU hV, fun h => h ▸ fun _ => Iff.rfl⟩,
    ⟨eq_of_maximal_iff hU hV, fun h => h ▸ fun _ => Iff.rfl⟩⟩

end FinsetLevel

section Transport

variable {α : Type} [Fintype α] [DecidableEq α]

/-- A family of subsets, read on finsets through the coercion. -/
def pull (U : Set (Set α)) : Set (Finset α) := {s | (↑s : Set α) ∈ U}

theorem isUpperSet_pull {U : Set (Set α)} (hU : IsUpperSet U) : IsUpperSet (pull U) :=
  fun _ _ hab ha => hU (Finset.coe_subset.2 hab) ha

theorem exists_coe (T : Set α) : ∃ t : Finset α, (↑t : Set α) = T :=
  ⟨(Set.toFinite T).toFinset, Set.Finite.coe_toFinset _⟩

theorem pull_injective {U V : Set (Set α)} (h : pull U = pull V) : U = V := by
  ext T
  obtain ⟨t, rfl⟩ := exists_coe T
  exact Set.ext_iff.1 h t

theorem isGround_coe (U : Set (Set α)) (s : Finset α) :
    IsGround U (↑s : Set α) ↔ Minimal (· ∈ pull U) s := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun t ht hts => ?_⟩
    by_contra hst
    exact h2 (↑t : Set α) (ssubset_iff_subset_not_subset.2
      ⟨Finset.coe_subset.2 hts, fun h => hst (Finset.coe_subset.1 h)⟩) ht
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun T hT hTU => ?_⟩
    obtain ⟨t, rfl⟩ := exists_coe T
    obtain ⟨hts, hst⟩ := ssubset_iff_subset_not_subset.1 hT
    exact hst (Finset.coe_subset.2 (@h2 t hTU (Finset.coe_subset.1 hts)))

theorem isMaxOut_coe (U : Set (Set α)) (s : Finset α) :
    IsMaxOut U (↑s : Set α) ↔ Maximal (· ∉ pull U) s := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun t ht hst => ?_⟩
    by_contra hts
    exact ht (h2 (↑t : Set α) (ssubset_iff_subset_not_subset.2
      ⟨Finset.coe_subset.2 hst, fun h => hts (Finset.coe_subset.1 h)⟩))
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun T hT => ?_⟩
    by_contra hTU
    obtain ⟨t, rfl⟩ := exists_coe T
    obtain ⟨hst, hts⟩ := ssubset_iff_subset_not_subset.1 hT
    exact hts (Finset.coe_subset.2 (@h2 t hTU (Finset.coe_subset.1 hst)))

end Transport

/-- The statement of `Cascade.Inquiry.RestrictionFutures.MeetFutures.min_eq_iff_maxOut_eq`, derived from
`Cascade.Family.UpperSets.Certificates.eq_of_agree_on_boundary`. -/
example {α : Type} [Finite α] {U V : Set (Set α)} (hU : IsUpperSet U)
    (hV : IsUpperSet V) :
    ((∀ S, IsGround U S ↔ IsGround V S) ↔ U = V) ∧ ((∀ M, IsMaxOut U M ↔ IsMaxOut V M) ↔ U = V) := by
  haveI := Fintype.ofFinite α
  classical
  refine ⟨⟨fun h => pull_injective (eq_of_minimal_iff (isUpperSet_pull hU) (isUpperSet_pull hV)
      fun s => ?_), fun h => h ▸ fun _ => Iff.rfl⟩,
    ⟨fun h => pull_injective (eq_of_maximal_iff (isUpperSet_pull hU) (isUpperSet_pull hV)
      fun s => ?_), fun h => h ▸ fun _ => Iff.rfl⟩⟩
  · exact (isGround_coe U s).symm.trans ((h _).trans (isGround_coe V s))
  · exact (isMaxOut_coe U s).symm.trans ((h _).trans (isMaxOut_coe V s))

end Duality

/-! ## Comparisons -/

section Comparisons

section AnyOrder

/-- Pointwise agreement on `T` is agreement of the traces on `T`. -/
theorem agree_iff_inter_eq {X : Type*} (U V T : Set X) :
    (∀ K ∈ T, K ∈ U ↔ K ∈ V) ↔ V ∩ T = U ∩ T := by
  constructor
  · intro h
    ext K
    exact ⟨fun ⟨hV, hT⟩ => ⟨(h K hT).2 hV, hT⟩, fun ⟨hU, hT⟩ => ⟨(h K hT).1 hU, hT⟩⟩
  · intro h K hK
    exact ⟨fun hU => ((Set.ext_iff.1 h K).2 ⟨hU, hK⟩).1,
      fun hV => ((Set.ext_iff.1 h K).1 ⟨hV, hK⟩).1⟩

variable {X : Type}

/-- Settling the identity of the family is settling every membership bit, on any rival class. -/
theorem settles_id_iff_forall_settles_mem {R : Set (Set X)} {M : Set X} :
    Settles R M id ↔ ∀ K₀, Settles R M (fun U => K₀ ∈ U) := by
  constructor
  · intro h K₀ U hU V hV ha
    exact congrArg (K₀ ∈ ·) (h U hU V hV ha)
  · intro h U hU V hV ha
    ext K
    exact Iff.of_eq (h K U hU V hV ha)

end AnyOrder

variable {α : Type} [Fintype α] [DecidableEq α]

/-- `Boundary.determines_iff` for menus: among upper sets, every rival agreeing with `U` on the menu `T` is `U` iff `T`
contains the boundary of `U`. -/
theorem teaches_iff_agree {U : Set (Finset α)} (hU : IsUpperSet U) (T : Set (Finset α)) :
    (∀ V ∈ {W : Set (Finset α) | IsUpperSet W}, Agree T U V → U = V) ↔ boundary U ⊆ T := by
  rw [← Boundary.determines_iff hU]
  exact ⟨fun h V hV ha => (h V hV ((agree_iff_inter_eq U V T).2 ha)).symm,
    fun h V hV ha => (h V hV ((agree_iff_inter_eq U V T).1 ha)).symm⟩

/-- `T` contains the boundary of `U` iff every comparison `K₀` is `Determined` by `U`'s results on `T` (positives
`T ∩ U`, negatives `T \ U`). -/
theorem teaches_iff_forall_determined {U : Set (Finset α)} (hU : IsUpperSet U)
    (T : Set (Finset α)) :
    boundary U ⊆ T ↔ ∀ K₀, Determined (T ∩ U) (T \ U) K₀ := by
  rw [← teaches_iff_agree hU T]
  constructor
  · intro h K₀ V W hV hW hfV hfW
    rw [← h V hV (agree_iff_fits.2 hfV), ← h W hW (agree_iff_fits.2 hfW)]
  · intro h V hV ha
    have hfU : Fits (T ∩ U) (T \ U) U := agree_iff_fits.1 (fun _ _ => Iff.rfl)
    ext K
    exact h K U V hU hV hfU (agree_iff_fits.1 ha)

/-- `T` contains the boundary of `U` iff every comparison lies above a positive result or below a negative one. -/
theorem boundary_subset_iff_up_down {U : Set (Finset α)} (hU : IsUpperSet U)
    (T : Set (Finset α)) :
    boundary U ⊆ T ↔
      ∀ K₀, K₀ ∈ (upperClosure (T ∩ U) : Set (Finset α)) ∪ (lowerClosure (T \ U) : Set (Finset α)) := by
  constructor
  · intro h K₀
    by_cases hK : K₀ ∈ U
    · obtain ⟨m, hmK, hm⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ U) _ hK
      have hmB : m ∈ boundary U := Or.inl hm
      exact Or.inl ⟨m, ⟨h hmB, hm.prop⟩, hmK⟩
    · obtain ⟨M, hKM, hM⟩ := exists_maximal_ge_of_wellFoundedGT (· ∉ U) _ hK
      have hMB : M ∈ boundary U := Or.inr hM
      exact Or.inr ⟨M, ⟨h hMB, hM.prop⟩, hKM⟩
  · intro h K hK
    rcases hK with hm | hM
    · have hm' : Minimal (· ∈ U) K := hm
      rcases h K with ⟨p, ⟨hpT, hpU⟩, hpK⟩ | ⟨n, ⟨_, hnU⟩, hKn⟩
      · have hpK' : p = K := le_antisymm hpK (hm'.2 hpU hpK)
        rw [← hpK']
        exact hpT
      · exact absurd (hU hKn hm'.prop) hnU
    · have hM' : Maximal (· ∉ U) K := hM
      rcases h K with ⟨p, ⟨_, hpU⟩, hpK⟩ | ⟨n, ⟨hnT, hnU⟩, hKn⟩
      · exact absurd (hU hpK hpU) hM'.prop
      · have hnK : n = K := le_antisymm (hM'.2 hnU hKn) hKn
        rw [← hnK]
        exact hnT

end Comparisons

/-! ## Small examples -/

/-- On two points, the boundary of the family of all finsets is `{∅}`. -/
theorem boundary_univ_fin2 : boundary (Set.univ : Set (Finset (Fin 2))) = {∅} := by
  ext K
  constructor
  · rintro (hK | hK)
    · have hK' : Minimal (· ∈ (Set.univ : Set (Finset (Fin 2)))) K := hK
      exact Finset.subset_empty.1 (hK'.2 (Set.mem_univ ∅) (Finset.empty_subset K))
    · have hK' : Maximal (· ∉ (Set.univ : Set (Finset (Fin 2)))) K := hK
      exact absurd (Set.mem_univ K) hK'.prop
  · rintro rfl
    exact Or.inl ⟨Set.mem_univ _, fun L _ _ => Finset.empty_subset L⟩

/-- The single labelled point `∅` singles out `univ` among all upper sets on two points. -/
theorem teaches_univ_fin2 :
    ∀ V : Set (Finset (Fin 2)), IsUpperSet V →
      (∀ K ∈ ({∅} : Set (Finset (Fin 2))), K ∈ Set.univ ↔ K ∈ V) → V = Set.univ :=
  fun V hV h => ((teaches_iff_agree isUpperSet_univ _).2 boundary_univ_fin2.le V hV h).symm

/-- Boundary case: the empty menu does not single out `univ`. -/
theorem not_teaches_univ_fin2_empty :
    ¬ ∀ V : Set (Finset (Fin 2)), IsUpperSet V →
      (∀ K ∈ (∅ : Set (Finset (Fin 2))), K ∈ Set.univ ↔ K ∈ V) → V = Set.univ := by
  intro H
  have h := (teaches_iff_agree isUpperSet_univ _).1 fun V hV ha => (H V hV ha).symm
  have hmem : (∅ : Finset (Fin 2)) ∈ boundary (Set.univ : Set (Finset (Fin 2))) := by
    rw [boundary_univ_fin2]
    exact Set.mem_singleton _
  simpa using h hmem

end Cascade.Family.UpperSets.Certificates.Bridges
