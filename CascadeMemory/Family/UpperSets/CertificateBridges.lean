import CascadeMemory.Family.UpperSets.Boundary
import CascadeMemory.Support.Comparisons.Menus

open Cascade.Support.Comparisons (Determined Fits agree_iff_fits)
open Cascade.Support.Comparisons (Agree Settles)
open Cascade.Family.UpperSets.Boundary (boundary)

/-!
# Upper-set certificates and comparisons

`Boundary.determines_iff` says that the menu `T` identifies the upper set `U` among upper sets iff it
contains the boundary of `U` (`teaches_iff_agree`).  Equivalently every comparison's answer is determined by the results
of `U` on `T` (`teaches_iff_forall_determined`), or every `K₀` lies in
`upperClosure (T ∩ U) ∪ lowerClosure (T \ U)` (`boundary_subset_iff_up_down`; pointwise, for consistent results, this
is `Cascade.Support.Comparisons.determined_iff`).

To settle the identity of the family is to settle every membership bit (`settles_id_iff_forall_settles_mem`).  A menu
settles "`K₀ ∈ U`" over all upper sets iff `K₀` is on it (`Cascade.Support.Comparisons.settles_upper_mem_iff`), so the
identity is settled over all upper sets at once only by the whole carrier.
-/

namespace Cascade.Family.UpperSets.Certificates.Bridges

set_option linter.unusedSectionVars false

/-! ## Comparisons -/

section Comparisons

section AnyOrder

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

theorem teaches_iff_agree {U : Set (Finset α)} (hU : IsUpperSet U) (T : Set (Finset α)) :
    (∀ V ∈ {W : Set (Finset α) | IsUpperSet W}, Agree T U V → U = V) ↔ boundary U ⊆ T := by
  rw [← Boundary.determines_iff hU]
  exact ⟨fun h V hV ha => (h V hV ((agree_iff_inter_eq U V T).2 ha)).symm,
    fun h V hV ha => (h V hV ((agree_iff_inter_eq U V T).1 ha)).symm⟩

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

theorem teaches_univ_fin2 :
    ∀ V : Set (Finset (Fin 2)), IsUpperSet V →
      (∀ K ∈ ({∅} : Set (Finset (Fin 2))), K ∈ Set.univ ↔ K ∈ V) → V = Set.univ :=
  fun V hV h => ((teaches_iff_agree isUpperSet_univ _).2 boundary_univ_fin2.le V hV h).symm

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
