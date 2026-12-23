import Mathlib
import CascadeMemory.Family.UpperSets.Boundary

/-!
# Certificates for upper sets of finite sets

`U` is an upper set of finite subsets of a finite type `α` (ordered by inclusion).

* `eq_of_agree_on_boundary`: an upper set that agrees with `U` on its *boundary* (`Boundary.boundary`), its minimal
  members together with its maximal non-members, is `U`.  `U` itself is not assumed upper; for upper `U`,
  `Boundary.determines_iff` says moreover that no boundary point can be dropped, so the boundary is the least identity
  certificate (teaching set) of `U` among all upper sets.
* `meets_all_iff_compl_not_mem`, `minimalTransversal_iff`: blocker duality on `Finset α`.  A set meets every member of
  an upper `U` iff its complement is a non-member, so the minimal transversals of `U` are exactly the complements of the
  maximal non-members.  `Boundary.mem_blocker_iff` and `Boundary.maximal_compl_iff_minimal_blocker` are the forms on
  `Set β`.

A certificate of membership is smaller: if every minimal member has at most `k` elements, every member contains a member
with at most `k` elements (`Scope.witness_bound'`, on any carrier).

Every member contains a minimal member and every non-member lies below a maximal non-member by Mathlib's
`exists_minimal_le_of_wellFoundedLT` and `exists_maximal_ge_of_wellFoundedGT`: finsets are well-founded under `⊂`, and
over a finite type also under `⊃`.
-/

namespace Cascade.Family.UpperSets.Certificates

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Determining set: an upper set agreeing with `U` on `U`'s minimal members and maximal
non-members equals `U`. (`U` itself need not be an upper set.) -/
theorem eq_of_agree_on_boundary {U V : Set (Finset α)} (hV : IsUpperSet V)
    (hmin : ∀ m, Minimal (· ∈ U) m → m ∈ V)
    (hmax : ∀ M, Maximal (· ∉ U) M → M ∉ V) : U = V := by
  ext s
  constructor
  · intro hs
    obtain ⟨m, hms, hm⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ U) _ hs
    exact hV hms (hmin m hm)
  · intro hs
    by_contra hns
    obtain ⟨M, hsM, hM⟩ := exists_maximal_ge_of_wellFoundedGT (· ∉ U) _ hns
    exact hmax M hM (hV hsM hs)

/-- Blocker duality, pointwise: `T` meets every member of an upper set `U` iff the complement of
`T` is not a member. -/
theorem meets_all_iff_compl_not_mem {U : Set (Finset α)} (hU : IsUpperSet U) (T : Finset α) :
    (∀ s ∈ U, (s ∩ T).Nonempty) ↔ Tᶜ ∉ U := by
  constructor
  · intro h hT
    obtain ⟨x, hx⟩ := h _ hT
    simp at hx
  · intro hT s hs
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hT
    refine hU ?_ hs
    intro x hx
    rw [Finset.mem_compl]
    intro hxT
    have : x ∈ s ∩ T := Finset.mem_inter.mpr ⟨hx, hxT⟩
    simp [hne] at this

/-- Blocker duality: the minimal transversals of an upper set are exactly the complements of its
maximal non-members. -/
theorem minimalTransversal_iff {U : Set (Finset α)} (hU : IsUpperSet U) (T : Finset α) :
    Minimal (fun T => ∀ s ∈ U, (s ∩ T).Nonempty) T ↔ Maximal (· ∉ U) Tᶜ := by
  have key := meets_all_iff_compl_not_mem hU
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(key T).1 h1, fun M hM hle => ?_⟩
    have hT' : ∀ s ∈ U, (s ∩ Mᶜ).Nonempty := (key Mᶜ).2 (by simpa using hM)
    have hsub : Mᶜ ⊆ T := by simpa using Finset.compl_subset_compl.mpr hle
    have h3 : T ⊆ Mᶜ := h2 hT' hsub
    simpa using Finset.compl_subset_compl.mpr h3
  · rintro ⟨h1, h2⟩
    refine ⟨(key T).2 h1, fun S hS hle => ?_⟩
    have hS' : Sᶜ ∉ U := (key S).1 hS
    have h3 : Sᶜ ⊆ Tᶜ := h2 hS' (Finset.compl_subset_compl.mpr hle)
    exact Finset.compl_subset_compl.mp h3

end Cascade.Family.UpperSets.Certificates
