import Mathlib.Data.Set.Lattice.Image
import Mathlib.Algebra.Group.End

/-!
# Selecting among entries that contradict one another

A rule keeps the entries `K` of a family `Γ` of retained entries and drops the others.  When it keeps at least one, it
excludes some case that an entry admits unless every entry kept admits all the cases any entry admits
(`selection_loses_nothing_iff`).  This uses no symmetry and holds of a priority order as well.  Without keeping an
entry a rule can do otherwise: the union of the entries does not depend on their order, excludes no admitted case and is
consistent once some entry is.

Symmetry decides how many entries are kept.  If the entries are alike up to a renaming of the cases, a rule that
respects both renamings keeps none of them or all (`invariant_selection`), and all together retain the contradiction.  To
keep only some of them, and so perhaps reach a consistent result, a rule has to break the symmetry, as a priority order
does; by the first theorem it still excludes an admitted case, if none of the entries kept admits them all.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision

variable {ι M : Type*}

/-- For `K = ∅` both sides hold. -/
theorem selection_loses_nothing_iff (Γ : ι → Set M) (K : Set ι) :
    ⋃ i, Γ i ⊆ ⋂ i ∈ K, Γ i ↔ ∀ i ∈ K, Γ i = ⋃ j, Γ j := by
  rw [Set.subset_iInter₂_iff]
  exact forall₂_congr fun i _ => ⟨(Set.subset_iUnion Γ i).antisymm, fun h => h.ge⟩

/-- `sel` is unchanged when the entries are permuted and the cases renamed.  Under permutations of the entries alone it
could still prefer an entry for its content. -/
theorem invariant_selection (sel : (ι → Set M) → Set ι)
    (hsel : ∀ Γ (σ : Equiv.Perm ι) (π : Equiv.Perm M), sel (fun i => π '' Γ (σ i)) = σ ⁻¹' sel Γ) (Γ : ι → Set M)
    (hΓ : ∀ i j, ∃ (σ : Equiv.Perm ι) (π : Equiv.Perm M), σ i = j ∧ ∀ k, π '' Γ (σ k) = Γ k) :
    sel Γ = ∅ ∨ sel Γ = Set.univ := by
  refine (sel Γ).eq_empty_or_nonempty.imp_right fun ⟨j, hj⟩ => Set.eq_univ_of_forall fun i => ?_
  obtain ⟨σ, π, rfl, h⟩ := hΓ i j
  have := hsel Γ σ π
  rw [funext h] at this
  exact this ▸ hj

end Cascade.Inquiry.Revision
