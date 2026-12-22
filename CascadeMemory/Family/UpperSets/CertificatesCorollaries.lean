import CascadeMemory.Family.UpperSets.Boundary
import CascadeMemory.Family.UpperSets.Certificates

/-!
# B013 — `Cascade.Family.UpperSets.Certificates` statements as corollaries of B012's `UpperBoundary`

Research Lean (not adopted), commission B013, participant formalizer-2, Cascade 1.0.1
(build 1.0.1+lean4.36.0).

Each theorem below restates, word for word (same binders, same conclusion), a declaration of the
B013 module `UpperSetCertificates` (workspace b013-certificates, commit 2f5f1163,
`Research/UpperSetCertificates.lean`), and proves it from B012's
`Family/UpperSets/Boundary.lean` by a one-step instantiation at the poset `Finset α`. That
module is not importable here, so agreement with it is textual.

Not derived here: `eq_of_agree_on_boundary` (it does not assume `U` upper, while B012's
`determines_iff` does), and the Finset blocker lemmas `meets_all_iff_compl_not_mem`,
`minimalTransversal_iff` (B012 states blocker duality on `Set β`, not on `Finset α`).
-/

namespace Cascade.Family.UpperSets

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `Certificates.boundary U` is B012's `boundary U` at the poset `Finset α`, by `rfl`. -/
theorem boundary_eq (U : Set (Finset α)) :
    UpperSets.Boundary.boundary U = {K | Minimal (· ∈ U) K} ∪ {K | Maximal (· ∉ U) K} := rfl


/-- Pointwise agreement on `T` is agreement of the traces on `T`. -/
theorem agree_iff_inter_eq (U V T : Set (Finset α)) :
    (∀ K ∈ T, K ∈ U ↔ K ∈ V) ↔ V ∩ T = U ∩ T := by
  constructor
  · intro h
    ext K
    exact ⟨fun ⟨hV, hT⟩ => ⟨(h K hT).2 hV, hT⟩, fun ⟨hU, hT⟩ => ⟨(h K hT).1 hU, hT⟩⟩
  · intro h K hK
    exact ⟨fun hU => ((Set.ext_iff.1 h K).2 ⟨hU, hK⟩).1,
      fun hV => ((Set.ext_iff.1 h K).1 ⟨hV, hK⟩).1⟩

/-- `Cascade.Family.UpperSets.Certificates.teaches_iff`, from B012's `determines_iff`. -/
theorem teaches_iff {U : Set (Finset α)} (hU : IsUpperSet U) (T : Set (Finset α)) :
    (∀ V, IsUpperSet V → (∀ K ∈ T, K ∈ U ↔ K ∈ V) → V = U) ↔
      UpperSets.Boundary.boundary U ⊆ T := by
  rw [← UpperSets.Boundary.determines_iff hU]
  exact ⟨fun h V hV hagree => h V hV ((agree_iff_inter_eq U V T).2 hagree),
    fun h V hV hagree => h V hV ((agree_iff_inter_eq U V T).1 hagree)⟩

end Cascade.Family.UpperSets
