import CascadeMemory.Observation.Recovery.Exactness

/-!
# The eigenvector test is exact for every target iff the never-seen dynamics is diagonalizable

By `pbh_exact_for_all_targets_iff` the eigenvector test over `K` is sufficient for every target iff the unread
eigenvectors span the never-seen subspace.  That is diagonalizability over `K` of the dynamics restricted to it.
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery.Exactness

theorem neverSeen_le_pbhSpan_iff {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (A : Module.End K V) (C : V →ₗ[K] W) :
    neverSeen A C ≤ pbhSpan A C ↔
      ⨆ μ, Module.End.eigenspace (A.restrict (neverSeen_invariant A C)) μ = ⊤ := by
  have key : (⨆ μ, Module.End.eigenspace (A.restrict (neverSeen_invariant A C)) μ).map
      (neverSeen A C).subtype = pbhSpan A C := by
    rw [Submodule.map_iSup]
    refine iSup_congr fun μ => ?_
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Module.End.mem_eigenspace_iff.2 (congrArg Subtype.val (Module.End.mem_eigenspace_iff.1 hx)),
        by simpa using mem_neverSeen.1 x.2 0⟩
    · intro hv
      exact ⟨⟨v, pbhSpan_le_neverSeen A C (Submodule.mem_iSup_of_mem μ hv)⟩,
        Module.End.mem_eigenspace_iff.2 (Subtype.ext (Module.End.mem_eigenspace_iff.1 hv.1)), rfl⟩
  rw [← key]
  refine ⟨fun h => eq_top_iff.2 fun x _ => ?_, fun h => by rw [h]; simp⟩
  obtain ⟨y, hy, e⟩ := h x.2
  rwa [← Subtype.ext e]

end Cascade.Observation.Recovery.Exactness
