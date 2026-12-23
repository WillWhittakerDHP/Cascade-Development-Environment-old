import Cascade.Reorganization
open Cascade

namespace Cascade.Reference.Placement

/-- Co-referring descriptions share every placement fact: placement is read through the bearer
(`fsem` of `constituent`).  Co-reference alone forces no two blobs to coincide; in a well-formed organization two atomic
blobs that hold the common bearer are the same blob (`atomic_placement_unique`). -/
theorem coref_transfers_placement (I : Input) (W : World) (L : List Law) (env : List Nat)
    (X : Nat) (t u : Tm) (h : fsem I W L env (.coref t u)) :
    fsem I W L env (.constituent X t) ↔ fsem I W L env (.constituent X u) := by
  rw [fsem] at h
  obtain ⟨b, ht, hu⟩ := h
  simp only [fsem, ht, hu]

end Cascade.Reference.Placement
