import Cascade.Reorganization

/-!
# Co-referring descriptions have the same placement

Descriptions that co-refer in an interpretation are constituents of the same blobs (`coref_transfers_placement`).
-/

open Cascade

namespace Cascade.Reference.Placement

theorem coref_transfers_placement (I : Input) (W : World) (L : List Law) (env : List Nat)
    (X : Nat) (t u : Tm) (h : fsem I W L env (.coref t u)) :
    fsem I W L env (.constituent X t) ↔ fsem I W L env (.constituent X u) := by
  rw [fsem] at h
  obtain ⟨b, ht, hu⟩ := h
  simp only [fsem, ht, hu]

end Cascade.Reference.Placement
