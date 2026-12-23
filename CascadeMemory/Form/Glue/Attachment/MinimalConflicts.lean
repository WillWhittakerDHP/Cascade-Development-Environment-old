import CascadeMemory.Form.Glue.Attachment
import CascadeMemory.Withdrawal.Core

/-!
# Restoring a common realization by deleting descriptions

Fix the local sets `e` and let the family of windows shrink.  In a finite family the deletions that restore a
realization are those that meet every minimal conflict, the inclusion-minimal subfamilies without one
(`realizable_sdiff_iff`).  The Boolean triangle has one minimal conflict, all three windows
(`Examples.CyclicTriangle.grounds_unrealizable`), and three minimal deletions, the single windows
(`Examples.CyclicTriangle.minimal_deletion_iff`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Attachment

open Withdrawal

section
variable {P : Type} {V : P → Type} {e : ∀ U : Set P, Set (Local V U)}

theorem isUpperSet_unrealizable : IsUpperSet {C : Set (Set P) | ¬ ∃ G, Realized C e G} :=
  fun _ _ h hC ⟨G, hG⟩ => hC ⟨G, realized_iff.2 fun U hU => realized_iff.1 hG U (h hU)⟩

theorem realizable_sdiff_iff {C : Set (Set P)} (hC : C.Finite) (D : Set (Set P)) :
    (∃ G, Realized (C \ D) e G) ↔ ∀ S ∈ Grounds {C | ¬ ∃ G, Realized C e G} C, (S ∩ D).Nonempty := by
  rw [← dies_iff isUpperSet_unrealizable (minComplete_of_finite _ hC), Set.mem_setOf_eq, not_not]

end

namespace Examples.CyclicTriangle

theorem grounds_unrealizable : Grounds {C | ¬ ∃ G, Realized C e G} cover = {cover} := by
  ext S
  constructor
  · rintro ⟨hS, hU, -⟩
    refine hS.antisymm fun U hc => by_contra fun hn => hU ?_
    obtain ⟨G, hG⟩ := withdraw_restores U hc
    exact ⟨G, realized_iff.2 fun W hW => realized_iff.1 hG W ⟨hS hW, fun h => hn (h ▸ hW)⟩⟩
  · rintro rfl
    refine ⟨subset_rfl, not_realizable, fun T hT hU => hU ?_⟩
    obtain ⟨U, hc, hn⟩ := Set.exists_of_ssubset hT
    obtain ⟨G, hG⟩ := withdraw_restores U hc
    exact ⟨G, realized_iff.2 fun W hW => realized_iff.1 hG W ⟨hT.subset hW, fun h => hn (h ▸ hW)⟩⟩

theorem minimal_deletion_iff (D : Set (Set Q)) :
    Minimal (fun D => ∃ G, Realized (cover \ D) e G) D ↔ ∃ U ∈ cover, D = {U} := by
  have hf : cover.Finite := by simp [cover]
  simp only [realizable_sdiff_iff hf, grounds_unrealizable, Set.mem_singleton_iff, forall_eq]
  constructor
  · rintro ⟨⟨U, hc, hU⟩, h⟩
    exact ⟨U, hc, (h ⟨U, hc, rfl⟩ (Set.singleton_subset_iff.2 hU)).antisymm (Set.singleton_subset_iff.2 hU)⟩
  · rintro ⟨U, hc, rfl⟩
    refine ⟨⟨U, hc, rfl⟩, ?_⟩
    rintro T ⟨W, -, hW⟩ hle
    exact Set.singleton_subset_iff.2 (hle hW ▸ hW)

end Examples.CyclicTriangle

end Cascade.Form.Glue.Attachment
