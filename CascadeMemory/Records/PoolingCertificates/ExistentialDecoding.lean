import CascadeMemory.Organization.Incidence.AttainableImages
import CascadeMemory.Records.PoolingCertificates.PatternCells

/-!
# Local confirmation is decodability from existential signatures

A set of background cases has as its order-`d` record the pattern cells it meets.  Whether it contains a case with `C`
can be decoded from that record iff `C` is locally confirmable at order `d`.
-/

set_option autoImplicit false

namespace Cascade.Records.PoolingCertificates.PatternCells
open _root_.Organization.Incidence Cascade.Organization.Incidence.ExistentialSignatures

theorem decodable_iff_locallyConfirmable {I V : Type} (d : ℕ) (B : Family I V) (C : Case I V → Prop) :
    (∃ D : Set (cells d B) → Prop, ∀ T : Set (Bg B),
      D (exImg (fun y c => y ∈ c.1) T) ↔ ∃ y ∈ T, y ∈ {y : Bg B | C y.1}) ↔ LocallyConfirmable d B C := by
  rw [new_test_decodable_iff, locallyConfirmable_iff, ← covered_iff_locallyRefutable]
  simp [FutureTests.Calculus.Covered, Set.subset_def, Set.compl_def, and_left_comm]

end Cascade.Records.PoolingCertificates.PatternCells
