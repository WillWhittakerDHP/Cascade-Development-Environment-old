import Cascade.Family.Hull
import Cascade.Language.Horn

/-!
# The hull and extremal decision: two instances of the bracket theorem

The two searches at the hull (`Cascade.Family.twoSearch_exact_iff`) are the bracket theorem for inclusion and every
question monotone along it.  Extremal decision (`extremal_decision`) is the bracket theorem for the homomorphism
preorder, asked only about positive existential sentences.  Neither is a case of the other: over `{R(0)}, {R(1)}` one
member decides every positive existential sentence, though neither the union nor the intersection is a member, and
"`0` is in the set" is monotone along inclusion but is no positive existential sentence.
-/

set_option autoImplicit false

namespace Cascade.Language.Definability
open Family

/-- The numbers, unnamed, with one unary relation of extent `X`. -/
def unary (X : Set ℕ) : Interp Boundary.sig ℕ := ⟨fun _ => Set.univ, fun _ => none, fun _ es => ∃ n ∈ X, es = [n]⟩

theorem unary_homLE (X : Set ℕ) {Y : Set ℕ} {n : ℕ} (hn : n ∈ Y) : HomLE (unary X) (unary Y) :=
  ⟨⟨fun _ => n, fun _ _ _ => trivial, nofun, fun _ _ ⟨_, _, h⟩ => ⟨n, hn, h ▸ rfl⟩⟩⟩

theorem hull_extremal_independent :
    (∀ φ : Formula Boundary.sig, φ.PosEx →
      ((∀ X ∈ ({{0}, {1}} : Set (Set ℕ)), sat (unary X) Assign.empty φ) ↔ sat (unary {0}) Assign.empty φ) ∧
      ((∃ X ∈ ({{0}, {1}} : Set (Set ℕ)), sat (unary X) Assign.empty φ) ↔ sat (unary {0}) Assign.empty φ)) ∧
    (⋂₀ {{0}, {1}} ∉ ({{0}, {1}} : Set (Set ℕ)) ∧ ⋃₀ {{0}, {1}} ∉ ({{0}, {1}} : Set (Set ℕ))) ∧
    MonoQ (fun X : Set ℕ => 0 ∈ X) ∧
    ¬ ∃ φ : Formula Boundary.sig, φ.PosEx ∧ ∀ X, sat (unary X) Assign.empty φ ↔ 0 ∈ X := by
  refine ⟨fun φ hφ => ?_, ?_, fun X Y h hX => h hX, fun ⟨φ, hφ, h⟩ => ?_⟩
  · have h : sat (unary {1}) Assign.empty φ ↔ sat (unary {0}) Assign.empty φ :=
      ⟨posEx_mono hφ _ _ (unary_homLE _ rfl), posEx_mono hφ _ _ (unary_homLE _ rfl)⟩
    simp [h]
  · simp [Set.ext_iff]
  · exact absurd ((h {1}).1 (posEx_mono hφ _ _ (unary_homLE {0} rfl) ((h {0}).2 rfl))) (by simp)

end Cascade.Language.Definability
