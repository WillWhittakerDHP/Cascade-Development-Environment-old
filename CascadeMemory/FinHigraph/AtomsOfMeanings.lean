import Cascade.FinHigraph.Meaning

/-!
# Atoms in the ordered meaning of a blob

An atom in the ordered meaning of a blob is a constituent of the blob (`constituent_of_means_atom`).
-/

set_option autoImplicit false

namespace Cascade.FinHigraph

theorem constituent_of_means_atom {D : Type} {n : ℕ} (H : FinHigraph n) (μ : Fin n → List D) {x : Fin n} {b : D}
    (h : OrdMeans H μ x (.atom b)) : ConstituentOf H μ x b := by
  generalize e : Value.atom b = v at h
  induction h using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
  | atom h1 h2 => cases e; exact ⟨_, .refl, h1, h2⟩
  | union _ _ hy _ ih => obtain ⟨a, ha, h⟩ := ih e; exact ⟨a, .head hy ha, h⟩
  | prod => cases e
  | nil => trivial
  | cons => trivial

end Cascade.FinHigraph
