import Mathlib
import Cascade.Assembly
import CascadeMemory.Agreement.Rejoining.Reconstruction
import CascadeMemory.Agreement.Rejoining.Factorization
import CascadeMemory.Agreement.Rejoining.AnswerPreservation
import CascadeMemory.Form.Splits.Hull.LocalHull
import CascadeMemory.Form.Glue.Windows.FiniteLocalSets

/-!
# Bridges for the extraction/reconstruction account (B026 critic-1)

* `Cascade.Assembly.CutImage.image_eq_join_iff`: B002's statement has a second proof as an instance of
  `Cascade.Agreement.Rejoining.Reconstruction.recon_eq_iff` (the unnamed `example` in `Research/B026/Recon.lean`).
* `Cascade.Form.Splits.LocalHull.inter_hull_eq_R`: `Γ ∩ H u D = R Γ proj (E proj D)` (any carrier, any windows);
  `relLocal_iff_recovery`: window-local presentability of `C` on `Γ` is recovery of `C ∩ Γ`.
* `AnswerPreservation` is stated over `Recon.E/R` themselves (its own copies were merged into them).
* `Compact.glue_iff_jd_finite`: with finite value
  types, on all finite windows of an ARBITRARY type `Q` (no countability), every pairwise
  compatible family is realized in the full product by its canonical candidate
  (`Cascade.Form.Glue.Windows.FiniteLocalSets.realized_W_of_finite`, which needs only finite local sets),
  so gluing is the join dependency.  The extension step is
  `Cascade.Form.Glue.Windows.FiniteLocalSets.extend_of_finite` at the windows `W` (`W_directed`, `W_cover`,
  every local set finite because the windows and the value types are): the Tychonoff proof for
  finite value types that stood here as `extend_finite` was that theorem's special case and is
  no longer stated separately.
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.LocalHull

variable {ι J : Type} {X : ι → Type}

/-- The local hull relative to a carrier is reconstruction after extraction. -/
theorem inter_hull_eq_R (u : J → Set ι) (Γ D : Set (∀ i, X i)) :
    Γ ∩ H u D = Agreement.Rejoining.Reconstruction.R Γ (fun j => Glue.Windows.JoinDependency.res (V := X) (u j))
      (Agreement.Rejoining.Reconstruction.E (fun j => Glue.Windows.JoinDependency.res (V := X) (u j)) D) := by
  ext x
  constructor
  · rintro ⟨hΓ, h⟩
    refine ⟨hΓ, fun j => ?_⟩
    obtain ⟨d, hd, hxd⟩ := h j
    exact ⟨d, hd, ((proj_eq_iff _ _ _).2 hxd).symm⟩
  · rintro ⟨hΓ, h⟩
    refine ⟨hΓ, fun j => ?_⟩
    obtain ⟨d, hd, e⟩ := h j
    exact ⟨d, hd, (proj_eq_iff _ _ _).1 e.symm⟩

/-- Window-local presentability on `Γ` is recovery `R (E A) = A` of `A = C ∩ Γ` with carrier `Γ`. -/
theorem relLocal_iff_recovery (u : J → Set ι) (Γ C : Set (∀ i, X i)) :
    (∃ P : J → (∀ i, X i) → Prop, (∀ j, ReadsOnly (u j) (P j)) ∧ ∀ x ∈ Γ, x ∈ C ↔ ∀ j, P j x) ↔
      Agreement.Rejoining.Reconstruction.R Γ (fun j => Glue.Windows.JoinDependency.res (V := X) (u j))
        (Agreement.Rejoining.Reconstruction.E (fun j => Glue.Windows.JoinDependency.res (V := X) (u j)) (C ∩ Γ)) = C ∩ Γ := by
  rw [relLocal_iff, inter_hull_eq_R]

end Cascade.Form.Splits.LocalHull

namespace Research.B026.Critic

end Research.B026.Critic
namespace Cascade.Form.Splits.Reconstruction.Compact

open Glue.Windows.JoinDependency Agreement.Rejoining.Factorization Agreement.Rejoining.Examples.CountableChain

variable {Q : Type} {V : Q → Type}

/-- **Finite value types: gluing is the join dependency on all finite windows of any type.** -/
theorem glue_iff_jd_finite [∀ p, Finite (V p)] (S : Set (∀ p, V p)) :
    Glue S (W (Q := Q)) ↔ JD S W := by
  classical
  rw [glue_iff_jd_and_free W_cover]
  exact ⟨fun h => h.1, fun h => ⟨h, Glue.Windows.FiniteLocalSets.free_finite_W S⟩⟩

/-- Instance: Boolean values on the uncountable `ℝ` (contrast `Uncountable.real_univ_not_glue`). -/
theorem real_bool_univ_glue : Glue (V := fun _ : ℝ => Bool) Set.univ W :=
  (glue_iff_jd_finite Set.univ).2 fun g _ => ⟨g, trivial, fun _ _ => rfl⟩

end Cascade.Form.Splits.Reconstruction.Compact
namespace Research.B026.Critic

end Research.B026.Critic
