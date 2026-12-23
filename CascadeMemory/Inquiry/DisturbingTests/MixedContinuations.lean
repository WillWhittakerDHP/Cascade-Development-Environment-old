import CascadeMemory.Inquiry.DisturbingTests.NoisyReadings
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Comparing first tests with noisy readings by loss

A first test, followed by any strategy that also uses a disclosed attribute of the original, gives a chance of each
decision for each original. One first test is at least as good as another for every weighting of the originals and
every loss iff each such table of chances after the other is a mixture of those after it, or a limit of mixtures
(`forall_loss_iff`). This is the counterpart, for tests that also disturb, of the comparison of experiments by garbling
(`Observation.Calibration.garbles_iff_forall_loss`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.NoisyReadings

open scoped NNReal
open BoundedDisturbance (Tree)

variable {F X Y E A D : Type} [Fintype X] [Fintype Y] [DecidableEq D]

/-- The chance that the plan, performed on a subject in state `x`, ends in the decision `d`. -/
def _root_.Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.chance (K : E → X → Y → X → ℝ≥0) :
    Tree E Y D → X → D → ℝ≥0
  | .done d', _, d => if d' = d then 1 else 0
  | .ask e next, x, d => ∑ y, ∑ x', K e x y x' * (next y).chance K x' d

/-- The tables of chances of each decision for each original that can be had by performing `e` first, when `α` of the
original is disclosed after its reading. The original `f` starts in state `σ f`. -/
def attainable (K : E → X → Y → X → ℝ≥0) (σ : F → X) (α : F → A) (D : Type) [DecidableEq D] (e : E) :
    Set (F → D → ℝ) :=
  {κ | ∃ next : A → Y → Tree E Y D, κ = fun f d => ((Tree.ask e (next (α f))).chance K (σ f) d : ℝ)}

/-- `l f d` is the loss of deciding `d` at the original `f`, times the weight of `f`. -/
theorem forall_loss_iff [Fintype F] [Fintype D] (K : E → X → Y → X → ℝ≥0) (σ : F → X) (α : F → A) (e e' : E) :
    (∀ l : F → D → ℝ, ∀ κ' ∈ attainable K σ α D e', ∀ ε > 0, ∃ κ ∈ attainable K σ α D e,
      ∑ f, ∑ d, κ f d * l f d ≤ ∑ f, ∑ d, κ' f d * l f d + ε) ↔
      attainable K σ α D e' ⊆ closure (convexHull ℝ (attainable K σ α D e)) := by
  classical
  constructor
  · intro h κ' hκ'
    by_contra hn
    obtain ⟨φ, u, hu, hφ⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ _).closure isClosed_closure hn
    have hsum (κ : F → D → ℝ) : φ κ = ∑ f, ∑ d, κ f d * φ (Pi.single f (Pi.single d 1)) := by
      conv_lhs => rw [← Finset.univ_sum_single κ]
      rw [map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      conv_lhs => rw [← Finset.univ_sum_single (κ f)]
      have (d : D) : Pi.single d (κ f d) = κ f d • (Pi.single d 1 : D → ℝ) := by simp [← Pi.single_smul]
      simp only [this, ← LinearMap.single_apply (R := ℝ), map_sum, map_smul, smul_eq_mul]
    obtain ⟨κ, hκ, hle⟩ := h (fun f d => φ (Pi.single f (Pi.single d 1))) κ' hκ' (u - φ κ') (sub_pos.2 hu)
    rw [← hsum, ← hsum] at hle
    linarith [hφ κ (subset_closure (subset_convexHull ℝ _ hκ))]
  · intro h l κ' hκ' ε hε
    by_contra! hn
    let φ : (F → D → ℝ) →ₗ[ℝ] ℝ := ∑ f, ∑ d, l f d •
      ((LinearMap.proj d : (D → ℝ) →ₗ[ℝ] ℝ) ∘ₗ (LinearMap.proj f : (F → D → ℝ) →ₗ[ℝ] D → ℝ))
    have hφ (κ : F → D → ℝ) : φ κ = ∑ f, ∑ d, κ f d * l f d := by simp [φ, mul_comm]
    have hc : closure (convexHull ℝ (attainable K σ α D e)) ⊆ {κ | φ κ' + ε ≤ φ κ} :=
      closure_minimal (convexHull_min (fun κ hκ => by simpa only [Set.mem_ofPred_eq, hφ] using (hn κ hκ).le)
        (convex_halfSpace_ge φ.isLinear _)) (isClosed_le continuous_const φ.continuous_of_finiteDimensional)
    have : φ κ' + ε ≤ φ κ' := hc (h hκ')
    linarith

end Cascade.Inquiry.DisturbingTests.NoisyReadings
