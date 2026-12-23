import CascadeMemory.Form.Glue.Windows.DistinctLabels

/-!
# Injective labellings extend over countably many windows

On all finite windows of a set, with the injective labellings by natural numbers as local sets, each local reading
extends compatibly over any countable family of windows (`extends_over_countable`).  On an uncountable set it
nevertheless belongs to no whole, and the least family of windows that shows this has size `ℵ₁`
(`Form.Glue.Windows.DistinctLabels.least_sizes_injective`).
-/

set_option autoImplicit false

namespace Cascade.Agreement.Rejoining.Examples.Uncountable
open Form.Glue.Windows.JoinDependency
open Factorization (W)
open Form.Glue.Windows.FiniteLocalSets (W_directed)
open Form.Glue.Windows.ExposingFamilies (not_exposes_of_countablyCovered countablyCovered_of_countable)

variable {Q : Type}

theorem extends_over_countable {J : Set (Finset Q)} (hJ : J.Countable) (F : Finset Q) {z : W F → ℕ} (hz : z ∈ inj F) :
    ∃ g : Q → ℕ, res (W F) g = z ∧ ∀ K ∈ J, res (W K) g ∈ inj K := by
  classical
  exact not_not.1 (not_exposes_of_countablyCovered W_directed Factorization.W_cover compatible hz
    (countablyCovered_of_countable hJ))

end Cascade.Agreement.Rejoining.Examples.Uncountable
