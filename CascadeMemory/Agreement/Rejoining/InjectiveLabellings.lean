import CascadeMemory.Form.Glue.Windows.ExposingFamilies

/-!
# How many windows expose the injective labellings

On all finite windows of an uncountable set, with the injective labellings by natural numbers as local sets, each
local reading extends compatibly over any countable family of windows, and some family of at most `ℵ₁` windows
admits no common labelling.  So no local reading belongs to a whole, and the least family that shows it has size
`ℵ₁`, whatever the size of the bounding number.  The countable half holds for every compatible family on a directed
cover (`Form.Glue.Windows.ExposingFamilies`): there too a family that exposes a reading has at least `ℵ₁` windows.
-/

set_option autoImplicit false

namespace Cascade.Agreement.Rejoining.Examples.Uncountable
open Form.Glue.Windows.JoinDependency Cardinal
open Factorization (W)
open Form.Glue.Windows.FiniteLocalSets (W_directed)
open Form.Glue.Windows.ExposingFamilies (not_exposes_of_countablyCovered countablyCovered_of_countable)

variable {Q : Type}

theorem extends_over_countable {J : Set (Finset Q)} (hJ : J.Countable) (F : Finset Q) {z : W F → ℕ} (hz : z ∈ inj F) :
    ∃ g : Q → ℕ, res (W F) g = z ∧ ∀ K ∈ J, res (W K) g ∈ inj K := by
  classical
  exact not_not.1 (not_exposes_of_countablyCovered W_directed Factorization.W_cover compatible hz
    (countablyCovered_of_countable hJ))

theorem exists_exposing_aleph_one (hQ : ¬ Countable Q) :
    ∃ J : Set (Finset Q), #J ≤ ℵ₁ ∧ ∀ g : Q → ℕ, ∃ K ∈ J, res (W K) g ∉ inj K := by
  classical
  obtain ⟨A, hA⟩ := le_mk_iff_exists_set.1 (aleph_one_le_iff.2 (not_le.1 (mk_le_aleph0_iff.not.2 hQ)))
  refine ⟨Set.range fun a : A × A => {a.1.1, a.2.1}, mk_range_le.trans ?_, fun g => ?_⟩
  · simp [hA]
  · by_contra! h
    have : Function.Injective fun a : A => g a := fun a b hab => Subtype.ext <| Subtype.mk.inj <|
      h _ ⟨(a, b), rfl⟩ (a₁ := ⟨a, by simp [W]⟩) (a₂ := ⟨b, by simp [W]⟩) hab
    exact absurd (mk_le_aleph0_iff.2 this.countable) (by simp [hA])

end Cascade.Agreement.Rejoining.Examples.Uncountable
