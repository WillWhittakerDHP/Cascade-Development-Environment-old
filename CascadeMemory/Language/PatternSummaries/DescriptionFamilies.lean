import CascadeMemory.Language.PatternSummaries.Congruences

/-!
# Families of descriptions are compared by their histograms

A description up to bijection is its histogram, the multiset of its patterns.  Two families of descriptions can give
every pattern the same range of counts and differ in which patterns one description can hold together.
-/
set_option autoImplicit false

namespace Cascade.Language.PatternSummaries.Congruence

/-- One constituent, `{0}` or `{1}`, against no constituent or one of each. -/
theorem count_ranges_not_histograms :
    let Γ : Finset (Multiset (Finset (Fin 2))) := {{{0}}, {{1}}}
    let Δ : Finset (Multiset (Finset (Fin 2))) := {0, {{0}, {1}}}
    (∀ T, Γ.image (·.count T) = Δ.image (·.count T)) ∧
      (¬ ∃ M ∈ Γ, {0} ∈ M ∧ {1} ∈ M) ∧ ∃ M ∈ Δ, {0} ∈ M ∧ {1} ∈ M := by
  decide

end Cascade.Language.PatternSummaries.Congruence
