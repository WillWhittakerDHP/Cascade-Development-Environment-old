import CascadeMemory.FutureTests.Calculus.Basic

/-!
# Which overwrite respects the report

In the overwrite example the report is `a ∧ b ∧ c` and the letters set `a` to true and `b` to a target.  The two letters
commute for either target.  Setting `b` respects the report, that is, keeps states with equal reports equal in report,
only for the target false, and this is the condition of `Cascade.Observation.Retention.fut_union_of_commute` that fails
where the separate records do not compose (`mixed_separates`).
-/

set_option autoImplicit false

namespace Cascade.FutureTests.Calculus.Examples.Overwrite

theorem respects_report_iff (t : Bool) :
    (∀ x y, q x = q y → q (act t x «false») = q (act t y «false»)) ↔ t = «false» := by
  revert t
  decide

end Cascade.FutureTests.Calculus.Examples.Overwrite
