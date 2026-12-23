import CascadeMemory.Form.Splits.ProfileTrees

/-!
# Combining least messages preserves their order

Order response profiles pointwise by any order on the outcomes.  Raising the profiles of a node's
finitely many children raises the profile of the node (`node_profile_mono`), so the combining maps of
`node_profile_factors` are monotone, and allowing monotone combiners only excludes none of the least
profile messages.  `node_profile_congr` is the case of equality.
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.ProfileTrees

theorem node_profile_mono {J : Type*} [Fintype J] [DecidableEq J] {Y : J → Type*} {E O : Type*}
    [Preorder O] (Q : (∀ j, Y j) → E → O) (y y' : ∀ j, Y j)
    (h : ∀ j, childProf Q j (y j) ≤ childProf Q j (y' j)) : nodeProf Q y ≤ nodeProf Q y' := by
  suffices ∀ s : Finset J, Q y ≤ Q (s.piecewise y' y) by
    simpa [nodeProf] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.piecewise_insert]
    refine ih.trans ?_
    have : Q (Function.update (s.piecewise y' y) j (y j)) ≤ _ := h j (s.piecewise y' y)
    rwa [← Finset.piecewise_eq_of_notMem s y' y hj, Function.update_eq_self] at this

end Cascade.Form.Splits.ProfileTrees
