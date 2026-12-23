import CascadeMemory.Inquiry.ChangeVersusRevision.Boundaries

/-!
# Two failures of revision with a fallback

A revision with a fallback is not pointwise (`reviseFB_not_pointwise`), unlike `update` and `revise`, and under it
dated grounds that conflict remain order-dependent (`dated_conflict_order_dependent`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.ChangeVersusRevision.Counterexamples

theorem reviseFB_not_pointwise :
    reviseFB ({0, 1} : Set (Fin 3)) {1, 2} ≠ reviseFB {0} {1, 2} ∪ reviseFB {1} {1, 2} := by
  have h1 : ({0, 1} ∩ {1, 2} : Set (Fin 3)) = {1} := by ext x; fin_cases x <;> simp
  have h2 : ({0} ∩ {1, 2} : Set (Fin 3)) = ∅ := by ext x; fin_cases x <;> simp
  have h3 : ({1} ∩ {1, 2} : Set (Fin 3)) = {1} := by ext x; fin_cases x <;> simp
  simp only [reviseFB, h1, h2, h3, Set.singleton_nonempty, if_true, Set.not_nonempty_empty,
    if_false]
  intro h
  have : (2 : Fin 3) ∈ ({1} : Set (Fin 3)) := by rw [h]; simp
  simp at this

theorem dated_conflict_order_dependent :
    reviseFB (reviseFB (Set.univ : Set (Bool × Bool)) (before {true}))
        (before {false}) ≠
      reviseFB (reviseFB (Set.univ : Set (Bool × Bool)) (before {false})) (before {true}) :=
  reviseFB_conflict_order_general _ _ _ (by ext ⟨x, y⟩; cases x <;> simp [before]) (.inl ⟨(true, true), rfl⟩)

end Cascade.Inquiry.ChangeVersusRevision.Counterexamples
