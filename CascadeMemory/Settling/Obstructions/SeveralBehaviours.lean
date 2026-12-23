import CascadeMemory.Settling.Obstructions.Inseparability

/-!
# A block that needs three behaviours at once

When the question has one answer in each case, joint settling over cases and behaviours of an instrument fails only
through two situations with the same readings and different answers.  When several responses may be acceptable it can
fail although the question is settled for each behaviour and any two situations share an acceptable response.
-/

set_option autoImplicit false

namespace Cascade.Settling.Obstructions

/- The situation is `(x, e)`, the reading `x + e`, and every response but `x` is acceptable. -/
theorem jointly_blocked :
    let R := fun (s : Fin 3 × Fin 3) (y : Fin 3) => y ≠ s.1
    let t := fun (_ : Unit) (s : Fin 3 × Fin 3) => s.1 + s.2
    (∀ e, Settleable R t Set.univ 1 (Set.univ ×ˢ {e})) ∧ (∀ s s', ∃ y, R s y ∧ R s' y) ∧
      ∀ n, ¬ Settleable R t Set.univ n Set.univ := by
  intro R t
  refine ⟨fun e => ⟨.ask () fun o => .stop (o - e + 1), ⟨trivial, fun _ => trivial⟩, ?_⟩, by decide, fun n =>
    not_settleable_of_obstruction R t Set.univ (Δ := {s | s.1 + s.2 = 0}) (Set.subset_univ _) ⟨(0, 0), rfl⟩
      (fun _ _ _ hx _ hx' => hx.trans hx'.symm) (fun ⟨y, hy⟩ => hy (y, -y) (add_neg_cancel y) rfl) n⟩
  rintro o ⟨x, e'⟩ ⟨⟨-, rfl⟩, rfl⟩
  revert x e'; decide

end Cascade.Settling.Obstructions
