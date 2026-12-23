import CascadeMemory.Inquiry.DisturbingTests.DecisionCounts

/-!
# A fork's branches grouped into two incompatible parts

If no list separates every branch of a reading, then for any split of the readings into two parts no list separates both
parts (`split_disjoint`). On instrument 1 with three modes (`Modes.inst 3 false`), for every two branches of the mode
reading some list separates both (`Modes.pair_solved`). The parts `{0, 1}` and `{2}` have a list each (`P_solved`,
`Q_solved`) and none in common (`P_Q_incompatible`). `Model.fork_two_parts` gives two such parts for every fork over
finitely many readings.
-/

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans
namespace ForkBipartition

open Modes

variable {X E Y : Type}

theorem split_disjoint (M : Model X E Y) (B : Y → Pairs X)
    (h : ¬ ∃ w : List E, ∀ y, separates (B y) (M.run (preset w))) (S : Y → Prop) :
    ¬ ∃ w : List E, (∀ y, S y → separates (B y) (M.run (preset w))) ∧
        (∀ y, ¬ S y → separates (B y) (M.run (preset w))) := by
  rintro ⟨w, h1, h2⟩
  exact h ⟨w, fun y => (Classical.em (S y)).elim (h1 y) (h2 y)⟩

/-- Instrument 1, three modes: the branch of mode `i`. The parts below are the modes `{0, 1}` and `{2}`. -/
def B3 (i : Fin 3) : Pairs (Fin 3 × Bool) := (inst 3 false).branch (Dm 3) .M (.inl i)

theorem P_solved : ∀ i : Fin 3, i ≠ 2 →
    separates (B3 i) ((inst 3 false).run (preset [.T 2])) := by
  intro i hi
  exact branch_solved 3 i 2 (Ne.symm hi)

theorem Q_solved : separates (B3 2) ((inst 3 false).run (preset [.T 0])) :=
  branch_solved 3 2 0 (by decide)

theorem P_Q_incompatible :
    ¬ ∃ w : List (Test 3), (∀ i : Fin 3, i ≠ 2 → separates (B3 i) ((inst 3 false).run (preset w))) ∧
      separates (B3 2) ((inst 3 false).run (preset w)) := by
  rintro ⟨w, h1, h2⟩
  apply no_common_solution 3
  refine ⟨w, fun i => ?_⟩
  by_cases hi : i = 2
  · subst hi; exact h2
  · exact h1 i hi

end ForkBipartition
end Cascade.Inquiry.DisturbingTests.AdaptivePlans
