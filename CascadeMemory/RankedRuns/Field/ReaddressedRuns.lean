import CascadeMemory.RankedRuns.Field.SharedFaults

/-!
# When the chance of re-addressing a report admits further histories
-/

set_option autoImplicit false

namespace Cascade.RankedRuns.Field.Readdress

variable {HA HB : Type*} (lawA : HA → ℕ∞) (lawB : HB → ℕ∞) (pA : HA → Prop) (pB : HB → Prop)
  [DecidablePred pA] [DecidablePred pB]

/-- If the report can be rejected (`e < ⊤`), every lawful pair of runs is admissible already and the second
address changes only costs. If it cannot, a second address of finite cost adds exactly the lawful pairs on
which the report is false of A and true of B; keeping only the first address (`ra = ⊤`) excludes them. -/
theorem exists_feasible_reading_iff (e ra : ℕ∞) (a : HA) (b : HB) :
    (∃ s, (a, b, s) ∈ Feasible (readCost lawA lawB pA pB e ra)) ↔
      lawA a < ⊤ ∧ lawB b < ⊤ ∧ (pA a ∨ e < ⊤ ∨ ra < ⊤ ∧ pB b) := by
  constructor
  · rintro ⟨_ | _ | _, h⟩ <;> simp only [Feasible, readCost, Set.mem_ofPred_eq] at h <;>
      (try split_ifs at h) <;> simp_all
  · rintro ⟨ha, hb, h | h | ⟨h, h'⟩⟩
    · exact ⟨.asA, by simp_all [Feasible, readCost]⟩
    · exact ⟨.reject, by simp_all [Feasible, readCost]⟩
    · exact ⟨.toB, by simp_all [Feasible, readCost]⟩

end Cascade.RankedRuns.Field.Readdress
