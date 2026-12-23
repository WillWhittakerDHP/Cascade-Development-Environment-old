import CascadeMemory.RankedRuns.Field.SharedFaults
import CascadeMemory.RankedRuns.Field.Basic

/-!
# Copied reports about the past, and joint fibre minima

* `past_copies_reverse_present`: two reports say "open at 0" and one says "shut at 1"; a change costs `5` and the later
  report `3` to reject. If the earlier reports are independent, each costing `2`, the present is settled as open; if
  they share one source, whose fault costs `2`, it is settled as shut.
* `joint_not_necessary`: two rankings with different joint `(q, r)` fibre minima can have revised `q`-fields that agree
  for every penalty `ρ` on `r`. Equal joint fibre minima suffice for that (`field_add_eq_of_joint`).
-/

namespace Cascade.RankedRuns.Field

namespace Limits

open DropCost Set

/-- Valve law: staying free, changing costs 5. -/
def vlaw5 (h : Bool × Bool) : ℕ∞ := if h.1 = h.2 then 0 else 5

/-- Independent: each earlier copy costs 2 to reject, the later report 3. -/
def indepE' : Finset (Fin 3) → ℕ∞ := additive ![2, 2, 3]
/-- Copy: the two earlier reports share one source (fault 2); the later report costs 3. -/
def copyE' : Finset (Fin 3) → ℕ∞ := copyCost (![0, 0, 1] : Fin 3 → Fin 2) ![2, 3]

theorem past_copies_reverse_present :
    Settled (dropCost vlaw5 indepE' honE) Prod.fst (true, true) ∧
    Settled (dropCost vlaw5 copyE' honE) Prod.fst (false, false) ∧
    Settled (dropCost vlaw5 indepE' honE) (Prod.snd ∘ Prod.fst) true ∧
    Settled (dropCost vlaw5 copyE' honE) (Prod.snd ∘ Prod.fst) «false» := by
  have mi : Monotone indepE' := additive_mono _
  have mc : Monotone copyE' := copyCost_mono _ _
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold Settled
  · rw [field_run mi]
    ext b; rw [mem_field_iff_exists]; simp only [Set.mem_singleton_iff]; revert b; decide
  · rw [field_run mc]
    ext b; rw [mem_field_iff_exists]; simp only [Set.mem_singleton_iff]; revert b; decide
  · rw [field_run_comp mi]
    ext b; rw [mem_field_iff_exists]; simp only [Set.mem_singleton_iff]; revert b; decide
  · rw [field_run_comp mc]
    ext b; rw [mem_field_iff_exists]; simp only [Set.mem_singleton_iff]; revert b; decide

/-! ## The joint marginal is sufficient, not necessary -/

def κb : Bool → ℕ∞ := fun _ => 0

open Classical in
lemma field_unit_eq {E : Type*} (κ : E → ℕ∞) :
    field κ (fun _ => ()) = if (Feasible κ).Nonempty then univ else ∅ := by
  split_ifs with h
  · obtain ⟨e, he⟩ := (best_nonempty_iff κ).2 h
    ext u; simp only [mem_univ, iff_true]; exact ⟨e, he, rfl⟩
  · ext u; simp only [mem_empty_iff_false, iff_false]
    rintro ⟨e, he, -⟩; exact h ⟨e, he.1⟩

theorem joint_not_necessary :
    projCost RankedRuns.Field.θT (fun e => ((), id e)) ≠ projCost κb (fun e => ((), id e)) ∧
    ∀ ρ : Bool → ℕ∞, field (RankedRuns.Field.θT + ρ ∘ id) (fun _ => ()) = field (κb + ρ ∘ id) (fun _ => ()) := by
  constructor
  · intro h
    have h1 := congrFun h ((), false)
    have ha : projCost RankedRuns.Field.θT (fun e => ((), id e)) ((), false) = 1 :=
      projCost_eq_of ⟨false, rfl, rfl⟩ (by
        rintro (_ | _) he
        · exact le_rfl
        · simp at he)
    have hb : projCost κb (fun e => ((), id e)) ((), false) = 0 :=
      projCost_eq_of ⟨false, rfl, rfl⟩ (fun _ _ => bot_le)
    rw [ha, hb] at h1
    exact one_ne_zero h1
  · intro ρ
    have : Feasible (RankedRuns.Field.θT + ρ ∘ id) = Feasible (κb + ρ ∘ id) := by
      ext b; cases b <;> simp [Feasible, RankedRuns.Field.θT, κb, ENat.add_lt_top]
    rw [field_unit_eq, field_unit_eq, this]

end Limits

end Cascade.RankedRuns.Field
