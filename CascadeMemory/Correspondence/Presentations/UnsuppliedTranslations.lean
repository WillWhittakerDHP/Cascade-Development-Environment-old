import CascadeMemory.Correspondence.Presentations.StateDependentWords

/-!
# When no translation of the operations is supplied

Words for the operations exist, for a given map of states and up to all later answers of the target, exactly when
the image of each result of one operation is reachable in the target from the image of the state operated on
(`exists_translateFrom_iff`).  If every target state is reachable from every other, as with switches that can be set
independently, words exist for every map of states (`exists_translateFrom_switches`).  Later answers then select no
map beyond agreement with the present answers.  A map is tested only by restricting the words, for instance to one
word for each operation (`no_fixed_word_for_press`).
-/

set_option autoImplicit false

namespace Cascade.Correspondence.Presentations.Transfer

open Withdrawal.Ledgers.EntryLedger (runOps runOps_nil runOps_cons runOps_append Fut)

variable {S₁ S₂ Op₁ Op₂ O : Type*}

theorem exists_translateFrom_iff (act₁ : S₁ → Op₁ → S₁) (act₂ : S₂ → Op₂ → S₂) (obs : S₂ → O) (τ : S₁ → S₂) :
    (∃ ω : S₁ → Op₁ → List Op₂, ∀ s w,
      Fut act₂ obs Set.univ (runOps act₂ (τ s) (translateFrom act₁ ω s w)) (τ (runOps act₁ s w))) ↔
      ∀ s o, ∃ u, Fut act₂ obs Set.univ (runOps act₂ (τ s) u) (τ (act₁ s o)) := by
  refine ⟨fun ⟨ω, h⟩ s o => ⟨ω s o, by simpa [translateFrom] using h s [o]⟩, fun h => ?_⟩
  choose ω h using h
  refine ⟨ω, fun s w => ?_⟩
  induction w generalizing s with
  | nil => exact fun _ _ => rfl
  | cons o w ih =>
    intro u hu
    rw [runOps_cons, ← ih (act₁ s o) u hu, translateFrom, ← runOps_append, List.append_assoc, runOps_append,
      h s o _ fun _ _ => trivial, runOps_append]

open Agreement.CommonQuestion in
/-- A letter `(true, b)` sets the first switch to `b`, and `(false, b)` the second. -/
theorem exists_translateFrom_switches (τ : Pos → Bool × Bool) :
    ∃ ω : Pos → Unit → List (Bool × Bool), ∀ s w,
      runOps (fun p l => bif l.1 then setX l.2 p else setY l.2 p) (τ s)
        (translateFrom (fun s _ => press s) ω s w) = τ (runOps (fun s _ => press s) s w) :=
  let ⟨ω, h⟩ := (exists_translateFrom_iff _ _ id τ).2 fun s _ =>
    ⟨[(true, (τ (press s)).1), (false, (τ (press s)).2)], fun _ _ => rfl⟩
  ⟨ω, fun s w => h s w [] (by simp)⟩

end Cascade.Correspondence.Presentations.Transfer
