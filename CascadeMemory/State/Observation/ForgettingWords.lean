import CascadeMemory.Inquiry.DisturbingTests.PresentQuestions
import CascadeMemory.State.Observation.ResetWords

/-!
# When some word forgets the beginning

For letters that keep the state or reset it, a word forgets the beginning exactly when it contains a reset
(`ResetWords.determined_iff_reset`).  For letters that act by arbitrary maps on finitely many states, some word forgets
the beginning exactly when for every two beginnings some word leads them to one state (`exists_forgetting_word_iff`),
and then one does so within the fourth power of the number of states.  The same holds when only the class of the state
under a function `f` is wanted, at the end of the word and ever after (`exists_forgetting_class_iff`).

This is the case, without readings, of settling the present lastingly by a fixed list of tests
(`Model.exists_lasting_partIssue_length_le`).
-/

set_option autoImplicit false

namespace Cascade.State.Observation.ResetWords

open Inquiry.DisturbingTests.AdaptivePlans

variable {S A O : Type}

theorem exists_forgetting_class_iff [Finite S] (act : A → S → S) (f : S → O) :
    (∃ w : List A, w.length ≤ Nat.card S ^ 4 ∧ ∀ s s' u, f (after act (w ++ u) s) = f (after act (w ++ u) s')) ↔
      ∀ s s', ∃ w : List A, ∀ u, f (after act (w ++ u) s) = f (after act (w ++ u) s') := by
  refine ⟨fun ⟨w, _, h⟩ s s' => ⟨w, h s s'⟩, fun h => ?_⟩
  let M : Model S A Unit := ⟨fun _ _ => (), act⟩
  have hr (w : List A) (s s' : S) : M.run (preset w) s = M.run (preset w) s' := by
    induction w generalizing s s' with
    | nil => rfl
    | cons a w ih => exact congrArg (List.cons ()) (ih _ _)
  obtain ⟨w, hl, hw⟩ := Model.exists_lasting_partIssue_length_le (M := M) (f := f) Set.finite_univ
    (fun _ _ _ => trivial) fun s _ s' _ => (h s s').imp fun v hv _ => fut_iff_after.2 fun u => by
      simpa only [Model.final, after, List.foldl_append] using hv u
  refine ⟨w, ?_, fun s s' u => ?_⟩
  · rw [Set.encard_univ, ENat.card_eq_coe_natCard] at hl
    have : w.length ≤ Nat.card S * Nat.card S * (Nat.card S * Nat.card S) := by exact_mod_cast hl
    exact this.trans (by ring_nf; exact le_rfl)
  · rw [lasting_partIssue, Model.settlesPresent_partIssue_iff] at hw
    have := congrFun (hw s trivial s' trivial (hr w s s')) u
    simpa only [Model.asks_preset, Model.final, after, List.foldl_append] using this

theorem exists_forgetting_word_iff [Finite S] (act : A → S → S) :
    (∃ w : List A, w.length ≤ Nat.card S ^ 4 ∧ ∀ s s', after act w s = after act w s') ↔
      ∀ s s', ∃ w : List A, after act w s = after act w s' := by
  refine ⟨fun ⟨w, _, h⟩ s s' => ⟨w, h s s'⟩, fun h => ?_⟩
  obtain ⟨w, hl, hw⟩ := (exists_forgetting_class_iff act id).2 fun s s' => (h s s').imp fun w hw u => by
    simp only [after, List.foldl_append] at hw ⊢
    rw [hw]
  exact ⟨w, hl, fun s s' => by simpa using hw s s' []⟩

end Cascade.State.Observation.ResetWords
