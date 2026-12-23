import Cascade.DescriptionCount
import CascadeMemory.Answer.Setting.WhichScope
import Mathlib.Data.List.Sublists

/-!
# Counting with the relevance closure

"Exactly `k` descriptions satisfy `φ`" is a polar question about the input with one appended law, so the relevance
closure answers it, with its certified fixing, its separation and its separate check of the rest.  On an input whose
containment is acyclic and whose constraints call only laws that it has, a verdict allows *yes* exactly when `k` is a
possible count (`closure_count_sound`), and with no allowance there always is a verdict (`Inquiry.closureRun_complete`).
Asking for each `k` up to the number of descriptions gives every possible count, and none exactly when nothing is
admissible.  The question lists the sets of `k` descriptions; no claim about cost is made.
-/

set_option autoImplicit false

namespace Cascade.DescriptionCount

open Cascade _root_.Inquiry

/-- "Exactly `k` descriptions satisfy the appended law": some set of `k` descriptions is the answer set. -/
def exactlyQ (I : Input) (k : ℕ) : Question :=
  ⟨.tt, (((List.range I.nDesc).sublistsLen k).map (exactBody I)).foldr .or .ff⟩

theorem fsem_exactlyQ (I : Input) (φ : Fml) (k : ℕ) (W : World) :
    fsem (withWhich I .tt φ) W (withWhich I .tt φ).laws [] (exactlyQ I k).body ↔ countOf I φ W = k := by
  classical
  have hor (J : Input) (l : List Fml) : fsem J W J.laws [] (l.foldr .or .ff) ↔ ∃ ψ ∈ l, fsem J W J.laws [] ψ := by
    induction l with
    | nil => simp [fsem]
    | cons ψ l ih => simp [fsem, ih]
  simp only [exactlyQ, hor, List.mem_map, exists_exists_and_eq_and, fsem_exactBody, List.mem_sublistsLen]
  have e (x : ℕ) (hx : x < I.nDesc) : WhichHolds I .tt φ W x ↔ decide (fsem I W I.laws [x] φ) = true := by
    simp [whichHolds_tt_iff, hx]
  constructor
  · rintro ⟨S, ⟨hS, rfl⟩, h⟩
    exact (length_of_char hS _ fun x hx => (h x hx).trans (e x hx)).symm
  · rintro rfl
    exact ⟨_, ⟨List.filter_sublist, rfl⟩, fun x hx => by simp [e x hx, hx]⟩

theorem closure_count_sound {I : Input} (hac : I.org.H.acyclicCheck = true)
    (hc : ∀ c ∈ I.constraints, lawsBelow I.laws.length c = true) {φ : Fml} {k : ℕ} {b : Option ℕ} {v : Verdict}
    (h : closureRun (withWhich I .tt φ) (exactlyQ I k) b = .verdict v) :
    v.poss.has .yes = true ↔ PossibleCount I φ k := by
  rw [closureRun_sound (withWhich I .tt φ) _ b hac h, semanticAnswer_poss_has]
  refine exists_congr fun W => and_congr
    (Cascade.Inquiry.Revision.admissible_appendLaws_of_lawsBelow I [whichLaw .tt φ] hc W) ?_
  rw [← fsem_exactlyQ I φ k W, answerOf, if_pos (by simp [exactlyQ, fsem])]
  split <;> simp_all

end Cascade.DescriptionCount
