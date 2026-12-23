import Cascade.Answer.Which

/-!
# Candidates read off a correct `which` answer
-/

set_option autoImplicit false

namespace Cascade.Inquiry

open Answer

theorem mem_candidates_of_whichCorrect {a : WhichAsk} {st : WhichStatus} (h : WhichCorrect a st) (x : ℕ) :
    x ∈ (st.filter fun e => e.2.poss.has .yes).map Prod.fst ↔
      ∃ W, Admissible a.I W ∧ _root_.Inquiry.WhichHolds a.I a.qual a.body W x := by
  have yes : (statusSem a.I a.qual a.body x).poss.has .yes = true ↔
      ∃ W, Admissible a.I W ∧ _root_.Inquiry.WhichHolds a.I a.qual a.body W x := by
    have key : ∀ y n, (Verdict.ofPoss ⟨y, n, false⟩).poss.has .yes = y := by decide
    simp only [statusSem, key, decide_eq_true_iff]
  rw [h, ← yes]
  simp only [List.mem_map, List.mem_filter, List.mem_range, Prod.exists]
  constructor
  · rintro ⟨_, _, ⟨⟨_, -, ⟨⟩⟩, h⟩, rfl⟩; exact h
  · intro h
    obtain ⟨W, -, hW⟩ := yes.1 h
    exact ⟨x, _, ⟨⟨x, hW.1, rfl⟩, h⟩, rfl⟩

end Cascade.Inquiry
