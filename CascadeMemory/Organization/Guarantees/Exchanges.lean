import CascadeMemory.Organization.Guarantees.Messages

/-!
# Two-way exchange and the cost of describing success

When one side sees the row and the other the column, the pairs with a given transcript form a rectangle.  So an exchange
after which the transcript settles success has at least `coverNum` accepting transcripts, however many rounds it takes.

If control is spread over the run, a column is a whole course of control.  `chooseNum_le_card_message` then bounds the
number of things the chooser can have seen by the end, so what it sees during the run can replace messages sent before.
-/

set_option autoImplicit false

namespace Cascade.Organization.Guarantees

variable {m n : ℕ}

/-- `rect` holds of the transcripts of any exchange in which each side's next message depends on its own input and the
messages so far.  Sending the row class first gives at most `rowsNum M` accepting transcripts. -/
theorem coverNum_le_accepting {τ : Type*} [DecidableEq τ] {M : Fin m → Fin n → Bool} (t : Fin m → Fin n → τ)
    (rect : ∀ r c r' c', t r c = t r' c' → t r c' = t r c) (accept : τ → Bool) (h : ∀ r c, accept (t r c) = M r c) :
    coverNum M ≤ {x ∈ Finset.univ.image fun p : Fin m × Fin n => t p.1 p.2 | accept x = true}.card := by
  refine (coverNum_le M (K := ({x ∈ Finset.univ.image fun p : Fin m × Fin n => t p.1 p.2 | accept x = true}).image
    fun x => (Finset.univ.filter fun r => ∃ c, t r c = x, Finset.univ.filter fun c => ∃ r, t r c = x)) fun r c => ?_).trans
    Finset.card_image_le
  rw [Finset.exists_mem_image, ← h r c]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · exact fun hx => ⟨_, ⟨⟨(r, c), rfl⟩, hx⟩, ⟨c, rfl⟩, r, rfl⟩
  · rintro ⟨x, ⟨-, hx⟩, ⟨c', hc⟩, r', hr⟩
    rwa [rect r c' r' c (hc.trans hr.symm), hc]

end Cascade.Organization.Guarantees
