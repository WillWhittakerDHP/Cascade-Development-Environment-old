import CascadeMemory.Histories.Edits.EditTargets
import CascadeMemory.Withdrawal.EarlierCommunications

/-!
# Replies that were only apparently warranted

A reply at a position of a history is a communication in the sense of `Withdrawal.EarlierCommunications`: it claims that
the actual situation is one where the reply is right, on the asserted entries that then stood.  Suppose that the
assertions of some entries `W` are later held to have been invalid from the start.  The reply was only apparently
warranted if taking `W` out of the asserted entries of its time undoes that claim (`Withdrawal.undone`).  Equivalently,
it was warranted and every least set of asserted entries that warranted it meets `W` (`onlyApparentlyWarranted_iff`).
For one entry `e` these are the replies that depended on the assertion of `e`.  They can be found from the history before
each reply, whatever came later (`onlyApparentlyWarranted_append`).

Only assertions are taken out.  An entry of `W` that the remaining assertions still justify stays in, and an entry that
was only inferred is not among the asserted ones, so putting it in `W` changes nothing.  An invalid inference or law is
therefore not reached in this way.
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits

open Withdrawal

variable {M E C A : Type} [DecidableEq E]

/-- The reply at `k` was in error at the time: warranted then, but not without the assertions of the entries `W`,
which are now held to have been invalid from the start.  An entry of `W` that the other assertions justify stays in,
and one that was only inferred makes no difference in `W`.  An entry withdrawn for another reason, such as a change of
the subject, does not belong in `W`, and the history does not record the reason.  A reply that is warranted without
`W`, and is not warranted by the present state (`Q2reread`), was warranted then and the grounds have changed since.
The history does not record who received a reply either: the consumers reached are those who hold one of these
replies.  Whether they must be told is a matter of policy.  A performed choice of test is judged in the same way when
it is recorded as a reply, with `R` saying where that choice is right, and so is each later choice at its own
position: if it was warranted by the state then (`Q2`), it was in error at the time when that was only through invalid
assertions, and otherwise it was warranted then and may not be now (`Q2reread`).  A choice for which `Q2` fails was
not warranted even then, which is a third case.  The reading it led to is another entry, which keeps its condition.
-/
def OnlyApparentlyWarranted (S : Setup M E) (pol : Edits.Policy E C) (R : M → A → Prop) (h : History M E C A) (k : ℕ)
    (W : Set E) : Prop :=
  ∃ a, Q1 h k = some a ∧ {m | R m a} ∈ undone S.base (Edits.cond (run S pol (h.take k))) (fun D => {t | In S D t})
    (fun i => env (run S pol (h.take i))) ⟨k, {{m | R m a}}⟩ W

theorem onlyApparentlyWarranted_append (S : Setup M E) (pol : Edits.Policy E C) (R : M → A → Prop)
    (h more : History M E C A) {k : ℕ} (hk : k < h.length) (W : Set E) :
    OnlyApparentlyWarranted S pol R (h ++ more) k W ↔ OnlyApparentlyWarranted S pol R h k W := by
  simp only [OnlyApparentlyWarranted, undone, Q1_append_lt h more hk, List.take_append_of_le_length hk.le]

theorem env_run_finite (S : Setup M E) (pol : Edits.Policy E C) (h : History M E C A) : (env (run S pol h)).Finite := by
  induction h using List.reverseRecOn with
  | nil => simp [env, run, St.init]
  | append_singleton h ev ih =>
    rw [run_append]
    have key (e : E) (n : ℕ) : {t | 0 < Function.update (run S pol h).cnt e n t}.Finite :=
      (ih.insert e).subset fun t ht => by
        by_cases hte : t = e
        · exact .inl hte
        · exact .inr (by simpa [hte, env] using ht)
    cases ev <;> first | exact ih | exact key _ _

theorem onlyApparentlyWarranted_iff (S : Setup M E) (pol : Edits.Policy E C) (R : M → A → Prop) (h : History M E C A)
    {k : ℕ} {a : A} (ha : Q1 h k = some a) (W : Set E) :
    let s := run S pol (h.take k)
    OnlyApparentlyWarranted S pol R h k W ↔
      Warranted S R s a ∧
        ∀ G ∈ Grounds (WarrantingSets S.base (Edits.cond s) (fun D => {t | In S D t}) {m | R m a}) (env s),
          (G ∩ W).Nonempty := by
  intro s
  simp only [OnlyApparentlyWarranted, ha, Option.some.injEq, exists_eq_left']
  rw [mem_undone_iff (fun _ _ h _ => in_mono h) (minComplete_of_finite _ (env_run_finite S pol _))]
  exact and_iff_right rfl

end Cascade.Histories.Edits
