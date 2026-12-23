import CascadeMemory.Histories.Edits.EditTargets
import CascadeMemory.Withdrawal.Core

/-!
# Replies that were only apparently warranted

A communication is a reply at a position of a history, made on the entries that then stood.  When some entries are
later found to have been invalid from the start, a reply was only apparently warranted if it was warranted by the
entries of its time and not by those without the invalid ones; equivalently, if every least set of entries that
warranted it contains an invalid one (`onlyApparentlyWarranted_iff`).  For one invalid entry `e` these are the replies
that depended on `e`.  They can be found from the history before each reply, whatever came later
(`onlyApparentlyWarranted_append`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits

open Withdrawal

variable {M E C A : Type} [DecidableEq E]

/-- The sets of asserted entries that would warrant the reply `a`, with contents and laws as in `s`. -/
def Warranting (S : Setup M E) (R : M → A → Prop) (s : St M E C) (a : A) : Set (Set E) :=
  {D | ∀ m ∈ Support.fam S.base (Edits.cond s) {t | In S D t}, R m a}

/-- The reply at `k` was in error at the time: warranted then, but not without the entries `W`, which are now held to
have been invalid from the start.  An entry withdrawn for another reason, such as a change of the subject, does not
belong in `W`, and the history does not record the reason.  A reply that is warranted without `W`, and is not warranted
by the present state (`Q2reread`), was warranted then and the grounds have changed since.  The history does not record
who received a reply either: the consumers reached are those who hold one of these replies.  Whether they must be told
is a matter of policy.  A performed choice of test is judged in the same way when it is recorded as a reply, with `R`
saying where that choice is right, and so is each later choice at its own position: if it was warranted only through
entries that were invalid it was in error at the time, and otherwise it was warranted then and may not be now
(`Q2reread`).  The reading it led to is another entry, which keeps its condition. -/
def OnlyApparentlyWarranted (S : Setup M E) (pol : Edits.Policy E C) (R : M → A → Prop) (h : History M E C A) (k : ℕ)
    (W : Set E) : Prop :=
  Q2 S pol R h k ∧ ∃ a, Q1 h k = some a ∧ env (run S pol (h.take k)) \ W ∉ Warranting S R (run S pol (h.take k)) a

theorem onlyApparentlyWarranted_append (S : Setup M E) (pol : Edits.Policy E C) (R : M → A → Prop)
    (h more : History M E C A) {k : ℕ} (hk : k < h.length) (W : Set E) :
    OnlyApparentlyWarranted S pol R (h ++ more) k W ↔ OnlyApparentlyWarranted S pol R h k W := by
  simp only [OnlyApparentlyWarranted, Q2_append_lt S pol R h more hk, Q1_append_lt h more hk,
    List.take_append_of_le_length hk.le]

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
      Warranted S R s a ∧ ∀ G ∈ Grounds (Warranting S R s a) (env s), (G ∩ W).Nonempty := by
  intro s
  have hU : IsUpperSet (Warranting S R s a) := fun _ _ h hD m hm =>
    hD m (Support.fam_anti (fun _ ht => in_mono h ht) hm)
  rw [← dies_iff hU (minComplete_of_finite _ (env_run_finite S pol _))]
  simp [OnlyApparentlyWarranted, Q2, ha, s]

end Cascade.Histories.Edits
