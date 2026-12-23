import CascadeMemory.Histories.Edits.EditTargets

/-!
# As-of answers depend on the evaluation data

`Q2` ("was the reply warranted when it was given?") is settled by the history before the reply together with
data the history does not carry: base, justifications, policy and response relation.  Changing any one of them
can change the answer about a fixed past reply (`Q2_depends_on_evaluation_data`).  When these data are
themselves revised, "warranted then" has at least three readings, and no two of them determine the third
(`readings_independent`).  To recompute each of them it is enough to keep, besides the history before the reply,
the data then in force, today's data, and the data now held to have governed then.  The history has to hold everything
these data read.  A record of it determines what a new rule says iff histories with the same record get the same
verdict (`Observation.Resolves`); if the rule reads a report that was dropped, or never sought because the old rule did
not need it, they need not, and today's reading is then open.

Which of the three is the reading meant by "warranted then", and so which revisions may legitimately change the
answer, is not settled here.  `Inquiry.Revision.DatedRules.asOf_correct_iff` says when correcting a dated rule
changes an answer as of a date.
-/

set_option autoImplicit false

namespace Cascade.Histories.Edits

/-- What `Q2` reads besides the history. -/
structure EvaluationData (M E C A : Type) where
  setup : Setup M E
  policy : Edits.Policy E C
  response : M → A → Prop

/-- Was the reply at `k` warranted under the evaluation data `D`? -/
def WarrantedUnder {M E C A : Type} [DecidableEq E] (D : EvaluationData M E C A) (h : History M E C A)
    (k : ℕ) : Prop := Q2 D.setup D.policy D.response h k

namespace Examples.TwoReports

/-- Entry `false` has a content but restricts nothing; entry `true` says the first coordinate is its content.
Entry `false` is corrected before the reply. -/
def h : History (Bool × Bool) Bool Bool Unit :=
  [.assert false true fun _ _ => True, .assert true true fun c m => m.1 = c, .correct false false, .reply ()]

/-- Entry `true` rests on entry `false`. -/
def just : Bool → Set (Set Bool) := fun t => if t then {{false}} else ∅

/-- Dependents take the corrected content. -/
def follow : Edits.Policy Bool Bool := fun _ c _ => c

/-- Only `(false, true)` accepts the reply. -/
def R : Bool × Bool → Unit → Prop := fun m _ => m = (false, true)

open Classical in
theorem Q2_iff (B : Set (Bool × Bool)) (j : Bool → Set (Set Bool)) (pol : Edits.Policy Bool Bool)
    (R : Bool × Bool → Unit → Prop) :
    Q2 ⟨B, j⟩ pol R h 3 ↔
      ∀ m ∈ B, (m.1 = if Setup.Dep ⟨B, j⟩ true false then pol true false true else true) → R m () := by
  have hin : ∀ t, In (⟨B, j⟩ : Setup (Bool × Bool) Bool) (env (run ⟨B, j⟩ pol (h.take 3))) t := fun t =>
    .asserted (by cases t <;> simp [h, run, step, St.init, env])
  simp only [Q2, Warranted, mem_fam, hin, true_imp_iff, Bool.forall_bool]
  by_cases hd : Setup.Dep ⟨B, j⟩ true false <;>
    simp [Q1, h, replyOf, run, step, St.init, Edits.cond, hd, Unique.exists_iff]

/-- The reply is warranted, and stops being so when the base, the justifications, the policy or the response
relation is changed and the history and the other three are kept. -/
theorem Q2_depends_on_evaluation_data :
    Q2 ⟨{m | m.2 = true}, just⟩ follow R h 3 ∧ ¬ Q2 ⟨Set.univ, just⟩ follow R h 3 ∧
      ¬ Q2 ⟨{m | m.2 = true}, fun _ => ∅⟩ follow R h 3 ∧
      ¬ Q2 ⟨{m | m.2 = true}, just⟩ (fun _ _ o => o) R h 3 ∧
      ¬ Q2 ⟨{m | m.2 = true}, just⟩ follow (fun m _ => m.1 = true) h 3 := by
  simp [Q2_iff, Setup.Dep, just, follow, R]

/-- Let `D known date` be the evaluation data that the rules recorded by stage `known` give for `date`.  A reply
at `3` can be judged by the data then in force (`D 3 3`), by today's data applied to what was then available
(`D now now`), or by the data now held to have governed then (`D now 3`).  All eight combinations of
verdicts occur, on one history. -/
theorem readings_independent (now : ℕ) (hnow : 3 < now) (p q r : Prop) :
    ∃ D : ℕ → ℕ → EvaluationData (Bool × Bool) Bool Bool Unit,
      (WarrantedUnder (D 3 3) h 3 ↔ p) ∧ (WarrantedUnder (D now now) h 3 ↔ q) ∧
        (WarrantedUnder (D now 3) h 3 ↔ r) := by
  have key : ∀ p : Prop, ∃ D : EvaluationData (Bool × Bool) Bool Bool Unit, WarrantedUnder D h 3 ↔ p := by
    intro p
    obtain ⟨h1, h2, -⟩ := Q2_depends_on_evaluation_data
    by_cases hp : p
    · exact ⟨⟨_, _, _⟩, iff_of_true h1 hp⟩
    · exact ⟨⟨_, _, _⟩, iff_of_false h2 hp⟩
  choose D hD using key
  refine ⟨fun a b => D (if a = 3 then p else if b = 3 then r else q), ?_, ?_, ?_⟩ <;>
    simp [hD, hnow.ne']

end Examples.TwoReports

end Cascade.Histories.Edits
