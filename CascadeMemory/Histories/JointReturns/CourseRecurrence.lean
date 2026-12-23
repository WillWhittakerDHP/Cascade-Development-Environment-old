import CascadeMemory.Histories.JointReturns.UnavoidableCuts
import CascadeMemory.Inquiry.Wanted

/-!
# When a course of joint states is certain to recur

An episode that recurs as an ordered course is a repeated factor of the word of joint states.  Whether some joint
word passes through given cuts, those of two such courses for instance, is `exists_realizing_through_iff`.
"Certainly" has several readings: every joint word repeats some course; one fixed course is repeated in all of them;
the course begins at two fixed cuts.
Whether every joint word passes through a fixed cut is `unavoidable_iff`.  Whether the second reading gives the third
is asked here; the first gives neither, already for single states (`Examples.ReturnGrades.ex1_not_certainState`).
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns.UnavoidableCuts

open OrderedCuts

variable {X Y L : Type} (A B : L → Prop) [DecidablePred A] [DecidablePred B]

/-- From the prefix of length `k`, the joint states along `w` are `z 0, …, z m`. -/
def CourseAt (sA : ℕ → X) (sB : ℕ → Y) (w : List L) (m : ℕ) (z : ℕ → X × Y) (k : ℕ) : Prop :=
  k + m ≤ w.length ∧ ∀ i ≤ m, jointState A B sA sB w (k + i) = z i

/-- If every letter of a part changes its state, and one fixed course occurs at two places in every word realizing
`u` and `v`, then it begins at two fixed cuts in all of them.  For a course of one state (`m = 0`) this says that
`CertainState` implies `IdentifiedReturn`.  Without the condition on letters that fails:
`Examples.ReturnGrades.ex2_not_identified`. -/
def certain_course_begins_at_fixed_cuts : Cascade.Wanted :=
  ⟨∀ (X Y L : Type) (A B : L → Prop) [DecidablePred A] [DecidablePred B] (u v : List L) (sA : ℕ → X) (sB : ℕ → Y)
    (m : ℕ) (z : ℕ → X × Y), (∀ a ∈ u, A a) → (∀ b ∈ v, B b) → proj B u = proj A v →
    (∀ i < u.length, sA i ≠ sA (i + 1)) → (∀ j < v.length, sB j ≠ sB (j + 1)) →
    (∀ w, Realizes A B w u v → ∃ k₁ k₂, k₁ < k₂ ∧ CourseAt A B sA sB w m z k₁ ∧ CourseAt A B sA sB w m z k₂) →
    ∃ c₁ c₂ : ℕ × ℕ, c₁ ≠ c₂ ∧ ∀ w, Realizes A B w u v → ∃ k₁ k₂, cutAt A B w k₁ = c₁ ∧ cutAt A B w k₂ = c₂ ∧
      CourseAt A B sA sB w m z k₁ ∧ CourseAt A B sA sB w m z k₂⟩

end Cascade.Histories.JointReturns.UnavoidableCuts
