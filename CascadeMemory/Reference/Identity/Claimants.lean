import Cascade.Answer.Field
import Cascade.Reference.Consequences

/-!
# Which subject?

A question about a subject can be asked in two ways.  About the bearer of a description, whichever it is, a question
is a function of the bearer.  Where two descriptions certainly have one bearer, `0` or `1`, its possible answers are
those for `0` and for `1` (`bearer_answers`): both stay possible when the two differ, in organization or otherwise,
and certain co-reference does not say which obtains.

"Which earlier subject is this?" is answered by the set of claimants under a supplied relation of continuity
(`claimants`).  If there are candidates, it is settled exactly when it is settled of each whether it is a claimant
(`claimants_determined_iff`).  While it is open the answers for the single candidates do not determine it: they are the
same whether there is certainly one claimant or there are none or two (`statuses_not_enough`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity

open Cascade.Answer

/-- `f b` is anything that is asked of the candidate bearer `b`, such as an answer about the whole it is, read by
its own organization. -/
theorem bearer_answers {X : Type} (A : Atoms) (f : ℕ → X) {d : ℕ} (hd : d < 2) :
    Field {W | AdmissibleA A CorefOpen.I W} (fun W => (W.ref d).map f) = {some (f 0), some (f 1)} := by
  ext x
  constructor
  · rintro ⟨W, hW, rfl⟩
    have := hW.dom d
    obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
    all_goals simp [CorefOpen.I, InputA.candOf] at this; rcases this with h | h <;> simp [h]
  · rintro (rfl | rfl)
    exacts [⟨_, CorefOpen.adm A 0 (by decide), by simp [CorefOpen.W, hd]⟩,
      ⟨_, CorefOpen.adm A 1 (by decide), by simp [CorefOpen.W, hd]⟩]

variable {M E L : Type}

/-- The earlier subjects that `b` continues in the case `m`.  The answer to "which one is it?" is *none* if the set is
empty, and it can have one member or several: in `statuses_not_enough` a relation has two claimants in one case.  That
several are claimants in one case differs from its being open which one is.  In the converse situation several later
subjects continue one earlier subject, as two hulls continue one ship under the disjunction of the two criteria of
`Cascade.State.Present.Stages.Examples.Planks.two_claimants`; the set of them is `claimants` of the reversed
relation. -/
def claimants (R : M → E → L → Prop) (b : L) (m : M) : Set E := {a | R m a b}

theorem claimants_determined_iff [Nonempty E] {Γ : Set M} {R : M → E → L → Prop} {b : L} {S : Set E} :
    Field.Determined Γ (claimants R b) S ↔ ∀ a, Field.Determined Γ (fun m => R m a b) (a ∈ S) := by
  refine ⟨fun h a => ⟨h.1, fun m hm => by rw [← h.2 m hm]; rfl⟩,
    fun h => ⟨(h (Classical.arbitrary E)).1, fun m hm => ?_⟩⟩
  ext a
  exact iff_of_eq ((h a).2 m hm)

theorem statuses_not_enough :
    let one : Bool → Bool → Unit → Prop := fun m a _ => a = m
    let noneOrTwo : Bool → Bool → Unit → Prop := fun m _ _ => m = true
    (∀ a, Field Set.univ (fun m => one m a ()) = Field Set.univ fun m => noneOrTwo m a ()) ∧
      (∀ m, ∃ a, claimants one () m = {a}) ∧
      claimants noneOrTwo () false = ∅ ∧ claimants noneOrTwo () true = Set.univ := by
  refine ⟨fun a => ?_, fun m => ⟨m, rfl⟩, by simp [claimants], by simp [claimants]⟩
  ext p
  cases a <;> simp [Field, or_comm]

end Cascade.Reference.Identity
