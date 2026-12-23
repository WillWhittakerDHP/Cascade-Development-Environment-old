import CascadeMemory.Reference.Presentations.DependentCarrier

/-!
# What remains of an answer when its meaning is withdrawn

When the last supplier of a question's meaning at an organization is withdrawn, the question can no longer be
formed there.  What is then in force does not depend on the meaning that was withdrawn (`withdraw_supply`), and a
report of an answer, accepted conditionally (`acceptIf`) under what is in force, excludes no case of that
organization, whatever answer it gives (`acceptIf_withdraw`).  So the earlier answer is lost to the present.
A valve known to be closed shows it (`earlier_answer_not_present`): one history asked whether it is open and
answered no, the other whether it is closed and answered yes.  Afterwards they agree in the family, the question in
force and its field; only acceptance of the report under the meaning in force when it was made tells them apart.

Assumed of the two histories: no supplier stands at the end, and the reports accepted on other matters are the same
in both.  Such reports may settle everything about the configuration, as here, and still not give the earlier answer.
The as-made content is not the only possible carrier: a record of which supplier stood, kept with the meaning that
supplier gave, also determines the earlier answer from the family, but it is a record of the past that has to be kept.
-/

set_option autoImplicit false

namespace Cascade.Reference.Presentations.DependentCarrier
open Cascade.Answer Cascade.Family

section
variable {P : Pres} {A : Type} [DecidableEq P.O]

/-- Withdraw the meaning at one organization. -/
def IQ.withdraw (q : IQ P A) (o : P.O) : IQ P A :=
  ⟨fun o' => if o' = o then none else q.interp o'⟩

theorem IQ.withdraw_supply (q : IQ P A) (o : P.O) (f : P.Cfg o → Option A) :
    (q.supply o f).withdraw o = q.withdraw o := by
  simp only [IQ.withdraw, IQ.supply, IQ.mk.injEq]
  funext o'
  by_cases h : o' = o <;> simp [h]

theorem acceptIf_withdraw {Γ : Set P.Case} {o : P.O} (h : ∀ x ∈ Γ, x.1 = o) (q : IQ P A) (a : A) :
    acceptIf Γ (q.withdraw o) a = Γ :=
  Set.ext fun x => ⟨And.left, fun hx => ⟨hx, .inr ((IQ.eval_uninterpreted_iff _ x).2 (if_pos (h x hx)))⟩⟩

end

/-- "Is it closed?", asked of valves. -/
def isShut : IQ vpPres Bool := isOpen.supply VP.valve fun f => some (!f ())

theorem earlier_answer_not_present :
    let Γ : Set vpPres.Case := {valveCase false}
    Field Γ isOpen.eval = {.value false} ∧ Field Γ isShut.eval = {.value true} ∧
      isOpen.withdraw VP.valve = isShut.withdraw VP.valve ∧
      Field Γ (isOpen.withdraw VP.valve).eval = {.uninterpreted} ∧
      (∀ a, acceptIf Γ (isOpen.withdraw VP.valve) a = Γ) ∧
      acceptIf Γ isOpen false = Γ ∧ acceptIf Γ isShut false = ∅ := by
  refine ⟨Set.image_singleton, Set.image_singleton, (isOpen.withdraw_supply VP.valve _).symm, Set.image_singleton,
    acceptIf_withdraw (by rintro _ rfl; rfl) _, ?_, ?_⟩
  · exact Set.ext fun x => ⟨And.left, by rintro rfl; exact ⟨rfl, .inl rfl⟩⟩
  · refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ⟨rfl, h | h⟩ <;> exact absurd h (by decide)

end Cascade.Reference.Presentations.DependentCarrier
