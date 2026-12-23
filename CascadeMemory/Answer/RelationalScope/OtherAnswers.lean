import CascadeMemory.Answer.RelationalScope.SupportBridge

/-!
# The exclusion of the other answers does not locate the added supply

When a relational reply rests on added supply and the unadded premises alone determine `x`, a support of the
exclusion of every answer other than `x` lies inside the unadded premises, although no support of the reply's
own exclusion does (`restsOnAdded_no_support`).  So the label is to be read through the exclusion of the
answers outside the reply's field.  A recorded sentence with its hypothetical negation is an instance, where
the reply is that no situation is admissible (`Examples.ReplyScopeSituations.qE_scope`, `qE_bridge`).
-/

set_option autoImplicit false

namespace Cascade.Answer.RelationalScope.SupportBridge
open Cascade Cascade.Answer Cascade.Language Cascade.Support

theorem restsOnAdded_determined_support {a : RelationalAsk} {p : RelationalPolicy} {tags : List Status}
    {v : Verdict} {r : RelationalRoute} {x : Cascade.Ans} (h : Setting.relational.askWith p a = .answered v r)
    (hs : (Setting.askScoped relationalCatalogue p a tags).scope = .restsOnAdded (.determined x)) :
    ∃ T, IsSupport (base a) (prem a) a.q.answer {b | b ≠ x} ↑(cat a) T ∧
      T ⊆ ↑(kept a (unaddedSet tags)) := by
  have hw := ((correct_iff _ _).1 (Setting.scope_restsOnAdded h hs).2.2).symm
  rw [← recorded_iff_support (cat a) _ (kept_subset a _), excludes_iff_field, ← keep_denote_eq_fam]
  have hf : a.q.field (a.family.keepConstraints (unaddedSet tags)).denote = {x} :=
    (Question.verdict_determined_iff _ _ _).1 hw
  exact Set.disjoint_left.2 fun b hb hne => hne (by rwa [← Set.mem_singleton_iff, ← hf])

end Cascade.Answer.RelationalScope.SupportBridge
