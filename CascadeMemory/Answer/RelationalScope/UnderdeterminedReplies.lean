import CascadeMemory.Answer.RelationalScope.Examples.ReplyScopeSituations

/-!
# An underdetermined reply excludes no answer's alternatives

An underdetermined reply leaves at least two answers, so for no answer `x` do its premises exclude every answer other
than `x`, and that exclusion has no support (`underdetermined_no_support`).  The scope label can still be
`onlyWarranted` (`onlyWarranted_underdetermined`): it locates the supports of the reply's own
exclusion, of the answers outside its field.  The two exclusions agree for a determined reply
(`excluded_of_determined`).
-/

set_option autoImplicit false

namespace Cascade.Answer.RelationalScope.SupportBridge
open Cascade Cascade.Answer Cascade.Language Cascade.Support

theorem underdetermined_no_support {a : RelationalAsk} {p : RelationalPolicy} {P : Poss} {r : RelationalRoute}
    (h : Setting.relational.askWith p a = .answered (.underdetermined P) r) (x : Cascade.Ans) (T : Set ℕ) :
    ¬ IsSupport (base a) (prem a) a.q.answer {b | b ≠ x} ↑(cat a) T := by
  intro hT
  have hf : a.q.field a.family.denote ⊆ {x} := by
    have := excludes_iff_field.1 (hT.2.1.mono hT.1)
    rw [fam_cat] at this
    exact fun b hb => by_contra fun hne => Set.disjoint_left.1 this hb hne
  have hv : .underdetermined P = a.q.verdict a.family.denote := Setting.askWith_sound h
  rcases Set.subset_singleton_iff_eq.1 hf with h0 | h1
  · rw [(Question.verdict_noAdmissible_iff _ _).2 (Set.image_eq_empty.1 h0)] at hv; cases hv
  · rw [(Question.verdict_determined_iff _ _ _).2 h1] at hv; cases hv

theorem onlyWarranted_underdetermined :
    Setting.askScoped relationalCatalogue Examples.ReplyScopeSituations.dflt
        (Examples.ReplyScopeSituations.ask3 []) [] =
      ⟨.answered (.underdetermined ⟨true, true, false⟩) .listed, .onlyWarranted, []⟩ := by decide

end Cascade.Answer.RelationalScope.SupportBridge
