import CascadeMemory.Answer.Scope.Converse.Examples.SuppliedStateBudget

/-!
# Only the state budget can leave an answered supplied question unanalysed

If a supplied question is answered under a policy, then the question with any of its premises kept is
answered under it or refused at the state budget: keeping premises preserves validity and never increases
the relevant open entries.  By `Setting.scope_notAnalysed`, a `notAnalysed` scope of an answered supplied
question therefore always carries a refusal at the state budget.
-/

set_option autoImplicit false

namespace Cascade.Answer.Scope.Converse
open Cascade Cascade.Reference Cascade.Supplied Cascade.Answer

theorem fmlOK_keep (I : InputA) (K : ℕ → Bool) (w n : ℕ) (φ : Fml) :
    ∀ d, fmlOK (keepInputPremises I K) w n d φ = fmlOK I w n d φ := by
  induction φ <;> intro d <;> simp only [fmlOK, *] <;> rfl

theorem validateSupplied_keep {a : SuppliedAsk} (K : ℕ → Bool) (h : validateSupplied a = none) :
    validateSupplied (suppliedCatalogue.keep a K) = none := by
  rw [validateSupplied_eq_none_iff] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  simp only [checkWF, checkQ, Bool.and_eq_true, List.all_eq_true] at h2 h3 ⊢
  simp only [suppliedCatalogue, SuppliedAsk.keepPremises, fmlOK_keep]
  refine ⟨h1, ?_, h3⟩
  exact ⟨⟨⟨h2.1.1.1, fun r hr => h2.1.1.2 r (keepFrom_sublist _ _ hr)⟩,
    fun c hc => h2.1.2 c (keepFrom_sublist _ _ hc)⟩, h2.2⟩

theorem supplied_answered_or_budget (p : SuppliedPolicy) {a : SuppliedAsk} (hv : validateSupplied a = none)
    (ho : a.openCount ≤ p.openEntries) :
    (∃ v, Setting.supplied.askWith p a = .answered v .evaluator) ∨
      ∃ k, Setting.supplied.askWith p a =
        .refused (.allDeclined [(.evaluator, .resource "frontier states" k)]) := by
  obtain ⟨h1, h2, h3⟩ := (validateSupplied_eq_none_iff a).1 hv
  change (∃ v, dispatch validateSupplied [suppliedRoute (some p.states) p.openEntries] a = _) ∨
    ∃ k, dispatch validateSupplied [suppliedRoute (some p.states) p.openEntries] a = _
  simp only [dispatch, hv, tryRoutes, suppliedRoute, ite_true, suppliedExec]
  rcases runFamily_cases a.input a.family a.q (some p.states) p.openEntries h1 h2 h3 with
    h | ⟨k, i, h⟩ | ⟨-, V, hV, hlt⟩
  · rw [h]; exact .inl ⟨_, rfl⟩
  · rw [h]; exact .inr ⟨k, rfl⟩
  · exact absurd (SuppliedAsk.openCount_le ho V hV) (not_le.2 hlt)

theorem supplied_keep_answered_or_budget {p : SuppliedPolicy} {a : SuppliedAsk} {v : Verdict}
    {r : SuppliedRoute} (h : Setting.supplied.askWith p a = .answered v r) (K : ℕ → Bool) :
    (∃ v', Setting.supplied.askWith p (suppliedCatalogue.keep a K) = .answered v' .evaluator) ∨
      ∃ k, Setting.supplied.askWith p (suppliedCatalogue.keep a K) =
        .refused (.allDeclined [(.evaluator, .resource "frontier states" k)]) := by
  have hv : validateSupplied a = none := by
    cases hv : validateSupplied a with
    | none => rfl
    | some d => have := Setting.askWith_invalid (S := Setting.supplied) (p := p) hv; rw [h] at this; cases this
  refine supplied_answered_or_budget p (validateSupplied_keep K hv)
    ((Examples.SuppliedStateBudget.openCount_keep_le a K).trans ?_)
  obtain ⟨rt, hm, -, -, he⟩ := Setting.askWith_inherits h
  obtain rfl := List.mem_singleton.1 hm
  obtain ⟨h1, h2, h3⟩ := (validateSupplied_eq_none_iff a).1 hv
  rcases a with ⟨I, F, q⟩
  cases F with
  | interval V =>
    by_contra hn
    simp only [SuppliedAsk.openCount] at hn
    simp [suppliedRoute, suppliedExec, runFamily, (problems_isEmpty_iff _).2 h1, h2, h3, runAdmitted, hn] at he
  | _ => exact Nat.zero_le _

end Cascade.Answer.Scope.Converse
