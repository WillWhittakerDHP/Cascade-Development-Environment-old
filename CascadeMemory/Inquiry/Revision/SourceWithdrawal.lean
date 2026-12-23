import CascadeMemory.Inquiry.Revision.Justification

/-!
# Withdrawing a source, and restoring consistency

Withdrawing a source is withdrawing all its entries, `src ⁻¹' {s}`.  So whatever holds of withdrawing a set of entries
holds of it: a node survives exactly when some of the other sources' entries asserted derive it
(`Justification.in_diff_iff`), and an exclusion when one of its supports survives
(`Justification.exclusion_survives_iff_labels`, for finitely many nodes in).  Two inquiries that agree after all
withdrawals of entries agree after all withdrawals of sources (`EntryLedger.fut_mono`), and not conversely: a copy and an
independent report from one source are told apart only by withdrawing one entry (`source_withdrawal_coarser`).

With the exclusion of every answer in place of `X`, `exclusion_survives_iff_labels` says when accepted descriptions become
consistent again: when every support of the conflict has lost a node.  In the example three descriptions
conflict and any two are consistent; a fourth repeats the first.  Withdrawing the first restores consistency if the
fourth is its copy and not if it was asserted independently; withdrawing their common source does
(`Justification.Examples.Conflict.restored_iff_copy`).  Admitting an entry that was asserted and
withdrawn restores the environment (`Set.insert_sdiff_self_of_mem`), and the conflict with it.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision

open Withdrawal.Ledgers.EntryLedger (Fut le_fut)

/-- One source holds both entries. -/
theorem source_withdrawal_coarser :
    let src : Fin 2 → Unit := fun _ => ()
    Fut Inquiry.withdraw Inquiry.fam (Set.range fun s => src ⁻¹' {s}) Copy.indep Copy.copied ∧
      ¬ Fut Inquiry.withdraw Inquiry.fam Set.univ Copy.indep Copy.copied := by
  intro src
  have h := Copy.copy_vs_independent
  refine ⟨le_fut (fun I J => I.fam = J.fam ∧ I.base = J.base) (fun _ _ h => h.1) ?_ ⟨h.2.2.2.1, rfl⟩, fun H => ?_⟩
  · rintro I J _ ⟨_, rfl⟩ ⟨-, hb⟩
    have e (I : Inquiry Bool (Fin 2)) : (I.withdraw (src ⁻¹' {()})).fam = I.base := by
      ext m; exact ⟨And.left, fun hm => ⟨hm, fun t ht => absurd .refl (ht.2 t rfl)⟩⟩
    exact ⟨by rw [e, e, hb], hb⟩
  · have := (fut_withdraw_iff_profile _ _).1 H {0}
    rw [h.2.2.2.2.1, h.2.2.2.2.2] at this
    exact absurd (this ▸ Set.mem_univ false : false ∈ ({true} : Set Bool)) (by simp)

namespace Justification.Examples.Conflict

/-- Three two-valued constituents.  Entries `0`, `1`, `2` say of each pair that its members differ; entry `3` says the
same as entry `0`, and with `copy` is justified by it. -/
def J (copy : Prop) : JInquiry (Fin 3 → Bool) (Fin 4) :=
  ⟨.univ, ![fun g => g 0 ≠ g 1, fun g => g 1 ≠ g 2, fun g => g 2 ≠ g 0, fun g => g 0 ≠ g 1],
    fun t => {A | copy ∧ t = 3 ∧ A = {0}}⟩

theorem in_iff {copy : Prop} {E : Set (Fin 4)} {t : Fin 4} : In (J copy) E t ↔ t ∈ E ∨ copy ∧ t = 3 ∧ 0 ∈ E := by
  constructor
  · intro h
    induction h with
    | asserted h => exact .inl h
    | derived hA _ ih =>
      obtain ⟨hc, rfl, rfl⟩ := hA
      exact .inr ⟨hc, rfl, (ih 0 rfl).resolve_right (by simp)⟩
  · rintro (h | ⟨hc, rfl, h⟩)
    exacts [.asserted h, .derived ⟨hc, rfl, rfl⟩ (by rintro _ rfl; exact .asserted h)]

/-- The copy is not itself asserted; the independent report is.  Entries `0` and `3` have one source. -/
theorem restored_iff_copy :
    let src : Fin 4 → Fin 3 := ![0, 1, 2, 0]
    fam (J True) {3}ᶜ = ∅ ∧ (∀ t ≠ 3, (fam (J True) ({3}ᶜ \ {t})).Nonempty) ∧
      fam (J False) .univ = ∅ ∧ fam (J False) (.univ \ {0}) = ∅ ∧ (fam (J False) (.univ \ src ⁻¹' {0})).Nonempty := by
  have mem {c : Prop} {E : Set (Fin 4)} {g : Fin 3 → Bool} : g ∈ fam (J c) E ↔
      ∀ t, (t ∈ E ∨ c ∧ t = 3 ∧ 0 ∈ E) → (J c).content t g := by
    simp only [fam, Support.fam, Set.mem_ofPred_eq, in_iff]; simp [J]
  simp only [Set.eq_empty_iff_forall_notMem, Set.Nonempty, mem]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [J, Fin.forall_fin_succ, Fin.exists_fin_succ_pi]
  all_goals simp
  all_goals decide

end Justification.Examples.Conflict

end Cascade.Inquiry.Revision
