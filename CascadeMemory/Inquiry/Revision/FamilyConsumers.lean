import CascadeMemory.Inquiry.Revision.Acts

/-!
# Consumers served by the family of possibilities alone

A consumer asks for the family of possibilities after acts of a given repertoire.  The family alone serves it exactly
when each act taken singly carries equal families to equal families (`family_suffices_iff`).  Admitting a constraint, a
law or a new report, does so (`Inquiry.fam_admit`).  Withdrawal does not: it needs what rests on what
(`Copy.dependence_is_retained`).  Nor does adding candidates, or correcting or reinterpreting an entry: they need the
contents of the entries (`candidates_and_corrections_need_contents`).  After such acts the answer about one history can
differ although the families were the same.  A consumer that asks for less than the family may need less
(`summary_suffices_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision

open Withdrawal.Ledgers.EntryLedger (Fut le_fut)

/-- `κ` is the family of possibilities, or any other summary that is itself the answer asked for. -/
theorem family_suffices_iff {S Op K : Type} {act : S → Op → S} {κ : S → K} {Ω : Set Op} :
    (∀ s s', κ s = κ s' → Fut act κ Ω s s') ↔ ∀ o ∈ Ω, ∀ s s', κ s = κ s' → κ (act s o) = κ (act s' o) :=
  ⟨fun h o ho s s' e => h s s' e [o] (by simpa using ho),
    fun h _ _ => le_fut (fun s s' => κ s = κ s') (fun _ _ e => e) fun s s' o ho => h o ho s s'⟩

/-- Two inquiries over the candidates `0` and `1` with the same family and independent entries.  Adding the candidate `2`
separates them, and so does correcting entry `0` to a content that says nothing. -/
theorem candidates_and_corrections_need_contents :
    let I : Inquiry (Fin 3) (Fin 2) := ⟨{0, 1}, ![(· ≠ 1), fun _ => True], fun _ _ => False, .univ⟩
    let J : Inquiry (Fin 3) (Fin 2) := ⟨{0, 1}, ![(· = 0), (· = 0)], fun _ _ => False, .univ⟩
    I.fam = J.fam ∧ { I with base := .univ }.fam ≠ { J with base := .univ }.fam ∧
      (I.correct 0 fun _ => True).fam ≠ (J.correct 0 fun _ => True).fam := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · ext m; fin_cases m <;> simp [Inquiry.fam, Support.fam, Fin.forall_fin_two]
  · simpa [Inquiry.fam, Support.fam, Fin.forall_fin_two] using Set.ext_iff.1 h 2
  · simpa [Inquiry.fam, Inquiry.correct, Support.fam, Fin.forall_fin_two] using Set.ext_iff.1 h 1

end Cascade.Inquiry.Revision
