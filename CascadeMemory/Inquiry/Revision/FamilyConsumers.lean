import CascadeMemory.Inquiry.Revision.Acts

/-!
# When the family determines the family after later acts

Let `κ` be a summary of states, such as the family of possibilities.  States with the same summary have the same
summary after every sequence of acts of a repertoire exactly when each act taken singly carries equal summaries to
equal summaries (`family_suffices_iff`).  Adding a candidate does not carry equal families to equal families, nor does
correcting an entry, even when no entry rests on another (`candidates_and_corrections_need_contents`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision

open Withdrawal.Ledgers.EntryLedger (Fut le_fut)

theorem family_suffices_iff {S Op K : Type} {act : S → Op → S} {κ : S → K} {Ω : Set Op} :
    (∀ s s', κ s = κ s' → Fut act κ Ω s s') ↔ ∀ o ∈ Ω, ∀ s s', κ s = κ s' → κ (act s o) = κ (act s' o) :=
  ⟨fun h o ho s s' e => h s s' e [o] (by simpa using ho),
    fun h _ _ => le_fut (fun s s' => κ s = κ s') (fun _ _ e => e) fun s s' o ho => h o ho s s'⟩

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
