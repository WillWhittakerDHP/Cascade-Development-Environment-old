import CascadeMemory.Inquiry.Revision.SameStageCorrections

/-!
# Admission order and coupled dates in a bitemporal log

The value in force about a date is the last one listed.  It is the latest admitted when the log is in admission
order (`stage_le_getLast`), the later listed among those of one stage, and may not be otherwise
(`current_unsorted`).  A correction about one date leaves a settled answer about another alone when no law couples
them (`current_append_of_ne`, `field_of_current`); under a law it can reverse that answer (`coupled_correction`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.Bitemporal

open Cascade.Answer

theorem stage_le_getLast {k : ℕ} {log : List Entry} {v : Fin 2} (h : log.Pairwise fun e e' => e.stage ≤ e'.stage)
    {x : Entry} (hx : x ∈ (held k log v).getLast?) {e : Entry} (he : e ∈ held k log v) : e.stage ≤ x.stage := by
  obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.1 hx
  have hp : (held k log v).Pairwise fun e e' => e.stage ≤ e'.stage := h.filter _
  rw [hl] at hp he
  rcases List.mem_append.1 he with he | he
  · exact (List.pairwise_append.1 hp).2.2 e he x (by simp)
  · rw [List.mem_singleton.1 he]

/-- The entry admitted at stage `2` says `true`. -/
theorem current_unsorted : current 2 [⟨0, true, 2⟩, ⟨0, false, 1⟩] 0 = some false := by decide

/-- By the law nothing changes between the two dates. -/
theorem coupled_correction :
    let law : Set H := {h | h 0 = h 1}
    Field (fam 1 [⟨0, true, 1⟩, ⟨0, false, 2⟩] ∩ law) (fun h => h 1) = {true} ∧
      Field (fam 2 [⟨0, true, 1⟩, ⟨0, false, 2⟩] ∩ law) (fun h => h 1) = {false} := by
  have key (k : ℕ) (log : List Entry) (b : Bool) (h0 : current k log 0 = some b) (h1 : current k log 1 = none) :
      Field (fam k log ∩ {h | h 0 = h 1}) (fun h => h 1) = {b} := by
    ext c
    constructor
    · rintro ⟨h, ⟨hh, hl⟩, rfl⟩; exact hl.symm.trans (hh 0 b h0)
    · rintro rfl
      exact ⟨fun _ => c, ⟨fun v b' hb => by fin_cases v <;> simp_all, rfl⟩, rfl⟩
  exact ⟨key _ _ _ (by decide) (by decide), key _ _ _ (by decide) (by decide)⟩

end Cascade.Inquiry.Revision.Bitemporal
