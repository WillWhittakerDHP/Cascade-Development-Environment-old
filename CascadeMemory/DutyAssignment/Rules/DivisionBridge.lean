import CascadeMemory.DutyAssignment.Rules.WeakestRule
import CascadeMemory.DutyAssignment.Services.Division
import CascadeMemory.DutyAssignment.Services.VerdictLocality
import Mathlib.Data.Set.Lattice.Indexed

/-!
# One added bearer is the one-window case of a division of labour

With one window `s` (`J = Unit`), admitted family `Γ = L`, service `W = G`, intended histories `Γ ∩ W`, and the new
bearer judged on the window restriction `p = res s`, `Cascade.DutyAssignment.exists_sound_clearing_iff_descends` and
`Cascade.DutyAssignment.Services.Division.division` state the same thing (`single_window_division_iff`): separation by
the window restriction is the one-window hull condition (`descends_res_iff_hull`).
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.DivisionBridge

open Form.Splits.LocalHull
open Form.Glue.Windows.JoinDependency (res)

variable {ι : Type} {X : ι → Type}

theorem descends_res_iff_hull (s : Set ι) (Γ W : Set (∀ i, X i)) :
    LawTransport.Descends Γ (res s) W ↔
      Γ ∩ H (fun _ : Unit => s) (Γ ∩ W) ⊆ W := by
  rw [LawTransport.descends_iff_fibre, ← Services.PumpDuties.localOn_mem_iff_hull]
  simp only [Support.Relevance.Determines, proj_eq_iff, AgreeOn, eq_iff_iff]

theorem single_window_division_iff (s : Set ι) (Γ W : Set (∀ i, X i)) :
    (∃ A : Set (∀ i : s, X i), (∀ h ∈ Γ, res s h ∈ A → h ∈ W) ∧ res s '' (Γ ∩ W) ⊆ A) ↔
      ∃ D : Unit → Set (∀ i, X i), Services.Division.WindowLocal (fun _ => s) D ∧
        Services.Division.Clears (Γ ∩ W) D ∧ Services.Division.Sound Γ W D := by
  rw [exists_sound_clearing_iff_descends, Services.Division.division, descends_res_iff_hull]

/-- The same statement straight from `Services.Division.division`, without the theory of weakest rules. -/
example (s : Set ι) (Γ W : Set (∀ i, X i)) :
    (∃ A : Set (∀ i : s, X i), (∀ h ∈ Γ, res s h ∈ A → h ∈ W) ∧ res s '' (Γ ∩ W) ⊆ A) ↔
      ∃ D : Unit → Set (∀ i, X i), Services.Division.WindowLocal (fun _ => s) D ∧
        Services.Division.Clears (Γ ∩ W) D ∧ Services.Division.Sound Γ W D := by
  rw [Services.Division.division]
  constructor
  · rintro ⟨A, hS, hC⟩ x ⟨hxΓ, hx⟩
    obtain ⟨d, hd, hxd⟩ := hx ()
    have hpd : res s x = res s d := (proj_eq_iff s x d).2 hxd
    exact hS x hxΓ (hpd ▸ hC ⟨d, hd, rfl⟩)
  · intro hh
    refine ⟨res s '' (Γ ∩ W), fun h hΓ ⟨d, hd, he⟩ => hh ⟨hΓ, fun _ => ⟨d, hd, ?_⟩⟩, le_rfl⟩
    exact (proj_eq_iff s h d).1 he.symm

end Cascade.DutyAssignment.DivisionBridge
