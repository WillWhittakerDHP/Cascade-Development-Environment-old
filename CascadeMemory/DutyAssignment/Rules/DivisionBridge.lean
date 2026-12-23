import CascadeMemory.DutyAssignment.Rules.WeakestRule
import CascadeMemory.DutyAssignment.Services.Division
import CascadeMemory.Form.Splits.Hull.LocalHull
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Bridge to B055's division theorem (B056, item 7)

`Cascade.DutyAssignment.Services.Division` (`WindowLocal`, `Sound`, `Clears`, `canon`, `division`
and the lemmas between them) is `DutyAssignment/Services/Division.lean` (card je8trn4m), imported.

The bridge (`Cascade.DutyAssignment.DivisionBridge`): with one window `s` (`J = Unit`), admitted
family `Γ = L`, service `W = G`, intended histories `Γ ∩ W`, and the new bearer judged on the window
restriction `p = proj s`, `Cascade.DutyAssignment.exists_sound_clearing_iff_descends` and
`Cascade.DutyAssignment.Services.Division.division` state the same thing
(`single_window_division_iff`).  Item 1 is more general in allowing any `p`, not only a coordinate
restriction; `division` is more general in allowing many windows and any intended `G`.
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.DivisionBridge

open Form.Splits.LocalHull

variable {ι : Type} {X : ι → Type}

/-- Separation by a window restriction is B055's one-window hull condition. -/
theorem descends_res_iff_hull (s : Set ι) (Γ W : Set (∀ i, X i)) :
    LawTransport.Descends Γ (Form.Glue.Windows.JoinDependency.res s) W ↔
      Γ ∩ H (fun _ : Unit => s) (Γ ∩ W) ⊆ W := by
  rw [exact_rule_exists_iff]
  constructor
  · rintro hsep x ⟨hxΓ, hx⟩
    obtain ⟨d, ⟨hdΓ, hdW⟩, hxd⟩ := hx ()
    exact hsep d hdΓ x hxΓ ((proj_eq_iff s x d).2 hxd).symm hdW
  · intro hh h hΓ h' hΓ' he hW
    exact hh ⟨hΓ', fun _ => ⟨h, ⟨hΓ, hW⟩, (proj_eq_iff s h' h).1 he.symm⟩⟩

/-- **Item 1 is the single-window instance of `division`.**  A sound, clearing rule on the window
restriction exists (item 1 form) iff a sound window-local one-bearer division clearing `Γ ∩ W`
exists (B055 form). -/
theorem single_window_division_iff (s : Set ι) (Γ W : Set (∀ i, X i)) :
    (∃ A : Set (∀ i : s, X i), (∀ h ∈ Γ, Form.Glue.Windows.JoinDependency.res s h ∈ A → h ∈ W) ∧ Form.Glue.Windows.JoinDependency.res s '' (Γ ∩ W) ⊆ A) ↔
      ∃ D : Unit → Set (∀ i, X i), Services.Division.WindowLocal (fun _ => s) D ∧
        Services.Division.Clears (Γ ∩ W) D ∧ Services.Division.Sound Γ W D := by
  rw [exists_sound_clearing_iff_descends, Services.Division.division, descends_res_iff_hull]

/-- Critic-1's check (B056): the statement of `single_window_division_iff`, proved straight from
`Cascade.DutyAssignment.Services.Division.division` without the B056 library.  (The check was written when this bridge was
proved against an excerpt of `Cascade.DutyAssignment.Services.Division`; here both import the real
file.) -/
example (s : Set ι) (Γ W : Set (∀ i, X i)) :
    (∃ A : Set (∀ i : s, X i), (∀ h ∈ Γ, Form.Glue.Windows.JoinDependency.res s h ∈ A → h ∈ W) ∧ Form.Glue.Windows.JoinDependency.res s '' (Γ ∩ W) ⊆ A) ↔
      ∃ D : Unit → Set (∀ i, X i), Services.Division.WindowLocal (fun _ => s) D ∧
        Services.Division.Clears (Γ ∩ W) D ∧ Services.Division.Sound Γ W D := by
  rw [Services.Division.division]
  constructor
  · rintro ⟨A, hS, hC⟩ x ⟨hxΓ, hx⟩
    obtain ⟨d, hd, hxd⟩ := hx ()
    have hpd : Form.Glue.Windows.JoinDependency.res s x = Form.Glue.Windows.JoinDependency.res s d := (proj_eq_iff s x d).2 hxd
    exact hS x hxΓ (hpd ▸ hC ⟨d, hd, rfl⟩)
  · intro hh
    refine ⟨Form.Glue.Windows.JoinDependency.res s '' (Γ ∩ W), fun h hΓ ⟨d, hd, he⟩ => hh ⟨hΓ, fun _ => ⟨d, hd, ?_⟩⟩, le_rfl⟩
    exact (proj_eq_iff s h d).1 he.symm

end Cascade.DutyAssignment.DivisionBridge
