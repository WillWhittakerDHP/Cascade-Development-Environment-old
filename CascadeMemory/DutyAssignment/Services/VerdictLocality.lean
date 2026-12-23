import CascadeMemory.DutyAssignment.Services.Division
import CascadeMemory.DutyAssignment.Services.FiniteSeparations

/-!
# Window locality of a verdict is a hull condition

Admitted histories that agree on `W` get the same verdict iff each value of the verdict passes the exact division test
(`Division.exact_division`) for one bearer whose record is `W`.  For membership in a set the condition on that set
suffices (`localOn_mem_iff_hull`); `DivisionBridge.descends_res_iff_hull` is the same condition for `Descends`.  So who
can bear a duty depends on which window is the bearer's record and on which histories are admitted:
`Obstructed.deliver_not_local`, `Obstructed.deliver_local_meter` and `Obstructed.deliver_local_clear` are one duty under
three such choices.
-/

set_option autoImplicit false

namespace Cascade.DutyAssignment.Services.PumpDuties

open Form.Splits.LocalHull

theorem localOn_iff_hull {ι V : Type} {X : ι → Type} (Γ : Set (∀ i, X i)) (W : Set ι) (D : (∀ i, X i) → V) :
    LocalOn Γ W D ↔ ∀ v, Γ ∩ H (fun _ : Unit => W) (Γ ∩ D ⁻¹' {v}) ⊆ D ⁻¹' {v} := by
  constructor
  · rintro h v x ⟨hx, hH⟩
    obtain ⟨y, ⟨hy, hv⟩, hxy⟩ := hH ()
    exact (h x hx y hy hxy).trans hv
  · exact fun h x hx y hy hxy => h (D y) ⟨hx, fun _ => ⟨y, ⟨hy, rfl⟩, hxy⟩⟩

theorem localOn_mem_iff_hull {ι : Type} {X : ι → Type} (Γ G : Set (∀ i, X i)) (W : Set ι) :
    LocalOn Γ W (· ∈ G) ↔ Γ ∩ H (fun _ : Unit => W) (Γ ∩ G) ⊆ G := by
  constructor
  · rintro h x ⟨hx, hH⟩
    obtain ⟨y, ⟨hy, hG⟩, hxy⟩ := hH ()
    exact (h x hx y hy hxy).mpr hG
  · exact fun h x hx y hy hxy => propext
      ⟨fun hG => h ⟨hy, fun _ => ⟨x, ⟨hx, hG⟩, fun i hi => (hxy i hi).symm⟩⟩,
        fun hG => h ⟨hx, fun _ => ⟨y, ⟨hy, hG⟩, hxy⟩⟩⟩

end Cascade.DutyAssignment.Services.PumpDuties
