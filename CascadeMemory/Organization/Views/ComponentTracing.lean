import CascadeMemory.Inquiry.ChangeVersusRevision.Change
import CascadeMemory.Organization.Occupancy.Replacement.FutureEquivalence
import CascadeMemory.Organization.Views.CoordinateViews

/-!
# Losses of information in the occupancy, the conditions and the attribution

The present attribution after a revision is read through the views after hiding the past of the histories that satisfy
the law and the grounds (`profile_update`, from `Cascade.Inquiry.ChangeVersusRevision.update_eq_present`).

* A repaired and a replaced pump agree at the roles and differ both in the occupancy and in the conditions of the
  constituents (`pump_differs_in_both`).
* Two configurations with the same occupancy and different conditions can agree at the roles after every sequence of
  repairs of constituents (`repairs_loss_is_subject_only`).
* Two different sets of conditions of two Boolean constituents can have the same images under the two coordinate views
  (`views_loss_is_attribution_only`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Views.ComponentTracing

open Occupancy.Replacement Views Inquiry.ChangeVersusRevision
open Agreement.Rejoining.Reconstruction (E)

theorem profile_update {W ι : Type} {L : ι → Type} (v : ∀ i, W → L i) (τ : W → W → Prop) (A φ : Set W) :
    E v (update τ A φ) = E (fun i h => v i h.2) (lawful τ ∩ before A ∩ after φ) := by
  rw [update_eq_present]
  exact funext fun i => Set.image_image (v i) Prod.snd _

theorem pump_differs_in_both :
    roleState Examples.Pump.repaired = roleState Examples.Pump.replaced ∧
      Examples.Pump.repaired.occ ≠ Examples.Pump.replaced.occ ∧
      Examples.Pump.repaired.cond ≠ Examples.Pump.replaced.cond := by
  refine ⟨(Examples.Pump.role_state_insufficient).1, Pump.repaired_replaced_occ_ne, ?_⟩
  intro h
  have := congrFun h 0
  simp [Examples.Pump.repaired, Examples.Pump.replaced, repair, install, Examples.Pump.start] at this

/-- One role, original installed and working; the shelf spare works in `a`, has failed in `b`. -/
def a : Config Unit (Fin 2) Bool := ⟨fun _ => 0, ![true, true]⟩
def b : Config Unit (Fin 2) Bool := ⟨fun _ => 0, ![true, false]⟩

theorem repairs_loss_is_subject_only :
    a.occ = b.occ ∧ a ≠ b ∧
      ∀ w : List (Fin 2 × Bool), roleState (runRepairs a w) = roleState (runRepairs b w) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    have := congrArg (fun σ : Config Unit (Fin 2) Bool => σ.cond 1) h
    simp [a, b] at this
  · intro w
    exact shelf_invisible_under_repairs a b rfl (fun r => rfl) w

/-! The two coordinate views on two Boolean constituents are `Views.coord`
(`Organization/Views/CoordinateViews.lean`). -/

def Gsame : Set (Fin 2 → Bool) := {![false, false], ![true, true]}
def Gdiff : Set (Fin 2 → Bool) := {![false, true], ![true, false]}

theorem views_loss_is_attribution_only :
    Gsame ≠ Gdiff ∧ E coord Gsame = E coord Gdiff := by
  constructor
  · intro h
    have : (![false, false] : Fin 2 → Bool) ∈ Gdiff := h ▸ (by simp [Gsame])
    simp only [Gdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h1 | h1
    · have := congrFun h1 1; simp at this
    · have := congrFun h1 0; simp at this
  · funext i
    ext x
    simp only [E, coord, Gsame, Gdiff, Set.mem_image,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases i <;> cases x <;> simp

end Cascade.Organization.Views.ComponentTracing
