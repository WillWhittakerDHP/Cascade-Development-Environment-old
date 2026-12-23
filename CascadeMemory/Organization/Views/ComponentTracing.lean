import CascadeMemory.Organization.Occupancy.Replacement.InstallBoundaries

/-!
# Subject, organization and grounds: which component does each loss lie in?

Conjecturally a state attribution has three components, each acted on by its own kind of operation: a history under a
supplied law, acted on by change of the subject; an organization, given by views or by an occupancy, acted on by
reorganization; and dated grounds, acted on by revision of what is accepted.  The present attribution is then read
through the views after hiding the past of the histories that satisfy the law and the grounds
(`profile_update`, from `Cascade.Inquiry.ChangeVersusRevision.update_eq_present`).

Each familiar loss of information would be traced to a component.  For three of them:

* repair against replacement, which observation of the roles identifies, lies in two components at once, the occupancy
  and the conditions of the constituents (`pump_differs_in_both`);
* what repairs of constituents never reveal at the roles can lie in the conditions alone, with the same occupancy
  (`repairs_loss_is_subject_only`);
* what two coordinate views forget of correlated conditions lies in the attribution alone, with one organization
  (`views_loss_is_attribution_only`).

So a loss need not lie in a single component.  Relative to the operations admitted, two states with one report are
conflated if they differ in components on which different operations act, and the report is a projection if they differ
within one component.  Repair and replacement are conflated, and so are change of the subject and revision of the grounds
when only the resulting attribution is kept (`Cascade.Inquiry.ChangeVersusRevision.Examples.BookTable.both_explain`).  The
coordinate views are a projection, and so is the present attribution, which forgets the past of the history
(`Cascade.Inquiry.ChangeVersusRevision.Examples.BookTable.present_forgets_past`).  Which it is depends on the operations
admitted, as future equivalence does, and not on the case: with other operations the same report can change type.

**Open.**  Is the triple more than a grouping of examples?  That a summary suffices for every future answer exactly when
its kernel lies in future equivalence (`Cascade.Inquiry.Revision.summary_suffices_iff`) applies to the whole state with
the operations of all three kinds together, and does not mention the division.  If every loss is an instance of it, the
division adds nothing.  What is wanted is a theorem that joins records of the three components, uses the division, and
does not follow from that criterion, nor from the one for a union of operation classes
(`Cascade.Observation.Retention.fut_union_iff`), for the undivided state.  For two components, one reading the other
through an interface, `Cascade.FutureTests.Calculus.future_iface` joins component records; it has no component of
grounds.  Without such a theorem the same losses are described as well by a carrier with views, by attributions indexed
by organizations, or by future equivalence under the operations alone.
-/

set_option autoImplicit false

namespace Cascade.Organization.Views.ComponentTracing

open Occupancy.Replacement Views Inquiry.ChangeVersusRevision

theorem profile_update {W ι : Type} {L : ι → Type} (v : ∀ i, W → L i) (τ : W → W → Prop) (A φ : Set W) :
    profile v (update τ A φ) = profile (fun i h => v i h.2) (lawful τ ∩ before A ∩ after φ) := by
  rw [update_eq_present]
  exact funext fun i => Set.image_image (v i) Prod.snd _

/-- Repaired vs replaced: same role-level state, different occupancy AND different conditions. -/
theorem pump_differs_in_both :
    roleState Examples.Pump.repaired = roleState Examples.Pump.replaced ∧
      Examples.Pump.repaired.occ ≠ Examples.Pump.replaced.occ ∧ Examples.Pump.repaired.cond ≠ Examples.Pump.replaced.cond := by
  refine ⟨(Examples.Pump.role_state_insufficient).1, Pump.repaired_replaced_occ_ne, ?_⟩
  intro h
  have := congrFun h 0
  simp [Examples.Pump.repaired, Examples.Pump.replaced, repair, install, Examples.Pump.start] at this

/-- One role, original installed and working; the shelf spare works in `a`, has failed in `b`. -/
def a : Config Unit (Fin 2) Bool := ⟨fun _ => 0, ![true, true]⟩
def b : Config Unit (Fin 2) Bool := ⟨fun _ => 0, ![true, false]⟩

/-- Under constituent repairs alone the loss is in the subject component: same occupancy,
different conditions, never distinguished at role level. -/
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
(`Inquiry/ChangeVersusRevision/PresentSufficiency.lean`). -/

def Gsame : Set (Fin 2 → Bool) := {![false, false], ![true, true]}
def Gdiff : Set (Fin 2 → Bool) := {![false, true], ![true, false]}

/-- One fixed organization; two attributions it cannot tell apart. -/
theorem views_loss_is_attribution_only :
    Gsame ≠ Gdiff ∧ profile coord Gsame = profile coord Gdiff := by
  constructor
  · intro h
    have : (![false, false] : Fin 2 → Bool) ∈ Gdiff := h ▸ (by simp [Gsame])
    simp only [Gdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h1 | h1
    · have := congrFun h1 1; simp at this
    · have := congrFun h1 0; simp at this
  · funext i
    ext x
    simp only [profile, Cascade.Answer.Field, coord, Gsame, Gdiff, Set.mem_image,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases i <;> cases x <;> simp

end Cascade.Organization.Views.ComponentTracing

#print axioms Cascade.Organization.Views.ComponentTracing.pump_differs_in_both
#print axioms Cascade.Organization.Views.ComponentTracing.repairs_loss_is_subject_only
#print axioms Cascade.Organization.Views.ComponentTracing.views_loss_is_attribution_only
