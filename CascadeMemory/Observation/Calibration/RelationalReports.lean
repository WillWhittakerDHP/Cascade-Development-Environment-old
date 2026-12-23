import CascadeMemory.Observation.Calibration.Sufficiency
import CascadeMemory.Settling.Strategies.Settleability

/-!
# Reports that may answer in several ways

A strategy settles a set of cases iff it settles each case by itself (`settles_iff_forall_singleton`).  So a report that
may have several possible outcomes in a case makes the rest of the inquiry settleable iff it is a sufficient calibration
for "strategy `σ` settles case `x`" (`relational_report_suffices_iff`).  By `sufficient_iff_refines_canonical` the report
naming some available strategy that settles the case is then the weakest one that suffices, and it has an outcome in
every case iff each case is settleable by itself.  Among reports with one outcome in each case there need be no weakest
(`Settling.Remedies.Examples.TwoSwitchParity.no_coarsest_sufficient_report`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Calibration

open Settling

variable {X Y ι O : Type} (R : X → Y → Prop) (t : ι → X → O)

theorem settles_iff_forall_singleton :
    ∀ (σ : Settling.Strat ι O Y) (Γ : Set X), settles R t σ Γ ↔ ∀ x ∈ Γ, settles R t σ {x}
  | .stop y, Γ => by simp [settles]
  | .ask i k, Γ => by
    refine ⟨fun h x hx => settles_mono R t _ (by simpa using hx) h, fun h o => ?_⟩
    refine (settles_iff_forall_singleton (k o) _).2 fun x hx => ?_
    exact settles_mono R t _ (by simpa [cell] using hx.2) (h x hx.1 o)

theorem relational_report_suffices_iff {B : Type*} (A : Set ι) (n : ℕ) {Γ : Set X} (Q : Γ → B → Prop) :
    Sufficient (fun (σ : {σ : Settling.Strat ι O Y // σ.Within A n}) (x : Γ) => settles R t σ {x.1}) Q ↔
      ∀ b, Settleable R t A n {x | ∃ hx : x ∈ Γ, Q ⟨x, hx⟩ b} := by
  constructor
  · rintro ⟨σ, h⟩ b
    exact ⟨σ b, (σ b).2, (settles_iff_forall_singleton R t _ _).2 fun x ⟨hx, hb⟩ => h ⟨x, hx⟩ b hb⟩
  · intro h
    choose σ hw hs using h
    exact ⟨fun b => ⟨σ b, hw b⟩, fun x b hb => (settles_iff_forall_singleton R t _ _).1 (hs b) x ⟨x.2, hb⟩⟩

end Cascade.Observation.Calibration
