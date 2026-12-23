import CascadeMemory.DutyAssignment.Rules.WeakestRule

/-!
# When a reading of a report is a ground on the recorded histories

A set of situations is a ground on what is recorded of them exactly when it does not separate situations with one record
(`DutyAssignment.isRule_iff`).  So correcting the referent of a report is withdrawing one ground and admitting another
only if neither the old reading nor the new one does (and then on the condition of
`Histories.Records.image_update_eq_iff`); otherwise the histories have to record more.

What the place reads at each time is a ground for a report about the place, whoever occupies it.  A report about an
occupant followed through time needs a criterion `γ` of its identity, such as `occ s = occ t`, and, where the
readings of the place are recorded, is a ground for every value it can report exactly when what else is recorded of the
occupancy determines `γ` (`criterion_ground_iff`).  The readings of the place alone do not determine whether its
occupant is the same at two distinct times, if there are two bearers (`same_occupant_not_ground`).  Correcting a criterion is subject to the same condition; which criterion is right is
supplied, not settled by the histories.
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy

variable {T K V R : Type*}

/-- A situation gives the occupant of the place at each time and the condition of each bearer at each time; its history
is `ρ` of the occupancy, with what the place reads at each time. -/
theorem criterion_ground_iff [Nonempty V] (ρ : (T → K) → R) (γ : (T → K) → Prop) (t : T) :
    (∀ v : V, ∃ ψ : Set (R × (T → V)), {w : (T → K) × (K → T → V) | γ w.1 ∧ w.2 (w.1 t) t = v} =
        (fun w => (ρ w.1, fun r => w.2 (w.1 r) r)) ⁻¹' ψ) ↔
      ∀ o o', ρ o = ρ o' → (γ o ↔ γ o') := by
  simp only [DutyAssignment.isRule_iff, Prod.mk.injEq, Set.mem_ofPred_eq]
  constructor
  · intro h o o' e
    obtain ⟨v⟩ := ‹Nonempty V›
    simpa using h v (o, fun _ _ => v) (o', fun _ _ => v) ⟨e, rfl⟩
  · rintro h v w w' ⟨e, e'⟩
    rw [h _ _ e, show w.2 (w.1 t) t = _ from congrFun e' t]

theorem same_occupant_not_ground [Nontrivial K] {s t : T} (hst : s ≠ t) (v : V) :
    ¬ ∃ ψ : Set (T → V), {w : (T → K) × (K → T → V) | w.1 s = w.1 t ∧ w.2 (w.1 t) t = v} =
      (fun w r => w.2 (w.1 r) r) ⁻¹' ψ := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne K
  rw [DutyAssignment.isRule_iff]
  intro h
  simpa [hst.symm, hab.symm] using h (fun _ => a, fun _ _ => v) (Function.update (fun _ => a) s b, fun _ _ => v) rfl

end Cascade.Organization.Occupancy
