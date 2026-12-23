import CascadeMemory.Reference.Identity.ProfileRival
import Mathlib.Logic.Equiv.Basic

/-!
# Records of tracking reidentify twins without naming them

The bodies `B` fill the places `P` on two occasions.  Records of tracking between the occasions leave exactly the
renamings of the bodies open (`tracked_profile_iff`), so with two bodies or more none of them names a body.  For two
bodies alike in every attribute they settle whether the item now at a place is the one that was there, which records of
the attributes at each place leave open, and they leave open which body it is (`tracking_reidentifies_twins`).

That a record of tracking is true of one body is the continuity criterion, and is supplied.  Only some records of
tracking may be at hand, over any number of occasions; `Cascade.Language.Identifications.CoherentAssignment` treats them
as equalities between observations, with different places on one occasion as distinctness.  When the number of bodies is
not given, it says which observations are certainly of one body (`forall_ident_eq_iff`) and which certainly of two
(`forall_ident_ne_iff`).  When finitely many bodies `B` are given and fill the places on every occasion, the possible
identifications are the colourings by `B` of the conflict graph (`identEquivColoring`), and a pair of observations is
settled iff all of these agree on whether its two colours are equal.  That can settle more, by elimination: with two
bodies, a record tracking one of them between two occasions settles the other as well.
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity.ProfileRival

open _root_.Organization.Incidence (wholesOf)
open Kinds.DegreesOfFreedom (FreeOf)

variable {B P : Type}

/-- The body at the place `r.1` on the first occasion is at `r.2` on the second; `s` holds the two placements. -/
def Tracked (s : (B ≃ P) × (B ≃ P)) (r : P × P) : Prop := s.2 (s.1.symm r.1) = r.2

theorem tracked_profile_iff (s s' : (B ≃ P) × (B ≃ P)) :
    wholesOf Tracked s = wholesOf Tracked s' ↔ ∃ π : Equiv.Perm B, s' = (π.trans s.1, π.trans s.2) := by
  rw [profile_eq_iff]
  constructor
  · refine fun h => ⟨s'.1.trans s.1.symm, Prod.ext (by ext; simp) (Equiv.ext fun b => ?_)⟩
    simpa [Tracked] using ((h (s'.1 b, s'.2 b)).2 (by simp [Tracked])).symm
  · rintro ⟨π, rfl⟩ r
    simp [Tracked]

theorem tracking_reidentifies_twins {A : Type} (attr : Bool → A) (twins : attr false = attr true) :
    let same (s : (Bool ≃ Bool) × (Bool ≃ Bool)) : Prop := s.1.symm false = s.2.symm false
    (∀ s, same s ↔ Tracked s (false, false)) ∧
      FreeOf Set.univ same (fun s p => (attr (s.1.symm p), attr (s.2.symm p))) ∧
      FreeOf Set.univ (fun s => s.2.symm false) (wholesOf (Tracked (B := Bool) (P := Bool))) := by
  have ha (b : Bool) : attr b = attr true := by cases b <;> simp [twins]
  refine ⟨fun s => (Equiv.apply_eq_iff_eq_symm_apply _).symm,
    ⟨(.refl _, .refl _), trivial, (.refl _, Equiv.swap false true), trivial, by simp [ha], ?_⟩,
    ⟨(.refl _, .refl _), trivial, (Equiv.swap false true, Equiv.swap false true), trivial,
      (tracked_profile_iff _ _).2 ⟨Equiv.swap false true, rfl⟩, ?_⟩⟩
  · simp
  · simp

end Cascade.Reference.Identity.ProfileRival
