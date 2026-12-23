import CascadeMemory.Reference.Presentations.DependentCarrier
import CascadeMemory.State.Present.WholeAndParts
import Mathlib.Data.Set.Card

/-!
# Rival readings of a condition word said of a whole

A word such as "on" or "isolating", said of a whole, has a truth value in a case only under a reading (`Reading`).  Two
readings are rivals on the admitted cases when some case separates them.

With every case admitted, and at least one, *some participant*, *every participant* and *the designated participant*
agree pairwise exactly when there is no participant besides the designated one (`agree_iff_subsingleton`).  Some band of
a quantity reproduces a reading on the admitted cases exactly when cases with equal quantities have equal answers
(`exists_band_iff`).  For finitely many participants, bands of the number active give *some* and *every*, and give the
designated one only if it is alone (`count_bands`).  A separate whole coordinate agrees with a reading of the parts under
no criterion, once two admitted cases with the same coordinate differ in that reading (`not_agree_whole`); agreement
needs a law that excludes such cases.
-/

set_option autoImplicit false

namespace Cascade.Inspection.HiddenConditions.WholeReadings

variable {I Q W : Type}

/-- A reading of a whole-level word for one organization with specified participants `I`.  A case gives the
participants that are in the mode the word names for them, and the value of a whole coordinate.  The arguments of a
constructor are what has to be supplied beyond the participants and their modes, by whoever supplies the word: a
designation; an aggregation law and a band; a criterion on the whole coordinate.  The organization determines none of
these.  Each organization can have its own reading, or none, as in
`Reference.Presentations.DependentCarrier.IQ`; which one is in force is part of the supply.  Whether the criterion is a
good one is not considered. -/
inductive Reading (I Q W : Type)
  | some
  | every
  | designated (d : I)
  | band (total : (I → Prop) → Q) (B : Set Q)
  | whole (C : Set W)

/-- The truth value of the word in a case. -/
def Reading.Holds : Reading I Q W → (I → Prop) × W → Prop
  | .some, x => ∃ i, x.1 i
  | .every, x => ∀ i, x.1 i
  | .designated d, x => x.1 d
  | .band total B, x => total x.1 ∈ B
  | .whole C, x => x.2 ∈ C

/-- The two readings give the same answer in every admitted case; otherwise they are rivals there. -/
def Agree (Γ : Set ((I → Prop) × W)) (r r' : Reading I Q W) : Prop := ∀ x ∈ Γ, r.Holds x ↔ r'.Holds x

theorem agree_iff_subsingleton [Nonempty W] (d : I) :
    (Agree Set.univ (.some : Reading I Q W) .every ↔ Subsingleton I) ∧
      (Agree Set.univ (.some : Reading I Q W) (.designated d) ↔ Subsingleton I) ∧
      (Agree Set.univ (.every : Reading I Q W) (.designated d) ↔ Subsingleton I) := by
  obtain ⟨w⟩ := ‹Nonempty W›
  refine ⟨⟨fun h => ?_, fun _ x _ => ?_⟩, ⟨fun h => ?_, fun _ x _ => ?_⟩, ⟨fun h => ?_, fun _ x _ => ?_⟩⟩
  · obtain ⟨_⟩ := State.Present.some_iff_every_iff_unique.1 fun on => h (on, w) trivial
    infer_instance
  · exact ⟨fun ⟨i, hi⟩ j => Subsingleton.elim i j ▸ hi, fun h => ⟨d, h d⟩⟩
  · exact subsingleton_of_forall_eq d fun i => ((h ((· = i), w) trivial).1 ⟨i, rfl⟩).symm
  · exact ⟨fun ⟨i, hi⟩ => Subsingleton.elim i d ▸ hi, fun h => ⟨d, h⟩⟩
  · exact subsingleton_of_forall_eq d ((h ((· = d), w) trivial).2 rfl)
  · exact ⟨fun h => h d, fun h j => Subsingleton.elim d j ▸ h⟩

theorem exists_band_iff {Γ : Set ((I → Prop) × W)} {r : Reading I Q W} {total : (I → Prop) → Q} :
    (∃ B, Agree Γ r (.band total B)) ↔
      ∀ x ∈ Γ, ∀ y ∈ Γ, total x.1 = total y.1 → (r.Holds x ↔ r.Holds y) := by
  constructor
  · rintro ⟨B, h⟩ x hx y hy e
    rw [h x hx, h y hy, Reading.Holds, Reading.Holds, e]
  · exact fun h => ⟨{t | ∃ y ∈ Γ, total y.1 = t ∧ r.Holds y}, fun x hx =>
      ⟨fun hr => ⟨x, hx, rfl, hr⟩, fun ⟨y, hy, e, hr⟩ => (h y hy x hx e).1 hr⟩⟩

theorem count_bands [Finite I] [Nonempty W] (d : I) :
    Agree Set.univ (.some : Reading I ℕ W) (.band (fun on => {i | on i}.ncard) {0}ᶜ) ∧
      Agree Set.univ (.every : Reading I ℕ W) (.band (fun on => {i | on i}.ncard) {Nat.card I}) ∧
      ((∃ B, Agree Set.univ (.designated d : Reading I ℕ W) (.band (fun on => {i | on i}.ncard) B)) ↔
        Subsingleton I) := by
  have hs : Agree Set.univ (.some : Reading I ℕ W) (.band (fun on => {i | on i}.ncard) {0}ᶜ) := fun x _ => by
    simp [Reading.Holds, Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  refine ⟨hs, fun x _ => ?_, fun h => ?_, fun h => ⟨{0}ᶜ, fun x hx => ?_⟩⟩
  · simp [Reading.Holds, ← Set.eq_univ_iff_ncard, Set.eq_univ_iff_forall]
  · obtain ⟨w⟩ := ‹Nonempty W›
    refine subsingleton_of_forall_eq d fun i => ?_
    exact ((exists_band_iff.1 h ((· = d), w) trivial ((· = i), w) trivial (by simp)).1 rfl).symm
  · exact (((agree_iff_subsingleton d).2.1.2 h) x hx).symm.trans (hs x hx)

theorem not_agree_whole {Γ : Set ((I → Prop) × W)} {r : Reading I Q W} {on on' : I → Prop} {w : W}
    (h : (on, w) ∈ Γ) (h' : (on', w) ∈ Γ) (hr : r.Holds (on, w)) (hr' : ¬ r.Holds (on', w)) (C : Set W) :
    ¬ Agree Γ r (.whole C) :=
  fun a => hr' ((a _ h').2 ((a _ h).1 hr))

end Cascade.Inspection.HiddenConditions.WholeReadings
