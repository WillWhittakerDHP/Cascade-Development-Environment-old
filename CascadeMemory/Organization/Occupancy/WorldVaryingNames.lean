import CascadeMemory.Organization.Occupancy.DatedResolution

/-!
# Records by a name whose bearer varies between worlds

Over all condition histories with at least two values, a record by a name `n` keeps the as-made content of a
dated report on `A` iff in every world of `A` the name denotes the occupant then (`name_preserves_iff`).  A
constituent record is the case of a constant `n`.  A correction of identity, "this was a different unit all
along", is then a change of admitted set like any other.  When the record was right on `A` it stays right on
`A'` iff it is right in the newly admitted worlds (`name_survives_iff`): excluding worlds never falsifies it, and
admitting one can (`Examples.admitting_falsifies`).

Withdrawing a ground is extensionally the same kind of change as correcting a date: each replaces the admitted
set `A` by some `A'`, and the criterion is then read at `A'`.  When `A` is the family of a set of grounds, a
withdrawal makes `A'` the family of the remaining grounds, which contains `A` (`Cascade.Support.fam_anti`); a
corrected date may bring some worlds in and leave others out.  In either case `name_survives_iff` says
which records survive.  The worlds `W` and the history `h` stay fixed, so a correction is expressible only when they already
contain the corrected history.

Rigidity of the occupancy is neither necessary nor sufficient for a given name (`Examples.name_and_rigidity`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.DatedResolution

variable {W T R K V : Type}

theorem name_preserves_iff [Nontrivial V] (A : Set W) (h : W → T → R → K) (r : R) (t : T) (n : W → K)
    (v : V) :
    (∀ c : W → T → K → V, PreservesOn A (asMade h c r t v) (fun w => c w t (n w) = v)) ↔
      ∀ w ∈ A, h w t r = n w := by
  rw [← core_separation A (fun w => h w t r) n v]
  exact ⟨fun H c => H fun w _ => c w, fun H c => H fun w => c w t⟩

theorem name_survives_iff [Nontrivial V] {A : Set W} (A' : Set W) {h : W → T → R → K} {r : R} {t : T}
    {n : W → K} {v : V}
    (H : ∀ c : W → T → K → V, PreservesOn A (asMade h c r t v) (fun w => c w t (n w) = v)) :
    (∀ c : W → T → K → V, PreservesOn A' (asMade h c r t v) (fun w => c w t (n w) = v)) ↔
      ∀ w ∈ A' \ A, h w t r = n w := by
  rw [name_preserves_iff] at H ⊢
  exact ⟨fun H' w hw => H' w hw.1, fun H' w hw => (em (w ∈ A)).elim (H w) fun hA => H' w ⟨hw, hA⟩⟩

/- One world, in which the occupant is `false`, and then a second admitted beside it, in which it is `true`. -/
theorem Examples.admitting_falsifies :
    (∀ c : Bool → Unit → Bool → Bool, PreservesOn {false}
        (asMade (fun w (_ : Unit) (_ : Unit) => w) c () () true) (constituentContent c false () true)) ∧
      ¬ ∀ c : Bool → Unit → Bool → Bool, PreservesOn Set.univ
        (asMade (fun w (_ : Unit) (_ : Unit) => w) c () () true) (constituentContent c false () true) := by
  simp [constituent_preserves_iff]

/- Two worlds and a name that denotes `false` in one and `true` in the other. -/
theorem Examples.name_and_rigidity :
    (¬ RigidOn Set.univ (fun (w : Bool) (_ : Unit) (_ : Unit) => w) () () ∧
      ∀ c : Bool → Unit → Bool → Bool, PreservesOn Set.univ
        (asMade (fun w (_ : Unit) (_ : Unit) => w) c () () true) (fun w => c w () w = true)) ∧
    RigidOn Set.univ (fun (_ : Bool) (_ : Unit) (_ : Unit) => false) () () ∧
      ¬ ∀ c : Bool → Unit → Bool → Bool, PreservesOn Set.univ
        (asMade (fun _ (_ : Unit) (_ : Unit) => false) c () () true) (fun w => c w () w = true) := by
  simp [name_preserves_iff, RigidOn]

end Cascade.Organization.Occupancy.DatedResolution
