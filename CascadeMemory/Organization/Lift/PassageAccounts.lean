import CascadeMemory.Organization.Lift.Passage

/-!
# What an account of a middle whole must keep

Whether something gets through a middle whole is fixed by the two facts "linked to X" and "linked to Z" only when the
passage relates all pairs of members or none (the types of the members outside being nonempty).  Otherwise the arrival
and departure witnesses count, and, for a class of partners, which of their rectangles the passage meets.  Knowing the
verdicts for one class of partners fixes those for another, perhaps through a part of the middle, exactly when each
new rectangle is a union of old ones.
-/

set_option autoImplicit false

namespace Cascade.Organization.Lift.Passage

open _root_.Organization.Lift Cascade.Withdrawal.Partners

variable {A M C A' C' : Type}

theorem through_fixed_by_links_iff [Nonempty A] [Nonempty C] {Y : Set M} {P : M → M → Prop} :
    (∀ q q' : Partner A M C, (Ex q.R q.X Y ↔ Ex q'.R q'.X Y) → (Ex q.S Y q.Z ↔ Ex q'.S Y q'.Z) →
        (Through q.R P q.S q.X Y q.Z ↔ Through q'.R P q'.S q'.X Y q'.Z)) ↔
      (∀ y ∈ Y, ∀ y' ∈ Y, P y y') ∨ ∀ y ∈ Y, ∀ y' ∈ Y, ¬ P y y' := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨c⟩ := ‹Nonempty C›
  constructor
  · refine fun h => or_iff_not_imp_right.2 fun hn y hy y' hy' => ?_
    push Not at hn
    obtain ⟨u, hu, u', hu', hP⟩ := hn
    have links {v : M} (hv : v ∈ Y) : Ex (fun (_ : A) m => m = v) Set.univ Y ∧ Ex (fun m (_ : C) => m = v) Y Set.univ :=
      ⟨⟨a, trivial, v, hv, rfl⟩, v, hv, c, trivial, rfl⟩
    exact (through_point P hy hy').1 ((h ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ (iff_of_true (links hu).1 (links hy).1)
      (iff_of_true (links hu').2 (links hy').2)).1 ((through_point (A := A) (C := C) P hu hu').2 hP))
  · rintro (h | h) q q' h1 h2
    · have key (q : Partner A M C) : Through q.R P q.S q.X Y q.Z ↔ Ex q.R q.X Y ∧ Ex q.S Y q.Z :=
        ⟨ex_of_through, fun e => (uniform_iff Y P).2 h _ _ _ _ e.1 e.2⟩
      rw [key, key, h1, h2]
    · have key (q : Partner A M C) : ¬ Through q.R P q.S q.X Y q.Z :=
        fun ⟨_, _, y, hy, y', hy', _, _, _, hP, _⟩ => h y hy y' hy' hP
      exact iff_of_false (key q) (key q')

/-- With `Q' = {q}` and `Y' = Y` a partner is added; with `Q' = Q` and `Y' ⊆ Y` only a part of the middle is used.
Passage from a part `Y₁` to a part `Y₂` is the case of partners whose `R` ends in `Y₁` and whose `S` begins in `Y₂`. -/
theorem agree_class_imp_iff {Q : Set (Partner A M C)} {Y : Set M} {Q' : Set (Partner A' M C')} {Y' : Set M} :
    (∀ P P' : M → M → Prop, (∀ q ∈ Q, Through q.R P q.S q.X Y q.Z ↔ Through q.R P' q.S q.X Y q.Z) →
        ∀ q ∈ Q', Through q.R P q.S q.X Y' q.Z ↔ Through q.R P' q.S q.X Y' q.Z) ↔
      ∀ q ∈ Q', Arr q.R q.X Y' ×ˢ Dep q.S Y' q.Z ∈ UnionClosure ((fun UV => UV.1 ×ˢ UV.2) '' rects Q Y) := by
  simp_rw [agree_class_iff_profileEq_A008]
  have : (∀ q ∈ Q', Arr q.R q.X Y' ×ˢ Dep q.S Y' q.Z ∈ UnionClosure ((fun UV => UV.1 ×ˢ UV.2) '' rects Q Y)) ↔
      Tests (toA008 Y' '' Q') ⊆ UnionClosure (Tests (toA008 Y '' Q)) := by
    rw [tests_toA008, tests_toA008]
    exact ⟨by rintro h _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩; exact h q hq, fun h q hq => h ⟨_, ⟨q, hq, rfl⟩, rfl⟩⟩
  rw [this, ← profileEq_imp_iff_subset_unionClosure (U := Unit)]
  exact ⟨fun h L L' => h (fun y y' => L () (y, y')) fun y y' => L' () (y, y'), fun h P P' => h _ _⟩

/-- One passage, from 0 to 1, in a middle whose member 2 is joined to nothing. -/
theorem through_of_unmet_of_disconnected :
    let P : Fin 3 → Fin 3 → Prop := fun y y' => y = 0 ∧ y' = 1
    let R : Unit → Fin 3 → Prop := fun _ y => y = 0
    let S : Fin 3 → Unit → Prop := fun y _ => y = 1
    Through R (Relation.ReflTransGen (restrict Set.univ P)) S Set.univ Set.univ Set.univ ∧
      Arr R Set.univ Set.univ ∩ Dep S Set.univ Set.univ = ∅ ∧ ¬ Relation.EqvGen P 0 2 := by
  refine ⟨(through_point _ trivial trivial).2 (.single ⟨trivial, trivial, rfl, rfl⟩), ?_, fun h => ?_⟩
  · exact Set.eq_empty_of_forall_notMem fun y ⟨⟨_, _, _, h⟩, _, _, _, h'⟩ => absurd (h.symm.trans h') (by decide)
  · have (y y' : Fin 3) (h : Relation.EqvGen (fun y y' : Fin 3 => y = 0 ∧ y' = 1) y y') : y = 2 ↔ y' = 2 := by
      induction h with
      | rel _ _ h => obtain ⟨rfl, rfl⟩ := h; decide
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact absurd ((this 0 2 h).2 rfl) (by decide)

/-- The verdict does not fix the witnesses, and verdict and witnesses together do not fix what other partners find. -/
theorem verdict_witnesses_profile :
    let all : Unit → Bool → Prop := fun _ _ => True
    let one : Unit → Bool → Prop := fun _ y => y = true
    let S : Bool → Unit → Prop := fun _ _ => True
    let U : Set Unit := Set.univ
    let Y : Set Bool := Set.univ
    let T : Bool → Bool → Prop := fun _ _ => True
    (Through one T S U Y U ∧ Through all T S U Y U ∧ Arr one U Y ≠ Arr all U Y) ∧
      Through all Eq S U Y U ∧ Through one T (fun y _ => y = false) U Y U ∧
        ¬ Through one Eq (fun y _ => y = false) U Y U := by
  refine ⟨⟨?_, ?_, fun h => ?_⟩, ?_, (through_point _ trivial trivial).2 trivial, fun h => ?_⟩
  · exact ⟨(), trivial, true, trivial, true, trivial, (), trivial, rfl, trivial, trivial⟩
  · exact ⟨(), trivial, true, trivial, true, trivial, (), trivial, trivial, trivial, trivial⟩
  · obtain ⟨-, _, -, h⟩ := h.superset (show false ∈ Arr _ _ _ from ⟨trivial, (), trivial, trivial⟩)
    exact absurd h (by decide)
  · exact ⟨(), trivial, true, trivial, true, trivial, (), trivial, trivial, rfl, trivial⟩
  · exact absurd ((through_point _ trivial trivial).1 h) (by decide)

end Cascade.Organization.Lift.Passage
