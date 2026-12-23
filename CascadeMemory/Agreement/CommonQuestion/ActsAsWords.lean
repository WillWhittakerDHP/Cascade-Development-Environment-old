import CascadeMemory.Agreement.CommonQuestion.ComponentFeasibility

/-!
# One act in one presentation, a word in another

A press of the selector is a two-step word on the switches, so the switches pass through a state that the press
does not show.  Whether the word can stand for the press, for a given question, depends on where that state is
linked.
-/

set_option autoImplicit false

namespace Cascade.Agreement.CommonQuestion

section Intermediate

variable {X β : Type*} (R : X → X → Prop) (D E : Set X) (m : X) (q : X → β)

/-- A word whose ends are `E` passes through `m`; the question `q` is asked at the cases `D`.  The word shows `q`
nothing beyond its ends if, wherever a case linked to `m` is asked, `q` answers there as at one of the ends.  If
`m` is hidden there is no such demand, and only the ends have to agree with those of the act. -/
def ShowsOnlyEnds : Prop := ∀ y ∈ D, Relation.EqvGen R m y → ∃ e ∈ E, q e = q y

theorem forall_showsOnlyEnds_iff [Nontrivial β] :
    (∀ q : X → β, (∀ x y, R x y → q x = q y) → ShowsOnlyEnds R D E m q) ↔
      ∀ y ∈ D, Relation.EqvGen R m y → ∃ e ∈ E, Relation.EqvGen R m e := by
  classical
  constructor
  · intro h y hy hmy
    obtain ⟨a, b, hab⟩ := exists_pair_ne β
    obtain ⟨e, he, hq⟩ := h (fun x => if Relation.EqvGen R m x then a else b) (fun x z hxz => by
      have : Relation.EqvGen R m x ↔ Relation.EqvGen R m z :=
        ⟨fun h => h.trans _ _ _ (.rel _ _ hxz), fun h => h.trans _ _ _ (.symm _ _ (.rel _ _ hxz))⟩
      simp only [this]) y hy hmy
    refine ⟨e, he, by_contra fun hn => hab ?_⟩
    simpa [hmy, hn] using hq.symm
  · intro h q hq y hy hmy
    obtain ⟨e, he, hme⟩ := h y hy hmy
    exact ⟨e, he, (Language.Identifications.eq_of_eqvGen hq hme).symm.trans
      (Language.Identifications.eq_of_eqvGen hq hmy)⟩

end Intermediate

/-! ## The press from `one` to `two` under wiring `A` -/

/-- Open (`false`) or close (`true`) the first switch.  The switches can be set independently; the selector's only
operation is `press`, and the device, seen only through its output, has none. -/
def setX (b : Bool) (p : Bool × Bool) : Bool × Bool := (b, p.2)

/-- Open or close the second switch. -/
def setY (b : Bool) (p : Bool × Bool) : Bool × Bool := (p.1, b)

/-- The switches and the wired selector side by side. -/
abbrev Case := (Bool × Bool) ⊕ (Wiring × Pos)

/-- The pulse count reported in either presentation. -/
def report : Case → ℕ := Sum.elim pulses fun c => count c.1 c.2

/-- Closing the second switch first passes through a state with three pulses, whose report no other case has;
opening the first switch first passes through one that reports as the selector's `off`. -/
theorem press_as_word :
    let p := switches .A .one
    setX false (setY true p) = switches .A (press .one) ∧
    setY true (setX false p) = switches .A (press .one) ∧
    (∀ c, report c = report (.inl (setY true p)) → c = .inl (setY true p)) ∧
    ∀ w, report (.inr (w, .off)) = report (.inl (setX false p)) := by
  refine ⟨rfl, rfl, ?_, fun w => by cases w <;> rfl⟩
  rintro (⟨x, y⟩ | ⟨w, s⟩)
  · cases x <;> cases y <;> decide
  · cases w <;> cases s <;> decide

end Cascade.Agreement.CommonQuestion
