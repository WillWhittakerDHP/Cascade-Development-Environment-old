import CascadeMemory.Observation.Calibration.Accounts

/-!
# Same reading from two observers, same condition of the item

`r` is sameness of condition, an equivalence, for instance future equivalence (`Dynamics.FutureEquivalence.FutEq f h`) for the
observation the comparison is to serve.  Two findings alone fit any pair of conditions, since suitable errors of the
observers give any readings (`Shift.exists_errors`): agreement does not show an unchanged item, nor a difference of
readings a changed one.  What evidence about the observers has to supply:

* For equal readings to warrant sameness, where readings are value plus offset, it must exclude
  every difference of the two offsets that equals a difference of value between two conditions that are not the same
  (`equal_readings_warrant_iff`).
* An item read by both, in one condition, and both observers reading as they did then, relate its two readings.  Findings
  with these readings then warrant the same condition iff each observer's reading does so by itself
  (`common_item_warrants_iff`): the common item adds nothing to what each observer resolves, and says nothing of readings
  it did not have.

With `r = FutEq f h` the warranted conclusion is itself carried along by the law `f` (`Dynamics.FutureEquivalence.futEq_isCongr`), and
`FutEq f h` contains every congruence refining `h` (`Dynamics.FutureEquivalence.isCongr_le_futEq`).  So the relation between the
two observers' findings need not itself be stable under the law: it is enough that related findings come only from
future-equivalent conditions.
-/

set_option autoImplicit false

namespace Cascade.Observation.Calibration

variable {X : Type*} {r : X → X → Prop}

theorem equal_readings_warrant_iff {G : Type*} [AddCommGroup G] {v : X → G} {D : Set (G × G)} :
    (∀ e ∈ D, ∀ x y, v x + e.1 = v y + e.2 → r x y) ↔ ∀ x y, ¬ r x y → ∀ e ∈ D, e.2 - e.1 ≠ v x - v y := by
  have h (x y) (e : G × G) : e.2 - e.1 = v x - v y ↔ v x + e.1 = v y + e.2 := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm e.2, eq_comm]
  simp only [ne_eq, h]
  exact ⟨fun H x y hr e he hv => hr (H e he x y hv), fun H e he x y hv => by_contra fun hr => H x y hr e he hv⟩

theorem common_item_warrants_iff (hr : Equivalence r) {O O' : Type*} (g : X → O) (g' : X → O') (z : X) :
    (∀ x y, g x = g z → g' y = g' z → r x y) ↔ (∀ x, g x = g z → r x z) ∧ ∀ y, g' y = g' z → r y z :=
  ⟨fun h => ⟨fun x hx => h x z hx rfl, fun y hy => hr.symm (h z y rfl hy)⟩,
    fun h x y hx hy => hr.trans (h.1 x hx) (hr.symm (h.2 y hy))⟩

end Cascade.Observation.Calibration
