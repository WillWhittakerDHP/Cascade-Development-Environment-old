import CascadeMemory.Histories.Time.Clocks
import Mathlib.Algebra.Order.SuccPred

/-!
# Which clock results need which scale

None of the results in `Clocks.lean` needs the real line.

* A linear order: a claim about order is settled by order (`order_claim_invariant`, `before_invariant`).
* A commutative group: dates relative to one occurrence settle the translation-invariant claims, and only those
  (`settled_by_relative_dates_iff`), so delays and, unless the group is trivial, no dates.  A shift can also carry a
  value out of any stipulated set that is neither empty nor everything, such as a band or the part beyond a threshold,
  so an unknown origin leaves membership open (`mem_not_invariant`).
* A linearly ordered commutative group: order across two clocks that agree within a tolerance
  (`cross_clock_before_field`).
* A linearly ordered field: increasing affine re-gradings settle ratios of durations and no delays
  (`ratio_invariant`, `delay_not_affine_invariant`), and order settles no ratios (`ratio_not_order_invariant`).

That order leaves delays open does need more than a linearly ordered group: on the integers the increasing
re-gradings are the translations (`strictMono_int_iff`), so there order settles delays.
-/

set_option autoImplicit false

namespace Cascade.Histories.Time.Clocks

variable {E T A : Type}

theorem order_claim_invariant [LinearOrder T] (f : (E → E → Prop) → A) :
    Invariant {g : T ≃ T | StrictMono g} fun t : E → T => f fun i j => t i < t j := fun _ _ hg =>
  congrArg f (funext₂ fun _ _ => propext (StrictMono.lt_iff_lt hg))

theorem settled_by_relative_dates_iff [AddCommGroup T] (e : E) (Q : (E → T) → A) :
    (∃ Q' : (E → T) → A, ∀ t, Q t = Q' fun i => t i - t e) ↔ Invariant {g : T ≃ T | ∃ c, ∀ x, g x = x + c} Q := by
  refine ⟨?_, fun h => ⟨Q, fun t => ?_⟩⟩
  · rintro ⟨Q', h⟩ t g ⟨c, hc⟩
    simp [h, hc]
  · rw [← h t (Equiv.subRight (t e)) ⟨-t e, fun x => sub_eq_add_neg x _⟩]; rfl

theorem strictMono_int_iff (g : ℤ ≃ ℤ) : StrictMono g ↔ ∃ c, ∀ x, g x = x + c := by
  refine ⟨fun hg => ⟨g 0, fun x => ?_⟩, fun ⟨c, h⟩ x y hxy => by simpa [h] using hxy⟩
  have hs : ∀ n, g (n + 1) = g n + 1 := (hg.orderIsoOfSurjective g g.surjective).map_succ
  induction x using Int.induction_on with
  | zero => simp
  | succ n ih => rw [hs, ih]; ring
  | pred n ih => have := hs (-n - 1); rw [sub_add_cancel, ih] at this; linarith

/-- `G` may be the translations, the affine maps of an ordered field, or the increasing re-gradings of an ordered
group. A relation among the bearers that does not mention the values, such as incidence, is the same before and after
a shift, so together with order it settles membership no better than order does. -/
theorem mem_not_invariant [AddCommGroup T] {G : Set (T ≃ T)} (hG : ∀ c, shift c ∈ G) (e : E) {B : Set T}
    (hB : B.Nonempty) (hB' : B ≠ Set.univ) : ¬ Invariant G fun t : E → T => t e ∈ B := fun h => by
  obtain ⟨x, hx⟩ := hB
  obtain ⟨y, hy⟩ := (Set.ne_univ_iff_exists_notMem B).1 hB'
  have := h (fun _ => x) (shift (y - x)) (hG _)
  simp [shift, hx, hy] at this

end Cascade.Histories.Time.Clocks
