import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic

/-!
# What a crossing or a comparison of two dates leaves open

Entering a condition that some value meets and some fails settles that it lasts for `k` occasions only for `k ≤ 1`
(`entered_settles_holds_iff`).  Where every value has a greater one, two dated values that do not fall settle that
the course between them never falls exactly when no date lies between (`two_dates_settle_trend_iff`).  A law that
the later grade is not below the earlier one settles a strict rise exactly when the two menus share no grade
(`strict_rise_of_law_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open Set

/-- An achieved episode asks that the condition last; `k` is the number of occasions required. -/
theorem entered_settles_holds_iff {V : Type*} {P : V → Prop} (hP : ∃ v, P v) (hP' : ∃ v, ¬ P v) (i k : ℕ) :
    (∀ x : ℕ → V, ¬ P (x i) → P (x (i + 1)) → ∀ j < k, P (x (i + 1 + j))) ↔ k ≤ 1 := by
  obtain ⟨v, hv⟩ := hP
  obtain ⟨u, hu⟩ := hP'
  refine ⟨fun H => ?_, fun hk x _ h j hj => by obtain rfl : j = 0 := by omega
                                               exact h⟩
  by_contra! hk
  have := H (fun t => if t = i + 1 then v else u) (by simpa using hu) (by simpa using hv) 1 hk
  exact hu (by simpa using this)

/-- The two readings also fix the mean rate of change between the dates (`slope`), not the rate at any date. -/
theorem two_dates_settle_trend_iff {T V : Type*} [LinearOrder T] [LinearOrder V] [NoMaxOrder V] {a b : T} {v w : V}
    (hab : a < b) (hvw : v ≤ w) :
    (∀ x : T → V, x a = v → x b = w → MonotoneOn x (Icc a b)) ↔ Ioo a b = ∅ := by
  classical
  constructor
  · rw [eq_empty_iff_forall_notMem]
    rintro H m ⟨ham, hmb⟩
    obtain ⟨z, hz⟩ := exists_gt w
    have := H (fun t => if t = m then z else if t = a then v else w) (by simp [ham.ne]) (by simp [hmb.ne', hab.ne'])
      ⟨ham.le, hmb.le⟩ ⟨hab.le, le_rfl⟩ hmb.le
    simp [hmb.ne', hab.ne'] at this
    exact this.not_gt hz
  · intro h x ha hb s hs t ht hst
    have key : ∀ u ∈ Icc a b, u = a ∨ u = b := fun u hu => by
      by_contra! hn
      exact h.subset ⟨hu.1.lt_of_ne hn.1.symm, hu.2.lt_of_ne hn.2⟩
    rcases key s hs with rfl | rfl <;> rcases key t ht with rfl | rfl
    exacts [le_rfl, by rwa [ha, hb], absurd hst hab.not_ge, le_rfl]

/-- `A` and `B` hold the grades possible at the earlier and at the later date.  That the two dates concern one
subject and are graded on one scale is a premise, and so is the law, which couples the dates.  A change in what is
possible may come from changed framing, from changed equipment or from a changed condition, and a wider present
menu from lost warrant alone; the grades do not tell these apart. -/
theorem strict_rise_of_law_iff {V : Type*} [PartialOrder V] {A B : Set V} :
    (∀ p ∈ A ×ˢ B, p.1 ≤ p.2 → p.1 < p.2) ↔ Disjoint A B := by
  rw [disjoint_left]
  exact ⟨fun H v hA hB => lt_irrefl v (H (v, v) ⟨hA, hB⟩ le_rfl),
    fun H p hp hle => hle.lt_of_ne fun e => H hp.1 (e ▸ hp.2)⟩

/-- Earlier grades 1 and 3.  With later grades 2, 3 and 4 the law excludes one pair and keeps an equal one, so it
settles that there is no fall and leaves a strict rise open; with later grades 2 and 4 it excludes the same pair
and settles the rise. -/
theorem grade_menus :
    let A : Finset ℕ := {1, 3}
    (A ×ˢ {2, 3, 4}).filter (fun p => ¬ p.1 ≤ p.2) = {(3, 2)} ∧
      (A ×ˢ {2, 3, 4}).filter (fun p => p.1 = p.2) = {(3, 3)} ∧
      (A ×ˢ {2, 4}).filter (fun p => ¬ p.1 < p.2) = {(3, 2)} := by decide

end Cascade.Histories.Time
