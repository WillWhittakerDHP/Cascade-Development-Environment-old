import CascadeMemory.Dynamics.Courses.Excursions
import Cascade.Assembly

/-!
# Timed joint histories

Two parts keep their own time, and a clock map `φ` says which time of the second is simultaneous with each time of
the first.  Their joint histories over a segment are the pairs of lawful histories that satisfy the interface
condition at every time of it (`timedJoint`).  Given both histories nothing else is needed for them to be joined.

Inspecting the ends of a segment is not enough: in `Examples.InteriorDisagreement` the interface condition holds at
both ends for the only lawful histories, and there is no joint history over the whole segment.
When each part moves by steps, the ends are enough for all lawful histories exactly when no violating pair of states
can be reached from a permitted pair, and a permitted pair from it, by both parts in the times the clocks allow
(`ends_suffice_iff`).  For one part alone this is `timed_between_iff`.
-/

set_option autoImplicit false

namespace Cascade.Histories.JointReturns

open Dynamics.Courses (PathIn ReachIn)

variable {S T X Y : Type}

/-- The pairs of a history in `HA` and one in `HB` whose states at simultaneous times satisfy `K` throughout `I`.
The laws `HA` and `HB` concern whole histories, each in the time of its own part.  The clock map `φ` is supplied.  Without
one, "at the same time" has no interpretation and there is no joint family to ask about, which is neither the empty family
nor the family of all pairs.  If `φ` is only unknown, there is one family for each `φ` that is possible. -/
def timedJoint (HA : Set (S → X)) (HB : Set (T → Y)) (φ : S → T) (K : X → Y → Prop) (I : Set S) :
    Set ((S → X) × (T → Y)) :=
  Assembly.join HA HB fun x y => ∀ t ∈ I, K (x t) (y (φ t))

theorem exists_pathIn_through_iff {R : X → X → Prop} {n k : ℕ} (hk : k ≤ n) {x y z : X} :
    (∃ s, PathIn R n s ∧ s 0 = x ∧ s k = y ∧ s n = z) ↔ ReachIn R k x y ∧ ReachIn R (n - k) y z := by
  constructor
  · rintro ⟨s, hs, rfl, rfl, rfl⟩
    refine ⟨⟨s, rfl, rfl, fun m hm => hs m (by omega)⟩, fun m => s (k + m), rfl, ?_, fun m hm => hs (k + m) (by omega)⟩
    simp only [Nat.add_sub_cancel' hk]
  · rintro ⟨⟨s, rfl, rfl, hs⟩, s', h0, rfl, hs'⟩
    have e : ∀ m, k ≤ m → (if m ≤ k then s m else s' (m - k)) = s' (m - k) := fun m hm => by
      split_ifs with h
      · obtain rfl := le_antisymm h hm
        simp [h0]
      · rfl
    refine ⟨fun m => if m ≤ k then s m else s' (m - k), fun m hm => ?_, by simp, by simp, e n hk⟩
    rcases lt_or_ge m k with h | h
    · simpa [h.le, Nat.succ_le_of_lt h] using hs m h
    · have h' := hs' (m - k) (by omega)
      rw [← Nat.sub_add_comm h] at h'
      simpa only [e m h, e (m + 1) (h.trans m.le_succ)] using h'

theorem ends_suffice_iff {R : X → X → Prop} {R' : Y → Y → Prop} {φ : ℕ → ℕ} (hφ : Monotone φ) (h0 : φ 0 = 0)
    {K : X → Y → Prop} {n : ℕ} :
    timedJoint {x | PathIn R n x} {y | PathIn R' (φ n) y} φ K {0, n} ⊆
        timedJoint {x | PathIn R n x} {y | PathIn R' (φ n) y} φ K (Set.Iic n) ↔
      ¬ ∃ k ≤ n, ∃ x₀ x₁ x₂ y₀ y₁ y₂, K x₀ y₀ ∧ ¬ K x₁ y₁ ∧ K x₂ y₂ ∧
        (ReachIn R k x₀ x₁ ∧ ReachIn R (n - k) x₁ x₂) ∧
        ReachIn R' (φ k) y₀ y₁ ∧ ReachIn R' (φ n - φ k) y₁ y₂ := by
  constructor
  · rintro H ⟨k, hk, x₀, x₁, x₂, y₀, y₁, y₂, k0, k1, k2, hx, hy⟩
    obtain ⟨x, px, rfl, rfl, rfl⟩ := (exists_pathIn_through_iff hk).2 hx
    obtain ⟨y, py, rfl, rfl, rfl⟩ := (exists_pathIn_through_iff (hφ hk)).2 hy
    exact k1 ((@H (x, y) ⟨px, py, by simp [h0, k0, k2]⟩).2.2 k hk)
  · rintro H ⟨x, y⟩ ⟨px, py, hK⟩
    refine ⟨px, py, fun k hk => by_contra fun k1 => H ⟨k, hk, x 0, x k, x n, y 0, y (φ k), y (φ n), ?_, k1, ?_,
      (exists_pathIn_through_iff hk).1 ⟨x, px, rfl, rfl, rfl⟩,
      (exists_pathIn_through_iff (hφ hk)).1 ⟨y, py, rfl, rfl, rfl⟩⟩⟩
    · simpa [h0] using hK 0 (by simp)
    · exact hK n (by simp)

/-! The first part flips at each of its two steps; the second never changes, and its clock runs twice as fast.
They are to be in equal states. -/

namespace Examples.InteriorDisagreement

/-- The histories of the first part, from `false`. -/
def flipping : Set (ℕ → Bool) := {x | x 0 = false ∧ PathIn (fun a b => b = !a) 2 x}

/-- The histories of the second part, from `false`. -/
def constant : Set (ℕ → Bool) := {y | y 0 = false ∧ PathIn (fun a b => b = a) 4 y}

theorem ends_agree : (timedJoint flipping constant (2 * ·) Eq {0, 2}).Nonempty :=
  ⟨(fun n => n == 1, fun _ => false), ⟨rfl, fun k hk => by interval_cases k <;> rfl⟩, ⟨rfl, fun _ _ => rfl⟩,
    by simp⟩

theorem no_joint_history : timedJoint flipping constant (2 * ·) Eq (Set.Iic 2) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun ⟨x, y⟩ ⟨⟨x0, hx⟩, ⟨y0, hy⟩, hK⟩ => ?_
  have h1 := hx 0 (by omega)
  have h2 := hy 0 (by omega)
  have h3 := hy 1 (by omega)
  have h4 := hK 1 (by simp)
  simp_all

end Examples.InteriorDisagreement

end Cascade.Histories.JointReturns
