import CascadeMemory.Dynamics.Courses.Excursions

open Cascade.Dynamics.Bisimulation (LTS)
open Cascade.Dynamics.Runs (Run Run.cons Run.nil)

/-!
# Which return re-permits a witnessed passage

* Under a total deterministic law, every condition-respecting simulation is contained in future
  equivalence with respect to the condition (`FutC`), and `FutC` is itself one (`isSim_le_futC`,
  `futC_isSim`).  Being related by `FutC` is not necessary for re-permission: two presents can permit the same words
  without it (`Examples.IdleLaw.same_permits_not_futC`).
* Under a relation, simulation is sufficient but not necessary for re-permission: a passage
  permitted from `0` is permitted from `1`, although `1` does not simulate `0` respecting the
  condition (`Examples.BranchingLaw.both_permit`, `Examples.BranchingLaw.no_sim_0_1`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Courses

section Det
variable {X L : Type}

def Total (S : LTS X L) : Prop := ∀ x a, ∃ y, S.step a x y

/-- Future equivalence with respect to the condition: after every word, the two presents agree on
`C`. -/
def FutC (S : LTS X L) (C : X → Prop) (x z : X) : Prop :=
  ∀ w x' z', Run S x w x' → Run S z w z' → (C x' ↔ C z')

theorem futC_isSim {S : LTS X L} (hT : Total S) (C : X → Prop) :
    IsSim S C (FutC S C) := by
  refine ⟨fun x z h => h [] x z (Run.nil x) (Run.nil z), fun x z a x' hxz hs => ?_⟩
  obtain ⟨z', hz'⟩ := hT z a
  refine ⟨z', hz', fun w x'' z'' hx hz => ?_⟩
  exact hxz (a :: w) x'' z'' (Run.cons hs hx) (Run.cons hz' hz)

theorem isSim_le_futC {S : LTS X L} (hD : Deterministic S) {C : X → Prop} {r : X → X → Prop}
    (hr : IsSim S C r) {x z : X} (hxz : r x z) : FutC S C x z := by
  intro w x' z' hx hz
  obtain ⟨z'', hz'', hr''⟩ := sim_run hr hxz hx
  rw [run_unique hD hz hz'']
  exact hr.1 _ _ hr''

end Det

/-! Nothing ever moves, and the condition tells the two presents apart: neither permits any word. -/
namespace Examples.IdleLaw

def S : LTS Bool Unit := ⟨fun _ x y => y = x⟩
def C : Bool → Prop := fun x => x = true

theorem run_eq {x z : Bool} {w : List Unit} (h : Run S x w z) : z = x := by
  induction h with
  | nil => rfl
  | cons hs _ ih => exact ih.trans hs

theorem same_permits_not_futC :
    Total S ∧ Deterministic S ∧ (∀ w, Permits S C true w ↔ Permits S C false w) ∧ ¬ FutC S C true false := by
  have no (x : Bool) (w : List Unit) : ¬ Permits S C x w := by
    rintro ⟨u, v, y, e, -, -, hy, hv, he⟩
    exact hy (run_eq hv ▸ he)
  refine ⟨fun x _ => ⟨x, rfl⟩, fun x a y y' h h' => h.trans h'.symm, fun w => iff_of_false (no _ w) (no _ w), ?_⟩
  intro h
  exact absurd ((h [] true false (Run.nil _) (Run.nil _)).1 rfl) (by simp [C])

end Examples.IdleLaw

/-! `0`: a, then b or c (via `4`); `1`: a to `2` (then only b)
or to `3` (then only c).  b leads out of the condition to `5`, d leads back to `6`, c to `7`.  The
condition is `≠ 5`.  Labels: 0 = a, 1 = b, 2 = c, 3 = d. -/
namespace Examples.BranchingLaw

def edges : List (Fin 8 × Fin 4 × Fin 8) :=
  [(0, 0, 4), (4, 1, 5), (4, 2, 7), (1, 0, 2), (1, 0, 3), (2, 1, 5), (3, 2, 7), (5, 3, 6)]

def S : LTS (Fin 8) (Fin 4) := ⟨fun l x y => (x, l, y) ∈ edges⟩
def C : Fin 8 → Prop := fun x => x ≠ 5

instance (x : Fin 8) (l : Fin 4) (y : Fin 8) : Decidable (S.step l x y) :=
  inferInstanceAs (Decidable ((x, l, y) ∈ edges))

theorem succ_1_a : ∀ z : Fin 8, (1, (0 : Fin 4), z) ∈ edges → z = 2 ∨ z = 3 := by decide
theorem no_c_from_2 : ∀ y : Fin 8, ((2 : Fin 8), (2 : Fin 4), y) ∉ edges := by decide
theorem no_b_from_3 : ∀ y : Fin 8, ((3 : Fin 8), (1 : Fin 4), y) ∉ edges := by decide

theorem no_sim_0_1 : ¬ ∃ r, IsSim S C r ∧ r 0 1 := by
  rintro ⟨r, hr, h01⟩
  obtain ⟨z, hz, h4z⟩ := hr.2 0 1 0 4 h01 (by decide)
  rcases succ_1_a z hz with rfl | rfl
  · obtain ⟨y, hy, -⟩ := hr.2 4 2 2 7 h4z (by decide)
    exact no_c_from_2 y hy
  · obtain ⟨y, hy, -⟩ := hr.2 4 3 1 5 h4z (by decide)
    exact no_b_from_3 y hy

theorem both_permit : Permits S C 0 [0, 1, 3] ∧ Permits S C 1 [0, 1, 3] := by
  refine ⟨⟨[0, 1], [3], 5, 6, rfl, Run.cons (y := 4) (by decide)
      (Run.cons (y := 5) (by decide) (Run.nil _)), by simp [C],
      Run.cons (y := 6) (by decide) (Run.nil _), by simp [C]⟩,
    ⟨[0, 1], [3], 5, 6, rfl, Run.cons (y := 2) (by decide)
      (Run.cons (y := 5) (by decide) (Run.nil _)), by simp [C],
      Run.cons (y := 6) (by decide) (Run.nil _), by simp [C]⟩⟩

end Examples.BranchingLaw

end Cascade.Dynamics.Courses
