import CascadeMemory.Histories.Equivalence.SamePresent

/-!
# Blocking in every context does not give the same words

Two configurations that block in the same contexts need not have the same words: `a.0` and `a.0 + a.b` are blocking
equivalent and not trace equivalent (`blockEq_not_traceEq`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Equivalence.Counterexamples.Deadlock
open Dynamics.Runs Histories.Equivalence Equivalence.Examples JointReturns JointReturns.Examples
open Dynamics.Bisimulation (LTS)

/-- `0 = a.0`, `1 = a.0 + a.b`, `2` dead, `3 = b.0`.  Labels `0 = a`, `1 = b`. -/
def S : LTS (Fin 4) (Fin 2) := ⟨fun a x y =>
  (x = 0 ∧ a = 0 ∧ y = 2) ∨ (x = 1 ∧ a = 0 ∧ y = 2) ∨ (x = 1 ∧ a = 0 ∧ y = 3) ∨
    (x = 3 ∧ a = 1 ∧ y = 2)⟩

theorem step2 {a : Fin 2} {y : Fin 4} : ¬ S.step a 2 y := by
  rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩) <;> exact absurd h (by decide)

theorem run2 {w : List (Fin 2)} {z : Fin 4} (h : Run S 2 w z) : w = [] ∧ z = 2 := by
  cases h with
  | nil => exact ⟨rfl, rfl⟩
  | cons hs _ => exact absurd hs step2

theorem run3 {w : List (Fin 2)} {z : Fin 4} (h : Run S 3 w z) :
    (w = [] ∧ z = 3) ∨ (w = [1] ∧ z = 2) := by
  cases h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons hs hr =>
    rcases hs with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, rfl⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · obtain ⟨rfl, rfl⟩ := run2 hr; exact Or.inr ⟨rfl, rfl⟩

theorem run0 {w : List (Fin 2)} {z : Fin 4} (h : Run S 0 w z) :
    (w = [] ∧ z = 0) ∨ (w = [0] ∧ z = 2) := by
  cases h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons hs hr =>
    rcases hs with ⟨-, rfl, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · obtain ⟨rfl, rfl⟩ := run2 hr; exact Or.inr ⟨rfl, rfl⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact absurd h (by decide)

theorem run1 {w : List (Fin 2)} {z : Fin 4} (h : Run S 1 w z) :
    (w = [] ∧ z = 1) ∨ (w = [0] ∧ z = 2) ∨ (w = [0] ∧ z = 3) ∨ (w = [0, 1] ∧ z = 2) := by
  cases h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons hs hr =>
    rcases hs with ⟨h, -⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · obtain ⟨rfl, rfl⟩ := run2 hr; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · rcases run3 hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · exact absurd h (by decide)

theorem sync_run {Y : Type} (E : LTS Y (Fin 2)) {x z : Fin 4} {e f : Y} {w : List (Fin 2)} :
    Run (sync S E full full) (x, e) w (z, f) ↔ Run S x w z ∧ Run E e w f := by
  rw [run_sync_iff, proj_of_all (full : Fin 2 → Prop) (w := w) (fun _ _ => trivial)]

theorem blocked_iff {Y : Type} (E : LTS Y (Fin 2)) (x : Fin 4) (f : Y) :
    Blocked S E (x, f) ↔ (∃ a g, E.step a f g) ∧ ∀ a y g, S.step a x y → ¬ E.step a f g := by
  unfold Blocked
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a y g hs he => h2 a (y, g) ((sync_full_step S E _ _ a).2 ⟨hs, he⟩)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a q hs => by rw [sync_full_step] at hs; exact h2 a q.1 q.2 hs.1 hs.2⟩

theorem blocked01 {Y : Type} (E : LTS Y (Fin 2)) (e : Y) : Blocked S E (0, e) ↔ Blocked S E (1, e) := by
  rw [blocked_iff, blocked_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a y g hs he => ?_⟩
    rcases hs with ⟨h, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact h2 0 2 g (Or.inl ⟨rfl, rfl, rfl⟩) he
    · exact h2 0 2 g (Or.inl ⟨rfl, rfl, rfl⟩) he
    · exact absurd h (by decide)
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun a y g hs he => ?_⟩
    rcases hs with ⟨-, rfl, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact h2 0 2 g (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) he
    all_goals exact absurd h (by decide)

theorem blockEq01 : BlockEq S 0 1 := by
  intro Y E e
  constructor
  · rintro ⟨w, ⟨z, f⟩, hr, hb⟩
    obtain ⟨r1, r2⟩ := (sync_run E).1 hr
    rcases run0 r1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Run.nil_iff] at r2; subst r2
      exact ⟨[], (1, e), Run.nil _, (blocked01 E e).1 hb⟩
    · exact ⟨[0], (2, f), (sync_run E).2 ⟨Run.single (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), r2⟩, hb⟩
  · rintro ⟨w, ⟨z, f⟩, hr, hb⟩
    obtain ⟨r1, r2⟩ := (sync_run E).1 hr
    rcases run1 r1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Run.nil_iff] at r2; subst r2
      exact ⟨[], (0, e), Run.nil _, (blocked01 E e).2 hb⟩
    · exact ⟨[0], (2, f), (sync_run E).2 ⟨Run.single (Or.inl ⟨rfl, rfl, rfl⟩), r2⟩, hb⟩
    · refine ⟨[0], (2, f), (sync_run E).2 ⟨Run.single (Or.inl ⟨rfl, rfl, rfl⟩), r2⟩, ?_⟩
      rw [blocked_iff] at hb ⊢
      exact ⟨hb.1, fun a y g hs => absurd hs step2⟩
    · obtain ⟨f1, he1, hr1⟩ := Run.cons_iff.1 r2
      obtain ⟨f2, he2, hr2⟩ := Run.cons_iff.1 hr1
      rw [Run.nil_iff] at hr2; subst hr2
      refine ⟨[0], (2, f1), (sync_run E).2 ⟨Run.single (Or.inl ⟨rfl, rfl, rfl⟩), Run.single he1⟩, ?_⟩
      rw [blocked_iff]
      exact ⟨⟨1, f2, he2⟩, fun a y g hs => absurd hs step2⟩

theorem blockEq_not_traceEq : BlockEq S 0 1 ∧ ¬ TraceEq S 0 1 := by
  refine ⟨blockEq01, fun h => ?_⟩
  have : [0, 1] ∈ Traces S 1 := ⟨2, Run.cons (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    (Run.single (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))⟩
  rw [← h] at this
  obtain ⟨z, hz⟩ := this
  rcases run0 hz with ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp at h1

end Cascade.Histories.Equivalence.Counterexamples.Deadlock
