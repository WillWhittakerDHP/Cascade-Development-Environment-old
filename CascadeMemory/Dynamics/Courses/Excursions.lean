import Mathlib.Tactic
import CascadeMemory.Dynamics.Runs.Returns

open Cascade.Dynamics.Bisimulation (LTS)
open Cascade.Dynamics.Runs (Run Run.cons Run.nil)

/-!
# Courses between observed endpoints: elapsed time, repeatability and evidence

1. **Known elapsed time.**  A course of `n` steps that is at `y` after `k ≤ n` steps is a course of `k` steps to `y`
   and one of `n - k` steps from it (`exists_pathIn_through_iff`), also when the present at each occasion is
   restricted to a given set (`reachWithin_through_iff`).  Every lawful course of exactly `n` steps from `x` to `z`
   stays in `C` iff no `y ∉ C` is reachable from `x` in `k` steps and reaches `z` in `n - k` (`timed_between_iff`).
   For a valve free to open or close at each tick, being closed at two inspections one tick apart gives
   persistence, and two ticks apart does not (`Examples.Valve.one_tick_persists`, `Examples.Valve.two_ticks_open`).
   For a mechanism that changes at every tick, the first is impossible and the second forces an excursion
   (`Examples.AlternatingLaw.one_tick_impossible`, `Examples.AlternatingLaw.two_ticks_forced`).
2. **A witnessed excursion and its repetition.**  A word *permits* a passage out of `C` and back
   when some course along it makes the passage, and *forces* it when it can be applied and every
   course along it leaves `C` and ends in `C`.  Under a deterministic law a
   permitted passage is forced (`det_permits_forces`); under a relation it may only be permitted
   (`Examples.Stiction.permits_not_forces`).  A passage permitted at `x` is permitted at any `z` simulating
   `x` respecting `C` (`permits_of_sim`).  A return of the class `C` alone does not suffice
   (`Examples.ClassReturn.class_return_blocks`).
3. **Evidence.**  An answer is possible when some admissible history meeting the evidence has it, warranted when such
   histories exist and all have it.  For the valve of `Evidence`, two closed readings warrant the return and not the
   course between (`Evidence.readings_warrant_return`), and one reading alone leaves the return possible and
   unwarranted (`Evidence.redesignate_removes_warrant`).  The report that no command was given warrants the return, and
   with one closed reading the course (`Evidence.independent_ground`, `Evidence.command_report_warrants_course`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Courses

/-! ## 1. Known elapsed time -/

section Timed
variable {X : Type} (R : X → X → Prop)

/-- `s` is lawful for its first `n` steps. -/
def PathIn (n : ℕ) (s : ℕ → X) : Prop := ∀ k < n, R (s k) (s (k + 1))

/-- `y` is reachable from `x` in exactly `n` steps. -/
def ReachIn (n : ℕ) (x y : X) : Prop := ∃ s : ℕ → X, s 0 = x ∧ s n = y ∧ PathIn R n s

/-- `z` is reached from `x` in exactly `n` steps, with the present at each occasion `k ≤ n` in `P k`. -/
def ReachWithin (P : ℕ → Set X) (n : ℕ) (x z : X) : Prop :=
  ∃ s : ℕ → X, s 0 = x ∧ s n = z ∧ PathIn R n s ∧ ∀ k ≤ n, s k ∈ P k

theorem exists_glue {X : Type*} {k : ℕ} {s t : ℕ → X} (h : s k = t 0) :
    ∃ r : ℕ → X, (∀ j ≤ k, r j = s j) ∧ ∀ j, r (k + j) = t j := by
  refine ⟨fun j => if j ≤ k then s j else t (j - k), fun j hj => if_pos hj, fun j => ?_⟩
  rcases j with _ | j
  · simpa using h
  · simp

variable {R}

theorem reachWithin_through_iff {P : ℕ → Set X} {n k : ℕ} (hk : k ≤ n) {x y z : X} :
    (∃ s, s 0 = x ∧ s k = y ∧ s n = z ∧ PathIn R n s ∧ ∀ j ≤ n, s j ∈ P j) ↔
      ReachWithin R P k x y ∧ ReachWithin R (fun j => P (k + j)) (n - k) y z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  constructor
  · rintro ⟨s, rfl, rfl, rfl, hs, hP⟩
    exact ⟨⟨s, rfl, rfl, fun j hj => hs j (by omega), fun j hj => hP j (by omega)⟩, fun j => s (k + j), rfl, rfl,
      fun j hj => hs (k + j) (by omega), fun j hj => hP (k + j) (by omega)⟩
  · rintro ⟨⟨s, rfl, rfl, hs, hP⟩, t, h0, rfl, ht, hQ⟩
    obtain ⟨r, h1, h2⟩ := exists_glue h0.symm
    refine ⟨r, h1 0 k.zero_le, h1 k le_rfl, h2 m, fun j hj => ?_, fun j hj => ?_⟩
    · rcases lt_or_ge j k with h | h
      · rw [h1 j h.le, h1 (j + 1) h]; exact hs j h
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [h2, Nat.add_assoc, h2]; exact ht i (by omega)
    · rcases le_total j k with h | h
      · rw [h1 j h]; exact hP j h
      · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [h2]; exact hQ i (by omega)

theorem reachWithin_univ_iff {n : ℕ} {x z : X} : ReachWithin R (fun _ => Set.univ) n x z ↔ ReachIn R n x z := by
  simp [ReachWithin, ReachIn]

theorem exists_pathIn_through_iff {n k : ℕ} (hk : k ≤ n) {x y z : X} :
    (∃ s, PathIn R n s ∧ s 0 = x ∧ s k = y ∧ s n = z) ↔ ReachIn R k x y ∧ ReachIn R (n - k) y z := by
  rw [← reachWithin_univ_iff, ← reachWithin_univ_iff, ← reachWithin_through_iff (P := fun _ => Set.univ) hk]
  exact exists_congr fun s => by simp; tauto

variable (R)

theorem timed_between_iff (C : X → Prop) (n : ℕ) (x z : X) :
    (∀ s : ℕ → X, s 0 = x → s n = z → PathIn R n s → ∀ k ≤ n, C (s k)) ↔
      ¬ ∃ k y, k ≤ n ∧ ¬ C y ∧ ReachIn R k x y ∧ ReachIn R (n - k) y z := by
  constructor
  · rintro H ⟨k, y, hk, hy, h⟩
    obtain ⟨s, hp, h0, rfl, hn⟩ := (exists_pathIn_through_iff hk).2 h
    exact hy (H s h0 hn hp k hk)
  · exact fun H s h0 hn hp k hk => by_contra fun hc =>
      H ⟨k, s k, hk, hc, (exists_pathIn_through_iff hk).1 ⟨s, hp, h0, rfl, hn⟩⟩

end Timed

/-! A valve free to open or close at each tick; `false` is closed. -/
namespace Examples.Valve

def R : Bool → Bool → Prop := fun _ _ => True

theorem one_tick_persists :
    ∀ s : ℕ → Bool, s 0 = false → s 1 = false → PathIn R 1 s → ∀ k ≤ 1, s k = «false» := by
  intro s h0 h1 _ k hk
  interval_cases k <;> assumption

theorem two_ticks_open :
    (∃ s : ℕ → Bool, s 0 = false ∧ s 2 = false ∧ PathIn R 2 s ∧ s 1 = true) ∧
    (∃ s : ℕ → Bool, s 0 = false ∧ s 2 = false ∧ PathIn R 2 s ∧ s 1 = false) :=
  ⟨⟨fun n => decide (n = 1), rfl, rfl, fun _ _ => trivial, rfl⟩,
   ⟨fun _ => false, rfl, rfl, fun _ _ => trivial, rfl⟩⟩

end Examples.Valve

/-! A mechanism that must change at every tick. -/
namespace Examples.AlternatingLaw

def R : Bool → Bool → Prop := fun x y => y = !x

theorem one_tick_impossible : ¬ ∃ s : ℕ → Bool, s 0 = false ∧ s 1 = false ∧ PathIn R 1 s := by
  rintro ⟨s, h0, h1, hp⟩
  have := hp 0 (by omega); rw [h0, h1] at this; exact absurd this (by simp [R])

theorem two_ticks_forced :
    (∃ s : ℕ → Bool, s 0 = false ∧ s 2 = false ∧ PathIn R 2 s) ∧
    ∀ s : ℕ → Bool, s 0 = false → s 2 = false → PathIn R 2 s → s 1 = «true» := by
  refine ⟨⟨fun n => decide (n = 1), rfl, rfl, fun k hk => ?_⟩, fun s h0 _ hp => ?_⟩
  · interval_cases k <;> simp [R]
  · have := hp 0 (by omega); rw [h0] at this; simpa [R] using this

end Examples.AlternatingLaw

/-! ## 2. Witnessed excursions and repetition -/

section Repeat
variable {X L : Type}


/-- The word **permits** a passage out of `C` and back. -/
def Permits (S : LTS X L) (C : X → Prop) (x : X) (w : List L) : Prop :=
  ∃ u v y z, w = u ++ v ∧ Run S x u y ∧ ¬ C y ∧ Run S y v z ∧ C z

/-- A run along `w` every present of which lies in `C`. -/
inductive RunIn (S : LTS X L) (C : X → Prop) : X → List L → X → Prop
  | nil {x : X} : C x → RunIn S C x [] x
  | cons {x y z : X} {a : L} {w : List L} : C x → S.step a x y → RunIn S C y w z →
      RunIn S C x (a :: w) z

/-- The word **forces** the passage: it can be applied, and every course along it (not merely every
endpoint) leaves `C`, and every course ends in `C`.  Only courses that spend the whole word count: one that blocks
earlier is ignored (`ForcesMax` in `ConditionTraces.lean` counts it). -/
def Forces (S : LTS X L) (C : X → Prop) (x : X) (w : List L) : Prop :=
  (∃ z, Run S x w z) ∧ (∀ z, Run S x w z → C z) ∧ ¬ ∃ z, RunIn S C x w z

def Deterministic (S : LTS X L) : Prop := ∀ x a y y', S.step a x y → S.step a x y' → y = y'

theorem run_unique {S : LTS X L} (hS : Deterministic S) {x z z' : X} {w : List L}
    (h : Run S x w z) (h' : Run S x w z') : z = z' := by
  induction h generalizing z' with
  | nil => cases h'; rfl
  | cons hs _ ih =>
    cases h' with
    | cons hs' hr' => exact ih (hS _ _ _ _ hs hs' ▸ hr')

theorem RunIn.toRun {S : LTS X L} {C : X → Prop} {x z : X} {w : List L} (h : RunIn S C x w z) :
    Run S x w z := by
  induction h with
  | nil _ => exact Run.nil _
  | cons _ hs _ ih => exact Run.cons hs ih

theorem RunIn.prefix {S : LTS X L} {C : X → Prop} {x z : X} {u v : List L}
    (h : RunIn S C x (u ++ v) z) : ∃ y, Run S x u y ∧ C y := by
  induction u generalizing x with
  | nil =>
    cases h with
    | nil hc => exact ⟨_, Run.nil _, hc⟩
    | cons hc _ _ => exact ⟨_, Run.nil _, hc⟩
  | cons a u ih =>
    cases h with
    | cons _ hs hr =>
      obtain ⟨y, hy, hc⟩ := ih hr
      exact ⟨y, Run.cons hs hy, hc⟩

theorem det_permits_forces {S : LTS X L} (hS : Deterministic S) {C : X → Prop} {x : X}
    {w : List L} (h : Permits S C x w) : Forces S C x w := by
  obtain ⟨u, v, y, z, rfl, hu, hy, hv, hz⟩ := h
  refine ⟨⟨z, hu.append hv⟩, fun z' hz' => (run_unique hS (hu.append hv) hz') ▸ hz, ?_⟩
  rintro ⟨z', hin⟩
  obtain ⟨y', hy', hc⟩ := hin.prefix
  exact hy (run_unique hS hu hy' ▸ hc)

/-- A simulation that respects `C`. -/
def IsSim (S : LTS X L) (C : X → Prop) (r : X → X → Prop) : Prop :=
  (∀ x z, r x z → (C x ↔ C z)) ∧ ∀ x z a x', r x z → S.step a x x' → ∃ z', S.step a z z' ∧ r x' z'

theorem sim_run {S : LTS X L} {C : X → Prop} {r : X → X → Prop} (hr : IsSim S C r) {x z x' : X}
    {w : List L} (hxz : r x z) (h : Run S x w x') : ∃ z', Run S z w z' ∧ r x' z' :=
  h.exists_of_matching hr.2 hxz

theorem permits_of_sim {S : LTS X L} {C : X → Prop} {r : X → X → Prop} (hr : IsSim S C r)
    {x z : X} {w : List L} (hxz : r x z) (h : Permits S C x w) : Permits S C z w := by
  obtain ⟨u, v, y, e, rfl, hu, hy, hv, he⟩ := h
  obtain ⟨y', hu', hry⟩ := sim_run hr hxz hu
  obtain ⟨e', hv', hre⟩ := sim_run hr hry hv
  exact ⟨u, v, y', e', rfl, hu', fun h => hy ((hr.1 _ _ hry).2 h), hv', (hr.1 _ _ hre).1 he⟩

end Repeat

/-! A sticking valve (`false` closed): a pulse may open a closed valve or leave it closed. -/
namespace Examples.Stiction

def S : LTS Bool Unit := ⟨fun _ x y => x = true → y = false⟩

theorem permits_not_forces :
    Permits S (fun b => b = false) false [(), ()] ∧
      ¬ Forces S (fun b => b = false) false [(), ()] := by
  refine ⟨⟨[()], [()], true, false, rfl, Run.cons (y := true) (fun h => absurd h (by decide))
    (Run.nil _), by decide, Run.cons (y := false) (fun _ => rfl) (Run.nil _), rfl⟩, ?_⟩
  rintro ⟨-, -, H⟩
  exact H ⟨false, RunIn.cons rfl (y := false) (fun h => absurd h (by decide))
    (RunIn.cons rfl (y := false) (fun h => absurd h (by decide)) (RunIn.nil rfl))⟩

end Examples.Stiction

/-! A valve that seizes: new and closed (0), open (1), closed and seized (2). -/
namespace Examples.ClassReturn

def S : LTS (Fin 3) Unit := ⟨fun _ x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)⟩
def C : Fin 3 → Prop := fun x => x ≠ 1

instance : DecidablePred C := fun x => by unfold C; infer_instance

theorem from_two {u : List Unit} {y : Fin 3} (h : Run S 2 u y) : y = 2 := by
  cases h with
  | nil => rfl
  | cons hs _ => rcases hs with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)

theorem class_return_blocks :
    Permits S C 0 [(), ()] ∧ C 0 ∧ C 2 ∧ (0 : Fin 3) ≠ 2 ∧ ∀ w, ¬ Permits S C 2 w := by
  refine ⟨⟨[()], [()], 1, 2, rfl, Run.cons (Or.inl ⟨rfl, rfl⟩) (Run.nil _), fun h => h rfl,
    Run.cons (Or.inr ⟨rfl, rfl⟩) (Run.nil _), by decide⟩, by decide, by decide, by decide, ?_⟩
  rintro w ⟨u, v, y, z, -, hu, hy, -, -⟩
  exact hy (by rw [from_two hu]; decide)

end Examples.ClassReturn

/-! ## 3. Evidence -/

/-! A history is the valve's position at occasions 0, 1, 2 (`false` closed) and
whether it was commanded in the interval; the law: uncommanded, it holds its position. -/
namespace Evidence

abbrev H := (Fin 3 → Bool) × Bool

def Adm (h : H) : Prop := h.2 = false → h.1 0 = h.1 1 ∧ h.1 1 = h.1 2

inductive Rep | closed0 | closed2 | noCommand
  deriving DecidableEq

def Sat (h : H) : Rep → Prop
  | .closed0 => h.1 0 = false
  | .closed2 => h.1 2 = false
  | .noCommand => h.2 = false

def Fam (ev : List Rep) (h : H) : Prop := Adm h ∧ ∀ r ∈ ev, Sat h r

def Possible (ev : List Rep) (Q : H → Prop) : Prop := ∃ h, Fam ev h ∧ Q h
def Warranted (ev : List Rep) (Q : H → Prop) : Prop := (∃ h, Fam ev h) ∧ ∀ h, Fam ev h → Q h

/-- The same position at occasions 0 and 2. -/
def Ret (h : H) : Prop := h.1 0 = h.1 2
/-- Closed at all three occasions. -/
def Stayed (h : H) : Prop := h.1 0 = false ∧ h.1 1 = false ∧ h.1 2 = false

instance (h : H) : Decidable (Adm h) := by unfold Adm; infer_instance
instance (h : H) (r : Rep) : Decidable (Sat h r) := by cases r <;> unfold Sat <;> infer_instance
instance (ev : List Rep) (h : H) : Decidable (Fam ev h) := by unfold Fam; infer_instance
instance (h : H) : Decidable (Ret h) := by unfold Ret; infer_instance
instance (h : H) : Decidable (Stayed h) := by unfold Stayed; infer_instance

theorem readings_warrant_return :
    Warranted [.closed0, .closed2] Ret ∧ ¬ Warranted [.closed0, .closed2] Stayed ∧
      Possible [.closed0, .closed2] Stayed := by
  unfold Warranted Possible; decide

theorem redesignate_removes_warrant :
    ¬ Warranted [.closed0] Ret ∧ Possible [.closed0] Ret := by
  unfold Warranted Possible; decide

theorem independent_ground :
    Warranted [.closed0, .noCommand] Ret ∧ Warranted [.closed0, .noCommand] Stayed ∧
      Warranted [.noCommand] Ret ∧ ¬ Warranted [.noCommand] Stayed := by
  unfold Warranted; decide

theorem command_report_warrants_course :
    Warranted [.closed0, .closed2, .noCommand] Stayed ∧ ¬ Warranted [.closed0, .closed2] Stayed := by
  unfold Warranted; decide

end Evidence

end Cascade.Dynamics.Courses
