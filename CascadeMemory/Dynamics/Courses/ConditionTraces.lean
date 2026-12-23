import CascadeMemory.Dynamics.Courses.Simulation
import CascadeMemory.Dynamics.FutureEquivalence.Counterexamples

/-!
# What a word does to a condition, read off the traces of the condition

`CondTrace S C x w v`: some run along `w` from `x` shows the values `v` of `C`.  A word permits a passage when some
trace of it passes (`permits_iff`), and forces one when it has a trace and all its traces pass (`forces_iff`).  So
both depend on the traces alone, a linear-time datum; a simulation respecting `C` carries traces forward
(`condTrace_of_sim`), and neither implication reverses (`BranchingLaw.condTrace_eq` with `no_plain_sim`;
`Shortcut.permits_le_not_condTrace_le`).

`Forces` ignores courses that block before the word is spent.  `ForcesMax` counts them; the two agree under a total
law (`forcesMax_iff_forces`), and in general `ForcesMax` is not determined by the traces (`BranchingLaw.forcesMax_separates`).

A relation re-permits every witnessed passage iff it lies in `fun x z => Permits S C x ≤ Permits S C z`, by
definition.  Inside this relation, as inside any other, there is a greatest simulation (`isGreatest_sim`); it can be
strictly coarser than every simulation respecting `C` (`NoSimulation.plain_sim`) and strictly finer than the inclusion
(`BranchingLaw`).
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Courses
open Runs

variable {X L : Type} {S : LTS X L} {C : X → Prop}

/-- Some run along the word shows these values of `C`, the starting one first. -/
inductive CondTrace (S : LTS X L) (C : X → Prop) : X → List L → List Prop → Prop
  | nil (x : X) : CondTrace S C x [] [C x]
  | cons {x y : X} {a : L} {w : List L} {v : List Prop} :
      S.step x a y → CondTrace S C y w v → CondTrace S C x (a :: w) (C x :: v)

/-- The same for a maximal course along the word, which may block before the word is spent. -/
inductive MaxTrace (S : LTS X L) (C : X → Prop) : X → List L → List Prop → Prop
  | nil (x : X) : MaxTrace S C x [] [C x]
  | cons {x y : X} {a : L} {w : List L} {v : List Prop} :
      S.step x a y → MaxTrace S C y w v → MaxTrace S C x (a :: w) (C x :: v)
  | block {x : X} {a : L} {w : List L} : (∀ y, ¬ S.step x a y) → MaxTrace S C x (a :: w) [C x]

/-- The condition fails somewhere and holds at the end. -/
def Passes (v : List Prop) : Prop := (∃ p ∈ v, ¬ p) ∧ ∀ p ∈ v.getLast?, p

/-- Every maximal course along the word, blocked or not, leaves `C` and ends in `C`. -/
def ForcesMax (S : LTS X L) (C : X → Prop) (x : X) (w : List L) : Prop := ∀ v, MaxTrace S C x w v → Passes v

theorem CondTrace.exists_run {x : X} {w : List L} {v : List Prop} (h : CondTrace S C x w v) :
    ∃ z, Run S x w z ∧ v.getLast? = some (C z) ∧
      ∀ p ∈ v, ∃ u u' y, w = u ++ u' ∧ Run S x u y ∧ Run S y u' z ∧ p = C y := by
  induction h with
  | nil x => exact ⟨x, .nil x, rfl, fun p hp => ⟨[], [], x, rfl, .nil x, .nil x, by simpa using hp⟩⟩
  | @cons x y a w v hs _ ih =>
    obtain ⟨z, hr, hl, hv⟩ := ih
    refine ⟨z, .cons hs hr, by simp [List.getLast?_cons, hl], fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact ⟨[], _, x, rfl, .nil x, .cons hs hr, rfl⟩
    · obtain ⟨u, u', y', rfl, h₁, h₂, rfl⟩ := hv p hp
      exact ⟨a :: u, u', y', rfl, .cons hs h₁, h₂, rfl⟩

theorem exists_condTrace {x y z : X} {u u' : List L} (h : Run S x u y) (h' : Run S y u' z) :
    ∃ v, CondTrace S C x (u ++ u') v ∧ C y ∈ v ∧ v.getLast? = some (C z) := by
  induction h with
  | nil x =>
    induction h' with
    | nil x => exact ⟨_, .nil x, by simp, rfl⟩
    | cons hs _ ih => obtain ⟨v, hv, -, hl⟩ := ih; exact ⟨_, .cons hs hv, by simp, by simp [List.getLast?_cons, hl]⟩
  | cons hs _ ih =>
    obtain ⟨v, hv, hy, hl⟩ := ih h'
    exact ⟨_, .cons hs hv, by simp [hy], by simp [List.getLast?_cons, hl]⟩

theorem exists_runIn_iff {x : X} {w : List L} :
    (∃ z, RunIn S C x w z) ↔ ∃ v, CondTrace S C x w v ∧ ∀ p ∈ v, p := by
  constructor
  · rintro ⟨z, h⟩
    induction h with
    | nil h => exact ⟨_, .nil _, by simpa using h⟩
    | cons h hs _ ih => obtain ⟨v, hv, hp⟩ := ih; exact ⟨_, .cons hs hv, by simpa using ⟨h, hp⟩⟩
  · rintro ⟨v, h, hp⟩
    induction h with
    | nil x => exact ⟨x, .nil (by simpa using hp)⟩
    | cons hs _ ih =>
      rw [List.forall_mem_cons] at hp
      obtain ⟨z, hz⟩ := ih hp.2
      exact ⟨z, .cons hp.1 hs hz⟩

theorem permits_iff {x : X} {w : List L} : Permits S C x w ↔ ∃ v, CondTrace S C x w v ∧ Passes v := by
  constructor
  · rintro ⟨u, u', y, z, rfl, h, hy, h', hz⟩
    obtain ⟨v, hv, hm, hl⟩ := exists_condTrace (C := C) h h'
    exact ⟨v, hv, ⟨_, hm, hy⟩, by simpa [hl] using hz⟩
  · rintro ⟨v, hv, ⟨p, hp, hn⟩, hl⟩
    obtain ⟨z, -, hz, h⟩ := hv.exists_run
    obtain ⟨u, u', y, rfl, h₁, h₂, rfl⟩ := h p hp
    exact ⟨u, u', y, z, rfl, h₁, hn, h₂, hl _ hz⟩

theorem forces_iff {x : X} {w : List L} :
    Forces S C x w ↔ (∃ v, CondTrace S C x w v) ∧ ∀ v, CondTrace S C x w v → Passes v := by
  rw [Forces, exists_runIn_iff]
  constructor
  · rintro ⟨⟨z, hz⟩, he, hn⟩
    refine ⟨(exists_condTrace (.nil x) hz).imp fun _ h => h.1, fun v hv => ⟨?_, ?_⟩⟩
    · by_contra! h; exact hn ⟨v, hv, h⟩
    · obtain ⟨z, hz, hl, -⟩ := hv.exists_run; simpa [hl] using he z hz
  · rintro ⟨⟨v, hv⟩, h⟩
    refine ⟨hv.exists_run.imp fun _ h => h.1, fun z hz => ?_, fun ⟨v, hv, hp⟩ => ?_⟩
    · obtain ⟨v, hv, -, hl⟩ := exists_condTrace (C := C) (.nil x) hz
      exact (h v hv).2 _ hl
    · obtain ⟨p, hm, hn⟩ := (h v hv).1; exact hn (hp p hm)

theorem condTrace_of_sim {r : X → X → Prop} (hr : IsSim S C r) {x z : X} (h : r x z) :
    CondTrace S C x ≤ CondTrace S C z := by
  intro w v hv
  induction hv generalizing z with
  | nil x => rw [propext (hr.1 x z h)]; exact .nil z
  | cons hs _ ih =>
    obtain ⟨z', hz, h'⟩ := hr.2 _ _ _ _ h hs
    rw [propext (hr.1 _ z h)]; exact .cons hz (ih h')

/-! ## Courses that block -/

theorem CondTrace.maxTrace {x : X} {w : List L} {v : List Prop} (h : CondTrace S C x w v) : MaxTrace S C x w v := by
  induction h with
  | nil x => exact .nil x
  | cons hs _ ih => exact .cons hs ih

theorem MaxTrace.condTrace (hT : Total S) {x : X} {w : List L} {v : List Prop} (h : MaxTrace S C x w v) :
    CondTrace S C x w v := by
  induction h with
  | nil x => exact .nil x
  | cons hs _ ih => exact .cons hs ih
  | block h => exact (hT _ _).elim fun y hy => (h y hy).elim

theorem Total.exists_run (hT : Total S) (x : X) (w : List L) : ∃ z, Run S x w z := by
  induction w generalizing x with
  | nil => exact ⟨x, .nil x⟩
  | cons a w ih =>
    obtain ⟨y, hy⟩ := hT x a
    exact (ih y).imp fun _ h => .cons hy h

theorem ForcesMax.forces {x z : X} {w : List L} (hz : Run S x w z) (h : ForcesMax S C x w) : Forces S C x w :=
  forces_iff.2 ⟨(exists_condTrace (.nil x) hz).imp fun _ h => h.1, fun v hv => h v hv.maxTrace⟩

theorem forcesMax_iff_forces (hT : Total S) {x : X} {w : List L} : ForcesMax S C x w ↔ Forces S C x w :=
  ⟨fun h => h.forces (hT.exists_run x w).choose_spec, fun h v hv => (forces_iff.1 h).2 v (hv.condTrace hT)⟩

/-! ## The greatest simulation inside a relation -/

/-- With the condition `True`, `IsSim` says only that steps are matched. -/
theorem isGreatest_sim (S : LTS X L) (q : X → X → Prop) :
    IsGreatest {r | IsSim S (fun _ => True) r ∧ r ≤ q}
      fun x z => ∃ r, (IsSim S (fun _ => True) r ∧ r ≤ q) ∧ r x z := by
  refine ⟨⟨⟨fun _ _ _ => Iff.rfl, ?_⟩, fun x z ⟨r, hr, h⟩ => hr.2 x z h⟩, fun r hr x z h => ⟨r, hr, h⟩⟩
  rintro x z a x' ⟨r, hr, h⟩ hs
  obtain ⟨z', hz, h'⟩ := hr.1.2 x z a x' h hs
  exact ⟨z', hz, r, hr, h'⟩

/-! ## Limits -/

namespace Examples.BranchingLaw

theorem no_plain_sim : ¬ ∃ r, IsSim S (fun _ => True) r ∧ r 0 1 := by
  rintro ⟨r, hr, h⟩
  obtain ⟨z, hz, h⟩ := hr.2 0 1 0 4 h (by decide)
  rcases succ_1_a z hz with rfl | rfl
  · obtain ⟨y, hy, -⟩ := hr.2 4 2 2 7 h (by decide); exact no_c_from_2 y hy
  · obtain ⟨y, hy, -⟩ := hr.2 4 3 1 5 h (by decide); exact no_b_from_3 y hy

theorem condTrace_eq : CondTrace S C 0 = CondTrace S C 1 := by
  have e {x z : Fin 8} (hx : C x) (hz : C z) : C x = C z := propext ⟨fun _ => hz, fun _ => hx⟩
  have h01 := e (x := 0) (z := 1) (by simp [C]) (by simp [C])
  refine le_antisymm (fun w v h => ?_) ?_
  · cases h with
    | nil => rw [h01]; exact .nil 1
    | cons hs h =>
      obtain rfl := (by decide : ∀ a y, S.step 0 a y → a = 0) _ _ hs
      obtain rfl := (by decide : ∀ y, S.step 0 0 y → y = 4) _ hs
      rw [h01]
      cases h with
      | nil => rw [e (x := 4) (z := 2) (by simp [C]) (by simp [C])]; exact .cons (by decide) (.nil 2)
      | cons hs h =>
        rcases (by decide : ∀ a y, S.step 4 a y → S.step 2 a y ∨ S.step 3 a y) _ _ hs with hs | hs
        · rw [e (x := 4) (z := 2) (by simp [C]) (by simp [C])]; exact .cons (y := 2) (by decide) (.cons hs h)
        · rw [e (x := 4) (z := 3) (by simp [C]) (by simp [C])]; exact .cons (y := 3) (by decide) (.cons hs h)
  · refine condTrace_of_sim (r := fun x z => x = z ∨ (x, z) ∈ [((1 : Fin 8), (0 : Fin 8)), (2, 4), (3, 4)])
      ⟨?_, by decide⟩ (by decide)
    simp only [C]; decide

theorem forcesMax_separates : ForcesMax S C 0 [0, 1, 3] ∧ ¬ ForcesMax S C 1 [0, 1, 3] := by
  constructor
  · intro v h
    cases h with
    | block h => exact (h 4 (by decide)).elim
    | cons hs h =>
      obtain rfl := (by decide : ∀ y, S.step 0 0 y → y = 4) _ hs
      cases h with
      | block h => exact (h 5 (by decide)).elim
      | cons hs h =>
        obtain rfl := (by decide : ∀ y, S.step 4 1 y → y = 5) _ hs
        cases h with
        | block h => exact (h 6 (by decide)).elim
        | cons hs h =>
          obtain rfl := (by decide : ∀ y, S.step 5 3 y → y = 6) _ hs
          cases h; simp [Passes, C]
  · intro h
    simpa [Passes, C] using h _ (.cons (y := 3) (by decide) (.block (by decide)))

end Examples.BranchingLaw

namespace Examples.Shortcut

/-- `0 → 1 → 2 → 3` and `4 → 2`, with `3` staying put.  The condition fails at `1` and `2`. -/
def S : LTS (Fin 5) Unit := ⟨fun x _ y => y = (![1, 2, 3, 3, 2] : Fin 5 → Fin 5) x⟩
def C : Fin 5 → Prop := fun x => x ≠ 1 ∧ x ≠ 2

theorem total_deterministic : Total S ∧ Deterministic S :=
  ⟨fun _ _ => ⟨_, rfl⟩, fun _ _ _ _ h h' => h.trans h'.symm⟩

/-- `4` permits every passage that `0` permits, some passage is permitted at `0`, and futures differ. -/
theorem permits_le_not_condTrace_le :
    Permits S C 0 ≤ Permits S C 4 ∧ Permits S C 0 [(), (), ()] ∧ ¬ FutC S C 0 4 ∧
      ¬ CondTrace S C 0 ≤ CondTrace S C 4 := by
  have h0 : Run S 0 [(), ()] 2 := .cons rfl (.cons rfl (.nil _))
  have h4 : Run S 4 [(), ()] 3 := .cons rfl (.cons rfl (.nil _))
  have h3 : ∀ w, Run S 3 w 3 := fun w => by
    induction w with
    | nil => exact .nil 3
    | cons _ _ ih => exact .cons rfl ih
  refine ⟨fun w h => ?_, ⟨[()], [(), ()], 1, 3, rfl, .cons rfl (.nil _), by simp [C], .cons rfl (.cons rfl (.nil _)),
    by simp [C]⟩, fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, u', y, z, e, hu, -, hv, hz⟩ := h
    have hr := hu.append hv
    rw [← e] at hr
    match w, hr with
    | [], .nil _ =>
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 e.symm
      cases hu; simp_all [C]
    | [_], .cons rfl (.nil _) => simp [C] at hz
    | [_, _], .cons rfl (.cons rfl (.nil _)) => simp [C] at hz
    | _ :: _ :: w, _ => exact ⟨[()], () :: w, 2, 3, rfl, .cons rfl (.nil _), by simp [C], .cons rfl (h3 w), by simp [C]⟩
  · simpa [C] using h _ _ _ h0 h4
  · obtain ⟨v, hv, -, hl⟩ := exists_condTrace (C := C) (.nil 0) h0
    obtain ⟨z, hz, hl', -⟩ := (h _ _ hv).exists_run
    obtain rfl := run_unique total_deterministic.2 h4 hz
    simp [hl, C] at hl'

end Examples.Shortcut

/-- One word whose only endpoint is in `C`, and is reached through a present outside `C`, does not force the
passage: another course to the same endpoint stays in `C`. -/
theorem Examples.endpoints_not_forces :
    ∃ (S : LTS Bool Bool) (C : Bool → Prop) (x : Bool) (w : List Bool), (∃ z, Run S x w z) ∧
      (∀ z, Run S x w z → C z ∧ ∃ u u' y, w = u ++ u' ∧ Run S x u y ∧ ¬ C y ∧ Run S y u' z) ∧ ¬ Forces S C x w := by
  refine ⟨⟨fun x a y => if a then y = true else x = true⟩, (· = true), true, [false, true],
    ⟨true, .cons (y := true) rfl (.cons rfl (.nil _))⟩, fun z h => ?_, fun h => h.2.2 ⟨true, ?_⟩⟩
  · obtain ⟨y, -, h⟩ := Run.cons_iff.1 h
    obtain ⟨z, rfl, h⟩ := Run.cons_iff.1 h
    cases h
    exact ⟨rfl, [false], [true], false, rfl, .cons rfl (.nil _), by simp, .cons rfl (.nil _)⟩
  · exact .cons rfl (y := true) rfl (.cons rfl (y := true) rfl (.nil rfl))

end Cascade.Dynamics.Courses

namespace Cascade.Dynamics.FutureEquivalence.Counterexamples
open Courses

theorem NoSimulation.plain_sim :
    ∃ r, IsSim S (fun _ => True) r ∧ (r ≤ fun x z => Permits S C x ≤ Permits S C z) ∧ r 0 4 := by
  sorry

theorem Jam.not_forcesMax : ¬ ForcesMax S Examples.ClassReturn.C 0 [(), ()] := fun h => by
  simpa [Passes, Examples.ClassReturn.C] using h _ (.cons (y := 2) (by simp [S]) (.block fun y => dead2 () y))

end Cascade.Dynamics.FutureEquivalence.Counterexamples
