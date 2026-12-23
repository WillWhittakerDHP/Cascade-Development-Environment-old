import CascadeMemory.Histories.Equivalence.SamePresent
import CascadeMemory.Dynamics.Courses.Excursions
import Mathlib.Data.Fintype.Basic

/-!
# Equal words and equal blocking together, and either of them

Failures are strictly finer than equal continuation words together with equal blocking in every environment
(`traceEq_blockEq_not_failEq`), so they are not the coarsest notion that refines both.  The finest equivalence that both
refine makes two presents the same only if they enable the same labels (`enabled_iff_of_eqvGen`).  It is exactly that if
some present has no step and each present has a companion with the same steps and also, under each label it enables, a
step to that present (`eqvGen_traceEq_blockEq_iff`).  Every system is a part, closed under steps, of one with these
companions, and there its presents have equal words, or equal blocking, exactly when they had before
(`exists_embedding_companions`).  So equality of the enabled labels is the answer for the presents of any system once
the companions are added; within the system itself the equivalence can be finer.
-/

set_option autoImplicit false

namespace Cascade.Histories.Equivalence

open Dynamics.Runs (LTS Run)

variable {X L : Type} {S : LTS X L}

theorem blockEq_of_dead_steps {x x' : X}
    (h : ∀ a y, S.step x a y → ∃ d, S.step x' a d ∧ ∀ b z, ¬ S.step d b z)
    (h' : ∀ a y, S.step x' a y → ∃ d, S.step x a d ∧ ∀ b z, ¬ S.step d b z) : BlockEq S x x' := by
  have one {x x' : X} (h : ∀ a y, S.step x a y → ∃ d, S.step x' a d ∧ ∀ b z, ¬ S.step d b z)
      (h' : ∀ a y, S.step x' a y → ∃ d, S.step x a d ∧ ∀ b z, ¬ S.step d b z) (Y : Type) (E : LTS Y L) (e : Y) :
      CanBlock S E (x, e) → CanBlock S E (x', e) := by
    rintro ⟨w, ⟨z, f⟩, hr, ⟨a, g, hg⟩, hb⟩
    cases hr with
    | nil =>
      refine ⟨[], _, .nil _, ⟨a, g, hg⟩, fun b q hs => ?_⟩
      obtain ⟨hs, hE⟩ := (sync_full_step S E _ _ _).1 hs
      obtain ⟨d, hd, -⟩ := h' b _ hs
      exact hb b (d, q.2) ((sync_full_step S E _ _ _).2 ⟨hd, hE⟩)
    | @cons _ q _ b w hs hr =>
      obtain ⟨hs, hE⟩ := (sync_full_step S E _ _ _).1 hs
      obtain ⟨d, hd, hdead⟩ := h b _ hs
      refine ⟨[b], (d, q.2), .single ((sync_full_step S E _ _ _).2 ⟨hd, hE⟩), ?_,
        fun c r hc => hdead c _ ((sync_full_step S E _ _ _).1 hc).1⟩
      cases hr with
      | nil => exact ⟨a, g, hg⟩
      | cons hs _ => exact ⟨_, _, ((sync_full_step S E _ _ _).1 hs).2⟩
  exact fun Y E e => ⟨one h h' Y E e, one h' h Y E e⟩

theorem enabled_iff_of_eqvGen {x x' : X}
    (h : Relation.EqvGen (fun x x' => TraceEq S x x' ∨ BlockEq S x x') x x') :
    ∀ a, (∃ y, S.step x a y) ↔ ∃ y, S.step x' a y := by
  induction h with
  | refl => exact fun _ => .rfl
  | symm _ _ _ ih => exact fun a => (ih a).symm
  | trans _ _ _ _ _ ih ih' => exact fun a => (ih a).trans (ih' a)
  | rel x x' h =>
    intro a
    rcases h with h | h
    · simpa [Traces, Run.cons_iff, Run.nil_iff] using Set.ext_iff.1 h [a]
    · have key (x : X) : CanBlock S ⟨fun e b f => e = false ∧ b = a ∧ f = true⟩ (x, false) ↔
          ¬ ∃ y, S.step x a y := by
        constructor
        · rintro ⟨w, q, hr, ⟨b, f, hq, rfl, rfl⟩, hb⟩ ⟨y, hy⟩
          cases hr with
          | nil => exact hb b (y, true) ((sync_full_step S _ _ _ _).2 ⟨hy, rfl, rfl, rfl⟩)
          | cons hs hr =>
            have h₁ := ((sync_full_step S _ _ _ _).1 hs).2.2.2
            cases hr with
            | nil => simp_all
            | cons hs _ => have := ((sync_full_step S _ _ _ _).1 hs).2.1; simp_all
        · intro hn
          refine ⟨[], _, .nil _, ⟨a, true, rfl, rfl, rfl⟩, fun b q hs => ?_⟩
          obtain ⟨h, -, rfl, -⟩ := (sync_full_step S _ _ _ _).1 hs
          exact hn ⟨_, h⟩
      exact not_iff_not.1 ((key x).symm.trans ((h _ _ _).trans (key x')))

theorem eqvGen_traceEq_blockEq_iff {d : X} (hd : ∀ a y, ¬ S.step d a y)
    (hat : ∀ x, ∃ x₀, ∀ a y, S.step x₀ a y ↔ S.step x a y ∨ y = d ∧ ∃ z, S.step x a z) {x x' : X} :
    Relation.EqvGen (fun x x' => TraceEq S x x' ∨ BlockEq S x x') x x' ↔
      ∀ a, (∃ y, S.step x a y) ↔ ∃ y, S.step x' a y := by
  refine ⟨enabled_iff_of_eqvGen, fun h => ?_⟩
  obtain ⟨u, hu⟩ := hat x
  obtain ⟨u', hu'⟩ := hat x'
  have tr {x u : X} (hu : ∀ a y, S.step u a y ↔ S.step x a y ∨ y = d ∧ ∃ z, S.step x a z) : TraceEq S x u := by
    ext w
    cases w with
    | nil => exact iff_of_true ⟨_, .nil _⟩ ⟨_, .nil _⟩
    | cons a w =>
      simp only [Traces, Set.mem_ofPred_eq, Run.cons_iff, hu]
      constructor
      · rintro ⟨z, y, hs, hr⟩; exact ⟨z, y, .inl hs, hr⟩
      · rintro ⟨z, y, hs | ⟨rfl, y', hs⟩, hr⟩
        · exact ⟨z, y, hs, hr⟩
        · cases hr with
          | nil => exact ⟨y', y', hs, .nil _⟩
          | cons h _ => exact (hd _ _ h).elim
  have bl {x x' u u' : X} (h : ∀ a, (∃ y, S.step x a y) → ∃ y, S.step x' a y)
      (hu : ∀ a y, S.step u a y ↔ S.step x a y ∨ y = d ∧ ∃ z, S.step x a z)
      (hu' : ∀ a y, S.step u' a y ↔ S.step x' a y ∨ y = d ∧ ∃ z, S.step x' a z) (a : L) (y : X)
      (hs : S.step u a y) : ∃ d, S.step u' a d ∧ ∀ b z, ¬ S.step d b z :=
    ⟨d, (hu' a d).2 (.inr ⟨rfl, h a (((hu a y).1 hs).elim (⟨y, ·⟩) (·.2))⟩), hd⟩
  exact .trans _ _ _ (.rel _ _ (.inl (tr hu))) (.trans _ _ _
    (.rel _ _ (.inr (blockEq_of_dead_steps (bl (fun a => (h a).1) hu hu') (bl (fun a => (h a).2) hu' hu))))
    (.symm _ _ (.rel _ _ (.inl (tr hu')))))

/-- The conditions on `S'` and `d` are those of `eqvGen_traceEq_blockEq_iff`. -/
theorem exists_embedding_companions (S : LTS X L) :
    ∃ (X' : Type) (S' : LTS X' L) (d : X') (ι : X → X'), (∀ a y, ¬ S'.step d a y) ∧
      (∀ x, ∃ x₀, ∀ a y, S'.step x₀ a y ↔ S'.step x a y ∨ y = d ∧ ∃ z, S'.step x a z) ∧
      Function.Injective ι ∧ (∀ x a q, S'.step (ι x) a q ↔ ∃ y, q = ι y ∧ S.step x a y) ∧
      ∀ x x', (TraceEq S' (ι x) (ι x') ↔ TraceEq S x x') ∧ (BlockEq S' (ι x) (ι x') ↔ BlockEq S x x') := by
  let S' : LTS (Option (X × Bool)) L := ⟨fun p a q => match p, q with
    | some (x, _), some (y, c) => S.step x a y ∧ c = false
    | some (x, b), none => b = true ∧ ∃ z, S.step x a z
    | none, _ => False⟩
  let ι : X → Option (X × Bool) := fun x => some (x, false)
  have hι (x : X) (a : L) (q) : S'.step (ι x) a q ↔ ∃ y, q = ι y ∧ S.step x a y := by
    rcases q with _ | ⟨y, c⟩ <;> simp [S', ι, and_comm]
  have run (x : X) (w : List L) (q) : Run S' (ι x) w q ↔ ∃ z, q = ι z ∧ Run S x w z := by
    induction w generalizing x with
    | nil => simp [Run.nil_iff, eq_comm]
    | cons a w ih =>
      simp only [Run.cons_iff, hι]
      constructor
      · rintro ⟨_, ⟨y, rfl, h⟩, hr⟩
        obtain ⟨z, e, hr⟩ := (ih y).1 hr
        exact ⟨z, e, y, h, hr⟩
      · rintro ⟨z, e, y, h, hr⟩
        exact ⟨ι y, ⟨y, rfl, h⟩, (ih y).2 ⟨z, e, hr⟩⟩
  have bl {Y : Type} (E : LTS Y L) (x : X) (e : Y) : CanBlock S' E (ι x, e) ↔ CanBlock S E (x, e) := by
    have one (z : X) (f : Y) : Blocked S' E (ι z, f) ↔ Blocked S E (z, f) := by
      refine and_congr_right fun _ => ?_
      simp only [sync_full_step, hι, Prod.forall]
      exact ⟨fun h a y g hs => h a (ι y) g ⟨⟨y, rfl, hs.1⟩, hs.2⟩,
        fun h a _ g ⟨⟨y, _, hs⟩, hE⟩ => h a y g ⟨hs, hE⟩⟩
    constructor
    · rintro ⟨w, ⟨q, f⟩, hr, hb⟩
      obtain ⟨h, h'⟩ := (JointReturns.run_sync_iff S' E full full).1 hr
      obtain ⟨z, rfl, hz⟩ := (run _ _ _).1 h
      exact ⟨w, (z, f), (JointReturns.run_sync_iff S E full full).2 ⟨hz, h'⟩, (one z f).1 hb⟩
    · rintro ⟨w, ⟨z, f⟩, hr, hb⟩
      obtain ⟨h, h'⟩ := (JointReturns.run_sync_iff S E full full).1 hr
      exact ⟨w, (ι z, f), (JointReturns.run_sync_iff S' E full full).2 ⟨(run _ _ _).2 ⟨z, rfl, h⟩, h'⟩, (one z f).2 hb⟩
  refine ⟨_, S', none, ι, fun _ _ h => h, ?_, fun x y h => by simpa [ι] using h, hι, fun x x' => ⟨?_, ?_⟩⟩
  · rintro (_ | ⟨x, b⟩)
    · exact ⟨none, by simp [S']⟩
    · refine ⟨some (x, true), fun a y => ?_⟩
      have hz : (∃ z, S'.step (some (x, b)) a z) ↔ ∃ z, S.step x a z :=
        ⟨fun ⟨q, h⟩ => by rcases q with _ | ⟨z, c⟩; exacts [h.2, ⟨z, h.1⟩], fun ⟨z, h⟩ => ⟨some (z, false), h, rfl⟩⟩
      rw [hz]
      rcases y with _ | ⟨y, c⟩ <;> simp [S']
  · simp [TraceEq, Traces, run, Set.ext_iff]
  · simp only [BlockEq, bl]

/-- One label.  `0` is dead and `1` steps to it, `2` steps to `1` only and `3` to `1` or `0`; `4` steps to `0` or `2`,
and `5` to `0` or `3`.  After two steps `5` can be at a dead end and `4` cannot. -/
theorem traceEq_blockEq_not_failEq :
    let S : LTS (Fin 6) Unit := ⟨fun x _ y => y ∈ (![[], [0], [1], [0, 1], [0, 2], [0, 3]] : Fin 6 → List (Fin 6)) x⟩
    TraceEq S 4 5 ∧ BlockEq S 4 5 ∧ ¬ FailEq S 4 5 := by
  intro S
  refine ⟨?_, blockEq_of_dead_steps (fun _ _ _ => ⟨0, by simp [S], by simp [S]⟩)
    fun _ _ _ => ⟨0, by simp [S], by simp [S]⟩, fun h => ?_⟩
  · have sim : Dynamics.Courses.IsSim S (fun _ => True) fun x x' =>
        x' ∈ (![[0, 1], [1], [3], [2], [5], [4]] : Fin 6 → List (Fin 6)) x :=
      ⟨fun _ _ _ => .rfl, fun x z _ => by revert x z; dsimp only [S]; decide⟩
    exact Set.ext fun w => ⟨fun ⟨_, h⟩ => (Dynamics.Courses.sim_run sim (by decide) h).imp fun _ h => h.1,
      fun ⟨_, h⟩ => (Dynamics.Courses.sim_run sim (by decide) h).imp fun _ h => h.1⟩
  · have : ([(), ()], {()}) ∈ Failures S 4 := h ▸ ⟨0, .cons (y := 3) (by decide) (.single (by decide)), by
      unfold Refuses; simp [S]⟩
    simp only [Failures, Set.mem_ofPred_eq, Run.cons_iff, Run.nil_iff, Refuses, Set.mem_singleton_iff, S] at this
    revert this
    decide

end Cascade.Histories.Equivalence
