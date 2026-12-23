import Cascade.Observation
import Mathlib.Topology.Instances.Real.Lemmas
import Pinned.BookIIIPreparation.BookIII.Source.HistDuration

/-!
# The temporal scope of a condition

For a condition that some state satisfies and another does not, whether it holds just before an occurrence, just after
it, at some time or at every time of a set containing its instant, and whether the occurrence ends it, are different
questions: none settles another over the histories with one occurrence (`scope_undetermined`).  At an instant `t`
without reference to occurrences the left limit, the value and the right limit are independent
(`exists_three_readings`). Endpoints and the exact log do not fix how long a condition held
(`ends_and_log_leave_duration`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open ASIMath ASIMath.Inquiry ASIMath.Dynamics ASIMath.Duration Set Topology

universe u

/-- States move only at occurrences: every segment is constant. -/
def steady (V : Type u) : Dyn ℝ V where
  L :=
    { Adm := fun a b p => ∀ t, a ≤ t → t ≤ b → p t = p a
      ext := fun h hp t h1 h2 => by rw [← h t h1 h2, ← h _ le_rfl (h1.trans h2), hp t h1 h2]
      glue := fun hab _ h₁ h₂ t h1 h2 => (le_total t _).elim (h₁ t h1) fun h => (h₂ t h h2).trans (h₁ _ hab le_rfl)
      mono := fun h1 h2 h3 hp t ht1 ht2 => (hp t (h1.trans ht1) (ht2.trans h3)).trans (hp _ h1 (h2.trans h3)).symm }
  Φ := fun _ => True
  E := fun _ _ => True
  formed := fun _ _ _ _ => trivial
  unit := fun _ _ _ _ _ _ => rfl
  ev_valid := fun _ => ⟨trivial, trivial⟩

variable {V : Type u}

theorem stepList_append {O : Type*} {D : Dyn ℝ V} {Ev : O → V → V → Prop} :
    ∀ {a b c : ℝ} {x y z : V} (h : Hist D Ev a b x y) (r : Hist D Ev b c y z),
      (h.append r).stepList = h.stepList ++ r.stepList
  | _, _, _, _, _, _, .done _ _ _, _ => rfl
  | _, _, _, _, _, _, .seg _ _ _ _ h, r => stepList_append h r
  | _, _, _, _, _, _, .evt _ _ h, r => congrArg (List.cons _) (stepList_append h r)

/-- Histories in which states move only at occurrences, and an occurrence may take any state to any other. -/
abbrev Steady (V : Type u) (a c : ℝ) (x y : V) := Hist (steady V) (fun (_ : Unit) _ _ => True) a c x y

/-- The state is `x` throughout `[a, c]`, without occurrences. -/
def still {a c : ℝ} (h : a ≤ c) (x : V) : Steady V a c x x :=
  .seg (fun _ => x) h (fun _ _ _ => rfl) rfl (.done c x trivial)

/-- The state is `x` from `0` to `1` and `y` from `1` to `2`, with one occurrence, at `1`. -/
def jump (x y : V) : Steady V 0 2 x y := (still zero_le_one x).append (.evt () trivial (still one_le_two y))

theorem jump_visits {x y v : V} {t : ℝ} :
    (jump x y).Visits t v ↔ (0 ≤ t ∧ t ≤ 1 ∧ v = x) ∨ (1 ≤ t ∧ t ≤ 2 ∧ v = y) := by
  simp only [jump, still, Hist.append, Hist.Visits]
  constructor
  · rintro (h | ⟨rfl, h⟩ | h | ⟨rfl, h⟩)
    exacts [.inl h, .inl ⟨zero_le_one, le_rfl, h⟩, .inr h, .inr ⟨one_le_two, le_rfl, h⟩]
  · rintro (h | h)
    exacts [.inl h, .inr (.inr (.inl h))]

/-- What a question about a condition has to name besides the condition: a side of the `i`-th occurrence (counted from
`0`), a set of times with `some` or `all`, or a transition, here the loss of the condition at the `i`-th occurrence.
`some {t}` and `all {t}` read an instant from any side and from all sides.  Occurrences that share an instant are taken
in the order the history gives them, and the states between them count as present at that instant.  The state may be an
organization together with a state of it, so that the condition is one of the whole and the organization may vary. -/
inductive Scope
  | before (i : ℕ)
  | after (i : ℕ)
  | some (S : Set ℝ)
  | all (S : Set ℝ)
  | loss (i : ℕ)

variable {O : Type*} {D : Dyn ℝ V} {Ev : O → V → V → Prop} {a c : ℝ} {x y : V}

/-- The condition `P` holds of the history `h` in the scope. -/
def Scope.Holds (P : V → Prop) (h : Hist D Ev a c x y) : Scope → Prop
  | before i => ∃ s, h.stepList[i]? = Option.some s ∧ P s.pre
  | after i => ∃ s, h.stepList[i]? = Option.some s ∧ P s.post
  | some S => ∃ t ∈ S, t ∈ h.timesAny P
  | all S => ∀ t ∈ S, t ∈ h.timesAll P
  | loss i => ∃ s, h.stepList[i]? = Option.some s ∧ P s.pre ∧ ¬ P s.post

/-- `P` is true of some state and false of another.  `S` may be the instant `{1}` of the occurrence, or a window around
it. -/
theorem scope_undetermined {V : Type} {P : V → Prop} {x y : V} (hx : P x) (hy : ¬ P y) {S : Set ℝ} (hS : 1 ∈ S) :
    let reads (q : Scope) (p : V × V) : Prop := q.Holds P (jump p.1 p.2)
    [Scope.before 0, .after 0, .some S, .all S, .loss 0].Pairwise fun q r =>
      ¬ Observation.Resolves univ (reads q) (reads r) ∧ ¬ Observation.Resolves univ (reads r) (reads q) := by
  intro reads
  have hb p : reads (.before 0) p = P p.1 := by simp [reads, Scope.Holds, jump, still, Hist.append, Hist.stepList]
  have ha p : reads (.after 0) p = P p.2 := by simp [reads, Scope.Holds, jump, still, Hist.append, Hist.stepList]
  have hl p : reads (.loss 0) p = (P p.1 ∧ ¬ P p.2) := by
    simp [reads, Scope.Holds, jump, still, Hist.append, Hist.stepList]
  have hs p : reads (.some S) p = (P p.1 ∨ P p.2) := by
    refine propext ⟨?_, fun h => ⟨1, hS, h.elim (fun h => ⟨p.1, ?_, h⟩) fun h => ⟨p.2, ?_, h⟩⟩⟩
    · rintro ⟨t, -, v, hv, h⟩
      rcases jump_visits.1 hv with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
      exacts [.inl h, .inr h]
    all_goals simp [jump_visits]
  have hall p : reads (.all S) p = (P p.1 ∧ P p.2) := by
    refine propext ⟨fun h => ⟨h 1 hS _ ?_, h 1 hS _ ?_⟩, fun h t _ v hv => ?_⟩
    · simp [jump_visits]
    · simp [jump_visits]
    · rcases jump_visits.1 hv with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
      exacts [h.1, h.2]
  have key {f g : V × V → Prop} (m m' : V × V) (h : f m = f m') (h' : g m ≠ g m') : ¬ Observation.Resolves univ f g :=
    fun H => h' (H m trivial m' trivial h)
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, funext hb, funext ha, funext hs, funext hall,
    funext hl]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;>
    first
    | (refine key (x, x) (x, y) ?_ ?_ <;> simp [hx, hy] <;> done)
    | (refine key (x, x) (y, x) ?_ ?_ <;> simp [hx, hy] <;> done)
    | (refine key (x, x) (y, y) ?_ ?_ <;> simp [hx, hy] <;> done)
    | (refine key (x, y) (y, x) ?_ ?_ <;> simp [hx, hy] <;> done)
    | (refine key (x, y) (y, y) ?_ ?_ <;> simp [hx, hy]; done)
    | (refine key (y, x) (y, y) ?_ ?_ <;> simp [hx, hy])

/-- "On at `t`", for a history on exactly at the times in `U`, can mean on just before `t` (the left limit), on at `t`
(the value) or on just after `t` (the right limit). -/
theorem exists_three_readings (t : ℝ) (p q r : Prop) :
    ∃ U : Set ℝ, (p ∧ U ∈ 𝓝[<] t ∨ ¬ p ∧ Uᶜ ∈ 𝓝[<] t) ∧ (t ∈ U ↔ q) ∧ (r ∧ U ∈ 𝓝[>] t ∨ ¬ r ∧ Uᶜ ∈ 𝓝[>] t) := by
  refine ⟨{s | s < t ∧ p ∨ s = t ∧ q ∨ t < s ∧ r}, ?_, by simp, ?_⟩
  · by_cases h : p <;> simp only [h, true_and, false_and, not_true, not_false_iff, or_false, false_or] <;>
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < t) <;> simp [hs, hs.ne, hs.le]
  · by_cases h : r <;> simp only [h, true_and, false_and, not_true, not_false_iff, or_false, false_or] <;>
      filter_upwards [self_mem_nhdsWithin] with s (hs : t < s) <;> simp [hs, hs.ne', hs.le]

/-- The histories have continuous profiles, one span, equal ends and no occurrences. -/
theorem ends_and_log_leave_duration :
    ∃ (D : Dyn ℝ ℝ) (h h' : Hist D (fun (_ : Unit) _ _ => True) 0 4 9 9), h.ops = [] ∧ h'.ops = [] ∧
      h.TimeIn (8 ≤ ·) 0 4 4 ∧ h'.TimeIn (8 ≤ ·) 0 4 2 := by
  let D : Dyn ℝ ℝ :=
    { L :=
        { Adm := fun a b p => ContinuousOn p (Icc a b)
          ext := fun h hp => hp.congr fun t ht => (h t ht.1 ht.2).symm
          glue := fun hab hbc h₁ h₂ => Icc_union_Icc_eq_Icc hab hbc ▸ h₁.union_of_isClosed h₂ isClosed_Icc isClosed_Icc
          mono := fun h1 _ h3 hp => hp.mono (Icc_subset_Icc h1 h3) }
      Φ := fun _ => True
      E := fun _ _ => True
      formed := fun _ _ _ _ => trivial
      unit := fun _ _ _ => continuousOn_const
      ev_valid := fun _ => ⟨trivial, trivial⟩ }
  have run (p : ℝ → ℝ) (hp : Continuous p) (x y : ℝ) (h0 : p 0 = x) (h4 : p 4 = y) :
      ∃ h : Hist D (fun (_ : Unit) _ _ => True) 0 4 x y, h.ops = [] ∧
        ∀ t, 0 < t → t < 4 → (t ∈ h.timesAny (8 ≤ ·) ↔ 8 ≤ p t) := by
    subst h4
    exact ⟨.seg p (by norm_num) hp.continuousOn h0 (.done 4 _ trivial), rfl, fun t => Hist.mem_timesAny_seg_head⟩
  obtain ⟨h, e, ht⟩ := run (fun _ => 9) continuous_const 9 9 rfl rfl
  obtain ⟨h', e', ht'⟩ := run (fun t => |t - 2| + 7) (by fun_prop) 9 9 (by norm_num) (by norm_num)
  refine ⟨D, h, h', e, e', ?_, ?_⟩
  · exact (Dur.full (by norm_num) fun t h1 h2 => (ht t h1 h2).2 (by norm_num)).of_eq (by norm_num)
  · refine (Dur.cat (m := 1) (.full (by norm_num) fun t h1 h2 => ?_)
      (.cat (m := 3) (.empty (by norm_num) fun t h1 h2 => ?_) (.full (by norm_num) fun t h1 h2 => ?_))).of_eq
        (by norm_num)
    · rw [ht' t h1 (by linarith), abs_of_neg (by linarith)]; linarith
    · rw [ht' t (by linarith) (by linarith), not_le, ← lt_sub_iff_add_lt, abs_lt]; constructor <;> linarith
    · rw [ht' t (by linarith) h2, abs_of_pos (by linarith)]; linarith

end Cascade.Histories.Time
