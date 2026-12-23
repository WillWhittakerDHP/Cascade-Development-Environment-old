import CascadeMemory.Histories.Time.QuestionScopes

/-!
# Conventions for occurrences that share an instant

A history lists its occurrences in order, and the states between two that share an instant count as present then.  Two
other conventions are special cases of it: the occurrences at one instant form a single joint occurrence, labelled by
the set of them, whose steps and joint guard are supplied, so that the stamps strictly increase; or occurrences are kept
a least time apart (`Separated`), so that they strictly increase again (`Separated.strict`).  So every theorem about all
histories holds under both, its premises read for the joint steps, and an instant with an occurrence has just the two
sides of that occurrence (`visits_iff_of_strict`).

What does not carry over:
* a state passed through between shared occurrences is lost (`passing_state_lost`);
* two histories need not join.  With joint occurrences they do exactly when they do not both have one at the junction
  (`strict_append_iff`); with a least separation, exactly when every occurrence of the first is that far before every
  occurrence of the second (`pairwise_append_iff`), which can fail with none at the junction;
* a run need not have a history: from one state to a different one at a single instant there is one, under either
  convention, only if a single occurrence leads there (`exists_at_instant_iff`), whatever succession of events the run
  takes;
* a condition kept by each single operation is kept by the joint steps, for every such condition, exactly when each
  joint step has a result the single operations can reach (`joint_keeps_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open ASIMath ASIMath.Inquiry ASIMath.Dynamics

variable {V O : Type*} {D : Dyn ℝ V} {Ev : O → V → V → Prop} {a b c : ℝ} {x y z : V}

theorem visits_iff_of_strict {h : Hist D Ev a c x y} (hh : h.stamps.Pairwise (· < ·)) {s : Step ℝ O V}
    (hs : s ∈ h.stepList) {v : V} : h.Visits s.time v ↔ v = s.pre ∨ v = s.post := by
  rw [h.visits_iff_side ⟨s, hs, rfl⟩]
  refine ⟨?_, fun hv => ⟨s, hs, rfl, hv⟩⟩
  rintro ⟨s', hs', e, hv⟩
  rw [Hist.stamps, ← h.stepList_stamp, List.map_map] at hh
  rwa [← List.inj_on_of_nodup_map (hh.imp ne_of_lt) hs' hs e]

/-- Any two occurrences are at least `δ` apart. -/
def Separated (δ : ℝ) (h : Hist D Ev a c x y) : Prop := h.stamps.Pairwise fun s t => s + δ ≤ t

theorem Separated.strict {δ : ℝ} (hδ : 0 < δ) {h : Hist D Ev a c x y} (hh : Separated δ h) :
    h.stamps.Pairwise (· < ·) := hh.imp (lt_add_of_pos_right _ hδ).trans_le

/-- With `R s t := s + δ ≤ t`, two separated histories join to a separated one exactly when every occurrence of the
first is at least `δ` before every occurrence of the second. -/
theorem pairwise_append_iff (R : ℝ → ℝ → Prop) (h : Hist D Ev a b x y) (r : Hist D Ev b c y z) :
    (h.append r).stamps.Pairwise R ↔
      h.stamps.Pairwise R ∧ r.stamps.Pairwise R ∧ ∀ s ∈ h.stamps, ∀ t ∈ r.stamps, R s t := by
  simp only [Hist.stamps, ← Hist.stepList_stamp, stepList_append, List.map_append, List.pairwise_append]

theorem strict_append_iff (h : Hist D Ev a b x y) (r : Hist D Ev b c y z) :
    (h.append r).stamps.Pairwise (· < ·) ↔
      h.stamps.Pairwise (· < ·) ∧ r.stamps.Pairwise (· < ·) ∧ ¬ (h.StepAt b ∧ r.StepAt b) := by
  have bd {a c : ℝ} {x y : V} (h : Hist D Ev a c x y) {t : ℝ} (ht : t ∈ h.stamps) : a ≤ t ∧ t ≤ c :=
    let ⟨_, hs, e⟩ := (h.mem_stamps_iff t).1 ht; e ▸ h.stepList_time hs
  rw [pairwise_append_iff, ← h.mem_stamps_iff, ← r.mem_stamps_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun H ⟨h1, h2⟩ => (H b h1 b h2).false,
    fun H s hs t ht => ?_⟩
  have h1 := (bd h hs).2
  have h2 := (bd r ht).1
  refine (h1.trans h2).lt_of_ne fun e => H ?_
  subst e
  obtain rfl := le_antisymm h1 h2
  exact ⟨hs, ht⟩

/-- `R` may be `<`, or a least separation. -/
theorem exists_at_instant_iff {R : ℝ → ℝ → Prop} (hR : ¬ R a a) (hΦ : ∀ o u w, Ev o u w → D.Φ u ∧ D.Φ w) :
    (∃ h : Hist D Ev a a x y, h.stamps.Pairwise R) ↔ (D.Φ x ∧ x = y) ∨ ∃ o, Ev o x y := by
  constructor
  · rintro ⟨h, hh⟩
    by_cases hs : h.StepAt a
    · obtain ⟨s, h1, -, rfl⟩ := h.start_is_pre hs
      obtain ⟨t, h2, -, rfl⟩ := h.stop_is_post hs
      have at_a {u} (hu : u ∈ h.stepList) : u.time = a := le_antisymm (h.stepList_time hu).2 (h.stepList_time hu).1
      rw [Hist.stamps, ← h.stepList_stamp, List.map_map, List.pairwise_map] at hh
      have e : s = t := by
        have hl : h.stepList.Pairwise fun _ _ => False := hh.imp_of_mem fun hu hv H =>
          hR (by simpa [Step.stamp, at_a hu, at_a hv] using H)
        rcases hL : h.stepList with _ | ⟨u, _ | ⟨v, l⟩⟩ <;> simp_all
      exact .inr ⟨s.op, by simpa [← e] using h.stepList_ev h1⟩
    · exact .inl ⟨h.start_formed fun o u w ho => (hΦ o u w ho).1, (h.visits_start_unique hs _ h.visits_stop).symm⟩
  · rintro (⟨hx, rfl⟩ | ⟨o, ho⟩)
    · exact ⟨.done a x hx, .nil⟩
    · exact ⟨.evt o ho (.done a y (hΦ o x y ho).2), List.pairwise_singleton _ _⟩

/-- `J` gives the joint steps, with whatever joint guard they have. -/
theorem joint_keeps_iff {J : V → V → Prop} :
    (∀ P : V → Prop, (∀ o u w, Ev o u w → P u → P w) → ∀ u w, J u w → P u → P w) ↔
      ∀ u w, J u w → Relation.ReflTransGen (fun u w => ∃ o, Ev o u w) u w :=
  ⟨fun H u w hJ => H _ (fun o _ _ ho hu => hu.tail ⟨o, ho⟩) u w hJ .refl,
    fun H _ hP u w hJ hu => (H u w hJ).rec hu fun _ ⟨o, ho⟩ ih => hP o _ _ ho ih⟩

/-- Two operations each reverse a switch.  Taken in turn at one instant they pass through "on"; taken jointly, with the
same start and stop, they do not. -/
theorem passing_state_lost :
    (∃ h : Hist (steady Bool) (fun (_ : Fin 2) u w => w = !u) 0 0 false false,
        h.ops = [(0, 0), (0, 1)] ∧ 0 ∈ h.timesAny (· = true)) ∧
      ∃ h : Hist (steady Bool) (fun (s : Finset (Fin 2)) u w => w = xor u (decide (Odd s.card))) 0 0 false false,
        h.ops = [(0, {0, 1})] ∧ 0 ∉ h.timesAny (· = true) := by
  refine ⟨⟨.evt 0 rfl (.evt 1 rfl (.done 0 false trivial)), rfl, true, .inr (.inl ⟨rfl, rfl⟩), rfl⟩,
    .evt {0, 1} (by decide) (.done 0 false trivial), rfl, ?_⟩
  rintro ⟨v, ⟨-, rfl⟩ | ⟨-, rfl⟩, h⟩ <;> cases h

end Cascade.Histories.Time
