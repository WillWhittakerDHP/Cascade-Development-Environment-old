import CascadeMemory.Histories.Time.AnsweringHistories
import CascadeMemory.Histories.Time.CoupledSegments

/-!
# A part that follows another without acting on it

A system with values in `V` offers the output `out x`.  A follower has values `z` with a bearer `β z`, which it keeps,
and a reference `ref z`, which equals the output at every instant; `Φ'` says which of its values are formed.  At a step
of the system it takes any formed value with its own bearer and the new output (`SegmentLaw.follow`, `followStep`).
Operations of the system are assumed to lead from formed values to formed values.

* The follower is a part with its own law, coupled to the system by the condition that its reference is the output
  (`SegmentLaw.follow_eq_couple`), and the joint step is the step of the two coupled parts (`followStep_eq_pairStep`).
* Every history of the system can be accompanied from every formed value of the follower that fits its start, the
  system keeping all its values, exactly when the follower can meet each change of output that a segment or a
  step makes, from each formed value that fits before it, on the bearer that it has there (`accompanied_iff`).  So a
  follower that is formed at every reference on every bearer constrains nothing (`exists_accompanied`).
* For such a follower, let its readout after a change be determined by its readout before and the new reference.
  Then a joint step can be repeated from every joint value with the same readouts exactly when the step of the
  system can (`stepLifts_followStep_iff`): the follower neither repairs nor spoils it.
* If some bearer is limited to part of the references, the step of the system may lift and the joint step not
  (`Examples.LimitedFollower.alone_lifts_joint_not`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

universe u v w

section Defs
variable {T : Type u} {V : Type v} {O : Type w} {Z B X : Type*}

/-- The system moves by `D`; the follower is formed, keeps its bearer and has the output as its reference. -/
def SegmentLaw.follow [LinearOrder T] (D : SegmentLaw T V) (out : V → X) (Φ' : Z → Prop) (β : Z → B) (ref : Z → X) :
    SegmentLaw T (V × Z) where
  L :=
    { Adm := fun a b p => D.L.Adm a b (fun t => (p t).1) ∧
        (IntervalLaw.always fun x : V × Z => Φ' x.2 ∧ ref x.2 = out x.1).Adm a b p ∧
        (IntervalLaw.const fun x : V × Z => β x.2).Adm a b p
      ext := fun h hp => ⟨D.L.ext (fun t h1 h2 => congrArg Prod.fst (h t h1 h2)) hp.1, IntervalLaw.ext _ h hp.2.1,
        IntervalLaw.ext _ h hp.2.2⟩
      glue := fun hab hbc h₁ h₂ => ⟨D.L.glue hab hbc h₁.1 h₂.1, IntervalLaw.glue _ hab hbc h₁.2.1 h₂.2.1,
        IntervalLaw.glue _ hab hbc h₁.2.2 h₂.2.2⟩
      mono := fun h1 h2 h3 hp => ⟨D.L.mono h1 h2 h3 hp.1, IntervalLaw.mono _ h1 h2 h3 hp.2.1,
        IntervalLaw.mono _ h1 h2 h3 hp.2.2⟩ }
  Φ x := D.Φ x.1 ∧ Φ' x.2 ∧ ref x.2 = out x.1
  formed h t h1 h2 := ⟨D.formed h.1 t h1 h2, h.2.1 t h1 h2⟩
  unit a _ hx := ⟨D.unit a _ hx.1, fun _ _ _ => hx.2, fun _ _ _ => rfl⟩

/-- The system takes a step in `R`, and the follower meets the new output on its own bearer. -/
def followStep (R : V → V → Prop) (out : V → X) (Φ' : Z → Prop) (β : Z → B) (ref : Z → X) (x y : V × Z) : Prop :=
  R x.1 y.1 ∧ (Φ' x.2 ∧ ref x.2 = out x.1) ∧ (Φ' y.2 ∧ ref y.2 = out y.1) ∧ β y.2 = β x.2

/-- A segment that starts at `x` has the value `y` at some instant, or a step leads from `x` to `y`. -/
def Moves [LE T] (D : SegmentLaw T V) (Ev : O → V → V → Prop) (x y : V) : Prop :=
  (∃ a t p, a ≤ t ∧ D.L.Adm a t p ∧ p a = x ∧ p t = y) ∨ ∃ o, Ev o x y

theorem SegmentLaw.follow_eq_couple [LinearOrder T] (D : SegmentLaw T V) (out : V → X) (Φ' : Z → Prop) (β : Z → B)
    (ref : Z → X) :
    D.follow out Φ' β ref =
      D.couple (.ofFormed Φ' (.const β) fun _ _ _ _ _ _ => rfl) fun x z => ref z = out x := by
  have h : (D.follow out Φ' β ref).L =
      (D.couple (.ofFormed Φ' (.const β) fun _ _ _ _ _ _ => rfl) fun x z => ref z = out x).L := by
    simp only [follow, couple, IntervalLaw.inf, IntervalLaw.mk.injEq]
    funext a b p
    exact propext ⟨fun h => ⟨⟨h.1, fun t h1 h2 => (h.2.1 t h1 h2).1, h.2.2⟩, fun t h1 h2 => (h.2.1 t h1 h2).2⟩,
      fun h => ⟨h.1.1, fun t h1 h2 => ⟨h.1.2.1 t h1 h2, h.2 t h1 h2⟩, h.1.2.2⟩⟩
  exact (SegmentLaw.mk.injEq ..).mpr ⟨h, rfl⟩

theorem followStep_eq_pairStep {Φ : V → Prop} {R : V → V → Prop} (hR : ∀ x y, R x y → Φ x ∧ Φ y) (out : V → X)
    (Φ' : Z → Prop) (β : Z → B) (ref : Z → X) :
    followStep R out Φ' β ref =
      pairStep (fun x => Φ x.1 ∧ Φ' x.2 ∧ ref x.2 = out x.1) R fun z w => β w = β z := by
  funext x y
  exact propext ⟨fun h => ⟨h.1, h.2.2.2, ⟨(hR _ _ h.1).1, h.2.1⟩, (hR _ _ h.1).2, h.2.2.1⟩,
    fun h => ⟨h.1, h.2.2.1.2, h.2.2.2.2, h.2.1⟩⟩

end Defs

section Accompanied
variable {T : Type u} {V : Type v} {O : Type w} {Z B X : Type*} [LinearOrder T] {D : SegmentLaw T V}
  {Ev : O → V → V → Prop} {out : V → X} {Φ' : Z → Prop} {β : Z → B} {ref : Z → X}

theorem accompanied_iff [Nonempty T] (hD : ∀ o x y, Ev o x y → D.Φ x ∧ D.Φ y) :
    (∀ (a c : T) (x y : V) (h : Hist D Ev a c x y) (z : Z), Φ' z → ref z = out x →
      ∃ z', ∃ h' : Hist (D.follow out Φ' β ref) (fun o => followStep (Ev o) out Φ' β ref) a c (x, z) (y, z'),
        h'.ops = h.ops ∧ ∀ n t v, h.VisitsAfter n t v ↔ ∃ u, h'.VisitsAfter n t (v, u)) ↔
      ∀ x y, Moves D Ev x y → ∀ z, Φ' z → ref z = out x → ∃ z', Φ' z' ∧ β z' = β z ∧ ref z' = out y := by
  have key := hist_answers_iff (E := D.follow out Φ' β ref) (Ev' := fun o => followStep (Ev o) out Φ' β ref)
    (R := fun w v => w.1 = v) hD fun o x y h => ⟨⟨(hD o _ _ h.1).1, h.2.1⟩, (hD o _ _ h.1).2, h.2.2.1⟩
  constructor
  · intro H
    obtain ⟨h1, h2⟩ := key.1 fun a c x y h w hw hx => by
      obtain ⟨x', z⟩ := w
      obtain rfl : x' = x := hx
      obtain ⟨z', h', e, hv⟩ := H a c x' y h z hw.2.1 hw.2.2
      exact ⟨_, rfl, h', e, fun n t => ⟨fun v hv' => let ⟨u, hu⟩ := (hv n t v).1 hv'; ⟨_, hu, rfl⟩,
        fun u hu => ⟨u.1, (hv n t u.1).2 ⟨u.2, hu⟩, rfl⟩⟩⟩
    rintro x y (⟨a, t, p, hat, hp, rfl, rfl⟩ | ⟨o, ho⟩) z hz hr
    · obtain ⟨q, hq, hqa, e⟩ := h1 hat hp (p a, z) ⟨D.formed hp a le_rfl hat, hz, hr⟩ rfl
      have h3 := hq.2.1 t hat le_rfl
      have h4 := hq.2.2 t hat le_rfl
      simp only [hqa] at h4
      exact ⟨(q t).2, h3.1, h4, h3.2.trans (congrArg out (e t hat le_rfl))⟩
    · obtain ⟨⟨y', z'⟩, h3, -, rfl⟩ := h2 o ho (x, z) ⟨(hD o x y ho).1, hz, hr⟩ rfl
      exact ⟨z', h3.2.2.1.1, h3.2.2.2, h3.2.2.1.2⟩
  · intro H a c x y h z hz hr
    have hx : D.Φ x := h.start_formed fun o x y ho => (hD o x y ho).1
    have hS : SegAnswers D.L.Adm (D.follow out Φ' β ref).Φ (D.follow out Φ' β ref).L.Adm fun w v => w.1 = v := by
      intro a c p hac hp w hw hR
      classical
      obtain ⟨x, z⟩ := w
      obtain rfl : x = p a := hR
      have hf (t : T) : ∃ z', a ≤ t → t ≤ c → Φ' z' ∧ β z' = β z ∧ ref z' = out (p t) := by
        by_cases ht : a ≤ t ∧ t ≤ c
        · obtain ⟨z', h⟩ := H _ _ (.inl ⟨a, t, p, ht.1, D.L.mono le_rfl ht.1 ht.2 hp, rfl, rfl⟩) z hw.2.1 hw.2.2
          exact ⟨z', fun _ _ => h⟩
        · exact ⟨z, fun h1 h2 => absurd ⟨h1, h2⟩ ht⟩
      choose f hf using hf
      -- the follower starts at `z` itself
      let g : T → Z := Function.update f a z
      have hg (t : T) (h1 : a ≤ t) (h2 : t ≤ c) : Φ' (g t) ∧ β (g t) = β z ∧ ref (g t) = out (p t) := by
        by_cases e : t = a
        · subst e
          simpa [g] using ⟨hw.2.1, hw.2.2⟩
        · simpa [g, e] using hf t h1 h2
      exact ⟨fun t => (p t, g t), ⟨hp, fun t h1 h2 => ⟨(hg t h1 h2).1, (hg t h1 h2).2.2⟩, fun t h1 h2 =>
        (hg t h1 h2).2.1.trans (hg a le_rfl hac).2.1.symm⟩, by simp [g], fun _ _ _ => rfl⟩
    have hE o : StepAnswers (Ev o) (D.follow out Φ' β ref).Φ (followStep (Ev o) out Φ' β ref) fun w v => w.1 = v := by
      intro x y ho w hw hR
      obtain ⟨x', z⟩ := w
      obtain rfl : x' = x := hR
      obtain ⟨z', h1, h2, h3⟩ := H _ _ (.inr ⟨o, ho⟩) z hw.2.1 hw.2.2
      exact ⟨(y, z'), ⟨ho, hw.2, ⟨h1, h3⟩, h2⟩, ⟨(hD o _ _ ho).2, h1, h3⟩, rfl⟩
    obtain ⟨⟨y', z'⟩, rfl, h', e, hv⟩ := key.2 ⟨hS, hE⟩ a c x y h (x, z) ⟨hx, hz, hr⟩ rfl
    refine ⟨z', h', e, fun n t v => ⟨fun hv' => ?_, fun ⟨u, hu⟩ => ?_⟩⟩
    · obtain ⟨⟨_, u⟩, hu, rfl⟩ := (hv n t).1 v hv'
      exact ⟨u, hu⟩
    · obtain ⟨_, hv', rfl⟩ := (hv n t).2 _ hu
      exact hv'

theorem exists_accompanied (hD : ∀ o x y, Ev o x y → D.Φ x ∧ D.Φ y)
    (hs : ∀ z, Φ' z → ∀ r, ∃ z', Φ' z' ∧ β z' = β z ∧ ref z' = r) {a c : T} {x y : V} (h : Hist D Ev a c x y) {z : Z}
    (hz : Φ' z) (hr : ref z = out x) :
    ∃ z', ∃ h' : Hist (D.follow out Φ' β ref) (fun o => followStep (Ev o) out Φ' β ref) a c (x, z) (y, z'),
      h'.ops = h.ops ∧ ∀ n t v, h.VisitsAfter n t v ↔ ∃ u, h'.VisitsAfter n t (v, u) :=
  have : Nonempty T := ⟨a⟩
  (accompanied_iff hD).2 (fun _ y _ z hz _ => hs z hz (out y)) a c x y h z hz hr

end Accompanied

theorem stepLifts_followStep_iff {V Z B X K K' : Type*} {Φ : V → Prop} {R : V → V → Prop} {Φ' : Z → Prop} {β : Z → B}
    {ref : Z → X} {κ : V → K} {out : K → X} {π : Z → K'} (h0 : ∃ z, Φ' z)
    (hs : ∀ z, Φ' z → ∀ r, ∃ z', Φ' z' ∧ β z' = β z ∧ ref z' = r)
    (hπ : ∀ z y z' y', Φ' z → Φ' y → Φ' z' → Φ' y' → β y = β z → β y' = β z' → π z' = π z → ref y' = ref y →
      π y' = π y) :
    StepLifts (fun x : V × Z => Φ x.1 ∧ Φ' x.2 ∧ ref x.2 = out (κ x.1))
        (followStep R (fun x => out (κ x)) Φ' β ref) (Prod.map κ π) ↔ StepLifts Φ R κ := by
  constructor
  · intro H x y hR x' hx' e
    obtain ⟨z₀, hz₀⟩ := h0
    obtain ⟨z, hz, -, hr⟩ := hs z₀ hz₀ (out (κ x))
    obtain ⟨w, hw, hb, hr'⟩ := hs z hz (out (κ y))
    obtain ⟨y', h1, h2, h3⟩ := H (x := (x, z)) (y := (y, w)) ⟨hR, ⟨hz, hr⟩, ⟨hw, hr'⟩, hb⟩ (x', z)
      ⟨hx', hz, hr.trans (congrArg out e.symm)⟩ (Prod.ext e rfl)
    exact ⟨y'.1, h1.1, h2.1, congrArg Prod.fst h3⟩
  · rintro H ⟨x, z⟩ ⟨y, w⟩ ⟨hR, ⟨hz, -⟩, ⟨hw, hr⟩, hb⟩ ⟨x', z'⟩ ⟨hx', hz', hr'⟩ e
    obtain ⟨y', h1, h2, h3⟩ := H hR x' hx' (congrArg Prod.fst e)
    obtain ⟨w', hw', hb', hr''⟩ := hs z' hz' (ref w)
    have h4 : ref w' = out (κ y') := by rw [hr'', h3]; exact hr
    exact ⟨(y', w'), ⟨h1, ⟨hz', hr'⟩, ⟨hw', h4⟩, hb'⟩, ⟨h2, hw', h4⟩,
      Prod.ext h3 (hπ z w z' w' hz hw hz' hw' hb hb' (congrArg Prod.snd e) hr'')⟩

namespace Examples.LimitedFollower

/-- A follower is a bearer and a reference; the bearer `true` is formed at the reference `false` only. -/
def Formed (z : Bool × Bool) : Prop := z.1 = true → z.2 = false

instance : DecidablePred Formed := fun _ => inferInstanceAs (Decidable (_ → _))

/-- The system changes from `false` to `true` and shows its value; the readout of the follower is its reference. -/
theorem alone_lifts_joint_not : StepLifts (fun _ => True) (fun x y : Bool => x = false ∧ y = true) id ∧
    ¬ StepLifts (fun x : Bool × (Bool × Bool) => True ∧ Formed x.2 ∧ x.2.2 = x.1)
      (followStep (fun x y => x = false ∧ y = true) id Formed Prod.fst Prod.snd) (Prod.map id Prod.snd) := by
  refine ⟨?_, fun H => ?_⟩
  · rintro x y ⟨rfl, rfl⟩ x' - rfl
    exact ⟨true, ⟨rfl, rfl⟩, trivial, rfl⟩
  · obtain ⟨⟨y, b, r⟩, ⟨⟨-, hy⟩, -, ⟨hF, hr⟩, hb⟩, -⟩ := H (x := (false, false, false)) (y := (true, false, true))
      ⟨⟨rfl, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, rfl⟩ (false, true, false) ⟨trivial, by decide, rfl⟩ rfl
    simp_all [Formed]

end Examples.LimitedFollower

end Cascade.Histories.Time
