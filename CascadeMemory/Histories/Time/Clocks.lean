import Cascade.Answer.Field
import Cascade.Sufficiency
import Mathlib.Tactic

/-!
# Clocks: which temporal claims a clock can settle

A clock is known only up to a set `G` of admissible re-gradings of its readings, and **a temporal claim is settled by
the readings exactly when it is invariant under `G`**, provided that `G` contains the identity
(`settled_iff_invariant`, a sufficiency statement through `Cascade.Sufficiency.SuffOn`).  The three sets below other
than the identity alone are also closed under composing one re-grading with the inverse of another
(`translations_closed`, …), which the principle does not use.  Different suppositions about the clock are different
`G`:

* A calibrated common clock (the identity) settles every claim.
* An unknown origin, or relative dating (translations), settles delays (`delay_invariant`) and no dates
  (`date_not_invariant`).
* An unknown origin and rate, or drift (increasing affine maps), settles ratios of durations (`ratio_invariant`) and no
  delays (`delay_not_affine_invariant`).
* The order of readings alone (strictly increasing bijections) settles before and after (`before_invariant`), and on an
  ordered field no ratios (`ratio_not_order_invariant`), hence no delays.

So "before" needs less than "how long", and "how long" less than "when".  A record that dates occurrences relative to
one another settles the translation-invariant claims and no others.

Two clocks.  A second clock is known to agree with the first only within `ε ≥ 0`; the first occurrence
is read at `r₁` on the first clock and the second at `r₂` on the second.  Whether the first occurrence
came before the second is settled exactly when `r₂ - r₁ > ε` or `r₂ - r₁ ≤ -ε`
(`cross_clock_before_field`); between those both answers survive.

Not covered: occurrences with one stamp, whose order is not a function of any stamps (`PrecedenceRecords.lean`), and
what the docstring of `cases` names.

Open: which results of the corpus use each of seven modelling assumptions, and what the weakest replacement of each is:
one subject, fixed components, two-valued activation, a designated controlling part, one clock, occurrences stamped with
points, and an external output that defines the condition.  Limits are known for one clock (`cross_clock_before_field`,
`correctClocks_changes_lt_iff`) and for full stamps (`precedence_settled_by_stamps_iff`).  To state the question one
would have to fix the model and its list of results, the family of organizations and referents of which it is to be the
case of one each, and the order in which a replacement is weakest.
-/

set_option autoImplicit false

namespace Cascade.Histories.Time.Clocks

open Cascade.Answer Cascade.Sufficiency

variable {E T A : Type}

/-- A situation of a clocked inquiry: the true times of the occurrences `E`, and the unknown re-grading
`g ∈ G` that the clock applies to them.  One regrading is common to all occurrences and to the whole history, it
is read exactly, and the true times are unconstrained.  So this leaves out clocks calibrated independently for each
source or component, coarse or window-averaged readings, clocks known on only part of a history, and partial
calibration; `translations` and `affine` also leave out a rate that varies in time. -/
def cases (G : Set (T ≃ T)) : Set ((E → T) × (T ≃ T)) := {p | p.2 ∈ G}

/-- What the clock shows. -/
def reading (p : (E → T) × (T ≃ T)) : E → T := p.2 ∘ p.1

/-- The claim `Q` about true times is invariant under the admissible re-gradings. -/
def Invariant (G : Set (T ≃ T)) (Q : (E → T) → A) : Prop := ∀ t, ∀ g ∈ G, Q (g ∘ t) = Q t

/-- **A clock settles exactly the claims invariant under its admissible re-gradings.**  Only the identity
is needed, and only for "settled ⇒ invariant": invariance alone gives settling, because `g ∘ t = g' ∘ t'`
forces `Q t = Q (g ∘ t) = Q (g' ∘ t') = Q t'`.  The identity cannot be dropped: a clock known to run exactly one unit
ahead settles dates (`Counterexamples.date_settled_ahead`), which are not invariant. -/
theorem settled_iff_invariant (G : Set (T ≃ T)) (h1 : Equiv.refl T ∈ G) (Q : (E → T) → A) [Nonempty A] :
    (∃ Q' : (E → T) → A, SuffOn (cases G) (fun p => Q p.1) reading Q') ↔ Invariant G Q := by
  constructor
  · rintro ⟨Q', hQ⟩ t g hg
    have e1 := hQ (t, g) hg
    have e2 := hQ (g ∘ t, Equiv.refl T) h1
    simp only [reading] at e1 e2
    rw [e2, e1]; rfl
  · intro hinv
    classical
    refine ⟨fun c => if h : ∃ p ∈ cases G, reading p = c then Q (Classical.choose h).1
      else Classical.arbitrary A, fun p hp => ?_⟩
    have h : ∃ p' ∈ cases G, reading p' = reading p := ⟨p, hp, rfl⟩
    simp only [dif_pos h]
    obtain ⟨hp', he⟩ := Classical.choose_spec h
    -- `Q p'.1 = Q (p'.2 ∘ p'.1) = Q (p.2 ∘ p.1) = Q p.1`
    symm
    calc Q (Classical.choose h).1 = Q ((Classical.choose h).2 ∘ (Classical.choose h).1) :=
          (hinv _ _ hp').symm
      _ = Q (p.2 ∘ p.1) := congrArg Q he
      _ = Q p.1 := hinv _ _ hp

/-! ## Four clock suppositions

Translations and delays need a commutative group `T`; affine maps and ratios an ordered field `K`; order a linear
order.  The real line is one case of each. -/

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Unknown origin: translations. -/
def translations [Add T] : Set (T ≃ T) := {g | ∃ c, ∀ x, g x = x + c}

/-- Unknown origin and rate: increasing affine maps. -/
def affine : Set (K ≃ K) := {g | ∃ a b, 0 < a ∧ ∀ x, g x = a * x + b}

/-- Only order: strictly increasing bijections. -/
def orderOnly [Preorder T] : Set (T ≃ T) := {g | StrictMono g}

theorem translations_closed [AddCommGroup T] : ∀ g ∈ translations (T := T), ∀ g' ∈ translations,
    g.trans g'.symm ∈ translations := by
  rintro g ⟨c, hc⟩ g' ⟨c', hc'⟩
  refine ⟨c - c', fun x => ?_⟩
  simp only [Equiv.trans_apply]
  have : g'.symm (g x) = g x - c' := by
    apply g'.injective; rw [Equiv.apply_symm_apply, hc']; abel
  rw [this, hc]; abel

theorem affine_closed : ∀ g ∈ affine (K := K), ∀ g' ∈ affine, g.trans g'.symm ∈ affine := by
  rintro g ⟨a, b, ha, hg⟩ g' ⟨a', b', ha', hg'⟩
  refine ⟨a / a', (b - b') / a', div_pos ha ha', fun x => ?_⟩
  simp only [Equiv.trans_apply]
  have : g'.symm (g x) = (g x - b') / a' := by
    apply g'.injective; rw [Equiv.apply_symm_apply, hg']; field_simp; ring
  rw [this, hg]; field_simp; ring

theorem orderOnly_closed [LinearOrder T] : ∀ g ∈ orderOnly (T := T), ∀ g' ∈ orderOnly, g.trans g'.symm ∈ orderOnly := by
  intro g hg g' hg' x y hxy
  simp only [Equiv.trans_apply]
  have h := hg hxy
  by_contra hle
  push Not at hle
  have := hg'.monotone hle
  simp only [Equiv.apply_symm_apply] at this
  exact absurd h (not_lt.2 this)

theorem refl_mem_translations [AddCommGroup T] : Equiv.refl T ∈ translations := ⟨0, fun x => by simp⟩
theorem refl_mem_affine : Equiv.refl K ∈ affine := ⟨1, 0, one_pos, fun x => by simp⟩
theorem refl_mem_orderOnly [Preorder T] : Equiv.refl T ∈ orderOnly := strictMono_id

/-- Translation by `c`. -/
def shift [AddCommGroup T] (c : T) : T ≃ T := ⟨fun x => x + c, fun x => x - c, fun x => by simp, fun x => by simp⟩

/-- Scaling by `2`. -/
noncomputable def double : K ≃ K := ⟨fun x => 2 * x, fun x => x / 2, fun x => by simp, fun x => by field_simp⟩

/-- A kinked re-grading: identity on the negatives, doubling on the positives.  Strictly increasing,
not affine. -/
noncomputable def kink : K ≃ K where
  toFun x := if x ≤ 0 then x else 2 * x
  invFun x := if x ≤ 0 then x else x / 2
  left_inv x := by
    by_cases h : x ≤ 0
    · simp [h]
    · have : ¬ 2 * x ≤ 0 := by linarith
      simp [h, this]
  right_inv x := by
    by_cases h : x ≤ 0
    · simp [h]
    · have : ¬ x / 2 ≤ 0 := by
        push Not at h ⊢; positivity
      simp [h, this]; ring

theorem kink_strictMono : StrictMono (kink (K := K)) := by
  intro x y hxy
  show (if x ≤ 0 then x else 2 * x) < (if y ≤ 0 then y else 2 * y)
  split_ifs <;> linarith

/-- Two or three occurrences to be dated. -/
abbrev E3 := Fin 3

/-- The delay from occurrence `0` to occurrence `1`. -/
def delay [Sub T] (t : E3 → T) : T := t 1 - t 0

/-- The date of occurrence `0`.  Like `delay`, `ratio` and `before`, it presupposes interpreted times and dates.  With
an unknown calibration of an interpreted calendar it has a field of possible dates.  A record with relative clauses only
and no calendar interpretation supplies no such question: asking it for a date is declined for want of a meaning, not
answered by every date (compare `Cascade.Supply.missing_not_union`).  Likewise "at the same time" across two sources
has no meaning until an alignment of their times is supplied. -/
def date (t : E3 → T) : T := t 0

/-- The ratio of the second interval to the first, by Lean's total division: it is `0` when `t 1 = t 0`.  Reading it
as a physical ratio of durations also presupposes `t 1 ≠ t 0`. -/
noncomputable def ratio (t : E3 → K) : K := (t 2 - t 1) / (t 1 - t 0)

/-- Did occurrence `0` precede occurrence `1`? -/
noncomputable def before [LinearOrder T] (t : E3 → T) : Bool := decide (t 0 < t 1)

/-- **An unknown origin settles delays** … -/
theorem delay_invariant [AddCommGroup T] : Invariant translations (delay (T := T)) := by
  rintro t g ⟨c, hc⟩
  simp only [delay, Function.comp, hc]; abel

/-- … **and no dates.** -/
theorem date_not_invariant [AddCommGroup T] [Nontrivial T] : ¬ Invariant translations (date (T := T)) := by
  intro h
  obtain ⟨c, hc⟩ := exists_ne (0 : T)
  have := h (fun _ => 0) (shift c) ⟨c, fun x => rfl⟩
  simp [date, shift, hc] at this

omit [IsStrictOrderedRing K] in
/-- **An unknown origin and rate settle ratios of durations** … -/
theorem ratio_invariant : Invariant affine (ratio (K := K)) := by
  rintro t g ⟨a, b, ha, hg⟩
  simp only [ratio, Function.comp, hg]
  by_cases h : t 1 - t 0 = 0
  · have h' : a * t 1 + b - (a * t 0 + b) = 0 := by
      have : a * t 1 + b - (a * t 0 + b) = a * (t 1 - t 0) := by ring
      rw [this, h, mul_zero]
    rw [h, h', div_zero, div_zero]
  · have : a * t 1 + b - (a * t 0 + b) = a * (t 1 - t 0) := by ring
    rw [this, show a * t 2 + b - (a * t 1 + b) = a * (t 2 - t 1) by ring, mul_div_mul_left _ _ ha.ne']

/-- … **and no delays.** -/
theorem delay_not_affine_invariant : ¬ Invariant affine (delay (T := K)) := by
  intro h
  have := h (fun i => ((i : ℕ) : K)) double ⟨2, 0, two_pos, fun x => by simp [double]⟩
  simp [delay, double] at this

/-- **Order alone settles before/after** … -/
theorem before_invariant [LinearOrder T] : Invariant orderOnly (before (T := T)) := by
  intro t g hg
  simp only [before, Function.comp_apply, decide_eq_decide]
  exact hg.lt_iff_lt

/-- … **and no ratios** (hence no delays: a delay-invariant re-grading would preserve ratios). -/
theorem ratio_not_order_invariant : ¬ Invariant orderOnly (ratio (K := K)) := by
  intro h
  have := h (fun i => ((i : ℕ) : K) - 1) kink kink_strictMono
  simp only [ratio, Function.comp, kink, Equiv.coe_fn_mk] at this
  norm_num at this

theorem delay_settled_by_relative_dating [AddCommGroup T] :
    ∃ Q', SuffOn (cases translations) (fun p => delay (T := T) p.1) reading Q' :=
  (settled_iff_invariant translations refl_mem_translations delay).2 delay_invariant

theorem date_not_settled_by_relative_dating [AddCommGroup T] [Nontrivial T] :
    ¬ ∃ Q', SuffOn (cases translations) (fun p => date (T := T) p.1) reading Q' := fun h =>
  date_not_invariant ((settled_iff_invariant translations refl_mem_translations date).1 h)

theorem before_settled_by_order [LinearOrder T] :
    ∃ Q', SuffOn (cases orderOnly) (fun p => before (T := T) p.1) reading Q' :=
  (settled_iff_invariant orderOnly refl_mem_orderOnly _).2 before_invariant

theorem ratio_not_settled_by_order :
    ¬ ∃ Q', SuffOn (cases orderOnly) (fun p => ratio (K := K) p.1) reading Q' := fun h =>
  ratio_not_order_invariant ((settled_iff_invariant orderOnly refl_mem_orderOnly _).1 h)

theorem ratio_settled_by_drifting_clock :
    ∃ Q', SuffOn (cases affine) (fun p => ratio (K := K) p.1) reading Q' :=
  (settled_iff_invariant affine refl_mem_affine _).2 ratio_invariant

/-! ## Two clocks agreeing within a tolerance -/

variable [AddCommGroup T] [LinearOrder T]

/-- With readings `r₁` (exact clock) and `r₂` (a clock agreeing within `ε`), the cases are the unknown
offsets `δ`, `|δ| ≤ ε`; the second occurrence was truly at `r₂ - δ`. -/
def offsets (ε : T) : Set T := {δ | |δ| ≤ ε}

/-- Did the first occurrence precede the second? -/
noncomputable def crossBefore (r₁ r₂ : T) (δ : T) : Bool := decide (r₁ < r₂ - δ)

/-- **Across two clocks, order is settled, for `ε ≥ 0`, exactly when `r₂ - r₁ > ε` or
`r₂ - r₁ ≤ -ε`.**  The boundary is
asymmetric because precedence is strict.  At `r₂ - r₁ = -ε` no admitted offset puts the first occurrence before the
second.  At `r₂ - r₁ = ε > 0` the offset `ε` makes them simultaneous and `-ε` puts the first before.  At `ε = 0`
nothing is open. -/
theorem cross_clock_before_field [IsOrderedAddMonoid T] (ε r₁ r₂ : T) (hε : 0 ≤ ε) :
    (r₁ + ε < r₂ → Field (offsets ε) (crossBefore r₁ r₂) = {true}) ∧
    (r₂ + ε ≤ r₁ → Field (offsets ε) (crossBefore r₁ r₂) = {false}) ∧
    (r₂ - ε ≤ r₁ → r₁ < r₂ + ε → Field (offsets ε) (crossBefore r₁ r₂) = {true, false}) := by
  have h0 : (0 : T) ∈ offsets ε := by simp [offsets, hε]
  have bound : ∀ δ ∈ offsets ε, -ε ≤ δ ∧ δ ≤ ε := fun δ hδ => abs_le.1 hδ
  refine ⟨fun h => ?_, fun h => ?_, fun h1 h2 => ?_⟩
  · have key : ∀ δ ∈ offsets ε, crossBefore r₁ r₂ δ = true := fun δ hδ =>
      decide_eq_true (lt_sub_iff_add_lt.2 ((add_le_add_right (bound δ hδ).2 r₁).trans_lt h))
    exact Set.Subset.antisymm (Set.image_subset_iff.2 key) (Set.singleton_subset_iff.2 ⟨0, h0, key 0 h0⟩)
  · have key : ∀ δ ∈ offsets ε, crossBefore r₁ r₂ δ = false := fun δ hδ =>
      decide_eq_false (not_lt.2 (sub_le_iff_le_add.2 (((le_sub_iff_add_le.2 h).trans_eq (sub_eq_add_neg _ _)).trans
        (add_le_add_right (bound δ hδ).1 r₁))))
    exact Set.Subset.antisymm (Set.image_subset_iff.2 key) (Set.singleton_subset_iff.2 ⟨0, h0, key 0 h0⟩)
  · ext b; simp only [Cascade.Answer.Field, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨δ, -, rfl⟩; cases crossBefore r₁ r₂ δ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨-ε, by simp [offsets, abs_neg, abs_of_nonneg hε], by simpa [crossBefore] using h2⟩
      · exact ⟨ε, by simp [offsets, abs_of_nonneg hε], by simpa [crossBefore] using h1⟩

end Cascade.Histories.Time.Clocks
