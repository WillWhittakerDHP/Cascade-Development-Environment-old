import Cascade.Support
import Mathlib.Order.Monotone.Basic

/-!
# When a condition held, was observed and was admitted

A report has three dates: when what it says held, when that was observed, and when the report was admitted.  What an
inquiry could say at a cut depends on which of the last two the cut is applied to (`warranted_at_cuts`), and the dates
of holding and admission do not determine what had been observed (`observation_not_determined`).  Correcting the date
of an observation moves its constraint along the history, so that what a law of persistence gave from the old date
must be derived again; a report of an intervention leaves the old constraint and adds a change
(`redated_or_intervention`).

One record covers a whole class of questions and cuts by one answer: under a law of persistence without interventions,
the answer about a date at a cut depends only on how the cut stands to the dates it is applied to and how the date asked
about stands to the dates of holding (`field_congr_dates`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.ReportDates

open Cascade.Answer

variable {T V : Type} [LinearOrder T]

/-- The condition had the value `val` at `held`; this was observed at `observed` and admitted at `admitted`.  The time
of recording, or of an attempt to answer, may differ from all three. -/
structure DatedReport (T V : Type) where
  held : T
  observed : T
  admitted : T
  val : V

/-- The histories of `B` that agree with the reports of `L` whose date `time` is at most `c`.  With `time := admitted`
these are the reports the inquiry had by `c`, with `time := observed` those of what had been observed by then; which of
the two "warranted at `c`" means is supplied.  A question about the date `t` may be put at one time and answered by an
attempt at another: neither need be `t` or the cut `c`, and only `t` and `c` enter the answer.  An attempt has only what
was admitted by its own time, so with `time := admitted` the cut it reads is no later than the attempt; it may be
earlier. -/
def account (B : Set (T → V)) (time : DatedReport T V → T) (L : Set (DatedReport T V)) (c : T) : Set (T → V) :=
  Support.fam B (fun e h => h e.held = e.val) {e | e ∈ L ∧ time e ≤ c}

/-- Correct the date of a reading that was taken when the condition held.  The report is admitted when it was. -/
def DatedReport.redate (e : DatedReport T V) (t : T) : DatedReport T V := { e with held := t, observed := t }

/-- The law that `true` persists except through a date in `I`. -/
def persists (I : Set T) : Set (T → Bool) :=
  {h | ∀ a b, a ≤ b → (∀ i ∈ I, ¬ (a < i ∧ i ≤ b)) → h a = true → h b = true}

theorem mem_account_singleton {B : Set (T → V)} {time : DatedReport T V → T} {e : DatedReport T V} {c : T}
    {h : T → V} : h ∈ account B time {e} c ↔ h ∈ B ∧ (time e ≤ c → h e.held = e.val) := by
  simp [account, Support.fam]

/-- Between observation and admission, and after admission, about the date the condition held; then about the date it
was observed, without a law and with one. -/
theorem warranted_at_cuts (e : DatedReport T Bool) (h₁ : e.held < e.observed) {c c' : T} (hc : e.observed ≤ c)
    (hc' : c < e.admitted) (h : e.admitted ≤ c') :
    Field (account Set.univ (·.admitted) {e} c) (· e.held) = Set.univ ∧
      Field (account Set.univ (·.observed) {e} c) (· e.held) = {e.val} ∧
      Field (account Set.univ (·.admitted) {e} c') (· e.held) = {e.val} ∧
      Field (account Set.univ (·.admitted) {e} c') (· e.observed) = Set.univ ∧
      (e.val = true → Field (account (persists ∅) (·.admitted) {e} c') (· e.observed) = {true}) := by
  refine ⟨?_, ?_, ?_, ?_, fun hv => ?_⟩ <;> ext b <;>
    simp only [Field.mem_iff, mem_account_singleton, Set.mem_univ, true_and, iff_true, Set.mem_singleton_iff]
  · exact ⟨fun _ => b, fun h => absurd h hc'.not_ge, rfl⟩
  · exact ⟨fun ⟨_, h, e⟩ => e ▸ h hc, fun hb => ⟨fun _ => b, fun _ => hb, rfl⟩⟩
  · exact ⟨fun ⟨_, h', e⟩ => e ▸ h' h, fun hb => ⟨fun _ => b, fun _ => hb, rfl⟩⟩
  · exact ⟨fun t => if t = e.held then e.val else b, by simp, by simp [h₁.ne']⟩
  · exact ⟨fun ⟨g, ⟨hp, h'⟩, e'⟩ => e' ▸ hp _ _ h₁.le (by simp) ((h' h).trans hv),
      fun hb => ⟨fun _ => b, ⟨fun _ _ _ _ h => h, fun _ => hb.trans hv.symm⟩, rfl⟩⟩

theorem observation_not_determined {t c a : T} (ht : t ≤ c) (hc : c < a) :
    let e : DatedReport T Bool := ⟨t, t, a, true⟩
    let e' : DatedReport T Bool := ⟨t, a, a, true⟩
    (∀ B k, account B (·.admitted) {e} k = account B (·.admitted) {e'} k) ∧
      Field (account Set.univ (·.observed) {e} c) (· t) = {true} ∧
      Field (account Set.univ (·.observed) {e'} c) (· t) = Set.univ := by
  refine ⟨fun B k => by ext; simp [mem_account_singleton], ?_, ?_⟩ <;> ext b <;>
    simp only [Field.mem_iff, mem_account_singleton, Set.mem_univ, true_and, iff_true, Set.mem_singleton_iff]
  · exact ⟨fun ⟨_, h, e⟩ => e ▸ h ht, fun hb => ⟨fun _ => b, fun _ => hb, rfl⟩⟩
  · exact ⟨fun _ => b, fun h => absurd h hc.not_ge, rfl⟩

/-- `true` was read at `s`.  First the answer about a later `t`; then the answer once the reading is redated to `s'`,
after `t`, with an admitted history in which nothing changes; then the answer when the reading stands and an intervention at
`s'` is reported, which set `false`. -/
theorem redated_or_intervention {s t s' a c : T} (hs : s ≤ t) (ht : t < s') (hc : a ≤ c) :
    let e : DatedReport T Bool := ⟨s, s, a, true⟩
    let redated := account (persists ∅) (·.admitted) {e.redate s'} c
    let intervened := account (persists {s'} ∩ {h | h s' = false}) (·.admitted) {e} c
    Field (account (persists ∅) (·.admitted) {e} c) (· t) = {true} ∧
      Field redated (· t) = Set.univ ∧ (fun _ => true) ∈ redated ∧
      Field intervened (· t) = {true} ∧ ∀ h ∈ intervened, h s = true ∧ h s' = false := by
  intro e redated intervened
  have hconst (I : Set T) : (fun _ => true) ∈ persists I := fun _ _ _ _ _ => rfl
  have hr : (fun _ => true) ∈ redated := mem_account_singleton.2 ⟨hconst _, fun _ => rfl⟩
  refine ⟨?_, Set.eq_univ_of_forall fun b => ?_, hr, ?_, fun h hh => ?_⟩
  · ext b
    simp only [Field.mem_iff, mem_account_singleton, Set.mem_singleton_iff]
    exact ⟨fun ⟨h, ⟨hp, h'⟩, e'⟩ => e' ▸ hp _ _ hs (by simp) (h' hc),
      fun hb => ⟨_, ⟨hconst _, fun _ => rfl⟩, hb.symm⟩⟩
  · cases b
    · refine ⟨fun x => decide (s' ≤ x), mem_account_singleton.2 ⟨fun x y hxy _ hx => ?_, fun _ => ?_⟩, by simp [ht]⟩
      · simp only [decide_eq_true_eq] at hx ⊢; exact hx.trans hxy
      · simp [e, DatedReport.redate]
    · exact ⟨_, hr, rfl⟩
  · ext b
    simp only [Field.mem_iff, intervened, mem_account_singleton, Set.mem_singleton_iff]
    refine ⟨fun ⟨h, ⟨hp, h'⟩, e'⟩ => e' ▸ hp.1 _ _ hs (by simp [ht]) (h' hc), fun hb =>
      ⟨fun x => decide (x < s'), ⟨⟨fun x y hxy hn hx => ?_, by simp⟩, fun _ => ?_⟩, by simp [ht, hb]⟩⟩
    · simp only [decide_eq_true_eq, Set.mem_singleton_iff, forall_eq] at hx hn ⊢
      exact not_le.1 fun h => hn ⟨hx, h⟩
    · simp [e, hs.trans_lt ht]
  · obtain ⟨hp, h'⟩ := mem_account_singleton.1 hh
    exact ⟨h' hc, hp.2⟩

/-- `B` may be any law kept by every monotone change of dates, skipping included, such as `persists ∅`; a bound on the
rate of change is not such a law. -/
theorem field_congr_dates {B : Set (T → V)} (hB : ∀ h ∈ B, ∀ r : T → T, Monotone r → h ∘ r ∈ B)
    (time : DatedReport T V → T) (L : Set (DatedReport T V)) {c c' t t' : T}
    (hc : ∀ e ∈ L, time e ≤ c ↔ time e ≤ c')
    (ht : ∀ e ∈ L, (t < e.held ↔ t' < e.held) ∧ (e.held < t ↔ e.held < t')) :
    Field (account B time L c) (· t) = Field (account B time L c') (· t') := by
  have key : ∀ {c c' t t' : T}, (∀ e ∈ L, time e ≤ c ↔ time e ≤ c') →
      (∀ e ∈ L, (t < e.held ↔ t' < e.held) ∧ (e.held < t ↔ e.held < t')) →
      Field (account B time L c) (· t) ⊆ Field (account B time L c') (· t') := by
    rintro c c' t t' hc ht _ ⟨h, ⟨hb, hh⟩, rfl⟩
    let r : T → T := fun x => if min t t' ≤ x ∧ x ≤ max t t' then t else x
    refine ⟨h ∘ r, ⟨hB h hb r fun x y hxy => ?_, fun e he => ?_⟩, by simp [r]⟩
    · simp only [r]
      split_ifs <;> grind
    · have := ht e he.1
      have hr : r e.held = e.held := by
        simp only [r]
        split_ifs <;> grind
      simpa [hr] using hh e ⟨he.1, (hc e he.1).2 he.2⟩
  exact (key hc ht).antisymm (key (fun e he => (hc e he).symm) fun e he => ⟨(ht e he).1.symm, (ht e he).2.symm⟩)

end Cascade.Inquiry.Revision.ReportDates
