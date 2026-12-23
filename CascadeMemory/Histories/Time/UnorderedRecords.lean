import CascadeMemory.Histories.Time.QuestionScopes
import Pinned.BookIIIPreparation.BookIII.History.Log
import Mathlib.Data.Set.Card

/-!
# Durations from records that leave occurrences at one instant unordered

Occurrences act on a state by `g`, and nothing else moves it.  The stamped occurrences `s`, without the order of those
that share a stamp, leave open the histories whose log is in `orders s`.  A record `R` of the log settles every duration
exactly when it settles the state between stamps (`record_settles_durations_iff`).  So `s` alone settles them exactly
when every order gives the same states there (`R` constant), and a record that does must take at least as many values as
there are courses of states (`courses_le_of_settles`), a bound met by the record of the course itself.  For
occurrences all at one instant before the end, the courses are as many as the states that the orders can leave
(`encard_courses_at_instant`): `n` occurrences that each set the state to a different value need `n` values of the record.
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

open ASIMath ASIMath.Inquiry Cascade.History

variable {A O K : Type*} (g : O → A → A) (β : A) {a c : ℝ} {s : Multiset (ℝ × O)}

/-- The logs with the stamped occurrences `s`: ordered by stamp, and in any order at one stamp. -/
def orders (s : Multiset (ℝ × O)) : Set (List (ℝ × O)) := {l | (l : Multiset (ℝ × O)) = s ∧ l.Pairwise (·.1 ≤ ·.1)}

/-- The states at the times of the window that are no stamp. -/
noncomputable def course (a c : ℝ) (s : Multiset (ℝ × O)) (l : List (ℝ × O))
    (t : {t // a < t ∧ t < c ∧ ∀ e ∈ s, e.1 ≠ t}) : A :=
  after g β l t

theorem exists_hist_of_log (l : List (ℝ × O)) : ∀ {a : ℝ} (β : A), a ≤ c → l.Pairwise (·.1 ≤ ·.1) →
    (∀ e ∈ l, a ≤ e.1 ∧ e.1 ≤ c) → ∃ (y : A) (h : Hist (steady A) (fun o u w => w = g o u) a c β y), h.ops = l := by
  induction l with
  | nil => exact fun β hac _ _ => ⟨β, .seg (fun _ => β) hac (fun _ _ _ => rfl) rfl (.done c β trivial), rfl⟩
  | cons e l ih =>
    intro a β _ hl hb
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
    obtain ⟨h3, h4⟩ := hb e List.mem_cons_self
    obtain ⟨y, h, rfl⟩ := ih (g e.2 β) h4 h2 fun e' he' => ⟨h1 e' he', (hb e' (List.mem_cons_of_mem _ he')).2⟩
    exact ⟨y, .seg (fun _ => β) h3 (fun _ _ _ => rfl) rfl (.evt e.2 rfl h), rfl⟩

theorem record_settles_durations_iff (hac : a ≤ c) (hs : ∀ e ∈ s, a ≤ e.1 ∧ e.1 ≤ c) (R : List (ℝ × O) → K) :
    (∀ (y y' : A) (h : Hist (steady A) (fun o u w => w = g o u) a c β y)
        (h' : Hist (steady A) (fun o u w => w = g o u) a c β y'), h.ops ∈ orders s → h'.ops ∈ orders s →
        R h.ops = R h'.ops → ∀ P u e d, h.TimeIn P u e d ↔ h'.TimeIn P u e d) ↔
      ∀ l ∈ orders s, ∀ l' ∈ orders s, R l = R l' → course g β a c s l = course g β a c s l' := by
  have kept {y} (h : Hist (steady A) (fun o u w => w = g o u) a c β y) : KeptOnSegments id h :=
    keptOnSegments_of_constant (fun hp => hp) id h
  have stamp {y} {h : Hist (steady A) (fun o u w => w = g o u) a c β y} (hh : h.ops ∈ orders s) (t : ℝ) :
      h.StepAt t ↔ ∃ e ∈ s, e.1 = t := by
    rw [stepAt_iff_stamp]
    simp only [← hh.1, Multiset.mem_coe]
  constructor
  · intro H l hl l' hl' hR
    obtain ⟨y, h, rfl⟩ := exists_hist_of_log g l β hac hl.2 fun e he => hs e (hl.1 ▸ he)
    obtain ⟨y', h', rfl⟩ := exists_hist_of_log g l' β hac hl'.2 fun e he => hs e (hl'.1 ▸ he)
    funext ⟨t, h1, h2, h3⟩
    exact after_eq_of_timeIn_iff id g (fun _ _ _ e => e) h h' (kept h) (kept h') (fun P => H y y' h h' hl hl' hR P)
      t h1 h2 (fun hn => let ⟨e, he, e'⟩ := (stamp hl t).1 hn; h3 e he e')
      fun hn => let ⟨e, he, e'⟩ := (stamp hl' t).1 hn; h3 e he e'
  · intro H y y' h h' hh hh' hR P u e d
    exact timeIn_iff_of_after_eq id g (fun _ _ _ e => e) h h' (kept h) (kept h') (fun t h1 h2 hn _ =>
      congrFun (H _ hh _ hh' hR) ⟨t, h1, h2, fun e he e' => hn ((stamp hh t).2 ⟨e, he, e'⟩)⟩) P

theorem courses_le_of_settles (R : List (ℝ × O) → K)
    (H : ∀ l ∈ orders s, ∀ l' ∈ orders s, R l = R l' → course g β a c s l = course g β a c s l') :
    (course g β a c s '' orders s).encard ≤ (R '' orders s).encard := by
  choose! f hf hR using fun k (hk : k ∈ R '' orders s) => hk
  refine (Set.encard_le_encard ?_).trans (Set.encard_image_le (course g β a c s ∘ f) _)
  rintro _ ⟨l, hl, rfl⟩
  have hk := Set.mem_image_of_mem R hl
  exact ⟨R l, hk, H _ (hf _ hk) _ hl (hR _ hk)⟩

theorem encard_courses_at_instant {b : ℝ} (hab : a ≤ b) (hbc : b < c) (m : Multiset O) :
    (course g β a c (m.map (b, ·)) '' orders (m.map (b, ·))).encard =
      {y | ∃ l : List O, (l : Multiset O) = m ∧ l.foldl (fun x o => g o x) β = y}.encard := by
  have val (l : List O) (t : ℝ) :
      after g β (l.map (b, ·)) t = if b ≤ t then l.foldl (fun x o => g o x) β else β := by
    rw [after_eq_foldl]
    split_ifs with h <;> simp [h, List.filter_map, Function.comp_def, List.foldl_map]
  let F : A → {t // a < t ∧ t < c ∧ ∀ e ∈ m.map (b, ·), e.1 ≠ t} → A := fun y t => if b ≤ t.1 then y else β
  have hF : F.Injective := fun y y' e => by
    obtain ⟨t, h1, h2⟩ := exists_between hbc
    have := congrFun e ⟨t, hab.trans_lt h1, h2, by simp [h1.ne]⟩
    simpa [F, h1.le] using this
  rw [← hF.encard_image]
  congr 1
  ext p
  constructor
  · rintro ⟨l, ⟨h1, -⟩, rfl⟩
    have e : l = (l.map Prod.snd).map (b, ·) := by
      rw [List.map_map]
      refine (List.map_id l).symm.trans (List.map_congr_left fun x hx => ?_)
      obtain ⟨o, -, rfl⟩ := Multiset.mem_map.1 (h1 ▸ Multiset.mem_coe.2 hx)
      rfl
    refine ⟨_, ⟨l.map Prod.snd, ?_, rfl⟩, ?_⟩
    · rw [← Multiset.map_coe, h1, Multiset.map_map]
      simp
    · funext t
      rw [course, e, val]
      simp [F, Function.comp_def]
  · rintro ⟨_, ⟨l, rfl, rfl⟩, rfl⟩
    refine ⟨l.map (b, ·), ⟨by simp, ?_⟩, funext fun t => val l t⟩
    exact List.pairwise_map.2 (List.pairwise_of_forall fun _ _ => le_rfl)

end Cascade.Histories.Time
