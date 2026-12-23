import CascadeMemory.Excursion.Hiding.TrapHorizons

/-!
# Which trap depths a list of readings distinguishes

A trap of unknown depth loses water step by step and is read as dry or wet at the dates of `N`.  With unit loss and
exact readings the horizon `h` leaves `h + 2` classes of depths.  When each step may lose any amount from `l` to `u`,
two depths `d ≤ e` never give the same exact readings exactly when at some date of `N` depth `d` is certainly dry and
depth `e` certainly wet.  For any law under which a dry trap stays dry, and which lets every depth go on, one-sided
errors never force a difference: if a wet trap may read dry, two depths have the same possible readings at finitely many
dates exactly when at each date either both or neither can still be wet, and if a dry trap may read wet, exactly when at
each date either both or neither can already be dry.  If both errors may occur at any date, every reading is possible.

That a physical trap follows such a law is a premise about it, which nothing here supplies.
-/

set_option autoImplicit false

namespace Cascade.Excursion.Hiding.TrapReadings

open Interfaces.Examples.EvaporatingTrap Withdrawal.Ledgers.EntryLedger TrapHorizons

theorem horizon_classes (h : ℕ) :
    (∀ d e, (∀ w : List Unit, w.length ≤ h → passes (runOps evaporate d w) = passes (runOps evaporate e w)) ↔
        min d (h + 1) = min e (h + 1)) ∧
      (Set.range fun d (w : {w : List Unit // w.length ≤ h}) => passes (runOps evaporate d w.1)).ncard = h + 2 := by
  have key : ∀ d e, (∀ w : List Unit, w.length ≤ h →
      passes (runOps evaporate d w) = passes (runOps evaporate e w)) ↔ min d (h + 1) = min e (h + 1) := by
    refine fun d e => Iff.trans ⟨fun H n hn => H _ (by simpa using hn), fun H w hw => ?_⟩
      ((trap_horizon_iff h d e).trans (by omega))
    rw [List.eq_replicate_of_mem (a := ()) (l := w) fun _ _ => rfl]
    exact H _ hw
  refine ⟨key, ?_⟩
  have hr : (Set.range fun d (w : {w : List Unit // w.length ≤ h}) => passes (runOps evaporate d w.1)) =
      (fun d (w : {w : List Unit // w.length ≤ h}) => passes (runOps evaporate d w.1)) '' Set.Iic (h + 1) :=
    subset_antisymm (Set.range_subset_iff.2 fun d => ⟨min d (h + 1), Set.mem_Iic.2 (min_le_right ..), funext fun w =>
      (key _ _).2 (by omega) w.1 w.2⟩) (Set.image_subset_range ..)
  rw [hr, Set.InjOn.ncard_image, Set.ncard_eq_toFinset_card']
  · simp
  · intro d hd e he hde
    have := (key d e).1 fun w hw => congrFun hde ⟨w, hw⟩
    simp only [Set.mem_Iic] at hd he
    omega

/-- The depths at the successive dates, starting from `d`, when `R` says which depth may follow which. -/
def Course (R : ℕ → ℕ → Prop) (d : ℕ) (c : ℕ → ℕ) : Prop := c 0 = d ∧ ∀ n, R (c n) (c (n + 1))

/-- One step loses some amount from `l` to `u`, as far as there is water. -/
def Loses (l u d d' : ℕ) : Prop := ∃ a, l ≤ a ∧ a ≤ u ∧ d' = d - a

theorem Course.dry {R : ℕ → ℕ → Prop} (h0 : ∀ m, R 0 m → m = 0) {d : ℕ} {c : ℕ → ℕ} (hc : Course R d c)
    {m n : ℕ} (hm : c m = 0) (hmn : m ≤ n) : c n = 0 := by
  induction n, hmn using Nat.le_induction with
  | base => exact hm
  | succ n _ ih => exact h0 _ (ih ▸ hc.2 n)

theorem Course.bounds {l u d : ℕ} {c : ℕ → ℕ} (hc : Course (Loses l u) d c) (n : ℕ) :
    d ≤ c n + n * u ∧ c n ≤ d - n * l := by
  induction n with
  | zero => simp [hc.1]
  | succ n ih =>
    obtain ⟨a, h1, h2, h3⟩ := hc.2 n
    rw [h3, Nat.succ_mul, Nat.succ_mul]
    omega

theorem course_const {l u a : ℕ} (h1 : l ≤ a) (h2 : a ≤ u) (d : ℕ) : Course (Loses l u) d fun n => d - n * a :=
  ⟨by simp, fun n => ⟨a, h1, h2, by simp only [Nat.succ_mul]; omega⟩⟩

theorem first_dry_iff {l u : ℕ} (hlu : l ≤ u) (d t : ℕ) :
    (∃ c, Course (Loses l u) d c ∧ ∀ n, c n = 0 ↔ t ≤ n) ↔ d ≤ t * u ∧ ∀ m < t, m * l < d := by
  constructor
  · rintro ⟨c, hc, h⟩
    have := hc.bounds t
    rw [(h t).2 le_rfl] at this
    refine ⟨by omega, fun m hm => ?_⟩
    have := hc.bounds m
    have := mt (h m).1 (by omega)
    omega
  · rintro ⟨h1, h2⟩
    induction t generalizing d with
    | zero => exact ⟨_, course_const le_rfl hlu d, by simp_all⟩
    | succ t ih =>
      have h0 := h2 0 (by omega)
      have ht := h2 t (by omega)
      rw [Nat.succ_mul] at h1
      have hlu' := Nat.mul_le_mul_left t hlu
      obtain ⟨a, ha1, ha2, ha3, ha4⟩ : ∃ a, l ≤ a ∧ a ≤ u ∧ d - a ≤ t * u ∧ ∀ m < t, m * l < d - a := by
        refine ⟨max l (d - t * u), le_max_left .., by omega, by omega, fun m hm => ?_⟩
        have h3 := Nat.mul_le_mul_right l (Nat.succ_le_of_lt hm)
        rw [Nat.succ_mul] at h3
        have h4 : d - t * u = 0 ∨ m * l < t * u := by
          rcases Nat.eq_zero_or_pos u with rfl | hu
          · omega
          · exact .inr ((Nat.mul_le_mul_left m hlu).trans_lt (Nat.mul_lt_mul_of_pos_right hm hu))
        omega
      obtain ⟨c, ⟨hc0, hc⟩, h⟩ := ih (d - a) ha3 ha4
      refine ⟨fun n => n.casesOn d c, ⟨rfl, fun n => ?_⟩, fun n => ?_⟩
      · cases n with
        | zero => exact ⟨a, ha1, ha2, hc0⟩
        | succ n => exact hc n
      · cases n with
        | zero => simp; omega
        | succ n => simp [h]

theorem always_distinguished_iff {l u : ℕ} (hlu : l ≤ u) {d e : ℕ} (hde : d ≤ e) (N : Set ℕ) :
    (¬ ∃ c c', Course (Loses l u) d c ∧ Course (Loses l u) e c' ∧ ∀ n ∈ N, c n = 0 ↔ c' n = 0) ↔
      ∃ n ∈ N, d ≤ n * l ∧ n * u < e := by
  constructor
  · intro h
    by_contra hN
    push Not at hN
    by_cases hx : ∃ n, n * l < d ∧ e ≤ n * u
    · obtain ⟨n, h1, h2⟩ := hx
      classical
      have hex : ∃ n, e ≤ n * u := ⟨n, h2⟩
      have ht : ∀ m < Nat.find hex, m * l < d := fun m hm =>
        (Nat.mul_le_mul_right l (hm.le.trans (Nat.find_min' hex h2))).trans_lt h1
      obtain ⟨c, hc, h3⟩ := (first_dry_iff hlu d _).2 ⟨hde.trans (Nat.find_spec hex), ht⟩
      obtain ⟨c', hc', h4⟩ := (first_dry_iff hlu e _).2 ⟨Nat.find_spec hex, fun m hm => (ht m hm).trans_le hde⟩
      exact h ⟨c, c', hc, hc', fun n _ => (h3 n).trans (h4 n).symm⟩
    · push Not at hx
      refine h ⟨_, _, course_const le_rfl hlu d, course_const hlu le_rfl e, fun n hn => ?_⟩
      have := hN n hn
      have := hx n
      simp only [Nat.sub_eq_zero_iff_le]
      constructor
      · assumption
      · intro h5; by_contra h6; omega
  · rintro ⟨n, hn, h1, h2⟩ ⟨c, c', hc, hc', h⟩
    have := hc.bounds n
    have := hc'.bounds n
    have := (h n hn).1 (by omega)
    omega

/-- `W` is the set of dates that read wet when only a wet trap reads wet (`P` is `· ≠ 0`), and of dates that read dry
when only a dry trap reads dry (`P` is `· = 0`).  The opposite reading then says nothing. -/
theorem same_readings_iff_of_one_sided {R : ℕ → ℕ → Prop} (h0 : ∀ m, R 0 m → m = 0) (hR : ∀ d, ∃ c, Course R d c)
    {P : ℕ → Prop} (hP : P = (· ≠ 0) ∨ P = (· = 0)) (d e : ℕ) (N : Finset ℕ) :
    (∀ W : Set ℕ, (∃ c, Course R d c ∧ ∀ n ∈ N, n ∈ W → P (c n)) ↔ ∃ c, Course R e c ∧ ∀ n ∈ N, n ∈ W → P (c n)) ↔
      ∀ n ∈ N, (∃ c, Course R d c ∧ P (c n)) ↔ ∃ c, Course R e c ∧ P (c n) := by
  classical
  constructor
  · intro h n hn
    have hs : ∀ c : ℕ → ℕ, (∀ m ∈ N, m ∈ ({n} : Set ℕ) → P (c m)) ↔ P (c n) := fun c =>
      ⟨fun H => H n hn rfl, fun H m _ hm => Set.mem_singleton_iff.1 hm ▸ H⟩
    simpa only [hs] using h {n}
  · intro h W
    have key : ∀ d e, (∀ n ∈ N, (∃ c, Course R d c ∧ P (c n)) → ∃ c, Course R e c ∧ P (c n)) →
        (∃ c, Course R d c ∧ ∀ n ∈ N, n ∈ W → P (c n)) → ∃ c, Course R e c ∧ ∀ n ∈ N, n ∈ W → P (c n) := by
      rintro d e h ⟨c, hc, hW⟩
      rcases (N.filter (· ∈ W)).eq_empty_or_nonempty with hS | hS
      · obtain ⟨c', hc'⟩ := hR e
        exact ⟨c', hc', fun n hn hw => absurd (Finset.mem_filter.2 ⟨hn, hw⟩) (hS ▸ Finset.notMem_empty n)⟩
      · obtain ⟨k, hk, hext⟩ : ∃ k ∈ N.filter (· ∈ W), ∀ c, Course R e c → P (c k) →
            ∀ n ∈ N.filter (· ∈ W), P (c n) := by
          rcases hP with rfl | rfl
          · exact ⟨_, Finset.max'_mem _ hS, fun c hc h n hn hz => h (hc.dry h0 hz (Finset.le_max' _ n hn))⟩
          · exact ⟨_, Finset.min'_mem _ hS, fun c hc h n hn => hc.dry h0 h (Finset.min'_le _ n hn)⟩
        have hk' := Finset.mem_filter.1 hk
        obtain ⟨c', hc', h'⟩ := h k hk'.1 ⟨c, hc, hW k hk'.1 hk'.2⟩
        exact ⟨c', hc', fun n hn hw => hext c' hc' h' n (Finset.mem_filter.2 ⟨hn, hw⟩)⟩
    exact ⟨key d e fun n hn => (h n hn).1, key e d fun n hn => (h n hn).2⟩

end Cascade.Excursion.Hiding.TrapReadings
