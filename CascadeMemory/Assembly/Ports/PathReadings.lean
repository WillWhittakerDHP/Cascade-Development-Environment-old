import CascadeMemory.Assembly.Ports.SeriesParallel
import CascadeMemory.DutyAssignment.Services.Division
import CascadeMemory.Records.Determination.LinearReadings

/-!
# What readings on a series path restore, on one occasion and across occasions

Values fall along the nodes of a path, and a reading gives the value at a node on an occasion.  A coupling law between
occasions restores a drop only by joining readings that together bound it.

* If the drops on different occasions are known positive multiples of one another, the supplies being free, a drop is
  determined exactly when its ends are joined by a chain of nodes, each read on one occasion with the next
  (`drop_determined_iff`).
* In a steady state, where values agree across occasions, the nodes read on any of them count together.  Without a
  coupling only those read on the occasion itself do.  The drop between two nodes is then determined exactly when both
  are among those that count (`drop_determined_iff_read`).

Both hold at values that fall strictly along a path of finitely many nodes.  For any other homogeneous linear coupling of
finitely many nonnegative rational unknowns, for instance drops that depend on a known flow by a different power in each
segment, let the readings include the coupling equations.  A share is then determined exactly when it agrees with a
combination of them on the unknowns that can be nonzero (`Records.Determination.reading_determines_at_iff`), and
`Records.Determination.le_of_reading_iff` gives its sharp bounds.

That one segment loses more than a nonnegative limit is established, or settled whatever the readings turn out to be, only
by reading both its ends (`loss_located_iff`, `loss_decided_iff`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports.PathReadings

open Relation DutyAssignment.Services.Division SeriesParallel

variable {T N : Type} [LinearOrder N] {a b : N} {ℓ : ℝ}

/-- The drops on occasion `t` are to those on occasion `s` as `c t` to `c s`.  The supplies are not related. -/
def ProportionalDrops (c : T → ℝ) (x : T → N → ℝ) : Prop :=
  ∀ s t a b, c s * (x t a - x t b) = c t * (x s a - x s b)

theorem drop_determined_iff [Finite N] {c : T → ℝ} (hc : ∀ t, 0 < c t) {x : T → N → ℝ} (hx : ProportionalDrops c x)
    (hs : ∀ t, StrictAnti (x t)) (M : T → Set N) (t : T) :
    (∀ y : T → N → ℝ, (∀ s, Antitone (y s)) → ProportionalDrops c y → (∀ s, ∀ k ∈ M s, y s k = x s k) →
        y t a - y t b = x t a - x t b) ↔
      ReflTransGen (fun k l => ∃ s, k ∈ M s ∧ l ∈ M s) a b := by
  classical
  constructor
  · intro h
    by_contra hab
    let C : N → ℝ := fun k => if ReflTransGen (fun k l => ∃ s, k ∈ M s ∧ l ∈ M s) a k then 1 else 0
    have hC (k : N) : 0 ≤ C k ∧ C k ≤ 1 := by dsimp only [C]; split_ifs <;> norm_num
    -- raise the nodes joined to `a`, and correct the supply on the occasions that read one of them
    obtain ⟨ε, hε, hgap⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ k l, k < l → ε * c t ≤ x t k - x t l := by
      cases isEmpty_or_nonempty {p : N × N // p.1 < p.2} with
      | inl e => exact ⟨1, one_pos, fun k l hkl => (e.false ⟨(k, l), hkl⟩).elim⟩
      | inr _ =>
        obtain ⟨p, hp⟩ := Finite.exists_min fun p : {p : N × N // p.1 < p.2} => x t p.1.1 - x t p.1.2
        exact ⟨(x t p.1.1 - x t p.1.2) / c t, div_pos (sub_pos.2 (hs t p.2)) (hc t),
          fun k l hkl => (div_mul_cancel₀ _ (hc t).ne').trans_le (hp ⟨(k, l), hkl⟩)⟩
    have := h (fun s k => x s k + c s * ε * (C k - if ∃ l ∈ M s, C l = 1 then 1 else 0)) (fun s k l hkl => ?_)
      (fun s s' k l => by linear_combination hx s s' k l) fun s k hk => ?_
    · have ha : C a = 1 := if_pos .refl
      have hb : C b = 0 := if_neg hab
      rw [ha, hb] at this
      have := mul_pos (hc t) hε
      linarith
    · rcases hkl.eq_or_lt with rfl | hkl
      · exact le_rfl
      have h1 : c s * (ε * c t) ≤ c t * (x s k - x s l) := by
        rw [hx t s k l]; exact mul_le_mul_of_nonneg_left (hgap k l hkl) (hc s).le
      have h2 : c s * ε ≤ x s k - x s l := le_of_mul_le_mul_left (by linarith) (hc t)
      have h3 := mul_pos (hc s) hε
      dsimp only
      nlinarith [hC k, hC l]
    · suffices C k = if ∃ l ∈ M s, C l = 1 then 1 else 0 by simp [this]
      split_ifs with hl
      · obtain ⟨l, hl, e⟩ := hl
        have : ReflTransGen (fun k l => ∃ s, k ∈ M s ∧ l ∈ M s) a l := by by_contra h; simp [C, h] at e
        exact if_pos (this.tail ⟨s, hl, hk⟩)
      · exact if_neg fun h => hl ⟨k, hk, if_pos h⟩
  · intro h y _ hy hM
    induction h with
    | refl => simp
    | @tail k l _ hkl ih =>
      obtain ⟨s, hk, hl⟩ := hkl
      have := hy s t k l
      rw [hM s k hk, hM s l hl, ← hx s t k l] at this
      linarith [mul_left_cancel₀ (hc s).ne' this]

theorem drop_determined_iff_read [Finite N] {x : N → ℝ} (hx : StrictAnti x) (M : Set N) :
    (∀ y : N → ℝ, Antitone y → (∀ k ∈ M, y k = x k) → y a - y b = x a - x b) ↔ a = b ∨ a ∈ M ∧ b ∈ M := by
  have := drop_determined_iff (a := a) (b := b) (c := fun _ : Unit => 1) (fun _ => one_pos) (x := fun _ => x)
    (fun _ _ _ _ => rfl) (fun _ => hx) (fun _ => M) ()
  refine ⟨fun h => ?_, ?_⟩
  · have h := this.1 fun y hy _ hM => h _ (hy ()) (hM ())
    rcases h.cases_head with e | ⟨_, ⟨_, ha, _⟩, _⟩
    · exact .inl e
    rcases h.cases_tail with e | ⟨_, _, _, _, hb⟩
    exacts [.inl e.symm, .inr ⟨ha, hb⟩]
  · rintro (rfl | ⟨ha, hb⟩) y - hM
    · simp
    · rw [hM a ha, hM b hb]

/-- The duty of a segment `(a, b)` is to lose at most `ℓ`, and the evidence is the readings at `M` on one occasion, or on
all occasions of a steady state. -/
theorem loss_located_iff (hab : a ⋖ b) (hℓ : 0 ≤ ℓ) {x : N → ℝ} (hx : Antitone x) (M : Set N) :
    LocatedTo {y : N → ℝ | Antitone y ∧ ∀ k ∈ M, y k = x k} (fun e : N × N => {y | y e.1 - y e.2 ≤ ℓ}) {(a, b)} ↔
      a ∈ M ∧ b ∈ M ∧ ℓ < x a - x b := by
  simp only [LocatedTo, Set.mem_setOf_eq, Set.mem_singleton_iff, exists_eq_left, not_le, and_imp]
  have ne (k n : N) (v : ℝ) (hn : n ∉ M) (hk : k ∈ M) : Function.update x n v k = x k :=
    Function.update_of_ne (ne_of_mem_of_not_mem hk hn) _ _
  refine ⟨fun h => ⟨?_, ?_, h x hx fun _ _ => rfl⟩, fun ⟨ha, hb, h⟩ y _ hM => by rwa [hM a ha, hM b hb]⟩ <;>
    by_contra hn
  · have := h (Function.update x a (x b)) (fun k l hkl => ?_) fun k => ne k a _ hn
    · simp [hab.ne', hℓ.not_gt] at this
    simp only [Function.update_apply]
    split_ifs with h1 h2 h2
    exacts [le_rfl, (hx hab.le).trans (hx (h1 ▸ hkl)), hx (hab.ge_of_gt (h2 ▸ hkl.lt_of_ne (by grind))), hx hkl]
  · have := h (Function.update x b (x a)) (fun k l hkl => ?_) fun k => ne k b _ hn
    · simp [hab.ne, hℓ.not_gt] at this
    simp only [Function.update_apply]
    split_ifs with h1 h2 h2
    exacts [le_rfl, hx (hab.le_of_lt (h1 ▸ hkl.lt_of_ne (by grind))), (hx (h2 ▸ hkl)).trans (hx hab.le), hx hkl]

/-- Whether a segment loses more than `ℓ` is settled whatever the readings exactly when both its ends are read.  The
least set of readings that settles this for several segments is therefore the set of their ends, and it is a cheapest one
whatever nonnegative costs the nodes have. -/
theorem loss_decided_iff (hab : a ⋖ b) (hℓ : 0 ≤ ℓ) (M : Set N) :
    (∀ x y : N → ℝ, Antitone x → Antitone y → (∀ k ∈ M, y k = x k) → ℓ < x a - x b → ℓ < y a - y b) ↔
      a ∈ M ∧ b ∈ M := by
  refine ⟨fun h => ?_, fun ⟨ha, hb⟩ x y _ _ hM hx => by rwa [hM a ha, hM b hb]⟩
  let x : N → ℝ := fun k => if k ≤ a then ℓ + 1 else 0
  have hx : Antitone x := fun k l hkl => by
    dsimp only [x]; split_ifs with h1 h2 h2 <;> first | exact absurd (hkl.trans h1) h2 | linarith
  have := (loss_located_iff hab hℓ hx M).1 fun y hy =>
    ⟨_, rfl, not_le.2 (h x y hx hy.1 hy.2 (by simp [x, hab.lt.not_ge]))⟩
  exact ⟨this.1, this.2.1⟩

/-- That the supply is low is known only by reading it: `a` is the inlet. -/
theorem supply_low_iff (ha : IsBot a) {s : ℝ} {x : N → ℝ} (hx : Antitone x) (M : Set N) :
    (∀ y : N → ℝ, Antitone y → (∀ k ∈ M, y k = x k) → y a < s) ↔ a ∈ M ∧ x a < s := by
  refine ⟨fun h => ⟨?_, h x hx fun _ _ => rfl⟩, fun ⟨ha, h⟩ y _ hM => by rwa [hM a ha]⟩
  by_contra hn
  have := h (Function.update x a (max (x a) s)) (fun k l hkl => ?_)
    fun k hk => Function.update_of_ne (ne_of_mem_of_not_mem hk hn) _ _
  · simp at this
  simp only [Function.update_apply]
  split_ifs with h1 h2 h2
  exacts [le_rfl, absurd (le_antisymm (h1 ▸ hkl) (ha k)) h2, (hx (ha l)).trans (le_max_left _ _), hx hkl]

/-- Without `0 ≤ d` a segment's share of a block total is unbounded; with it the share is bounded
(`SeriesParallel.share_iff`). -/
theorem share_unbounded {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j) (S s : ℝ) :
    ∃ d : ι → ℝ, ∑ k, d k = S ∧ d i = s :=
  ⟨Pi.single i s + Pi.single j (S - s), by simp [Finset.sum_add_distrib], by simp [hij]⟩

theorem downstream_append_le (p : ℝ) (ds : List ℝ) {ds' : List ℝ} (h : ∀ d ∈ ds', 0 ≤ d) :
    downstream p (ds ++ ds') ≤ downstream p ds := by
  simp only [downstream_eq, List.sum_append]
  linarith [List.sum_nonneg h]

/-- A shortfall below a requirement passes downstream (`downstream_append_le`) and not upstream. -/
theorem shortfall_not_upstream : downstream 40 ([10] ++ [15]) < 20 ∧ ¬ downstream 40 [10] < 20 := by
  norm_num [downstream_eq]

/-- `F a b` is what `a` feeds to `b`.  Whether it meets a requirement is not a function of the relation "feeds", hence of
no lift of that relation to wholes (`Organization.Lift`); the quantity delivered is needed. -/
theorem requirement_not_from_relation {A B : Type} [Nonempty A] [Nonempty B] {r : ℝ} (hr : 0 < r) :
    ¬ ∃ G : (A → B → Prop) → A → B → Prop, ∀ F : A → B → ℝ, ∀ a b, r ≤ F a b ↔ G (fun a b => 0 < F a b) a b := by
  rintro ⟨G, hG⟩
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  have h1 := hG (fun _ _ => r) a b
  have h2 := hG (fun _ _ => r / 2) a b
  simp only [hr, half_pos hr, le_refl, true_iff] at h1 h2
  linarith [h2.2 h1]

end Cascade.Assembly.Ports.PathReadings
