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

On one occasion or in a steady state, that one segment loses more than a nonnegative limit is established, or settled
whatever the readings turn out to be, only by reading both its ends (`loss_located_iff`, `loss_decided_iff`).  Under a
coupling that is not necessary.  With proportional drops a chain of nodes read together suffices, since it determines the
drop, but a loss can be located without one (`located_without_chain`).  Under any homogeneous linear coupling of finitely
many nonnegative rational unknowns it is located exactly when the sharp lower bound that the readings and the coupling put
on the drop exceeds the limit (`located_iff_lower_bound`).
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

/-- Four nodes, equal drops on two occasions, nodes 0 and 2 read on the one and nodes 1 and 3 on the other.  The first
segment loses at least 6 on both, though no chain of nodes read together joins its ends. -/
theorem located_without_chain (t : Bool) :
    let x : Bool → Fin 4 → ℝ := fun _ => ![11, 4, 1, 0]
    let M : Bool → Set (Fin 4) := fun s => if s then {0, 2} else {1, 3}
    LocatedTo {y : Bool → Fin 4 → ℝ | (∀ s, Antitone (y s)) ∧ ProportionalDrops (fun _ => 1) y ∧
        ∀ s, ∀ k ∈ M s, y s k = x s k} (fun e : Fin 4 × Fin 4 => {y | y t e.1 - y t e.2 ≤ 5}) {(0, 1)} ∧
      (∀ s, StrictAnti (x s)) ∧ ProportionalDrops (fun _ => 1) x ∧
        ¬ ReflTransGen (fun k l => ∃ s, k ∈ M s ∧ l ∈ M s) 0 1 := by
  refine ⟨fun y ⟨h, hp, hM⟩ => ⟨_, rfl, fun hle => ?_⟩, fun _ => ?_, fun _ _ _ _ => rfl, fun h => ?_⟩
  · have h0 := hM true 0 (by simp)
    have h2 := hM true 2 (by simp)
    have h1 := hM false 1 (by simp)
    have h3 := hM false 3 (by simp)
    have h4 := hp true false 1 2
    have h5 := h false (show (2 : Fin 4) ≤ 3 by decide)
    have h6 := hp true t 0 1
    change y t 0 - y t 1 ≤ 5 at hle
    simp at h0 h1 h2 h3 h4 h6
    linarith
  · refine Fin.strictAnti_iff_succ_lt.2 fun i => ?_
    fin_cases i <;> norm_num
  · have (k : Fin 4) (h : ReflTransGen (fun k l => ∃ s : Bool, k ∈ (if s then {0, 2} else {1, 3} : Set (Fin 4)) ∧
        l ∈ (if s then {0, 2} else {1, 3} : Set (Fin 4))) 0 k) : k = 0 ∨ k = 2 := by
      induction h with
      | refl => simp
      | tail _ h ih =>
        obtain ⟨s, h, h'⟩ := h
        cases s <;> rcases ih with rfl | rfl <;> simp_all
    simpa using this 1 h

/-- The unknowns `μ` are the drops and supplies on all occasions, `L` gives the readings and the two sides' differences in
the coupling equations, and `q` selects the drop.  The right side is a lower bound above `ℓ` got by combining the readings,
and `Records.Determination.le_of_reading_iff` at `-q` says that the best such bound is sharp. -/
theorem located_iff_lower_bound {Ω W : Type*} [Fintype Ω] [DecidableEq Ω] [AddCommGroup W] [Module ℚ W]
    (L : (Ω → ℚ) →ₗ[ℚ] W) (q μ₀ : Ω → ℚ) (h₀ : ∀ ω, 0 ≤ μ₀ ω) (ℓ : ℚ) :
    (∀ μ : Ω → ℚ, (∀ ω, 0 ≤ μ ω) → L μ = L μ₀ → ℓ < μ ⬝ᵥ q) ↔
      ∃ g : Module.Dual ℚ W, (∀ ω, g (L (Pi.single ω 1)) ≤ q ω) ∧ ℓ < g (L μ₀) := by
  have sum (μ : Ω → ℚ) : L μ = ∑ ω, μ ω • L (Pi.single ω 1) := by
    conv_lhs => rw [pi_eq_sum_univ' μ, map_sum]
    simp only [map_smul]
  constructor
  · intro h
    -- no nonnegative unknowns with these readings and a slack give the drop the value `ℓ`
    have hn := (Records.Determination.exists_nonneg_combination_iff
      (fun o : Option Ω => o.elim ((0, 1) : W × ℚ) fun ω => (L (Pi.single ω 1), q ω)) (L μ₀, ℓ)).not.1 (by
        rintro ⟨x, hx, e⟩
        simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, Prod.ext_iff, Prod.fst_add, Prod.snd_add,
          Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_zero, zero_add, smul_eq_mul, mul_one] at e
        have := h (fun ω => x (some ω)) (fun _ => hx _) ((sum _).trans e.1)
        have h0 := hx none
        simp only [dotProduct] at this
        linarith [e.2])
    push Not at hn
    obtain ⟨g, hg, hlt⟩ := hn
    have split (w : W) (r : ℚ) : g (w, r) = g (w, 0) + r * g (0, 1) := by
      rw [← smul_eq_mul, ← map_smul, ← map_add]; simp
    have ht : 0 ≤ g (0, 1) := hg none
    have hω (ω) : 0 ≤ g (L (Pi.single ω 1), 0) + q ω * g (0, 1) := split _ _ ▸ hg (some ω)
    rw [split] at hlt
    rcases ht.eq_or_lt with ht | ht
    · -- without the slack the readings `L μ₀` would themselves be impossible
      have : 0 ≤ (g ∘ₗ LinearMap.inl ℚ W ℚ) (L μ₀) := by
        rw [sum, map_sum]
        exact Finset.sum_nonneg fun ω _ => by
          simpa using mul_nonneg (h₀ ω) (by simpa [← ht] using hω ω)
      simp [← ht] at hlt this
      linarith
    · refine ⟨-((g (0, 1))⁻¹ • (g ∘ₗ LinearMap.inl ℚ W ℚ)), fun ω => ?_, ?_⟩ <;>
        simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.inl_apply, smul_eq_mul,
          inv_mul_eq_div, ← neg_div]
      · rw [div_le_iff₀ ht]; linarith [hω ω]
      · rw [lt_div_iff₀ ht]; linarith
  · rintro ⟨g, hg, hlt⟩ μ hμ e
    refine hlt.trans_le ?_
    rw [← e, sum, map_sum, dotProduct]
    exact Finset.sum_le_sum fun ω _ => by simpa using mul_le_mul_of_nonneg_left (hg ω) (hμ ω)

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
