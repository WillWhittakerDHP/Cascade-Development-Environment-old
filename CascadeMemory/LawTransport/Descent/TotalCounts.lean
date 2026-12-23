import CascadeMemory.LawTransport.Descent.Algebra
import CascadeMemory.LawTransport.Descent.CountInterface

/-!
# Laws on a total, along summaries of the groups

A law on families `x g` descends along separate summaries `σ g (x g)` of finitely many groups iff changing one group
within a fibre of its summary never changes the law (`descends_pi_iff`).  Let every group carry a weight, and let the
law ask that the total lie in a set `T` of numbers.  Then only the totals reached by the other groups matter
(`sum_mem_descends_iff`); for marked constituents, where the summary may read a group's whole configuration, these are
the numbers up to the count of constituents outside the group (`card_mem_descends_iff`).

For a total at most `k`, or exactly `k`, if the other groups can reach every total up to `k`, the law descends iff each
summary determines its group's weight clipped at `k + 1` (`total_descends_iff`).  Two cases: counts, with at least two
groups (`count_descends_iff`; `countLaw_descends_iff` is its case of total at most `1` and one summary for all groups),
and marked constituents, with at least `k` of them outside each group (`marked_descends_iff`).  When the other groups
cannot reach `k`, coarser summaries can suffice (`countLaw_descends_one_group`).

The counts of the groups do not tell which constituent of a group is marked (`not_descends_marked`).
-/

set_option autoImplicit false

namespace Cascade.LawTransport.Counts

open Set Function

theorem add_mem_iff_clip {k : ℕ} {T M : Set ℕ} (hT : T = Iic k ∨ T = {k}) (hM : Iic k ⊆ M) {a b : ℕ} :
    (∀ m ∈ M, a + m ∈ T ↔ b + m ∈ T) ↔ min a (k + 1) = min b (k + 1) := by
  refine ⟨fun h => ?_, fun h m _ => ?_⟩
  · have h0 := h 0 (hM (Nat.zero_le k))
    have ha := h (k - a) (hM (Nat.sub_le k a))
    have hb := h (k - b) (hM (Nat.sub_le k b))
    obtain rfl | rfl := hT <;> simp only [mem_Iic, mem_singleton_iff] at h0 ha hb <;> omega
  · obtain rfl | rfl := hT <;> simp only [mem_Iic, mem_singleton_iff] <;> omega

section Pi

variable {G : Type*} [DecidableEq G] {X S : G → Type*}

theorem descends_pi_iff [Finite G] (σ : ∀ g, X g → S g) (L : Set (∀ g, X g)) :
    Descends univ (fun x g => σ g (x g)) L ↔
      ∀ g a b, σ g a = σ g b → ∀ x, update x g a ∈ L ↔ update x g b ∈ L := by
  have := Fintype.ofFinite G
  rw [descends_iff_fibre]
  constructor
  · refine fun h g a b e x => h _ trivial _ trivial (funext fun g' => ?_)
    obtain rfl | hg := eq_or_ne g' g <;> simp [*]
  · intro h x _ y _ e
    suffices H : ∀ s : Finset G, x ∈ L ↔ s.piecewise y x ∈ L by simpa using H Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert g s hg ih =>
      rw [ih, Finset.piecewise_insert, ← h g (x g) (y g) (congrFun e g), ← Finset.piecewise_eq_of_notMem s y x hg,
        update_eq_self]

theorem sum_mem_descends_iff [Fintype G] (w : ∀ g, X g → ℕ) (σ : ∀ g, X g → S g) (T : Set ℕ) :
    Descends univ (fun (x : ∀ g, X g) g => σ g (x g)) {x | ∑ g, w g (x g) ∈ T} ↔
      ∀ g a b, σ g a = σ g b → ∀ m ∈ range fun x : ∀ g, X g => ∑ h ∈ Finset.univ.erase g, w h (x h),
        w g a + m ∈ T ↔ w g b + m ∈ T := by
  have key g a (x : ∀ g, X g) :
      ∑ h, w h (update x g a h) = w g a + ∑ h ∈ Finset.univ.erase g, w h (x h) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g), update_self]
    exact congrArg _ (Finset.sum_congr rfl fun h hh => by rw [update_of_ne (Finset.ne_of_mem_erase hh)])
  simp only [descends_pi_iff, mem_setOf_eq, key, forall_mem_range]

theorem total_descends_iff [Fintype G] (w : ∀ g, X g → ℕ) (σ : ∀ g, X g → S g) {k : ℕ} {T : Set ℕ}
    (hT : T = Iic k ∨ T = {k}) (hw : ∀ g, ∀ m ≤ k, ∃ x : ∀ g, X g, ∑ h ∈ Finset.univ.erase g, w h (x h) = m) :
    Descends univ (fun (x : ∀ g, X g) g => σ g (x g)) {x | ∑ g, w g (x g) ∈ T} ↔
      ∀ g, FactorsThrough (fun a => min (w g a) (k + 1)) (σ g) :=
  (sum_mem_descends_iff w σ T).trans <| forall_congr' fun g => forall₃_congr fun _ _ _ =>
    add_mem_iff_clip hT fun m hm => hw g m hm

theorem count_descends_iff [Fintype G] [Nontrivial G] (s : ∀ g, ℕ → S g) {k : ℕ} {T : Set ℕ}
    (hT : T = Iic k ∨ T = {k}) :
    Descends univ (fun (c : G → ℕ) g => s g (c g)) {c | ∑ g, c g ∈ T} ↔
      ∀ g, FactorsThrough (fun n => min n (k + 1)) (s g) := by
  refine total_descends_iff (fun _ n => n) s hT fun g m _ => ?_
  obtain ⟨g', hg⟩ := exists_ne g
  exact ⟨Pi.single g' m, by rw [Finset.sum_pi_single']; simp [hg]⟩

end Pi

variable {C G : Type*} [Fintype C] [DecidableEq G] (γ : C → G)

theorem card_mem_descends_iff [Fintype G] {S : G → Type*} (σ : ∀ g, ({c // γ c = g} → Bool) → S g) (T : Set ℕ) :
    Descends univ (fun (x : C → Bool) g => σ g fun c => x c) {x | (Finset.univ.filter fun c => x c = true).card ∈ T} ↔
      ∀ g a b, σ g a = σ g b → ∀ m ∈ Iic (Finset.univ.filter fun c => γ c ≠ g).card,
        (Finset.univ.filter fun c => a c = true).card + m ∈ T ↔
          (Finset.univ.filter fun c => b c = true).card + m ∈ T := by
  classical
  let r (x : C → Bool) (g : G) (c : {c // γ c = g}) : Bool := x c
  let w (g : G) (a : {c // γ c = g} → Bool) : ℕ := (Finset.univ.filter fun c => a c = true).card
  have hr : Surjective r := fun y => ⟨fun c => y (γ c) ⟨c, rfl⟩, by funext g ⟨c, hc⟩; subst hc; rfl⟩
  have hcnt x g : w g (r x g) = cnt γ x g := by
    refine (Finset.card_map (Embedding.subtype _)).symm.trans (congrArg _ ?_)
    ext c
    simp [r, and_comm]
  have hrest g : (range fun y : ∀ g, {c // γ c = g} → Bool => ∑ h ∈ Finset.univ.erase g, w h (y h)) =
      Iic (Finset.univ.filter fun c => γ c ≠ g).card := by
    ext m
    rw [← hr.range_comp, mem_range, mem_Iic]
    simp only [comp_apply, hcnt]
    constructor
    · rintro ⟨x, rfl⟩
      rw [Finset.card_eq_sum_card_fiberwise (f := γ) (t := Finset.univ.erase g) fun c hc => by simpa using hc]
      refine Finset.sum_le_sum fun h hh => Finset.card_le_card fun c hc => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      simp_all
    · intro hm
      obtain ⟨t, ht, rfl⟩ := Finset.exists_subset_card_eq hm
      refine ⟨fun c => decide (c ∈ t), ?_⟩
      simp only [cnt_indicator]
      refine (Finset.card_eq_sum_card_fiberwise fun c hc => ?_).symm
      simpa using ht hc
  simp only [← hrest]
  rw [← sum_mem_descends_iff w σ T, ← image_univ_of_surjective hr, ← descends_comp_preimage_iff]
  simp only [preimage_setOf_eq, hcnt, ← card_eq_sum_cnt]; rfl

theorem marked_descends_iff [Fintype G] {S : G → Type*} (σ : ∀ g, ({c // γ c = g} → Bool) → S g) {k : ℕ} {T : Set ℕ}
    (hT : T = Iic k ∨ T = {k}) (hk : ∀ g, k ≤ (Finset.univ.filter fun c => γ c ≠ g).card) :
    Descends univ (fun (x : C → Bool) g => σ g fun c => x c) {x | (Finset.univ.filter fun c => x c = true).card ∈ T} ↔
      ∀ g, FactorsThrough (fun a => min (Finset.univ.filter fun c => a c = true).card (k + 1)) (σ g) :=
  (card_mem_descends_iff γ σ T).trans <| forall_congr' fun g => forall₃_congr fun _ _ _ =>
    add_mem_iff_clip hT (Iic_subset_Iic.2 (hk g))

theorem not_descends_marked {c₁ c₂ : C} (hc : c₁ ≠ c₂) (hγ : γ c₁ = γ c₂) :
    ¬ Descends univ (cnt γ) {x | x c₁ = true} := by
  classical
  intro h
  have key c₀ g : cnt γ (fun c => decide (c = c₀)) g = if γ c₀ = g then 1 else 0 := by
    unfold cnt
    split_ifs with e
    · exact Finset.card_eq_one.2 ⟨c₀, by ext c; simpa using fun h => h ▸ e⟩
    · exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c _ => by
        simp only [decide_eq_true_eq]; rintro ⟨h, rfl⟩; exact e h)
  have := (descends_iff_fibre ..).1 h (fun c => decide (c = c₁)) trivial (fun c => decide (c = c₂)) trivial
    (funext fun g => by rw [key, key, hγ])
  simp [hc] at this

end Cascade.LawTransport.Counts
