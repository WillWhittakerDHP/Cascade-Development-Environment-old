import CascadeMemory.LawTransport.Descent.Algebra
import CascadeMemory.LawTransport.Descent.CountInterface
import CascadeMemory.Language.PatternSummaries.Retention

/-!
# Laws on a total, along summaries of the groups

A law on families `x g` descends along separate summaries `σ g (x g)` of finitely many groups iff changing one group
within a fibre of its summary never changes the law (`descends_pi_iff`).  Let every group carry a weight, and let the law
say that the total is at most `k`, or that it is exactly `k`.  If the other groups can reach every total up to `k`, the
law descends iff each summary determines its group's weight clipped at `k + 1` (`total_descends_iff`).  Two cases:
counts, with at least two groups (`count_descends_iff`), and marked constituents, where the summary may read a group's
whole configuration, with at least `k` constituents outside each group (`marked_descends_iff`).  When the other groups
cannot reach `k`, coarser summaries can suffice (`countLaw_descends_one_group`), and `descends_pi_iff` still decides.

The counts of the groups do not tell which constituent of a group is marked (`not_descends_marked`).
-/

set_option autoImplicit false

namespace Cascade.LawTransport.Counts

open Set Function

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

theorem total_descends_iff [Fintype G] (w : ∀ g, X g → ℕ) (σ : ∀ g, X g → S g) {k : ℕ} {T : Set ℕ}
    (hT : T = Iic k ∨ T = {k}) (hw : ∀ g, ∀ m ≤ k, ∃ x : ∀ g, X g, ∑ h ∈ Finset.univ.erase g, w h (x h) = m) :
    Descends univ (fun (x : ∀ g, X g) g => σ g (x g)) {x | ∑ g, w g (x g) ∈ T} ↔
      ∀ g, FactorsThrough (fun a => min (w g a) (k + 1)) (σ g) := by
  have key g a (x : ∀ g, X g) :
      ∑ h, w h (update x g a h) = w g a + ∑ h ∈ Finset.univ.erase g, w h (x h) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ g), update_self]
    exact congrArg _ (Finset.sum_congr rfl fun h hh => by rw [update_of_ne (Finset.ne_of_mem_erase hh)])
  simp only [descends_pi_iff, mem_setOf_eq, key]
  refine forall_congr' fun g => forall₃_congr fun a b _ => ⟨fun h => ?_, fun h x => ?_⟩
  · have H m (hm : m ≤ k) : w g a + m ∈ T ↔ w g b + m ∈ T := by obtain ⟨x, rfl⟩ := hw g m hm; exact h x
    have h0 := H 0 (by omega)
    have ha := H (k - w g a) (by omega)
    have hb := H (k - w g b) (by omega)
    obtain rfl | rfl := hT <;> simp only [mem_Iic, mem_singleton_iff] at h0 ha hb <;> dsimp only <;> omega
  · dsimp only at h
    obtain rfl | rfl := hT <;> simp only [mem_Iic, mem_singleton_iff] <;> omega

theorem count_descends_iff [Fintype G] [Nontrivial G] (s : ∀ g, ℕ → S g) {k : ℕ} {T : Set ℕ}
    (hT : T = Iic k ∨ T = {k}) :
    Descends univ (fun (c : G → ℕ) g => s g (c g)) {c | ∑ g, c g ∈ T} ↔
      ∀ g, FactorsThrough (fun n => min n (k + 1)) (s g) := by
  refine total_descends_iff (fun _ n => n) s hT fun g m _ => ?_
  obtain ⟨g', hg⟩ := exists_ne g
  exact ⟨Pi.single g' m, by rw [Finset.sum_pi_single']; simp [hg]⟩

end Pi

variable {C G : Type*} [Fintype C] [DecidableEq G] (γ : C → G)

theorem marked_descends_iff [Fintype G] {S : G → Type*} (σ : ∀ g, ({c // γ c = g} → Bool) → S g) {k : ℕ} {T : Set ℕ}
    (hT : T = Iic k ∨ T = {k}) (hk : ∀ g, k ≤ (Finset.univ.filter fun c => γ c ≠ g).card) :
    Descends univ (fun (x : C → Bool) g => σ g fun c => x c) {x | (Finset.univ.filter fun c => x c = true).card ∈ T} ↔
      ∀ g, FactorsThrough (fun a => min (Finset.univ.filter fun c => a c = true).card (k + 1)) (σ g) := by
  classical
  let r (x : C → Bool) (g : G) (c : {c // γ c = g}) : Bool := x c
  let w (g : G) (a : {c // γ c = g} → Bool) : ℕ := (Finset.univ.filter fun c => a c = true).card
  have hr : Surjective r := fun y => ⟨fun c => y (γ c) ⟨c, rfl⟩, by funext g ⟨c, hc⟩; subst hc; rfl⟩
  have hcnt x g : w g (r x g) = cnt γ x g := by
    refine (Finset.card_map (Embedding.subtype _)).symm.trans (congrArg _ ?_)
    ext c
    simp [r, and_comm]
  rw [← total_descends_iff w σ hT, ← image_univ_of_surjective hr, ← descends_comp_preimage_iff]
  · simp only [preimage_setOf_eq, hcnt, ← card_eq_sum_cnt]; rfl
  · intro g m hm
    obtain ⟨t, ht, rfl⟩ := Finset.exists_subset_card_eq (hm.trans (hk g))
    refine ⟨r fun c => decide (c ∈ t), ?_⟩
    simp only [hcnt, cnt_indicator]
    refine (Finset.card_eq_sum_card_fiberwise fun c hc => ?_).symm
    simpa using ht hc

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
