import CascadeMemory.Choice.Transversal.Compactness

/-!
# Certificate size and adaptive depth

If at every assignment of freely varying bits at most `k` of them certify the value of a two-valued function, then
`k * k` adaptive readings settle the function (`settleable_sq_of_certificates`).

For relations no function of the certificate size bounds adaptive depth, even when the demand is pairwise witnessed
(`depth_unbounded_of_pairwiseWitnessed`). A sequence of bits
taken to start at 0 and to end at 1 steps from 0 to 1 somewhere. Two readings certify a step, and as the sequences
lengthen no fixed number of readings finds one.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Issues.Limits.CertificateDepth

open _root_.Inquiry.Resolution MentionSome Settling Choice.Transversal

/-- With bit `0` taken as 0 and bit `N + 1` as 1, the bits step from 0 to 1 at `i`. -/
def Step (N : ℕ) (x : ℕ → Bool) (i : ℕ) : Prop :=
  i ≤ N ∧ (i = 0 ∨ x i = false) ∧ (i = N ∨ x (i + 1) = true)

/-- Every two sequences in the state step together somewhere. -/
def sharedStep (N : ℕ) : Issue (ℕ → Bool) := {Γ | ∀ x ∈ Γ, ∀ y ∈ Γ, ∃ i, Step N x i ∧ Step N y i}

theorem exists_step (N : ℕ) (x : ℕ → Bool) : ∃ i, Step N x i := by
  classical
  have h : ∃ i, i = N ∨ x (i + 1) = true := ⟨N, .inl rfl⟩
  refine ⟨Nat.find h, Nat.find_min' h (.inl rfl), ?_, Nat.find_spec h⟩
  rcases hj : Nat.find h with _ | j
  · exact .inl rfl
  · have := Nat.find_min h (m := j) (by omega)
    simp_all

theorem not_settleable_of_gap {Y : Type} {R : (ℕ → Bool) → Y → Prop} {N : ℕ} (hR : mentionSome R = sharedStep N)
    (k : ℕ) : ∀ {a b : ℕ} {Γ : Set (ℕ → Bool)}, a + 2 ^ k < b → b ≤ N + 1 →
      {x | (∀ i ≤ a, x i = false) ∧ ∀ i, b ≤ i → x i = true} ⊆ Γ →
      ¬ Settleable R (fun i x => x i) Set.univ k Γ := by
  have base : ∀ {a b : ℕ} {Γ : Set (ℕ → Bool)}, a + 1 < b → b ≤ N + 1 →
      {x | (∀ i ≤ a, x i = false) ∧ ∀ i, b ≤ i → x i = true} ⊆ Γ → Γ ∉ mentionSome R := by
    intro a b Γ hab hb hΓ h
    rw [hR] at h
    obtain ⟨i, ⟨_, h1, h2⟩, _, h3, h4⟩ := h (fun i => decide (a < i)) (hΓ (by simp; omega))
      (fun i => decide (b ≤ i)) (hΓ (by simp; omega))
    simp at h1 h2 h3 h4
    omega
  induction k with
  | zero => exact fun hab hb hΓ h => base hab hb hΓ ((settleable_zero_iff ..).1 h)
  | succ k ih =>
    intro a b Γ hab hb hΓ h
    have hk : 0 < 2 ^ k := by positivity
    rw [pow_succ] at hab
    obtain h | ⟨j, -, h⟩ := (settleable_succ_iff ..).1 h
    · exact base (by omega) hb hΓ h
    · by_cases hj : a + 2 ^ k < j
      · refine ih (a := a) (b := min j b) (by omega) (by omega) (fun x hx => ?_) (h true)
        exact ⟨hΓ ⟨hx.1, fun i hi => hx.2 i (by omega)⟩, hx.2 j (by omega)⟩
      · refine ih (a := max j a) (b := b) (by omega) hb (fun x hx => ?_) (h false)
        exact ⟨hΓ ⟨fun i hi => hx.1 i (by omega), hx.2⟩, hx.1 j (by omega)⟩

theorem depth_unbounded_of_pairwiseWitnessed (k : ℕ) :
    ∃ (Y : Type) (R : (ℕ → Bool) → Y → Prop), PairwiseWitnessed (mentionSome R) ∧
      (∀ x, ∃ F : Finset ℕ, F.card ≤ 2 ∧ jointCell (fun i x => x i) (F : Set ℕ) Set.univ x ∈ mentionSome R) ∧
      ¬ Settleable R (fun i x => x i) Set.univ k Set.univ := by
  have hR := eq_mentionSome_mem (sharedStep (2 ^ k)) fun s t h hs x hx y hy => hs x (h hx) y (h hy)
  refine ⟨_, _, hR ▸ fun Γ h x hx y hy => h x hx y hy x (by simp) y (by simp), fun x => ?_,
    not_settleable_of_gap hR.symm k (a := 0) (by omega) le_rfl (Set.subset_univ _)⟩
  obtain ⟨i, hi, h1, h2⟩ := exists_step (2 ^ k) x
  refine ⟨{i, i + 1}, Finset.card_le_two, hR ▸ fun y hy z hz => ⟨i, ?_, ?_⟩⟩
  · exact ⟨hi, by simpa [hy.2 i (by simp)] using h1, by simpa [hy.2 (i + 1) (by simp)] using h2⟩
  · exact ⟨hi, by simpa [hz.2 i (by simp)] using h1, by simpa [hz.2 (i + 1) (by simp)] using h2⟩

/-! ## Two-valued functions -/

section Square

variable {ι : Type}

private theorem settleable_of_forall_fixed [DecidableEq ι] {R : (ι → Bool) → Bool → Prop} {n : ℕ} (F : Finset ι) :
    ∀ Γ : Set (ι → Bool),
      (∀ w : ι → Bool, Settleable R (fun i x => x i) Set.univ n {x ∈ Γ | ∀ i ∈ F, x i = w i}) →
        Settleable R (fun i x => x i) Set.univ (F.card + n) Γ := by
  induction F using Finset.induction_on with
  | empty => intro Γ h; simpa using h fun _ => true
  | insert a F ha ih =>
    intro Γ h
    rw [Finset.card_insert_of_notMem ha, show F.card + 1 + n = F.card + n + 1 by omega]
    refine (settleable_succ_iff ..).2 (.inr ⟨a, trivial, fun o => ih _ fun w => ?_⟩)
    convert h (Function.update w a o) using 1
    ext x
    simp only [cell, Set.mem_setOf_eq, Finset.forall_mem_insert, Function.update_self]
    have : (∀ i ∈ F, x i = Function.update w a o i) ↔ ∀ i ∈ F, x i = w i :=
      forall₂_congr fun i hi => by rw [Function.update_of_ne (by rintro rfl; exact ha hi)]
    rw [this]; tauto

/- Induction on the size `m` of the certificates for `false`.  A certificate for `true` meets each of them in a bit
not yet read, so reading all its bits lowers `m` by one. -/
private theorem settleable_mul [DecidableEq ι] {f : (ι → Bool) → Bool} {k : ℕ} :
    ∀ (m : ℕ) (J : Set ι) (v : ι → Bool), let Γ := {x : ι → Bool | ∀ i ∈ J, x i = v i}
      (∀ x ∈ Γ, f x = true → ∃ F : Finset ι, F.card ≤ k ∧ ∀ y ∈ Γ, (∀ i ∈ F, y i = x i) → f y = true) →
      (∀ x ∈ Γ, f x = false → ∃ F : Finset ι, F.card ≤ m ∧ ∀ y ∈ Γ, (∀ i ∈ F, y i = x i) → f y = false) →
        Settleable (fun x b => f x = b) (fun i x => x i) Set.univ (k * m) Γ := by
  intro m
  induction m with
  | zero =>
    intro J v Γ h1 h0
    refine (settleable_zero_iff ..).2 ?_
    by_cases h : ∃ x ∈ Γ, f x = false
    · obtain ⟨x, hx, hf⟩ := h
      obtain ⟨F, hF, h⟩ := h0 x hx hf
      obtain rfl := Finset.card_eq_zero.1 (Nat.le_zero.1 hF)
      exact ⟨false, fun y hy => h y hy (by simp)⟩
    · push Not at h
      exact ⟨true, fun y hy => by simpa using h y hy⟩
  | succ m ih =>
    intro J v Γ h1 h0
    by_cases h : ∃ x ∈ Γ, f x = true
    · obtain ⟨x, hx, hf⟩ := h
      obtain ⟨F, hF, hc⟩ := h1 x hx hf
      refine settleable_mono _ _ subset_rfl (show F.card + k * m ≤ k * (m + 1) by rw [Nat.mul_succ]; omega)
        subset_rfl (settleable_of_forall_fixed F Γ fun w => ?_)
      by_cases hw : ∃ z ∈ Γ, ∀ i ∈ F, z i = w i
      · obtain ⟨z, hz, hzw⟩ := hw
        have e : {x ∈ Γ | ∀ i ∈ F, x i = w i} = {x | ∀ i ∈ J ∪ ↑F, x i = z i} := by
          ext y
          simp only [Set.mem_setOf_eq, Γ, Set.mem_union, Finset.mem_coe, or_imp, forall_and]
          exact and_congr (forall₂_congr fun i hi => by rw [hz i hi]) (forall₂_congr fun i hi => by rw [hzw i hi])
        have hsub : {x | ∀ i ∈ J ∪ ↑F, x i = z i} ⊆ Γ := e ▸ Set.sep_subset _ _
        rw [e]
        refine ih _ z (fun a ha hfa => ?_) fun a ha hfa => ?_
        · obtain ⟨G, hG, h⟩ := h1 a (hsub ha) hfa
          exact ⟨G, hG, fun y hy => h y (hsub hy)⟩
        · obtain ⟨G, hG, h⟩ := h0 a (hsub ha) hfa
          have hne : ∃ i ∈ G, i ∈ F := by
            by_contra! hd
            have hzΓ : (fun i => if i ∈ F then x i else a i) ∈ Γ := fun i hi => by
              dsimp only; split_ifs; exacts [hx i hi, hsub ha i hi]
            have e1 := hc _ hzΓ fun i hi => by simp [hi]
            have e0 := h _ hzΓ fun i hi => by simp [hd i hi]
            simp [e1] at e0
          obtain ⟨i, hiG, hiF⟩ := hne
          refine ⟨G.erase i, by rw [Finset.card_erase_of_mem hiG]; omega,
            fun y hy hya => h y (hsub hy) fun j hj => ?_⟩
          by_cases hji : j = i
          · subst hji; rw [hy j (.inr hiF), ha j (.inr hiF)]
          · exact hya j (Finset.mem_erase.2 ⟨hji, hj⟩)
      · exact settleable_mono _ _ subset_rfl (Nat.zero_le _) subset_rfl
          ((settleable_zero_iff ..).2 ⟨true, fun y hy => (hw ⟨y, hy.1, hy.2⟩).elim⟩)
    · push Not at h
      exact settleable_mono _ _ subset_rfl (Nat.zero_le _) subset_rfl
        ((settleable_zero_iff ..).2 ⟨false, fun y hy => by simpa using h y hy⟩)

theorem settleable_sq_of_certificates (f : (ι → Bool) → Bool) (k : ℕ)
    (h : ∀ x, ∃ F : Finset ι, F.card ≤ k ∧
      jointCell (fun i x => x i) (F : Set ι) Set.univ x ∈ mentionSome fun x b => f x = b) :
    Settleable (fun x b => f x = b) (fun i x => x i) Set.univ (k * k) Set.univ := by
  classical
  have key : ∀ x, ∃ F : Finset ι, F.card ≤ k ∧ ∀ y, (∀ i ∈ F, y i = x i) → f y = f x := fun x => by
    obtain ⟨F, hF, b, hb⟩ := h x
    exact ⟨F, hF, fun y hy => (hb y ⟨trivial, hy⟩).trans (hb x ⟨trivial, fun _ _ => rfl⟩).symm⟩
  have := settleable_mul (f := f) (k := k) k ∅ (fun _ => true)
    (fun x _ hx => (key x).imp fun F h => ⟨h.1, fun y _ hy => (h.2 y hy).trans hx⟩)
    (fun x _ hx => (key x).imp fun F h => ⟨h.1, fun y _ hy => (h.2 y hy).trans hx⟩)
  simpa using this

end Square

end Cascade.Inquiry.Issues.Limits.CertificateDepth
