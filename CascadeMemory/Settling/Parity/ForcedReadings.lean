import CascadeMemory.Settling.Obstructions.AnchoredAdversaries
import CascadeMemory.Settling.Obstructions.BlockSensitivity
import CascadeMemory.Settling.Parity.Criterion
import CascadeMemory.Settling.Strategies.FreeAccess
import CascadeMemory.Settling.Strategies.SettlingDepth

/-!
# Readings that no strategy can save

A settling strategy reads, along the branch of a case, some test that tells the case from any other case with which it
shares no acceptable response (`exists_mem_branch_ne`).  So when the tests in `B` determine an answer, and at one case
each of them alone tells it from such a case, settling takes access to all of `B` and `B.card` readings, and no more
(`settleable_iff_of_sensitive`).  Parity is sensitive in this way at every case: each settling strategy reads every
relevant unread switch on every branch (`mem_branch_of_settles`), so choosing readings adaptively saves nothing on any
case.  OR on two switches is sensitive only at the case with both off.

There is no lucky branch when no case has a certificate, a set of accessible tests whose outcomes at the case warrant a
response, smaller than the settling depth (`noLuckyBranch_of_certificates`).  The condition is not necessary
(`noLuckyBranch_with_small_certificate`).  Nor is it the same to need every accessible test: OR on two switches does and
has a lucky branch, and parity with an irrelevant accessible switch does not and has none.  Adding a test whose outcome
the others already determine can remove every lucky branch (`presentation_removes_luck`).
-/

set_option autoImplicit false

namespace Cascade.Settling.Parity

open _root_.Inquiry.Resolution BlockSensitivity Remedies

section

variable {X Y ι O : Type} {R : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ} {Γ : Set X}

theorem exists_mem_branch_ne {σ : Strat ι O Y} (hs : settles R t σ Γ) {x x' : X} (hx : x ∈ Γ) (hx' : x' ∈ Γ)
    (h : ∀ y, ¬ (R x y ∧ R x' y)) : ∃ i ∈ branch t σ x, t i x' ≠ t i x := by
  by_contra! hc
  exact h _ ⟨settles_leaf R t σ Γ hs x hx, (leaf_eq_of_agree t σ x x' hc).2 ▸ settles_leaf R t σ Γ hs x' hx'⟩

theorem settleable_iff_of_sensitive [Nonempty Y] {B : Finset ι}
    (hB : ∀ x ∈ Γ, ∃ y, ∀ x' ∈ Γ, (∀ i ∈ B, t i x' = t i x) → R x' y) {x : X} (hx : x ∈ Γ)
    (h : ∀ i ∈ B, ∃ x' ∈ Γ, (∀ k ≠ i, t k x' = t k x) ∧ ∀ y, ¬ (R x y ∧ R x' y)) :
    Settleable R t A n Γ ↔ ↑B ⊆ A ∧ B.card ≤ n := by
  classical
  constructor
  · rintro ⟨σ, hw, hs⟩
    have hb : ∀ i ∈ B, i ∈ branch t σ x := fun i hi => by
      obtain ⟨x', hx', ha, hn⟩ := h i hi
      obtain ⟨k, hk, hne⟩ := exists_mem_branch_ne hs hx hx' hn
      exact (not_not.1 fun e => hne (ha k e) : k = i) ▸ hk
    obtain ⟨hl, hA⟩ := branch_within t A σ n x hw
    exact ⟨fun i hi => hA i (hb i hi), (Finset.card_le_card fun i hi => List.mem_toFinset.2 (hb i hi)).trans
      ((List.toFinset_card_le _).trans hl)⟩
  · rintro ⟨hA, hn⟩
    exact settleable_mono R t subset_rfl (by simpa using hn) subset_rfl
      (FreeAccess.settleable_readAll R t A B.toList (fun i hi => hA (by simpa using hi)) Γ (by simpa using hB))

/-- Every strategy that settles `Γ` within its settling depth reads that many tests at every case.  Equivalently, along
such a strategy each reading lowers the depth by exactly one on every outcome that occurs. -/
def NoLuckyBranch (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (Γ : Set X) : Prop :=
  ∀ (n : ℕ) (σ : Strat ι O Y), depth R t A Γ = n → σ.Within A n → settles R t σ Γ →
    ∀ x ∈ Γ, (branch t σ x).length = n

theorem noLuckyBranch_of_certificates
    (h : ∀ x ∈ Γ, ∀ T : Finset ι, ↑T ⊆ A → agree t Γ x T ∈ mentionSome R → depth R t A Γ ≤ T.card) :
    NoLuckyBranch R t A Γ := by
  classical
  intro n σ hn hw hs x hx
  obtain ⟨hl, hA⟩ := branch_within t A σ n x hw
  have := h x hx (branch t σ x).toFinset (fun i hi => hA i (by simpa using hi)) ⟨leaf t σ x, fun z hz =>
    (leaf_eq_of_agree t σ x z fun i hi => hz.2 i (by simpa using hi)).2 ▸ settles_leaf R t σ Γ hs z hz.1⟩
  rw [hn] at this
  exact hl.antisymm ((Nat.cast_le.1 this).trans (List.toFinset_card_le _))

end

theorem par_update_not {κ : Type} [DecidableEq κ] {S : Finset κ} (x : κ → Bool) {j : κ} (hj : j ∈ S) :
    par S (Function.update x j (!x j)) = !par S x := by
  have := parity_flip (psum (S.erase j) x) (x j)
  rw [← psum_update S x hj, ← psum_update S x hj, Function.update_eq_self] at this
  exact Bool.eq_not.2 this.symm

theorem mem_branch_of_settles {κ : Type} [DecidableEq κ] {S U : Finset κ} {v : κ → Bool} {σ : Strat κ Bool Bool}
    (hs : settles (R S) sw σ (live U v)) {x : κ → Bool} (hx : x ∈ live U v) {j : κ} (hj : j ∈ S ∩ U) :
    j ∈ branch sw σ x := by
  obtain ⟨hS, hU⟩ := Finset.mem_inter.1 hj
  obtain ⟨k, hk, hne⟩ := exists_mem_branch_ne hs hx (x' := Function.update x j (!x j))
    (fun k hk => (Function.update_of_ne (by rintro rfl; exact hk hU) _ _).trans (hx k hk))
    fun y ⟨h, h'⟩ => by simp_all [R, par_update_not x hS]
  exact (not_not.1 fun e => hne (Function.update_of_ne e _ _) : k = j) ▸ hk

/- Four cases, to be told apart, with the tests "is it below 2?", "is it odd?" and "is it 0?".  The last alone settles the
case `0`, but a strategy that begins with it needs three readings. -/
theorem noLuckyBranch_with_small_certificate :
    let t : Fin 3 → Fin 4 → Bool := fun i x => ![decide (x < 2), decide (x.val % 2 = 1), decide (x = 0)] i
    NoLuckyBranch (fun x y => x = y) t Set.univ Set.univ ∧ depth (fun x y => x = y) t Set.univ Set.univ = 2 ∧
      agree t Set.univ 0 {2} ∈ mentionSome fun x y : Fin 4 => x = y := by
  intro t
  have key (σ : Strat (Fin 3) Bool (Fin 4)) (hw : σ.Within Set.univ 2) (hs : settles (fun x y => x = y) t σ Set.univ)
      (x : Fin 4) : 2 ≤ (branch t σ x).length := by
    have h1 : ∀ (i : Fin 3) (x : Fin 4), (i = 2 ∧ x = 0) ∨ ∃ z, z ≠ x ∧ t i z = t i x := by decide
    have h2 : ∀ j : Fin 3, ∃ a b, a ≠ b ∧ t 2 a = false ∧ t 2 b = false ∧ t j a = t j b := by decide
    match σ, hw with
    | .stop y, _ => exact absurd ((hs 0 trivial).trans (hs 1 trivial).symm) (by decide)
    | .ask i k, hw =>
      cases hk : k (t i x) with
      | ask j l => simp [branch, hk]
      | stop y =>
        have hx := hs (t i x); rw [hk] at hx
        obtain ⟨rfl, rfl⟩ | ⟨z, hz, h⟩ := h1 i x
        · have hf := hs false; have wf := hw.2 false
          cases hk' : k false with
          | stop y =>
            rw [hk'] at hf
            exact absurd ((hf 1 ⟨trivial, by decide⟩).trans (hf 2 ⟨trivial, by decide⟩).symm) (by decide)
          | ask j l =>
            rw [hk'] at hf wf
            obtain ⟨a, b, hab, ha, hb, h⟩ := h2 j
            have hj := hf (t j a); have wj := wf.2 (t j a)
            cases hl : l (t j a) with
            | stop y => rw [hl] at hj; exact absurd ((hj a ⟨⟨trivial, ha⟩, rfl⟩).trans (hj b ⟨⟨trivial, hb⟩, h.symm⟩).symm) hab
            | ask _ _ => rw [hl] at wj; exact wj.elim
        · exact absurd ((hx z ⟨trivial, h⟩).trans (hx x ⟨trivial, rfl⟩).symm) hz
  have h2 : Settleable (fun x y => x = y) t Set.univ 2 Set.univ :=
    FreeAccess.settleable_readAll _ t _ [0, 1] (by simp) _ fun x _ => ⟨x, by revert x; decide⟩
  have hd : depth (fun x y => x = y) t Set.univ Set.univ = 2 := by
    refine (depth_le_iff.2 h2).antisymm (le_of_not_gt fun h => ?_)
    obtain ⟨σ, hw, hs⟩ := depth_le_iff.1 (show _ ≤ ((1 : ℕ) : ℕ∞) from Order.le_of_lt_add_one h)
    have := key σ (within_mono subset_rfl σ one_le_two hw) hs 0
    have := (branch_within t _ σ 1 0 hw).1
    omega
  refine ⟨fun n σ hn hw hs x _ => ?_, hd, 0, by rintro z ⟨-, h⟩; revert z; decide⟩
  obtain rfl : n = 2 := by rw [hd] at hn; exact_mod_cast hn.symm
  exact (branch_within t _ σ 2 x hw).1.antisymm (key σ hw hs x)

/- The added test `none` reads the OR itself. -/
theorem presentation_removes_luck :
    ¬ NoLuckyBranch Examples.OrQuestion.ROr sw Set.univ Set.univ ∧
      NoLuckyBranch Examples.OrQuestion.ROr (fun (i : Option (Fin 2)) x => i.elim (x 0 || x 1) x) Set.univ Set.univ := by
  constructor
  · intro h
    have hd : depth Examples.OrQuestion.ROr sw Set.univ Set.univ = (2 : ℕ) :=
      (depth_le_iff.2 Examples.OrQuestion.settleable_two).antisymm
        (le_of_not_gt fun h => Examples.OrQuestion.not_settleable_one (depth_le_iff.1 (Order.le_of_lt_add_one h)))
    have := h 2 (.ask 0 fun a => if a then .stop true else .ask 1 .stop) hd
      ⟨trivial, fun a => by cases a; exacts [⟨trivial, fun _ => trivial⟩, trivial]⟩
      (by rintro (_ | _)
          · rintro o x ⟨⟨-, h⟩, rfl⟩; simp_all [sw, Examples.OrQuestion.ROr]
          · rintro x ⟨-, h⟩; simp_all [sw, Examples.OrQuestion.ROr]) (fun _ => true) trivial
    simp [branch, sw] at this
  · refine noLuckyBranch_of_certificates fun x _ T _ hT => ?_
    have h1 : Settleable Examples.OrQuestion.ROr (fun (i : Option (Fin 2)) x => i.elim (x 0 || x 1) x) Set.univ 1 Set.univ :=
      ⟨.ask none .stop, ⟨trivial, fun _ => trivial⟩, fun o x hx => hx.2.symm⟩
    refine (depth_le_iff.2 h1).trans ?_
    norm_cast
    refine Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 ?_)
    rintro rfl
    obtain ⟨y, hy⟩ := hT
    exact absurd ((hy (fun _ => false) ⟨trivial, by simp⟩).symm.trans (hy (fun _ => true) ⟨trivial, by simp⟩)) (by simp)

end Cascade.Settling.Parity
