import CascadeMemory.Settling.Obstructions.Characterization
import CascadeMemory.Settling.Remedies.ReportSufficiency
import CascadeMemory.Settling.Strategies.SettlingDepth

/-!
# The largest part a strategy leaves unresolved

The least size, over the strategies with tests from `A` and at most `n` readings, to which the final cells without a
common acceptable response can be kept.  When there is a response it is `0` iff the family is settleable within `n`
readings (`residue_eq_zero_iff`), so three crossings are its zeros at three allowances: warrant at `0`, settling within
the allowance at hand at that allowance, and access, for finite `A`, at the number of tests in `A`.  It falls or stays as
the allowance grows, so they are ordered; the settling depth is the first allowance at which it is `0`.  More access, a
smaller family and a coarser demand never raise it (`residue_mono`).

At allowance `0` it is the size of an unresolved family, and once all of a finite `A` can be read it is the size of the largest
unresolved part that `A` does not split (`residue_le_iff_of_card_le`).  It can therefore fall while the depth stays `⊤`
and the family and demand, hence the possible answers, stay as they are (`parity_residue`).  It need not fall at every
useful step, since another part as large may remain.
-/

set_option autoImplicit false

namespace Cascade.Settling

open _root_.Inquiry.Resolution

section

variable {X Y Y' ι O : Type} {R : X → Y → Prop} {R' : X → Y' → Prop} {t : ι → X → O} {A A' : Set ι}
  {n n' : ℕ} {Γ Γ' Δ : Set X} {k : ℕ∞}

/-- The demand `R`, or else a set of at most `k` cases that contains the case. -/
def orAmong (R : X → Y → Prop) (k : ℕ∞) (x : X) : Y ⊕ Set X → Prop :=
  Sum.elim (R x) fun C => x ∈ C ∧ C.encard ≤ k

theorem mem_mentionSome_orAmong_iff : Γ ∈ mentionSome (orAmong R k) ↔ Γ ∈ mentionSome R ∨ Γ.encard ≤ k := by
  constructor
  · rintro ⟨y | C, h⟩
    · exact .inl ⟨y, h⟩
    · obtain rfl | ⟨x, hx⟩ := Γ.eq_empty_or_nonempty
      · simp
      · exact .inr ((Set.encard_le_encard fun x hx => (h x hx).1).trans (h x hx).2)
  · rintro (⟨y, h⟩ | h)
    · exact ⟨.inl y, h⟩
    · exact ⟨.inr Γ, fun x hx => ⟨hx, h⟩⟩

/-- The least `k` such that some strategy with tests from `A` and at most `n` readings ends every branch in a cell that
has a common acceptable response or at most `k` cases. -/
noncomputable def residue (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (n : ℕ) (Γ : Set X) : ℕ∞ :=
  sInf {k | Settleable (orAmong R k) t A n Γ}

theorem residue_le_iff : residue R t A n Γ ≤ k ↔ Settleable (orAmong R k) t A n Γ := by
  have hne : {k | Settleable (orAmong R k) t A n Γ}.Nonempty := ⟨⊤, .stop (.inr Γ), trivial, fun x hx => ⟨hx, le_top⟩⟩
  refine ⟨fun h => settleable_of_mentionSome_subset (fun Δ hΔ => ?_) (csInf_mem hne), fun h => sInf_le h⟩
  exact mem_mentionSome_orAmong_iff.2 ((mem_mentionSome_orAmong_iff.1 hΔ).imp_right fun hk => hk.trans h)

theorem residue_mono (hR : mentionSome R ⊆ mentionSome R') (hA : A ⊆ A') (hn : n ≤ n') (hΓ : Γ' ⊆ Γ) :
    residue R' t A' n' Γ' ≤ residue R t A n Γ :=
  residue_le_iff.2 <| settleable_mono _ _ hA hn hΓ <| settleable_of_mentionSome_subset
    (fun _ h => mem_mentionSome_orAmong_iff.2 ((mem_mentionSome_orAmong_iff.1 h).imp_left (@hR _))) (residue_le_iff.1 le_rfl)

theorem residue_eq_zero_iff [Nonempty Y] : residue R t A n Γ = 0 ↔ Settleable R t A n Γ := by
  rw [← nonpos_iff_eq_zero, residue_le_iff]
  refine settleable_congr (Set.ext fun Δ => mem_mentionSome_orAmong_iff.trans (or_iff_left_of_imp fun h => ?_)) n Γ
  obtain rfl := Set.encard_eq_zero.1 (nonpos_iff_eq_zero.1 h)
  exact ⟨Classical.arbitrary Y, fun _ h => h.elim⟩

theorem encard_le_residue (hΔ : Δ ⊆ Γ) (hs : Inseparable t A Δ) (hno : Δ ∉ mentionSome R) :
    Δ.encard ≤ residue R t A n Γ := by
  obtain rfl | hne := Δ.eq_empty_or_nonempty
  · simp
  · obtain ⟨σ, hw, h⟩ := residue_le_iff.1 (le_refl (residue R t A n Γ))
    exact (mem_mentionSome_orAmong_iff.1 (warrant_of_settles_inseparable _ t A σ n hw h hΔ hne hs)).resolve_left hno

theorem residue_le_iff_of_card_le {A : Finset ι} (hn : A.card ≤ n) :
    residue R t A n Γ ≤ k ↔ ∀ Δ ⊆ Γ, Inseparable t A Δ → Δ ∉ mentionSome R → Δ.encard ≤ k := by
  refine ⟨fun h Δ hΔ hs hno => (encard_le_residue hΔ hs hno).trans h, fun h => residue_le_iff.2 ?_⟩
  have : Nonempty (Y ⊕ Set X) := ⟨.inr ∅⟩
  obtain ⟨m, hm⟩ := (settleable_iff_no_obstruction (orAmong R k) t A Γ).2 fun Δ hΔ _ hs =>
    mem_mentionSome_orAmong_iff.2 (or_iff_not_imp_left.2 (h Δ hΔ hs))
  exact settleable_mono _ t subset_rfl hn subset_rfl
    (FreeAccess.settleable_of_pointSettleable _ t A m Γ (settleable_pointSettleable _ t _ m Γ hm))

end

section

open Remedies.Examples.TwoSwitchParity

/- Parity of two switches: with no switch or one accessible the depth is `⊤`, and with both it is `2`. -/
theorem parity_residue :
    (∀ n, residue R t ∅ n Set.univ = 4) ∧ (∀ n, residue R t {readX} (n + 1) Set.univ = 2) ∧
      residue R t Set.univ 1 Set.univ = 2 ∧ residue R t Set.univ 2 Set.univ = 0 := by
  have hno {Δ : Set Case} {a b : Case} (ha : a ∈ Δ) (hb : b ∈ Δ) (h : xor a.1 a.2 ≠ xor b.1 b.2) : Δ ∉ mentionSome R :=
    fun ⟨_, hy⟩ => h ((hy a ha).symm.trans (hy b hb))
  have h1 : residue R t {readX} 1 Set.univ ≤ 2 := by
    refine residue_le_iff.2 <| (settleable_succ_iff ..).2 <| .inr ⟨readX, rfl, fun o => (settleable_zero_iff ..).2 <|
      mem_mentionSome_orAmong_iff.2 <| .inr ?_⟩
    refine (Set.encard_le_encard (t := {(o, false), (o, true)}) ?_).trans (Set.encard_pair (by simp)).le
    rintro ⟨a, b⟩ ⟨-, rfl⟩
    cases b <;> simp [t, readX]
  refine ⟨fun n => le_antisymm (residue_le_iff.2 ⟨.stop (.inr Set.univ), trivial, fun _ _ => ⟨trivial, ?_⟩⟩) ?_,
    fun n => le_antisymm ((residue_mono subset_rfl subset_rfl (by omega) subset_rfl).trans h1) ?_,
    le_antisymm ((residue_mono subset_rfl (Set.subset_univ _) le_rfl subset_rfl).trans h1) ?_, ?_⟩
  · simp [Set.encard_univ]
  · refine le_trans ?_ (encard_le_residue subset_rfl (fun _ h => h.elim)
      (hno (a := (false, false)) (b := (false, true)) trivial trivial (by decide)))
    simp [Set.encard_univ]
  · refine (Set.encard_pair (x := ((false, false) : Case)) (y := (false, true)) (by decide)).ge.trans
      (encard_le_residue (Set.subset_univ _) ?_ (hno (.inl rfl) (.inr rfl) (by decide)))
    rintro _ rfl; simp [t, readX]
  · by_contra! hlt
    have hno' {Δ : Set Case} {a b : Case} (ha : a ∈ Δ) (hb : b ∈ Δ) (h : xor a.1 a.2 ≠ xor b.1 b.2) :
        Δ ∉ mentionSome (orAmong R 1) := fun hΔ => (mem_mentionSome_orAmong_iff.1 hΔ).elim (hno ha hb h) fun h' =>
      h (Set.encard_le_one_iff.1 h' a b ha hb ▸ rfl)
    obtain h | ⟨i, -, h⟩ := (settleable_succ_iff ..).1 (residue_le_iff.1 (Order.le_of_lt_add_one (hlt.trans_eq one_add_one_eq_two.symm)))
    · exact hno' (a := (false, false)) (b := (false, true)) trivial trivial (by decide) h
    · exact hno' (Δ := cell t Set.univ i false) (a := (false, false)) (b := (i, !i)) ⟨trivial, by cases i <;> rfl⟩ ⟨trivial, by cases i <;> rfl⟩
        (by cases i <;> decide) ((settleable_zero_iff ..).1 (h false))
  · refine residue_eq_zero_iff.2 ⟨.ask readX fun a => .ask readY fun b => .stop (xor a b),
      ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩, ?_⟩
    rintro a b ⟨x, y⟩ ⟨⟨-, rfl⟩, rfl⟩
    rfl

end

end Cascade.Settling
