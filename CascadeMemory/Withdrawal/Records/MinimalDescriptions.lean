import CascadeMemory.Withdrawal.Records.Correction
import Mathlib.Order.Zorn

/-!
# Which retained descriptions are least

An identification `ι` is kept together with a retained description, here a setoid: larger setoids retain less.  There is
a least description from which the answer `L` can still be corrected only in the two extreme cases, where `ι` merges
nothing on which `L` differs or merges everything (`exists_least_iff`).  Every description from which `L` can be
corrected coarsens to a minimal one (`Supports.exists_le_maximal`), and there are two minimal descriptions, neither of
which refines the other, exactly outside the two extreme cases (`exists_incomparable_minimal`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Records.Correction

open Cascade.Observation (Resolves)
open Family.Expansion.Refinement (resolves_pair_iff_kernel)

variable {S T Y : Type}

/-- What `ι` keeps and the class under `s` together determine `L`. -/
def Supports (ι : S → T) (L : S → Y) (s : Setoid S) : Prop :=
  Resolves Set.univ (fun σ => (ι σ, Quotient.mk s σ)) L

theorem supports_iff {ι : S → T} {L : S → Y} {s : Setoid S} :
    Supports ι L s ↔ ∀ x y, ι x = ι y → s x y → L x = L y := by
  simp [Supports, resolves_pair_iff_kernel, Quotient.eq]

theorem exists_supports_merging {ι : S → T} (L : S → Y) {a c : S} (h : ι c ≠ ι a) : ∃ s, Supports ι L s ∧ s c a := by
  classical
  refine ⟨Setoid.ker fun x => if x = c then a else x, supports_iff.2 fun x y hι hs => ?_, ?_⟩
  · simp only [Setoid.ker_def] at hs
    split_ifs at hs <;> simp_all
  · simp [Setoid.ker_def]

theorem exists_least_iff (ι : S → T) (L : S → Y) :
    (∃ s, IsGreatest {s | Supports ι L s} s) ↔ Resolves Set.univ ι L ∨ ∀ x y, ι x = ι y := by
  constructor
  · rintro ⟨s, hs, hmax⟩
    by_contra! h
    obtain ⟨h, c, e, hce⟩ := h
    simp only [Resolves, Set.mem_univ, true_imp_iff, not_forall] at h
    obtain ⟨a, b, hι, hL⟩ := h
    obtain ⟨c, hc⟩ : ∃ c, ι c ≠ ι a := by
      by_contra! h; exact hce ((h c).trans (h e).symm)
    obtain ⟨s₁, h₁, h₁'⟩ := exists_supports_merging L hc
    obtain ⟨s₂, h₂, h₂'⟩ := exists_supports_merging L (hι ▸ hc)
    exact hL (supports_iff.1 hs a b hι (s.trans (s.symm (hmax h₁ h₁')) (hmax h₂ h₂')))
  · rintro (h | h)
    · exact ⟨⊤, supports_iff.2 fun x y hι _ => h x trivial y trivial hι, fun _ _ => le_top⟩
    · exact ⟨Setoid.ker L, supports_iff.2 fun _ _ _ hs => hs, fun s hs x y => supports_iff.1 hs x y (h x y)⟩

theorem Supports.exists_le_maximal {ι : S → T} {L : S → Y} {s : Setoid S} (hs : Supports ι L s) :
    ∃ t, s ≤ t ∧ Maximal (Supports ι L) t := by
  refine zorn_le_nonempty₀ {s | Supports ι L s} (fun c hc hch a ha => ?_) s hs
  refine ⟨⟨fun x y => ∃ t ∈ c, t x y, fun x => ⟨a, ha, a.refl x⟩, fun ⟨t, ht, h⟩ => ⟨t, ht, t.symm h⟩, ?_⟩,
    supports_iff.2 fun x y hι ⟨t, ht, h⟩ => supports_iff.1 (hc ht) x y hι h, fun t ht x y h => ⟨t, ht, h⟩⟩
  rintro x y z ⟨t, ht, h⟩ ⟨u, hu, h'⟩
  rcases hch.total ht hu with le | le
  · exact ⟨u, hu, u.trans (le h) h'⟩
  · exact ⟨t, ht, t.trans h (le h')⟩

theorem exists_incomparable_minimal {ι : S → T} {L : S → Y} :
    (∃ s₁ s₂, Maximal (Supports ι L) s₁ ∧ Maximal (Supports ι L) s₂ ∧ ¬ s₁ ≤ s₂ ∧ ¬ s₂ ≤ s₁) ↔
      ¬ Resolves Set.univ ι L ∧ ¬ ∀ x y, ι x = ι y := by
  rw [← not_or, ← exists_least_iff]
  constructor
  · rintro ⟨s₁, s₂, h₁, h₂, h, -⟩ ⟨t, ht, hmax⟩
    exact h ((hmax h₁.1).trans (h₂.2 ht (hmax h₂.1)))
  · intro h
    obtain ⟨s₁, -, h₁⟩ := Supports.exists_le_maximal (supports_iff.2 fun x y _ e => congrArg L e : Supports ι L ⊥)
    obtain ⟨t, ht, hn⟩ : ∃ t, Supports ι L t ∧ ¬ t ≤ s₁ := by
      by_contra! hall; exact h ⟨s₁, h₁.1, hall⟩
    obtain ⟨s₂, le, h₂⟩ := ht.exists_le_maximal
    have h₂₁ : ¬ s₂ ≤ s₁ := fun hle => hn (le.trans hle)
    exact ⟨s₁, s₂, h₁, h₂, fun hle => h₂₁ (h₁.2 h₂.1 hle), h₂₁⟩

end Cascade.Withdrawal.Records.Correction
