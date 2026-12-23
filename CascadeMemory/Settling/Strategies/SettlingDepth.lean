import CascadeMemory.Settling.Strategies.Settleability
import Mathlib.Data.ENat.Lattice

/-!
# Settling depth

The least number of readings within which a family can be settled.  It depends on the response relation only through the
states it lets resolve.
-/

set_option autoImplicit false

namespace Cascade.Settling

open _root_.Inquiry.Resolution

variable {X Y Y' ι O : Type} {R : X → Y → Prop} {R' : X → Y' → Prop} {t : ι → X → O} {A : Set ι} {Γ Γ' : Set X}

/-- The least allowance within which `Γ` is settleable with tests from `A`, and `⊤` if there is none.  It counts the
readings along the longest branch.

Relative to `Γ`, `A` and an allowance `b`, a line of inquiry is settled when the depth is `0`, and known how to settle when
it is at most `b`.  When `A` is finite and there is a response, the depth is `⊤` iff `Γ` contains an A-obstruction, which
certifies the limit (`settleable_iff_no_obstruction`); the inquiry then needs other access, a smaller family or a coarser
demand.  With infinite `A` the depth can be `⊤` with no obstruction (`Limits.InfiniteFamily`), and a search that has
established none of these has ended without a certificate.  The tests here are exact and leave case and access alone; for
access that readings change see `Remedies.not_settleableFrom_iff`, for noisy tests `exists_error_le_iff`. -/
noncomputable def depth (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) (Γ : Set X) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : Settleable R t A n Γ), (n : ℕ∞)

theorem depth_le_iff {n : ℕ} : depth R t A Γ ≤ n ↔ Settleable R t A n Γ := by
  refine ⟨fun h => ?_, fun h => iInf₂_le n h⟩
  by_contra hn
  have : ((n + 1 : ℕ) : ℕ∞) ≤ depth R t A Γ := le_iInf₂ fun m hm => by
    by_contra! hlt
    exact hn (settleable_mono R t subset_rfl (Nat.lt_succ_iff.1 (by exact_mod_cast hlt)) subset_rfl hm)
  exact absurd (this.trans h) (by exact_mod_cast n.lt_succ_self.not_ge)

theorem depth_eq_top_iff : depth R t A Γ = ⊤ ↔ ∀ n, ¬ Settleable R t A n Γ := by
  simp [depth, iInf_eq_top]

theorem depth_lt_depth_iff {A' : Set ι} :
    depth R t A' Γ' < depth R t A Γ ↔ ∃ n, Settleable R t A' n Γ' ∧ ¬ Settleable R t A n Γ := by
  simp only [← depth_le_iff, not_le]
  refine ⟨fun h => ?_, fun ⟨n, h, h'⟩ => h.trans_lt h'⟩
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h.ne_top
  exact ⟨n, hn.ge, hn ▸ h⟩

/-- Settleability is monotone in the demand too.  In particular `h` holds when `R` is coarsened: when `R'` has the
responses of `R` and accepts each wherever `R` does. -/
theorem settleable_of_mentionSome_subset (h : mentionSome R ⊆ mentionSome R') {n : ℕ} {Γ : Set X} :
    Settleable R t A n Γ → Settleable R' t A n Γ := by
  induction n generalizing Γ with
  | zero => simpa only [settleable_zero_iff] using @h Γ
  | succ n ih =>
    simp only [settleable_succ_iff]
    exact Or.imp (@h Γ) fun ⟨i, hi, hc⟩ => ⟨i, hi, fun o => ih (hc o)⟩

theorem settleable_congr (h : mentionSome R = mentionSome R') (n : ℕ) (Γ : Set X) :
    Settleable R t A n Γ ↔ Settleable R' t A n Γ :=
  ⟨settleable_of_mentionSome_subset h.subset, settleable_of_mentionSome_subset h.superset⟩

theorem depth_congr (h : mentionSome R = mentionSome R') : depth R t A Γ = depth R' t A Γ := by
  simp only [depth, settleable_congr h]

end Cascade.Settling
