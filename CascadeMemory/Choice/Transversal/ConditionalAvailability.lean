import CascadeMemory.Choice.Transversal.Basic
import CascadeMemory.Settling.Obstructions.AccessWitnessBound

/-!
# Tests available only in some situations

When which tests can be made, or what they read, depends on an unknown organization, take as situations the pairs of
an organization and a state.  A dependent reading is then a test on the pairs, so the sufficient choices are again
the transversals of the sets of breaking tests (`sufficient_iff_hits`, and `sufficient_partIssue_iff` for a
single-valued demand).

Availability is not of this kind unless a failed attempt is itself an outcome.  If a test may be made only where it is
known to be available, a strategy asks a test only when it is available throughout the current cell
(`AsksAvailable`).  With finitely many tests and a response available, such a strategy settles exactly when every
nonempty part without a common response is broken by some test available throughout that part
(`settles_available_iff`).  The sets of usable tests are thus again the transversals of a family, but the edge of a
part keeps only the tests available on all of it.  Reading an unavailable test as a further outcome would add the tests
whose availability varies on the part, which is right only when the failure can be seen and costs nothing.

In either form the usable sets of tests are upward closed.  With finitely many tests, a test lies in every minimal
usable set exactly when all the other tests together are not usable (`mem_minimal_iff`).
-/

set_option autoImplicit false

namespace Cascade.Choice.Transversal

open _root_.Inquiry.Resolution Settling

variable {X Y ι O : Type}

/-- `σ` asks a test only where it is available throughout the current cell; test `i` is available on `av i`. -/
def AsksAvailable (t : ι → X → O) (av : ι → Set X) : Strat ι O Y → Set X → Prop
  | .stop _, _ => True
  | .ask i k, Γ => Γ ⊆ av i ∧ ∀ o, AsksAvailable t av (k o) (cell t Γ i o)

theorem settles_available_iff [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O) (av : ι → Set X) (A : Finset ι)
    (Γ : Set X) :
    (∃ (σ : Strat ι O Y) (n : ℕ), σ.Within ↑A n ∧ AsksAvailable t av σ Γ ∧ settles R t σ Γ) ↔
      ∀ S ⊆ Γ, S.Nonempty → S ∉ mentionSome R → ∃ i ∈ A, S ⊆ av i ∧ Breaks t i S := by
  classical
  constructor
  · rintro ⟨σ, n, hw, ha, hs⟩
    induction σ generalizing n Γ with
    | stop y => exact fun S hS _ hn => (hn ⟨y, fun x hx => hs x (hS hx)⟩).elim
    | ask i k ih =>
      intro S hS hne hn
      obtain _ | n := n
      · exact hw.elim
      by_cases hb : Breaks t i S
      · exact ⟨i, hw.1, fun x hx => ha.1 (hS hx), hb⟩
      obtain ⟨x, hx⟩ := hne
      have hc : S ⊆ cell t Γ i (t i x) := fun y hy =>
        ⟨hS hy, by_contra fun h => hb ⟨y, hy, x, hx, h⟩⟩
      exact ih (t i x) _ n (hw.2 _) (ha.2 _) (hs _) S hc ⟨x, hx⟩ hn
  · intro h
    suffices ∀ (A : Finset ι) (Γ : Set X),
        (∀ S ⊆ Γ, S.Nonempty → S ∉ mentionSome R → ∃ i ∈ A, S ⊆ av i ∧ Breaks t i S) →
        ∃ σ : Strat ι O Y, σ.Within ↑A A.card ∧ AsksAvailable t av σ Γ ∧ settles R t σ Γ from
      (this A Γ h).imp fun σ hσ => ⟨A.card, hσ⟩
    intro A
    induction A using Finset.strongInduction with
    | H A ih =>
      intro Γ h
      by_cases hΓ : Γ ∈ mentionSome R
      · obtain ⟨y, hy⟩ := hΓ
        exact ⟨.stop y, trivial, trivial, hy⟩
      have hne : Γ.Nonempty := Set.nonempty_iff_ne_empty.2 fun e =>
        hΓ (e ▸ Settling.Obstructions.AccessWitness.empty_mem_mentionSome R)
      obtain ⟨i, hi, hav, -⟩ := h Γ subset_rfl hne hΓ
      have hsub : ∀ o, ∃ σ : Strat ι O Y, σ.Within ↑(A.erase i) (A.erase i).card ∧
          AsksAvailable t av σ (cell t Γ i o) ∧ settles R t σ (cell t Γ i o) := by
        intro o
        refine ih _ (Finset.erase_ssubset hi) _ fun S hS hSne hSn => ?_
        obtain ⟨j, hj, hjav, hb⟩ := h S (fun x hx => (hS hx).1) hSne hSn
        refine ⟨j, Finset.mem_erase.2 ⟨fun e => ?_, hj⟩, hjav, hb⟩
        subst e
        obtain ⟨x, hx, y, hy, hxy⟩ := hb
        exact hxy (((hS hx).2).trans ((hS hy).2).symm)
      choose k hk using hsub
      refine ⟨.ask i k, ?_, ⟨hav, fun o => (hk o).2.1⟩, fun o => (hk o).2.2⟩
      rw [← Finset.card_erase_add_one hi]
      exact ⟨hi, fun o => within_mono (by simp) (k o) le_rfl (hk o).1⟩

theorem mem_minimal_iff [Finite ι] {F : Set (Set ι)} (hF : IsUpperSet F) (i : ι) :
    (∀ J, Minimal (· ∈ F) J → i ∈ J) ↔ {i}ᶜ ∉ F := by
  constructor
  · intro h hc
    obtain ⟨J, hJ, hmin⟩ := (Set.toFinite F).exists_le_minimal hc
    exact hJ (h J hmin) rfl
  · intro h J hJ
    by_contra hi
    exact h (hF (fun x hx e => hi (e ▸ hx)) hJ.1)

end Cascade.Choice.Transversal
