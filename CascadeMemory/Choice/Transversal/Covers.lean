import CascadeMemory.Choice.Transversal.Basic
import CascadeMemory.Settling.Remedies.ReportSufficiency
import CascadeMemory.Settling.Obstructions.AccessWitnessBound

/-!
# Least sufficient reports and least supplies of tests are covering problems

With no readings left and a response available, the least number of outcomes that a sufficient report takes on `Γ` is
the least number of responses covering `Γ` (`exists_report_zero_iff_cover`).  Conversely, any set cover instance is a
choice of tests: with the elements and one extra point as situations, "is it the extra point?" as demand and membership
in the sets as tests, a choice is sufficient iff its sets cover (`sufficient_isNone_iff_cover`).  Set cover is known to
be NP-complete, and sufficiency is checked cell by cell; so deciding from explicit tables whether some sufficient
report has at most `k` outcomes, or some sufficient choice at most `k` tests, is NP-complete, for choices of tests
already when every situation accepts one response.

For a question `q`, every choice of tests is in turn a set cover problem.  A choice settles `q` iff it separates every
pair with different answers (`sufficient_partIssue_iff`), so the points to cover are those pairs, and each test covers
the pairs it separates.  Beside a reading `s` already taken, the pairs to cover are only those that `s` confuses for
`q`: equal under `s`, with different answers (`Cascade.Family.Expansion.Refinement.resolves_pair_iff`).  With `s`
constant these are all the pairs with different answers, and if moreover `q` is injective they are all pairs of distinct
situations, which is minimum test collection.  The known greedy bound for set cover therefore applies: taking at each
step a test that separates the most confused pairs still left gives a sufficient choice, when there is one, of at most
`1 + log n` times the least size, where `n ≥ 1` is the number of pairs that `s` confuses for `q`.

A joint report of the sources in `J` suffices with no readings left exactly when `J` is a sufficient choice
(`reportSuffices_zero_iff_sufficient`).  With a price on each source, the cheapest sufficient joint report is therefore
a least-price hitting set of the sets of sources that break the obstructions (`sufficient_iff_hits`).  Cheapness and
refinement then come apart: for parity of two bits the reports of `x` and of `y` both suffice with one reading left
(`Settling.Remedies.Examples.TwoSwitchParity.reportX_suffices`, `reportY_suffices`), and neither refines the other
(`parity_reports_incomparable`), so any price making one source dearer makes the other report strictly cheapest
without being comparable to it.

The NP-completeness and the greedy bound are cited, not proved; only the reductions are proved.
-/

set_option autoImplicit false

namespace Cascade.Choice.Transversal

open _root_.Inquiry.Resolution Settling Settling.Remedies

theorem exists_report_zero_iff_cover {X Y ι O : Type} [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O)
    (A : Set ι) (Γ : Set X) (k : ℕ∞) :
    (∃ (β : Type) (f : X → β), ReportSuffices R t A 0 Γ f ∧ (f '' Γ).encard ≤ k) ↔
      ∃ S : Set Y, S.encard ≤ k ∧ ∀ x ∈ Γ, ∃ y ∈ S, R x y := by
  classical
  constructor
  · rintro ⟨β, f, hf, hk⟩
    choose y hy using fun b => (settleable_zero_iff R t A _).1 (hf b)
    exact ⟨y '' (f '' Γ), (Set.encard_image_le _ _).trans hk,
      fun x hx => ⟨y (f x), ⟨f x, ⟨x, hx, rfl⟩, rfl⟩, hy (f x) x ⟨hx, rfl⟩⟩⟩
  · rintro ⟨S, hk, hS⟩
    choose y hyS hy using hS
    let f : X → Y := fun x => if hx : x ∈ Γ then y x hx else Classical.arbitrary Y
    refine ⟨Y, f, fun b => (settleable_zero_iff R t A _).2 ⟨b, ?_⟩, (Set.encard_le_encard ?_).trans hk⟩
    · rintro x ⟨hx, rfl⟩
      simpa [f, hx] using hy x hx
    · rintro _ ⟨x, hx, rfl⟩
      simpa [f, hx] using hyS x hx

theorem sufficient_isNone_iff_cover {U ι : Type} (S : ι → Set U) (B : Set ι) :
    Sufficient (partIssue Option.isNone) (fun j (x : Option U) => ∃ u, x = some u ∧ u ∈ S j) B Set.univ ↔
      ∀ u, ∃ j ∈ B, u ∈ S j := by
  rw [sufficient_partIssue_iff]
  constructor
  · intro h u
    obtain ⟨j, hj, hne⟩ := h none trivial (some u) trivial (by simp)
    exact ⟨j, hj, by_contra fun hu => hne (by simp [hu])⟩
  · intro h x _ x' _ hxx'
    have key : ∀ u, ∃ j ∈ B,
        (∃ v, (none : Option U) = some v ∧ v ∈ S j) ≠ ∃ v, some u = some v ∧ v ∈ S j :=
      fun u => (h u).imp fun j ⟨hj, hu⟩ => ⟨hj, by simp [hu]⟩
    cases x <;> cases x'
    · exact absurd rfl hxx'
    · exact key _
    · exact (key _).imp fun j ⟨hj, hne⟩ => ⟨hj, Ne.symm hne⟩
    · exact absurd rfl hxx'

theorem reportSuffices_zero_iff_sufficient {X Y ι O κ Q : Type} [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O)
    (A : Set ι) (s : κ → X → Q) (J : Set κ) (Γ : Set X) :
    ReportSuffices R t A 0 Γ (fun x (j : J) => s j x) ↔ Sufficient (mentionSome R) s J Γ := by
  rw [sufficient_iff_cells (Settling.Obstructions.AccessWitness.empty_mem_mentionSome R)]
  exact forall_congr' fun c => settleable_zero_iff R t A _

theorem parity_reports_incomparable :
    open Examples.TwoSwitchParity in
    ¬ (∀ c c', t readX c = t readX c' → t readY c = t readY c') ∧
      ¬ (∀ c c', t readY c = t readY c' → t readX c = t readX c') := by
  simp only [Examples.TwoSwitchParity.t, Examples.TwoSwitchParity.readX, Examples.TwoSwitchParity.readY]
  decide

end Cascade.Choice.Transversal
