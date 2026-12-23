import CascadeMemory.Settling.Remedies.Counterexamples

/-!
# Settling while access changes

What may be read next depends on a state that each reading changes, according to the test and its outcome; the case
stays as it is.  The state may be the set of tests still accessible, from which a reading removes some.

A strategy that first reads a test settles iff the test is accessible and each outcome's cell is settleable from the
state that the outcome leaves (`settlesFrom_ask_iff`).  When readings remove tests according to their outcomes, the
report of a test that some settling strategy reads first is sufficient (`reportSuffices_of_settlesFrom_ask`).  Removal
that depends on the test alone is a special case (`settleableFrom_sdiff_iff`), so a sufficient report of an accessible
test need not be worth a reading (`Examples.TwoSwitchParity.not_forall_report_worth_reading`).

If no reading adds an accessible test, a family settleable from a state within an allowance is settleable within it by
the tests accessible there (`settleable_of_settleableFrom`).

A family is not settleable from a state within an allowance exactly when some sequence of sets of states with families
defeats every reading (`not_settleableFrom_iff`).  Inseparable cases are not necessary for this, even with finite
access: when reading either bit destroys access to the other, parity is not settleable
(`Examples.TwoSwitchParity.not_settleableD`), though the two tests together tell all four cases apart.

When reading the first bit destroys access to the second and not conversely, no strategy that begins with the first bit
settles parity (`Counterexamples.oneWay_x_first_never`), and one that begins with the second settles it in two readings
(`Counterexamples.oneWay_settles_two`).
-/

set_option autoImplicit false

namespace Cascade.Settling.Remedies

open _root_.Inquiry.Resolution
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

variable {X Y ι O Q : Type}

/-- From state `q`, `σ` asks at most `n` tests along any branch, each accessible in the state then reached.  In state
`q` the tests `acc q` are accessible, and reading `i` with outcome `o` leads to the state `next q i o`. -/
def _root_.Cascade.Inquiry.DisturbingTests.BoundedDisturbance.Tree.WithinFrom (acc : Q → Set ι)
    (next : Q → ι → O → Q) : Q → Tree ι O Y → ℕ → Prop
  | _, .done _, _ => True
  | _, .ask _ _, 0 => False
  | q, .ask i k, n + 1 => i ∈ acc q ∧ ∀ o, (k o).WithinFrom acc next (next q i o) n

def SettleableFrom (R : X → Y → Prop) (t : ι → X → O) (acc : Q → Set ι) (next : Q → ι → O → Q) (q : Q) (n : ℕ)
    (Γ : Set X) : Prop :=
  ∃ σ : Tree ι O Y, Tree.WithinFrom acc next q σ n ∧ settles R t σ Γ

variable {R : X → Y → Prop} {t : ι → X → O} {acc : Q → Set ι} {next : Q → ι → O → Q} {q : Q} {n : ℕ} {Γ : Set X}

theorem settleableFrom_sdiff_iff {D : ι → Set ι} {A : Set ι} :
    SettleableFrom R t id (fun A i _ => A \ D i) A n Γ ↔ SettleableD R t D A n Γ := by
  have (σ : Tree ι O Y) : ∀ A n, Tree.WithinFrom id (fun A i _ => A \ D i) A σ n ↔ Tree.WithinD D A σ n := by
    induction σ with
    | done y => simp [Tree.WithinFrom, Tree.WithinD]
    | ask i k ih => rintro A (_ | n) <;> simp [Tree.WithinFrom, Tree.WithinD, ih]
  simp [SettleableFrom, SettleableD, this]

theorem settlesFrom_ask_iff {i : ι} :
    (∃ k, Tree.WithinFrom acc next q (.ask i k) (n + 1) ∧ settles R t (.ask i k) Γ) ↔
      i ∈ acc q ∧ ∀ o, SettleableFrom R t acc next (next q i o) n (cell t Γ i o) := by
  refine ⟨fun ⟨k, hw, hs⟩ => ⟨hw.1, fun o => ⟨k o, hw.2 o, hs o⟩⟩, fun ⟨hi, h⟩ => ?_⟩
  choose k hk using h
  exact ⟨k, ⟨hi, fun o => (hk o).1⟩, fun o => (hk o).2⟩

theorem settleableFrom_mono [Preorder Q] (ha : Monotone acc) (hn : ∀ i o, Monotone (next · i o))
    {q' : Q} (hq : q ≤ q') :
    SettleableFrom R t acc next q n Γ → SettleableFrom R t acc next q' n Γ := by
  rintro ⟨σ, hw, hs⟩
  refine ⟨σ, ?_, hs⟩
  clear hs
  induction σ generalizing q q' n with
  | done y => trivial
  | ask i k ih =>
    cases n with
    | zero => exact hw
    | succ n => exact ⟨ha hq hw.1, fun o => ih o (hn i o hq) (hw.2 o)⟩

theorem settleable_of_settleableFrom (h : ∀ q i o, acc (next q i o) ⊆ acc q) :
    SettleableFrom R t acc next q n Γ → Settleable R t (acc q) n Γ := by
  rintro ⟨σ, hw, hs⟩
  refine ⟨σ, ?_, hs⟩
  clear hs
  induction σ generalizing q n with
  | done y => trivial
  | ask i k ih =>
    cases n with
    | zero => exact hw
    | succ n => exact ⟨hw.1, fun o => within_mono (h q i o) (k o) le_rfl (ih o (hw.2 o))⟩

theorem reportSuffices_of_settlesFrom_ask {D : ι → O → Set ι} {A : Set ι} {i : ι} {k : O → Tree ι O Y}
    (hw : Tree.WithinFrom id (fun A i o => A \ D i o) A (.ask i k) (n + 1)) (hs : settles R t (.ask i k) Γ) (o : O) :
    SettleableFrom R t id (fun A i o => A \ D i o) A n (fibre (t i) Γ o) :=
  settleableFrom_mono (next := fun A i o => A \ D i o) monotone_id (fun _ _ _ _ h => Set.sdiff_subset_sdiff_left h)
    Set.sdiff_subset
    ((settlesFrom_ask_iff.1 ⟨k, hw, hs⟩).2 o)

theorem not_settleableFrom_iff :
    ¬ SettleableFrom R t acc next q n Γ ↔ ∃ F : ℕ → Set (Q × Set X), (∀ k, ∀ s ∈ F k, s.2 ∉ mentionSome R) ∧
      (∀ k, ∀ s ∈ F (k + 1), ∀ i ∈ acc s.1, ∃ o, (next s.1 i o, cell t s.2 i o) ∈ F k) ∧ (q, Γ) ∈ F n := by
  refine ⟨fun h => ⟨fun k => {s | ¬ SettleableFrom R t acc next s.1 k s.2}, fun k s hs ⟨y, hy⟩ =>
    hs ⟨.done y, trivial, hy⟩, fun k s hs i hi => ?_, h⟩, ?_⟩
  · by_contra! hc
    obtain ⟨c, hc⟩ := settlesFrom_ask_iff.2 ⟨hi, fun o => not_not.1 (hc o)⟩
    exact hs ⟨_, hc⟩
  · rintro ⟨F, h0, h1, hF⟩ ⟨σ, hw, hs⟩
    induction σ generalizing q n Γ with
    | done y => exact h0 _ _ hF ⟨y, hs⟩
    | ask i k ih =>
      cases n with
      | zero => exact hw
      | succ n =>
        obtain ⟨o, ho⟩ := h1 n _ hF i hw.1
        exact ih o ho (hw.2 o) (hs o)

theorem Counterexamples.oneWay_x_first_never (n : ℕ) (k : Bool → Tree Bool Bool Bool)
    (hw : Tree.WithinD D1 Set.univ (.ask false k) n) :
    ¬ settles Examples.TwoSwitchParity.R Examples.TwoSwitchParity.t (.ask false k) Set.univ := fun hs => by
  cases n with
  | zero => exact hw
  | succ n =>
    refine not_settles_of_inseparable_within _ _ (a := (false, false)) (b := (false, true)) ?_ ?_ (k false) n
      (cell _ Set.univ false false) (Tree.within_of_withinD D1 _ n (hw.2 false))
      ⟨trivial, rfl⟩ ⟨trivial, rfl⟩ (hs false)
    · simp [D1, Examples.TwoSwitchParity.t]
    · simp [Examples.TwoSwitchParity.R]

end Cascade.Settling.Remedies
