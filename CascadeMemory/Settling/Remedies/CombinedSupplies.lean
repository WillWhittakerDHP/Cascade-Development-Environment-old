import CascadeMemory.Choice.Transversal.QuestionTrees
import CascadeMemory.Settling.Obstructions.Limits
import CascadeMemory.Settling.Remedies.ReportComparison

/-!
# What supplies of different kinds are worth

With finite access, some response at all and no bound on the number of readings, further tests, an advance report, a
confinement of the cases and a coarser demand are interchangeable: together they let the inquiry finish iff each
obstruction left by the tests held is broken by a further test, split by the report, not inside the confinement, or
given a common response by the coarser demand (`exists_reportSuffices_iff`).  So, for a chosen demand, finding the
cheapest supply from priced tests, reports and confinements is one least-price hitting set problem: each item removes
a set of obstructions, several reports count as one joint report, and several confinements as their intersection.  Two
items trade against each other through the obstructions they remove and through nothing else.  Several coarsenings at
once are one further demand, not the union of what each removes.  A lift of the cases removes nothing unless it brings
a test, a report or a demand that does not factor through it (`settleable_lift_iff`).

Within a bounded number of readings the exchange is one-sided: a report whose value `k` readings can determine is
worth at most `k` readings (`settleable_add_of_reportSuffices`).  A report that they cannot determine can be worth
more than any number: with the first bit alone accessible, the report of the second settles parity in one reading
(`Examples.TwoSwitchParity.reportY_suffices`) and no number of readings does without it.

When a free reading of a test `j` lets `n` readings finish although `n + 1` would not without it, no reading in hand
determines its outcome.  When there is some response, the exact condition is that some question tree beginning with
`j`, and going on with at most `n` tests in hand, splits every set of live cases without a common response on that
set's own route, while no tree of at most `n + 1` tests in hand does (`reading_crosses_iff`).  This is the split
criterion for question trees (`settleable_iff_exists_splitOnRoute`) applied to both sides; it does not compare
directly the obstructions left before the reading of `j` with those left after it, and no such condition is given.
-/

set_option autoImplicit false

namespace Cascade.Settling.Remedies

open _root_.Inquiry.Resolution Choice.Transversal Choice.Transversal.Allowance

variable {X Y ι O β : Type} {R R' : X → Y → Prop} {t : ι → X → O} {A : Set ι} {n : ℕ} {Γ : Set X}

theorem reportSuffices_of_refines_of_nonempty {γ : Type} {f : X → β} {g : X → γ} (hΓ : Γ.Nonempty)
    (hfg : ∀ x ∈ Γ, ∀ x' ∈ Γ, g x = g x' → f x = f x') (h : ReportSuffices R t A n Γ f) : ReportSuffices R t A n Γ g := by
  obtain ⟨x, hx⟩ := hΓ
  obtain ⟨σ, hw, hs⟩ := h (f x)
  obtain ⟨y, -⟩ := FreeAccess.settlesAt_full_cell R t A σ n _ x hw ((settles_iff_forall_settlesAt ..).1 hs x ⟨hx, rfl⟩)
  have : Inhabited Y := ⟨y⟩
  exact reportSuffices_of_refines R t hfg h

theorem settleable_add_of_reportSuffices {f : X → β} {k : ℕ} (hf : Settleable (fun x b => f x = b) t A k Γ)
    (h : ReportSuffices R t A n Γ f) : Settleable R t A (n + k) Γ := by
  induction k generalizing Γ with
  | zero =>
    obtain ⟨b, hb⟩ := (Settling.settleable_zero_iff ..).1 hf
    refine settleable_mono R t subset_rfl le_rfl ?_ (h b)
    exact fun x hx => ⟨hx, hb x hx⟩
  | succ k ih =>
    obtain ⟨b, hb⟩ | ⟨i, hi, hc⟩ := (Settling.settleable_succ_iff ..).1 hf
    · refine settleable_mono R t subset_rfl (Nat.le_add_right ..) ?_ (h b)
      exact fun x hx => ⟨hx, hb x hx⟩
    · refine (Settling.settleable_succ_iff ..).2 (.inr ⟨i, hi, fun o => ih (hc o) fun b => ?_⟩)
      refine settleable_mono R t subset_rfl le_rfl ?_ (h b)
      exact fun _ hx => ⟨hx.1.1, hx.2⟩

theorem exists_reportSuffices_iff [DecidableEq ι] [Nonempty Y] (hR : ∀ x y, R x y → R' x y) (A B : Finset ι) (C : Set X)
    (f : X → β) :
    (∃ n, ReportSuffices R' t ↑(A ∪ B) n (Γ ∩ C) f) ↔
      ∀ Δ ⊆ Γ, Δ.Nonempty → Inseparable t ↑A Δ → Δ ∉ mentionSome R →
        (∃ i ∈ B, Breaks t i Δ) ∨ (∃ x ∈ Δ, ∃ x' ∈ Δ, f x ≠ f x') ∨ ¬ Δ ⊆ C ∨ Δ ∈ mentionSome R' := by
  constructor
  · rintro ⟨n, h⟩ Δ hΔ ⟨d, hd⟩ hA -
    by_contra! hc
    obtain ⟨hB, hf, hC, hno⟩ := hc
    obtain ⟨σ, hw, hs⟩ := h (f d)
    refine hno (warrant_of_settles_inseparable R' t _ σ n hw hs (fun x hx => ⟨⟨hΔ hx, hC hx⟩, hf x hx d hd⟩) ⟨d, hd⟩ ?_)
    intro i hi x hx x' hx'
    obtain hi | hi := Finset.mem_union.1 (Finset.mem_coe.1 hi)
    · exact hA i hi x hx x' hx'
    · by_contra hne
      exact hB i hi ⟨x, hx, x', hx', hne⟩
  · refine fun h => ⟨_, fun b =>
      Settling.Limits.complete_of_finite_access R' t _ (A ∪ B).toList (by simp) _ fun Δ hΔ hne hs => ?_⟩
    by_cases hR0 : Δ ∈ mentionSome R
    · exact hR0.imp fun y hy x hx => hR x y (hy x hx)
    obtain ⟨i, hi, x, hx, x', hx', hi'⟩ | ⟨x, hx, x', hx', hf⟩ | hC | h :=
      h Δ (fun x hx => (hΔ hx).1.1) hne (fun i hi => hs i (by simp [Finset.mem_coe.1 hi])) hR0
    · exact (hi' (hs i (by simp [hi]) x hx x' hx')).elim
    · exact (hf ((hΔ hx).2.trans (hΔ hx').2.symm)).elim
    · exact (hC fun x hx => (hΔ hx).1.2).elim
    · exact h

theorem reading_crosses_iff [Nonempty Y] {j : ι} :
    ReportSuffices R t A n Γ (t j) ∧ ¬ Settleable R t A (n + 1) Γ ↔
      (∃ τ : O → Strat ι O Unit, (∀ o, (τ o).Within A n) ∧
        ∀ S ⊆ Γ, S.Nonempty → S ∉ mentionSome R → splitOnRoute t (.ask j τ) S) ∧
      ∀ τ : Strat ι O Unit, τ.Within A (n + 1) → ∃ S ⊆ Γ, S.Nonempty ∧ S ∉ mentionSome R ∧ ¬ splitOnRoute t τ S := by
  rw [settleable_iff_exists_splitOnRoute]
  push Not
  refine and_congr_left fun _ => ⟨fun h => ?_, fun ⟨τ, hw, hs⟩ o => ?_⟩
  · choose τ hw hs using fun o => (settleable_iff_exists_splitOnRoute ..).1 (h o)
    exact ⟨τ, hw, fun S hS hne hno => .inr fun o ho => hs o S (fun x hx => ⟨hS hx, ho x hx⟩) hne hno⟩
  · refine (settleable_iff_exists_splitOnRoute ..).2 ⟨τ o, hw o, fun S hS hne hno => ?_⟩
    obtain ⟨x, hx, x', hx', h⟩ | h := hs S (fun x hx => (hS hx).1) hne hno
    · exact (h ((hS hx).2.trans (hS hx').2.symm)).elim
    · exact h o fun x hx => (hS hx).2

/-! ## The least reports for parity -/

/-- The reports of either bit and of the parity. -/
def Parity.bitReports : List (Bool × Bool → Bool) := [Prod.fst, Prod.snd, fun c => xor c.1 c.2]

theorem Parity.reportSuffices_iff (g : Bool × Bool → β) :
    ReportSuffices Examples.TwoSwitchParity.R Examples.TwoSwitchParity.t Set.univ 1 Set.univ g ↔
      ∃ h ∈ bitReports, ∀ c c', g c = g c' → h c = h c' := by
  constructor
  · intro hs
    have key (a b c : Bool × Bool) (h : g a = g c) (h' : g b = g c) : a = b ∨ a = c ∨ b = c := by
      by_contra! hne
      have h2 := (settleable_one_iff _).1 (hs (g c))
      have h3 : ({a, b, c} : Set (Bool × Bool)).ncard = 3 := Set.ncard_eq_three.2 ⟨a, b, c, hne.1, hne.2.1, hne.2.2, rfl⟩
      have := Set.ncard_le_ncard (s := {a, b, c}) (t := fibre g Set.univ (g c))
        (by rintro _ (rfl | rfl | rfl) <;> simp [fibre, h, h'])
      omega
    have h1 := key (false, false) (false, true) (true, false)
    have h2 := key (false, false) (false, true) (true, true)
    have h3 := key (false, false) (true, false) (true, true)
    have h4 := key (false, true) (true, false) (true, true)
    simp only [bitReports, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, Prod.forall,
      Bool.forall_bool]
    simp at h1 h2 h3 h4
    grind
  · rintro ⟨h, hh, hg⟩
    refine reportSuffices_of_refines _ _ (f := h) (fun c _ c' _ => hg c c') ?_
    simp only [bitReports, List.mem_cons, List.not_mem_nil, or_false] at hh
    obtain rfl | rfl | rfl := hh
    · exact Examples.TwoSwitchParity.reportX_suffices _ trivial
    · exact Examples.TwoSwitchParity.reportY_suffices _ trivial
    · exact better_not_refines.1 _ _

theorem Parity.bitReports_incomparable : bitReports.Pairwise fun h h' =>
    (∃ c c', h c = h c' ∧ h' c ≠ h' c') ∧ ∃ c c', h' c = h' c' ∧ h c ≠ h c' := by
  unfold bitReports; decide

end Cascade.Settling.Remedies
