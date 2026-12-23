import CascadeMemory.Choice.Transversal.Basic
import CascadeMemory.Settling.Obstructions.Characterization
import CascadeMemory.Choice.Transversal.ExactConverses

open Cascade.Choice.Transversal.ExactConverses (PairCriterion)

/-!
# Sufficiency and settling with finite access, and boundary examples

* `exists_settleable_iff_sufficient`: with finite access, some allowance settles iff the access is sufficient
  (`Cascade.Settling.settleable_iff_no_obstruction` composed with `sufficient_iff_no_obstruction`); needs
  `[Nonempty Y]` (`nonempty_response_needed`).  For tests added to an access already held see
  `Allowance.settleable_union_iff_hits`.
* `pairCriterion_empty_issue`, `pairwiseWitnessed_of_pairCriterion`: the converse of the pair
  criterion fails for the empty issue and holds once `∅ ∈ I`.
* `cantor_sufficient`, `cantor_no_finite`: finite outcomes and a closed profile image
  (`Compactness.cantor_profile_image_closed`) do *not* make a sufficient access have a finite sufficient sub-choice.
* `nT`: the tests "is it `i`?" on `ℕ`.  All of them together are sufficient for naming the number
  (`Compactness.nat_locallyCertified`), yet no allowance settles it (`Settling.Limits.InfiniteFamily.never`).
-/

namespace Cascade.Choice.Transversal.BoundaryWitnesses

open _root_.Inquiry.Resolution Inquiry.Issues.MentionSome Transversal Settling

/-! ## Access -/

section Access

variable {X Y ι O : Type}

/-- With finite access and some response, settleable at some allowance iff the access is
sufficient for `mentionSome R`. -/
theorem exists_settleable_iff_sufficient [Nonempty Y] (R : X → Y → Prop) (t : ι → X → O)
    (A : Finset ι) (Γ : Set X) :
    (∃ n, Settleable R t (↑A : Set ι) n Γ) ↔ Sufficient (mentionSome R) t (↑A : Set ι) Γ := by
  rw [settleable_iff_no_obstruction, sufficient_iff_no_obstruction (mentionSome_down R)]
  constructor
  · rintro h S ⟨hS, hne, hnI, hins⟩
    exact hnI (h S hS hne hins)
  · intro h Δ hΔ hne hins
    by_contra hc
    exact h Δ ⟨hΔ, hne, hc, hins⟩

theorem strat_empty : Strat Unit Unit Empty → False
  | .stop e => e.elim
  | .ask _ k => strat_empty (k ())

/-- `[Nonempty Y]` is needed in the composition: with no responses and `Γ = ∅`, the empty access is
(vacuously) sufficient but no strategy exists. -/
theorem nonempty_response_needed :
    Sufficient (mentionSome (fun (_ : Unit) (_ : Empty) => True)) (fun (_ : Unit) (_ : Unit) => ())
        (↑(∅ : Finset Unit) : Set Unit) (∅ : Set Unit) ∧
    ¬ ∃ n, Settleable (fun (_ : Unit) (_ : Empty) => True) (fun (_ : Unit) (_ : Unit) => ())
        (↑(∅ : Finset Unit) : Set Unit) n (∅ : Set Unit) :=
  ⟨fun _ hx => hx.elim, fun ⟨_, σ, _, _⟩ => strat_empty σ⟩

end Access

/-! ## The converse of the pair criterion -/

section Pairs

variable {X ι O : Type}


/-- For the empty issue the pair criterion is exact for all tests, choices and states, yet the issue
is downward closed and not pairwise witnessed. So "valid for every Γ and J only if pairwise
witnessed" needs `∅ ∈ I` (or obstructions taken nonempty). -/
theorem pairCriterion_empty_issue :
    DownClosed (∅ : Issue X) ∧ ¬ PairwiseWitnessed (∅ : Issue X) ∧
    ∀ (t : ι → X → O) (J : Set ι) (Γ : Set X),
      (Sufficient (∅ : Issue X) t J Γ ↔ PairCriterion (∅ : Issue X) t J Γ) := by
  refine ⟨fun _ _ _ h => absurd h (Set.notMem_empty _),
    fun h => Set.notMem_empty _ (h ∅ fun _ hx => hx.elim), fun t J Γ => ⟨?_, ?_⟩⟩
  · intro h x hx
    exact absurd (h x hx) (Set.notMem_empty _)
  · intro h x hx
    obtain ⟨i, -, hne⟩ := h x hx x hx (Set.notMem_empty _)
    exact absurd rfl hne

/-- With `∅ ∈ I`, the converse holds: if the pair criterion is exact for every state (already with
the empty choice), the issue is pairwise witnessed. -/
theorem pairwiseWitnessed_of_pairCriterion {I : Issue X} (hI : DownClosed I) (h0 : (∅ : Set X) ∈ I)
    (t : ι → X → O)
    (h : ∀ Γ : Set X, Sufficient I t ∅ Γ ↔ PairCriterion I t ∅ Γ) : PairwiseWitnessed I := by
  intro S hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact h0
  · have hsuff : Sufficient I t ∅ S := (h S).2 fun a ha b hb hab => absurd (hS a ha b hb) hab
    exact hI (jointCell t ∅ S x) S (fun y hy => ⟨hy, fun i hi => hi.elim⟩) (hsuff x hx)

end Pairs

/-! ## Compactness: finite outcomes and a closed profile image are not enough -/

section Cantor

def cT (i : ℕ) (x : ℕ → Bool) : Bool := x i

/-- Two responses: `true` exactly at the all-`false` sequence. -/
def cR (x : ℕ → Bool) (b : Bool) : Prop := (b = true ↔ ∀ n, x n = false)

/-- The whole access is sufficient. -/
theorem cantor_sufficient : Sufficient (mentionSome cR) cT Set.univ Set.univ := by
  intro x _
  by_cases hx : ∀ n, x n = false
  · refine ⟨true, fun x' hx' => ?_⟩
    have : x' = x := funext fun i => hx'.2 i trivial
    subst this
    simpa [cR] using hx
  · refine ⟨false, fun x' hx' => ?_⟩
    have : x' = x := funext fun i => hx'.2 i trivial
    subst this
    simpa [cR] using hx

/-- No finite sub-choice is sufficient. -/
theorem cantor_no_finite (B : Finset ℕ) : ¬ Sufficient (mentionSome cR) cT (↑B : Set ℕ) Set.univ := by
  intro h
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset B
  obtain ⟨b, hb⟩ := h (fun _ => false) trivial
  have h0 := hb (fun _ => false) ⟨trivial, fun _ _ => rfl⟩
  have h1 := hb (fun n => decide (n = m)) ⟨trivial, fun i hi => by
    have : i ≠ m := fun e => hm (e ▸ hi)
    simp [cT, this]⟩
  have hb' : b = «true» := h0.2 fun _ => rfl
  have := (h1.1 hb') m
  simp at this

end Cantor

/-! ## ℕ with "is it i?" -/

section NatAccess

def nT (i x : ℕ) : Bool := decide (x = i)

end NatAccess

end Cascade.Choice.Transversal.BoundaryWitnesses
