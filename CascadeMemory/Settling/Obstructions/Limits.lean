import CascadeMemory.Settling.Obstructions.Inseparability
import CascadeMemory.Settling.Strategies.FreeAccess


/-!
# Where the obstruction certificate is complete, and where it is not

1. `InfiniteFamily`: an infinite live family where every case is point-settleable with one reading
   (`InfiniteFamily.point`), no obstruction exists (`InfiniteFamily.no_obstruction`: every nonempty
   inseparable part has a common response), and yet nothing is settleable at any allowance
   (`InfiniteFamily.never`).  So with infinite access the certificate `not_settleable_of_obstruction`
   is sound but not complete.
2. `complete_of_finite_access`: for a finite access set, given by a list `l`, and a nonempty
   response type, absence of an obstruction suffices for settlement within `l.length` readings.
3. `EmptyCases`: with an empty response type the empty family has no obstruction, having no nonempty
   part, yet it is not settleable without a reading (`EmptyCases.empty_Y_zero`).  So 2 needs a
   nonempty response type, already for `l = []`.  With an empty outcome type too, one reading settles it
   (`EmptyCases.empty_Y_one`).
-/

namespace Cascade.Settling.Limits

open _root_.Inquiry.Resolution Settling
open Cascade.Inquiry.DisturbingTests.BoundedDisturbance (Tree)

/-! ## 1. Infinite family: no obstruction, still never settleable -/

namespace InfiniteFamily

def R (x y : ℕ) : Prop := x = y
def t (i x : ℕ) : Bool := decide (x = i)

theorem point : PointSettleable R t Set.univ 1 (Set.univ : Set ℕ) := by
  intro x _
  refine ⟨.ask x (fun _ => .done x), ⟨trivial, fun _ => trivial⟩, ?_⟩
  rintro x' ⟨-, h⟩
  simpa [t, R] using h

theorem no_obstruction (Δ : Set ℕ) (hne : Δ.Nonempty) (hsep : Inseparable t Set.univ Δ) :
    Δ ∈ mentionSome R := by
  obtain ⟨d, hd⟩ := hne
  refine ⟨d, fun x hx => ?_⟩
  have := hsep d trivial x hx d hd
  simpa [t, R] using this

theorem not_settles_infinite :
    ∀ (σ : Tree ℕ Bool ℕ) (n : ℕ) (Γ : Set ℕ), σ.Within Set.univ n → Γ.Infinite →
      ¬ settles R t σ Γ
  | .done y, _, Γ, _, hΓ, hs => by
      obtain ⟨a, ha, b, hb, hab⟩ := hΓ.nontrivial
      exact hab ((hs a ha).trans (hs b hb).symm)
  | .ask _ _, 0, _, hw, _, _ => hw.elim
  | .ask i k, n + 1, Γ, hw, hΓ, hs => by
      refine not_settles_infinite (k false) n (cell t Γ i false) (hw.2 false) ?_ (hs false)
      have : cell t Γ i false = Γ \ {i} := by
        ext x; simp [cell, t]
      rw [this]
      exact hΓ.diff (Set.finite_singleton i)

theorem never (n : ℕ) : ¬ Settleable R t Set.univ n (Set.univ : Set ℕ) := by
  rintro ⟨σ, hw, hs⟩
  exact not_settles_infinite σ n _ hw Set.infinite_univ hs

end InfiniteFamily

/-! ## 2. Finite access: the obstruction certificate is complete -/

variable {X Y ι O : Type}

theorem complete_of_finite_access (R : X → Y → Prop) (t : ι → X → O) (A : Set ι) [Nonempty Y]
    (l : List ι) (hl : ∀ i, i ∈ A ↔ i ∈ l) (Γ : Set X)
    (hno : ∀ Δ ⊆ Γ, Δ.Nonempty → Inseparable t A Δ → Δ ∈ mentionSome R) :
    Settleable R t A l.length Γ := by
  refine FreeAccess.settleable_readAll R t A l (fun i hi => (hl i).2 hi) Γ fun x hx => ?_
  obtain ⟨y, hy⟩ := hno {x' | x' ∈ Γ ∧ ∀ i ∈ l, t i x' = t i x} (fun _ hx' => hx'.1) ⟨x, hx, fun _ _ => rfl⟩
    fun i hi a ha b hb => (ha.2 i ((hl i).1 hi)).trans (hb.2 i ((hl i).1 hi)).symm
  exact ⟨y, fun x' hx' h => hy x' ⟨hx', h⟩⟩

/-! ## 3. Boundary: empty response type, empty outcome type -/

namespace EmptyCases

theorem empty_Y_zero : ¬ Settleable (fun (_ : Empty) (_ : Empty) => True)
    (fun (_ : Unit) (x : Empty) => (x.elim : Empty)) (Set.univ : Set Unit) 0 (∅ : Set Empty) := by
  rw [settleable_zero_iff]
  rintro ⟨y, -⟩
  exact y.elim

theorem empty_Y_one : Settleable (fun (_ : Empty) (_ : Empty) => True)
    (fun (_ : Unit) (x : Empty) => (x.elim : Empty)) (Set.univ : Set Unit) 1 (∅ : Set Empty) :=
  ⟨.ask () (fun o => o.elim), ⟨trivial, fun o => o.elim⟩, fun o => o.elim⟩

end EmptyCases

end Cascade.Settling.Limits
