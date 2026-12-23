import Cascade.Answer.Field

/-!
# Negative observations with coverage and a detection limit

A history assigns a quantity to each point (a place, an instant, or a place at an instant).  The observation "nothing
detected on the covered points `C`, with detection limit `θ`" keeps the histories that stay below `θ` on `C`
(`NotDetected C θ`).

* `notDetected_anti_cover`, `notDetected_mono_limit`, `field_anti_cover` — more coverage or a finer limit only
  removes compatible histories, and more coverage never adds a possible answer.
* `absent_underdetermined` — if there is a point and something positive lies below the limit, "the quantity is zero
  everywhere" stays open, even with total coverage.
* `uncovered_underdetermined` — if the scale has a nonzero value, the quantity at a point outside the coverage is left
  open, whatever the (positive) limit.
* `below_limit_determined` — with a positive limit the observation settles any bound no finer than the limit, on any
  part of the covered points.
* `covered_zero_determined` — with a positive limit and exact detection (nothing positive below the limit) of a
  nonnegative quantity the observation settles "zero on the covered points"; if the quantity can also be
  positive, it settles "zero everywhere" exactly when every point is covered (`everywhere_zero_determined_iff`).
-/

namespace Cascade.Observation.Coverage
open Cascade.Answer

variable {X V : Type} [LinearOrder V] [Zero V]

/-- The histories compatible with "nothing detected on `C` at detection limit `θ`".  A point may include the test
condition and the time. -/
def NotDetected (C : Set X) (θ : V) : Set (X → V) := {h | ∀ x ∈ C, h x < θ}

theorem notDetected_anti_cover {C C' : Set X} (hC : C ⊆ C') (θ : V) : NotDetected C' θ ⊆ NotDetected C θ :=
  fun _ h x hx => h x (hC hx)

theorem notDetected_mono_limit (C : Set X) {θ θ' : V} (hθ : θ ≤ θ') : NotDetected C θ ⊆ NotDetected C θ' :=
  fun _ h x hx => lt_of_lt_of_le (h x hx) hθ

theorem field_anti_cover {A : Type} {C C' : Set X} (hC : C ⊆ C') (θ : V) (q : (X → V) → A) :
    Field (NotDetected C' θ) q ⊆ Field (NotDetected C θ) q := Field.mono (notDetected_anti_cover hC θ) q

/-- "The quantity is zero everywhere." -/
def AbsentEverywhere : (X → V) → Prop := fun h => ∀ x, h x = 0

theorem absent_underdetermined [Nonempty X] (C : Set X) {θ ε : V} (hε : 0 < ε) (hεθ : ε < θ) :
    Field.Underdetermined (NotDetected C θ) (AbsentEverywhere (X := X) (V := V)) := by
  refine ⟨fun _ => 0, fun _ _ => lt_trans hε hεθ, fun _ => ε, fun _ _ => hεθ, ?_⟩
  have h1 : AbsentEverywhere (fun _ : X => (0 : V)) = True := eq_true fun _ => rfl
  have h2 : AbsentEverywhere (fun _ : X => ε) = False :=
    eq_false fun h => (ne_of_gt hε) (h (Classical.arbitrary X))
  rw [h1, h2]; exact fun h => h ▸ trivial

theorem uncovered_underdetermined (C : Set X) {θ : V} (hθ : 0 < θ) {x₀ : X} (hx₀ : x₀ ∉ C) {v : V}
    (hv : v ≠ 0) : Field.Underdetermined (NotDetected C θ) (fun h : X → V => h x₀) := by
  classical
  refine ⟨fun _ => 0, fun _ _ => hθ, fun x => if x = x₀ then v else 0, fun x hx => ?_, ?_⟩
  · have : x ≠ x₀ := fun h => hx₀ (h ▸ hx)
    simp [this, hθ]
  · simp only [ite_true]; exact fun h => hv h.symm

theorem below_limit_determined {C D : Set X} (hD : D ⊆ C) {θ θ' : V} (hθ : θ ≤ θ') (h0 : 0 < θ) :
    Field.Determined (NotDetected C θ) (fun h : X → V => ∀ x ∈ D, h x < θ') True :=
  ⟨⟨fun _ => 0, fun _ _ => h0⟩, fun _ hh => eq_true fun x hx => lt_of_lt_of_le (hh x (hD hx)) hθ⟩

/-- Detection is **exact** at `θ` when no positive amount lies below it. -/
def Exact (θ : V) : Prop := ∀ v : V, 0 ≤ v → v < θ → v = 0

theorem covered_zero_determined (C : Set X) {θ : V} (h0 : 0 < θ) (hex : Exact θ) :
    Field.Determined ({h | h ∈ NotDetected C θ ∧ ∀ x, 0 ≤ h x}) (fun h : X → V => ∀ x ∈ C, h x = 0) True :=
  ⟨⟨fun _ => 0, fun _ _ => h0, fun _ => le_refl 0⟩,
   fun h hh => eq_true fun x hx => hex (h x) (hh.2 x) (hh.1 x hx)⟩

theorem everywhere_zero_determined_iff (C : Set X) {θ : V} (h0 : 0 < θ) (hex : Exact θ) {v : V} (hv : 0 < v) :
    Field.Determined ({h | h ∈ NotDetected C θ ∧ ∀ x, 0 ≤ h x}) (AbsentEverywhere (X := X) (V := V)) True ↔
      C = Set.univ := by
  classical
  constructor
  · intro hd
    by_contra hC
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∉ C := by
      by_contra hne
      exact hC (Set.eq_univ_of_forall fun x => by_contra fun hx => hne ⟨x, hx⟩)
    have hmem : (fun x => if x = x₀ then v else (0 : V)) ∈
        {h : X → V | h ∈ NotDetected C θ ∧ ∀ x, 0 ≤ h x} := by
      refine ⟨fun x hx => ?_, fun x => ?_⟩
      · have : x ≠ x₀ := fun h => hx₀ (h ▸ hx)
        simp [this, h0]
      · by_cases hx : x = x₀ <;> simp [hx, hv.le]
    have := of_eq_true (hd.2 _ hmem) x₀
    simp only [ite_true] at this
    exact (ne_of_gt hv) this
  · intro hC
    refine ⟨⟨fun _ => 0, fun _ _ => h0, fun _ => le_refl 0⟩, fun h hh => eq_true fun x => ?_⟩
    exact hex (h x) (hh.2 x) (hh.1 x (hC ▸ trivial))

end Cascade.Observation.Coverage
