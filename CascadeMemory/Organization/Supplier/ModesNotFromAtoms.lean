import Organization.ProductMeaning
import Organization.Supplier
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The structural relations do not tell which modes there are

A mode of an organization puts some of its edges in effect.  Two well-formed organizations can agree on every
structural relation to a whole, at every bearer, component and length, while some mode of one connects one bearer to
the whole and not another, and no mode of the other does (`modes_not_from_atoms`).  In the one the two bearers stand in
two blobs, in the other in one.
-/

set_option autoImplicit false

namespace Cascade.Organization.Supplier.ModesNotFromAtoms

open Cascade Cascade.Reference Cascade.FinHigraph

/-- Atomic blobs with the given bearers and edges. -/
def flat (n : ℕ) (μ : Fin n → List ℕ) (E : List (Fin n × Fin n)) : Org := ⟨n, ⟨fun _ => [], fun _ _ => 0, E⟩, μ⟩

/-- Putting the edges `E` of `flat n μ F` in effect gives `flat n μ E`. -/
example (n : ℕ) (μ : Fin n → List ℕ) (E F : List (Fin n × Fin n)) :
    let O := flat n μ F
    (⟨O.n, ⟨O.H.sub, O.H.comp, E⟩, O.μ⟩ : Org) = flat n μ E := rfl

theorem flat_reaches {n : ℕ} {μ : Fin (n + 1) → List ℕ} {E : List (Fin (n + 1) × Fin (n + 1))} (h0 : μ 0 = [])
    (hE : ∀ e ∈ E, e.1 ≠ 0 ∧ e.2 = 0) (b ℓ : ℕ) :
    (flat (n + 1) μ E).atoms.reaches b 0 ℓ ↔ 1 ≤ ℓ ∧ ∃ a, (a, 0) ∈ E ∧ b ∈ μ a := by
  constructor
  · rintro ⟨hX, y, a, -, hb, hs, k, hk, hw⟩
    obtain rfl : a = y := by
      rcases Relation.ReflTransGen.cases_head hs with e | ⟨z, hz, -⟩
      · exact e
      · exact absurd hz List.not_mem_nil
    generalize hz : (⟨0, hX⟩ : Fin (flat (n + 1) μ E).n) = z at hw
    cases hw with
    | nil =>
      subst hz
      exact absurd (show b ∈ μ 0 from hb) (by rw [h0]; exact List.not_mem_nil)
    | @snoc j _ y' _ hw' he =>
      subst hz
      refine ⟨by omega, a, ?_, hb⟩
      have hy' := (hE _ he).1
      generalize hz' : y' = z' at hw'
      cases hw' with
      | nil => subst hz'; exact he
      | snoc _ he' => exact absurd (hz'.trans (hE _ he').2) hy'
  · rintro ⟨hℓ, a, he, hb⟩
    exact ⟨Nat.succ_pos n, a, a, rfl, hb, .refl, 1, hℓ, .snoc (.nil a) he⟩

theorem flat_holds {n : ℕ} {μ : Fin (n + 1) → List ℕ} {E : List (Fin (n + 1) × Fin (n + 1))} (h0 : μ 0 = [])
    (hE : ∀ e ∈ E, e.1 ≠ 0 ∧ e.2 = 0) (k : Key) (hk : k.whole = 0) (b : ℕ) :
    (flat (n + 1) μ E).atoms.holds k b ↔ (∃ ℓ, k = .reaches 0 ℓ ∧ 1 ≤ ℓ) ∧ ∃ a, (a, 0) ∈ E ∧ b ∈ μ a := by
  cases k with
  | constituent X =>
    obtain rfl : X = 0 := hk
    simp only [reduceCtorEq, false_and, exists_false, iff_false]
    rintro ⟨hX, y, hs, -, hb⟩
    rcases Relation.ReflTransGen.cases_head hs with e | ⟨z, hz, -⟩
    · subst e; exact absurd (show b ∈ μ 0 from hb) (by rw [h0]; exact List.not_mem_nil)
    · exact absurd hz List.not_mem_nil
  | member X =>
    obtain rfl : X = 0 := hk
    simp only [reduceCtorEq, false_and, exists_false, iff_false]
    rintro ⟨hX, hm⟩
    obtain ⟨d, hd, -⟩ := (ordMeans_atomic_iff _ _ rfl _).1 hm
    exact absurd (show d ∈ μ 0 from hd) (by rw [h0]; exact List.not_mem_nil)
  | inComponent X c =>
    simp only [reduceCtorEq, false_and, exists_false, iff_false]
    rintro ⟨hX, hp, -⟩
    rw [partitioned_false_of_sub_nil _ rfl] at hp; cases hp
  | reaches X ℓ =>
    obtain rfl : X = 0 := hk
    rw [show (flat (n + 1) μ E).atoms.holds (.reaches 0 ℓ) b ↔ _ from flat_reaches h0 hE b ℓ]
    simp

theorem modes_not_from_atoms :
    let pooled := flat 2 ![[], [0, 1]]
    let apart := flat 3 ![[], [0], [1]]
    ((pooled [(1, 0)]).wellFormed = true ∧ (apart [(1, 0), (2, 0)]).wellFormed = true) ∧
      (∀ k : Key, k.whole = 0 → ∀ b,
        ((pooled [(1, 0)]).atoms.holds k b ↔ (apart [(1, 0), (2, 0)]).atoms.holds k b)) ∧
      (∀ E ⊆ [(1, 0)], ∀ ℓ, ((pooled E).atoms.reaches 0 0 ℓ ↔ (pooled E).atoms.reaches 1 0 ℓ)) ∧
      ∃ E ⊆ [(1, 0), (2, 0)], (apart E).atoms.reaches 0 0 1 ∧ ¬ (apart E).atoms.reaches 1 0 1 := by
  refine ⟨⟨by decide, by decide⟩, fun k hk b => ?_, fun E hE ℓ => ?_, [(1, 0)], ?_, ?_, ?_⟩
  · refine (flat_holds (n := 1) rfl (by decide) k hk b).trans
      (Iff.trans ?_ (flat_holds (n := 2) rfl (by decide) k hk b).symm)
    simp
  · have h (b : ℕ) := flat_reaches (n := 1) (μ := ![[], [0, 1]]) (E := E) rfl
      (fun e he => (by decide : ∀ e ∈ ([(1, 0)] : List (Fin 2 × Fin 2)), e.1 ≠ 0 ∧ e.2 = 0) e (hE he)) b ℓ
    refine (h 0).trans (Iff.trans ?_ (h 1).symm)
    refine and_congr_right fun _ => exists_congr fun a => and_congr_right fun _ => ?_
    fin_cases a <;> simp
  · exact fun e he => List.mem_singleton.1 he ▸ List.mem_cons_self
  · exact (flat_reaches (n := 2) rfl (by decide) 0 1).2 (by decide)
  · exact fun h => absurd ((flat_reaches (n := 2) rfl (by decide) 1 1).1 h) (by decide)

end Cascade.Organization.Supplier.ModesNotFromAtoms
