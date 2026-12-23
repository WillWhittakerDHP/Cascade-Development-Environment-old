import CascadeMemory.Form.Splits.RivalRoots

/-!
# Reading the diagonal triple adaptively can need all three cases

`Square.diagonal_triple_decides` separates an AND root from an OR root by three cases.  For the family
below no reader who asks two of those three, choosing the second after the first answer, can name the
root (`two_reads_insufficient`).  Some AND completion agrees with the OR answers `false, true, true`
at any two of the three.
-/

set_option autoImplicit false

namespace Cascade.Form.Splits.RivalRoots.Examples.AdaptiveTriple

open Square

abbrev Row := Fin 4 × Fin 2 × Fin 2 × Fin 4

/-- Admitted rows that pass. -/
def passes : List Row := [(1,0,1,2), (2,1,0,1), (3,1,1,2), (1,0,1,3)]

/-- The admitted rows; each coordinate has a flip among them. -/
def Γ : Set Row := {x | x ∈ passes ++ [(0,0,1,2), (2,1,0,0), (3,0,1,2), (1,0,0,3)]}

def T (x : Row) : Bool := x ∈ passes

/-- The diagonal triple of the flips `0012, 1012` and `2100, 2101`. -/
def triple : Fin 3 → Row := ![(0,1,1,0), (0,1,1,1), (1,1,1,0)]

theorem rival_flips : AndRoot row1 row2 Γ T ∧ OrRoot col1 col2 Γ T ∧
    T (0,0,1,2) = false ∧ T (1,0,1,2) = true ∧ T (2,1,0,0) = false ∧ T (2,1,0,1) = true :=
  ⟨⟨(· ∈ [(1,0), (2,1), (3,1)]), (· ∈ [(0,1), (1,2), (1,3)]), by unfold AndFits Γ; decide⟩,
    ⟨(· ∈ [(1,1)]), (· ∈ [(1,1), (1,2)]), by unfold OrFits Γ; decide⟩, by decide⟩

/-- Three AND completions, by the pairs their two conditions accept. -/
private def left : Fin 3 → List (Fin 4 × Fin 2) :=
  ![[(0,1), (1,0), (2,1), (3,1)], [(1,0), (1,1), (2,1), (3,1)], [(0,1), (1,0), (1,1), (2,1), (3,1)]]
private def right : Fin 3 → List (Fin 2 × Fin 4) :=
  ![[(0,1), (1,1), (1,2), (1,3)], [(0,1), (1,0), (1,2), (1,3)], [(0,1), (1,0), (1,1), (1,2), (1,3)]]

private theorem and_agrees : ∀ i j : Fin 3, ∃ m, ∀ k, k = i ∨ k = j →
    (decide (row1 (triple k) ∈ left m) && decide (row2 (triple k) ∈ right m)) = decide (k ≠ 0) := by
  decide

private theorem and_fits (m : Fin 3) : AndFits row1 row2 Γ T (· ∈ left m) (· ∈ right m) := by
  unfold AndFits Γ
  revert m
  decide

/-- The reader asks case `i`, then case `next` of the answer, and names the root by `name`. -/
theorem two_reads_insufficient (i : Fin 3) (next : Bool → Fin 3) (name : Bool → Bool → Bool) :
    let named (F : Row → Bool) := name (F (triple i)) (F (triple (next (F (triple i)))))
    ¬ ((∀ f g, AndFits row1 row2 Γ T f g → named (fun x => f (row1 x) && g (row2 x)) = false) ∧
      ∀ p q, OrFits col1 col2 Γ T p q → named (fun x => p (col1 x) || q (col2 x)) = true) := by
  rintro named ⟨hA, hO⟩
  obtain ⟨m, h⟩ := and_agrees i (next (decide (i ≠ 0)))
  have h1 := hA _ _ (and_fits m)
  have h2 := hO (· ∈ [(1,1)]) (· ∈ [(1,1), (1,2)]) (by unfold OrFits Γ; decide)
  have e : ∀ k, (decide (col1 (triple k) ∈ [(1,1)]) || decide (col2 (triple k) ∈ [(1,1), (1,2)])) =
      decide (k ≠ 0) := by decide
  simp only [named, e] at h2
  simp only [named, h i (.inl rfl), h _ (.inr rfl)] at h1
  exact Bool.false_ne_true (h1.symm.trans h2)

end Cascade.Form.Splits.RivalRoots.Examples.AdaptiveTriple
