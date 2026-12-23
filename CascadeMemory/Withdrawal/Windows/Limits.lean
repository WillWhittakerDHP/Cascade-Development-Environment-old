import CascadeMemory.Withdrawal.Windows.JointField
import CascadeMemory.Withdrawal.Windows.Relaxation
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

/-!
# Limits of the window results over infinite types

* `minimal_form_needs_finite`: with infinitely many windows a reading can be excluded by the windows together and by no
  minimal set of them, so whether a withdrawal meets every minimal excluding set does not say whether the reading
  extends.
* `not_covers_nat`, `relax_never_exact_nat`: with values in `ℕ` and one coordinate no lists cover the tuples over every
  schema, and in a tree of one node, withdrawn, no list as its relation gives `J D T`.  `Relaxation.exists_covers_iff`
  says for which values and coordinates covering lists exist.
-/

namespace Cascade.Withdrawal.Windows.Limits

open Windows Cascade.Support

/-! ## No minimal excluding set -/

/-- Window `i` is violated by `x` iff `x ≤ i`: configuration `x` violates exactly the tail `[x, ∞)`. -/
def πN : ℕ → ℕ → Bool := fun i x => decide (x ≤ i)
def EN : ℕ → Set Bool := fun _ => {false}

theorem excludes_N (C : Set ℕ) :
    Excludes Set.univ (fun i x => πN i x ∈ EN i) (fun _ => ()) {()} C ↔ ∀ n, ∃ m, n ≤ m ∧ m ∈ C := by
  constructor
  · intro h n
    by_contra hn
    push Not at hn
    refine h n ⟨trivial, fun i hi => ?_⟩ rfl
    have : ¬ n ≤ i := fun hle => hn i hle hi
    simp [πN, EN, this]
  · rintro h x ⟨-, hx⟩ -
    obtain ⟨m, hm, hmC⟩ := h x
    have := hx m hmC
    simp [πN, EN, hm] at this

theorem minimal_form_needs_finite :
    () ∉ (fun _ : ℕ => ()) '' J Set.univ πN EN ∅ ∧
      ∀ C, Minimal (Excludes Set.univ (fun i x => πN i x ∈ EN i) (fun _ => ()) {()}) C →
        ((∅ : Set ℕ) ∩ C).Nonempty := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, ⟨-, hx⟩, -⟩
    have := hx x (Set.notMem_empty x)
    simp [πN, EN] at this
  · intro C hC
    exfalso
    have hs := (excludes_N C).1 hC.1
    obtain ⟨c, -, hc⟩ := hs 0
    have hs' : Excludes Set.univ (fun i x => πN i x ∈ EN i) (fun _ => ()) {()} (C \ {c}) := by
      rw [excludes_N]
      intro n
      obtain ⟨m, hm, hmC⟩ := hs (max n (c + 1))
      refine ⟨m, le_trans (le_max_left _ _) hm, hmC, ?_⟩
      intro e
      rw [Set.mem_singleton_iff] at e
      have := le_trans (le_max_right _ _) hm
      omega
    have := hC.2 hs' Set.sdiff_subset hc
    exact this.2 rfl

/-! ## No covering list -/

theorem not_covers_nat (full : List Unit → List (Unit → ℕ)) : ¬ Withdrawal.Windows.Relaxation.Covers full := by
  intro h
  obtain ⟨t, ht, htu⟩ := h [()] (fun _ => ((full [()]).map (fun t => t ())).sum + 1)
  have h1 := htu () (by simp)
  have h2 : t () ≤ ((full [()]).map (fun t => t ())).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨t, ht, rfl⟩)
  omega

/-- One node, schema `[()]`, any relation. -/
def oneN (R : List (Unit → ℕ)) : Cascade.JoinTree.RelTree Unit ℕ := ⟨[()], R, .nil⟩

theorem relax_never_exact_nat (full : List Unit → List (Unit → ℕ)) (R : List (Unit → ℕ)) :
    (Withdrawal.Windows.Relaxation.relax full (fun _ => true) (oneN R)).FullJoin ≠
      Withdrawal.Windows.Relaxation.J (fun _ => true) (oneN R) := by
  intro h
  have hJ : (fun _ : Unit => ((full [()]).map (fun t => t ())).sum + 1) ∈
      Withdrawal.Windows.Relaxation.J (fun _ => true) (oneN R) := by
    intro p U _ hD; simp at hD
  rw [← h] at hJ
  obtain ⟨⟨t, ht, htu⟩, -⟩ := hJ
  simp only [Withdrawal.Windows.Relaxation.relax, oneN, ite_true] at ht htu
  have h1 := htu () (by simp)
  have h2 : t () ≤ ((full [()]).map (fun t => t ())).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨t, ht, rfl⟩)
  omega

end Cascade.Withdrawal.Windows.Limits
