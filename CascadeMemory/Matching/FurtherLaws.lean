import CascadeMemory.Inquiry.Wanted
import CascadeMemory.Matching.Pairs
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# When the remainder test stays exact under a further law

The remainder test, which Hall's condition decides (`possible_iff_hall_remainder`), is exact under a further law for
every relation of allowed pairs only if the law admits every matching, given at least one source
(`remainder_exact_iff`).  A law that itself only restricts pairs is absorbed into the relation and needs no other test.

Under the law "even permutations", an allowed matching of the wrong sign can be corrected exactly when the exchanges it
allows contain a cycle of even length (`exists_opposite_sign_iff`).  To ask about one pair `a ↦ b`, allow `a` only `b`:
if the remainder test passes and no even matching uses the pair, an odd one whose exchanges have no even cycle shows
it.  Whether an even matching exists is asked to be decided in polynomial time (`evenMatching_polytime`).
-/

set_option autoImplicit false

namespace Cascade.Matching

open _root_.Organization.Lift Equiv

theorem remainder_exact_iff {A B : Type} {U : Set A} {V : Set B} [Nonempty U] (L : Set (U ≃ V)) :
    (∀ (R : A → B → Prop) (a : U) (b : V), R a.1 b.1 ∧ Matching R (U \ {a.1}) (V \ {b.1}) →
      Possible (Allowed R U V ∩ L) a b) ↔ L = Set.univ := by
  constructor
  · refine fun h => Set.eq_univ_of_forall fun e => ?_
    let R : A → B → Prop := fun x y => ∃ u : U, u.1 = x ∧ (e u).1 = y
    have he : e ∈ Allowed R U V := fun u => ⟨u, rfl, rfl⟩
    obtain ⟨a⟩ := ‹Nonempty U›
    obtain ⟨e', ⟨h1, h2⟩, -⟩ := h R a (e a) ⟨he a, matching_remainder_of_mem he rfl⟩
    suffices e' = e from this ▸ h2
    ext u
    obtain ⟨u', hu, h'⟩ := h1 u
    rw [← h', Subtype.ext hu]
  · rintro rfl R a b h
    simpa using (possible_iff_remainder a b).2 h

theorem exists_opposite_sign_iff {α : Type} [Fintype α] [DecidableEq α] {R : α → α → Prop} {σ : Perm α}
    (hσ : ∀ x, R x (σ x)) : (∃ τ : Perm α, (∀ x, R x (τ x)) ∧ Perm.sign τ = -Perm.sign σ) ↔
      ∃ c : Perm α, c.IsCycle ∧ Even c.support.card ∧ ∀ x ∈ c.support, R x (σ (c x)) := by
  constructor
  · rintro ⟨τ, hτ, hs⟩
    have hg : Perm.sign (σ⁻¹ * τ) = -1 := by simp [hs]
    by_contra! hn
    have : Perm.sign (σ⁻¹ * τ) = 1 := by
      rw [Perm.sign_of_cycleType', Multiset.prod_eq_one]
      intro z hz
      obtain ⟨k, hk, rfl⟩ := Multiset.mem_map.1 hz
      rw [Perm.cycleType_def] at hk
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hk
      obtain ⟨hc, hcx⟩ := Perm.mem_cycleFactorsFinset_iff.1 hc
      have : ¬ Even c.support.card := fun h => by
        obtain ⟨x, hx, hR⟩ := hn c hc h
        exact hR (by simpa [hcx x hx] using hτ x)
      simp [(Nat.not_even_iff_odd.1 this).neg_one_pow]
    exact absurd (hg.symm.trans this) (by decide)
  · rintro ⟨c, hc, he, h⟩
    refine ⟨σ * c, fun x => ?_, by simp [hc.sign, he.neg_one_pow]⟩
    by_cases hx : x ∈ c.support
    · exact h x hx
    · simpa [Perm.notMem_support.1 hx] using hσ x

/-- Some function computable in polynomial time decides, from the table of allowed pairs on `n` points (`n` in unary,
then the rows), whether an even permutation uses allowed pairs only.  Clearing the rest of the row of `a` asks it about
the pair `a ↦ b`. -/
def evenMatching_polytime : Wanted := ⟨∃ f : (Σ n, Fin n → Fin n → Bool) → Bool,
  Nonempty (Turing.TM2ComputableInPolyTime
    (fun x => List.replicate x.1 true ++ false :: (List.finRange x.1).flatMap fun i => List.ofFn (x.2 i))
    (fun b => [b]) f) ∧
    ∀ x, f x = true ↔ ∃ σ : Perm (Fin x.1), Perm.sign σ = 1 ∧ ∀ i, x.2 i (σ i) = true⟩

end Cascade.Matching
