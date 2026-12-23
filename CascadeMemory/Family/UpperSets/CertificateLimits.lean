import Mathlib

/-!
# Which upper-set certificates need a finite carrier

For families of `Finset α`.

* `witness_bound'` holds for every type `α`: the subsets of a finite set are finitely many, so minimal members exist
  below every member (Mathlib's `exists_minimal_le_of_wellFoundedLT`).  `witness_bound_sharp`: the bound cannot be
  lowered below the size of a minimal member.
* That a determining set contains the boundary also holds for every `α` (`Boundary.boundary_subset_of_determines`).
* That the boundary determines `U` fails on `Finset ℕ` (`teaches_suff_fails_nat`): `U = ∅` is an upper set with empty
  boundary, yet `univ` is another upper set, which agrees with it on the boundary.  So `Boundary.determines_iff` needs
  its finiteness hypothesis.
-/

namespace Cascade.Family.UpperSets.Certificates.Scope

/-- Witness bound: if every minimal member has at most `k` elements, every member contains a member of size at most `k`.
`U` need not be upper here, so the small member `t` is found from `s ∈ U`; it shows that `s` is a member only when `U`
is upper.  On one point, `∅ ∈ {∅}` lies below the whole set, which is not in `{∅}`. -/
theorem witness_bound' {α : Type*} (U : Set (Finset α)) (k : ℕ)
    (hk : ∀ m, Minimal (· ∈ U) m → m.card ≤ k) {s : Finset α} (hs : s ∈ U) :
    ∃ t, t ⊆ s ∧ t ∈ U ∧ t.card ≤ k := by
  obtain ⟨m, hms, hm⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ U) _ hs
  exact ⟨m, hms, hm.prop, hk m hm⟩

/-- No finset of naturals is a maximal one. -/
theorem not_maximal_nat (K : Finset ℕ) : ¬ Maximal (fun _ : Finset ℕ => True) K := by
  intro h
  have hsub : K ⊆ insert (K.sup id + 1) K := Finset.subset_insert _ _
  have := h.2 trivial hsub
  have hmem : K.sup id + 1 ∈ K := this (Finset.mem_insert_self _ _)
  have : K.sup id + 1 ≤ K.sup id := Finset.le_sup (f := id) hmem
  omega

/-- Sufficiency of the boundary fails on an infinite carrier, already for `Finset ℕ`:
`U = ∅` is upper, its boundary is empty, and the upper set `univ` agrees with `U` on it. -/
theorem teaches_suff_fails_nat :
    ∃ U : Set (Finset ℕ), IsUpperSet U ∧
      ({K | Minimal (· ∈ U) K} ∪ {K | Maximal (· ∉ U) K} : Set (Finset ℕ)) = ∅ ∧
      ∃ V : Set (Finset ℕ), IsUpperSet V ∧ V ≠ U := by
  refine ⟨∅, isUpperSet_empty, ?_, Set.univ, isUpperSet_univ, ?_⟩
  · ext K
    simp only [Set.mem_union, Set.mem_empty_iff_false, iff_false]
    rintro (h | h)
    · exact (show Minimal (fun _ : Finset ℕ => False) K from h).prop
    · have h' : Maximal (fun _ : Finset ℕ => True) K := by
        refine ⟨trivial, fun y _ hy => ?_⟩
        exact (show Maximal (fun x : Finset ℕ => x ∉ (∅ : Set (Finset ℕ))) K from h).2
          (Set.notMem_empty y) hy
      exact not_maximal_nat K h'
  · intro h
    have : (∅ : Finset ℕ) ∈ (Set.univ : Set (Finset ℕ)) := trivial
    rw [h] at this
    exact this

/-- Exactness of the witness bound: if some minimal
member has more than `k` elements, the bound at `k` fails at that member. -/
theorem witness_bound_sharp {α : Type*} (U : Set (Finset α)) (k : ℕ) {m : Finset α}
    (hm : Minimal (· ∈ U) m) (hk : k < m.card) :
    ¬ ∃ t, t ⊆ m ∧ t ∈ U ∧ t.card ≤ k := by
  rintro ⟨t, htm, htU, htk⟩
  have : m ⊆ t := hm.2 htU htm
  have := Finset.card_le_card this
  omega

end Cascade.Family.UpperSets.Certificates.Scope
