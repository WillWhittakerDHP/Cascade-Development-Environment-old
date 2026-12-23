import CascadeMemory.Support.Transversals.ViolationFamily
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Set.Finite.Powerset

/-!
# Relevant premises from the violation family

In a finite catalogue a premise lies in some support exactly when it lies in an inclusion-minimal violation set of an
unwanted situation; equivalently, when an unwanted situation with an inclusion-maximal set of satisfied premises violates
it.  So over a listed background relevance is read off by comparing the violation sets in pairs, with no enumeration of
supports.
-/

set_option autoImplicit false

namespace Cascade.Support.Transversals

variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A}

theorem relevant_iff_mem_minimal_viol {C : Set P} (hC : C.Finite) {p : P} :
    Relevant base prem q X C p ↔
      ∃ V, Minimal (· ∈ {V | ∃ m ∈ base, q m ∈ X ∧ viol prem C m = V}) V ∧ p ∈ V := by
  constructor
  · rintro ⟨S, hS, hp⟩
    have hx := (excludes_iff_meets_viol base prem q X hS.1).1 hS.2.1
    have hn := hS.2.2 (S \ {p}) (Set.sdiff_singleton_ssubset.2 hp)
    rw [excludes_iff_meets_viol base prem q X (Set.sdiff_subset.trans hS.1)] at hn
    push Not at hn
    obtain ⟨m, hm, hX, he⟩ := hn
    have hfin : {V | ∃ m ∈ base, q m ∈ X ∧ viol prem C m = V}.Finite :=
      hC.finite_subsets.subset (by rintro _ ⟨m, -, -, rfl⟩ r hr; exact hr.1)
    obtain ⟨V, hle, hV⟩ := hfin.exists_le_minimal ⟨m, hm, hX, rfl⟩
    obtain ⟨m', hm', hX', rfl⟩ := hV.1
    obtain ⟨r, hrS, hr⟩ := hx m' hm' hX'
    by_cases h : r = p
    · exact ⟨_, hV, h ▸ hr⟩
    · exact (Set.eq_empty_iff_forall_notMem.1 he r ⟨⟨hrS, h⟩, hle hr⟩).elim
  · classical
    rintro ⟨V, hV, hp⟩
    obtain ⟨m, hm, hX, rfl⟩ := hV.1
    have hsub : C \ (viol prem C m \ {p}) ⊆ C := Set.sdiff_subset
    have hx : Excludes base prem q X (C \ (viol prem C m \ {p})) := by
      by_contra h
      obtain ⟨m', hm', hX', hle⟩ := (not_excludes_diff_iff base prem q X).1 h
      exact (hle (hV.2 ⟨m', hm', hX', rfl⟩ (hle.trans Set.sdiff_subset) hp)).2 rfl
    obtain ⟨T, hT, hs⟩ := exists_support (C := C) (hC.subset hsub).toFinset (by simp) (by simpa using hx)
    obtain ⟨r, hrT, hr⟩ := (excludes_iff_meets_viol base prem q X hs.1).1 hs.2.1 m hm hX
    have hr' := (hC.subset hsub).mem_toFinset.1 (hT hrT)
    exact ⟨T, hs, (by_contra fun h => hr'.2 ⟨hr, h⟩ : r = p) ▸ hrT⟩

end Cascade.Support.Transversals
