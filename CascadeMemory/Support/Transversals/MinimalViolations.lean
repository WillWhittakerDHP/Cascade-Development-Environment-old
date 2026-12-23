import CascadeMemory.Support.Transversals.ViolationFamily
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Order.Preorder.Finite

/-!
# Relevance read off the minimal violation sets

In a finite catalogue a premise is relevant iff it lies in an inclusion-minimal violation set of an unwanted situation,
that is, iff an unwanted situation with an inclusion-maximal set of satisfied premises violates it.  Over a listed
background this is decided by comparing the violation sets of pairs of situations, without listing the supports.
-/

set_option autoImplicit false

namespace Cascade.Support.Transversals

variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A} {C : Set P} {p : P}

theorem relevant_iff_mem_minimal_viol (hC : C.Finite) :
    Relevant base prem q X C p ↔ ∃ V, Minimal (· ∈ viol prem C '' {m ∈ base | q m ∈ X}) V ∧ p ∈ V := by
  constructor
  · rintro ⟨S, hS, hp⟩
    have hx := (excludes_iff_meets_viol base prem q X hS.1).1 hS.2.1
    have hn := hS.2.2 _ (Set.sdiff_singleton_ssubset.2 hp)
    rw [excludes_iff_meets_viol base prem q X (Set.sdiff_subset.trans hS.1)] at hn
    simp only [not_forall, Set.not_nonempty_iff_eq_empty] at hn
    obtain ⟨m, hm, hX, he⟩ := hn
    have hfin : (viol prem C '' {m ∈ base | q m ∈ X}).Finite :=
      hC.finite_subsets.subset (by rintro _ ⟨m, -, rfl⟩ x hx; exact hx.1)
    obtain ⟨V, hle, hV⟩ := hfin.exists_le_minimal ⟨m, ⟨hm, hX⟩, rfl⟩
    refine ⟨V, hV, ?_⟩
    obtain ⟨⟨m', hm', rfl⟩, -⟩ := hV
    obtain ⟨r, hrS, hr⟩ := hx m' hm'.1 hm'.2
    by_cases h : r = p
    · exact h ▸ hr
    · exact absurd (⟨⟨hrS, h⟩, hle hr⟩ : r ∈ S \ {p} ∩ viol prem C m) (Set.eq_empty_iff_forall_notMem.1 he r)
  · classical
    rintro ⟨_, ⟨⟨m, ⟨hm, hX⟩, rfl⟩, hmin⟩, hp⟩
    have hsub : insert p (C \ viol prem C m) ⊆ C := Set.insert_subset hp.1 Set.sdiff_subset
    have hx : Excludes base prem q X (insert p (C \ viol prem C m)) := by
      rw [excludes_iff_meets_viol base prem q X hsub]
      intro m' hm' hX'
      by_contra hne
      have hle : viol prem C m' ⊆ viol prem C m := fun r hr =>
        by_contra fun h => hne ⟨r, .inr ⟨hr.1, h⟩, hr⟩
      exact hne ⟨p, .inl rfl, hmin ⟨m', ⟨hm', hX'⟩, rfl⟩ hle hp⟩
    obtain ⟨S, hSsub, hS⟩ := exists_support (C := C) (hC.subset hsub).toFinset (by simpa using hsub) (by simpa using hx)
    refine ⟨S, hS, ?_⟩
    obtain ⟨r, hrS, hr⟩ := (excludes_iff_meets_viol base prem q X hS.1).1 hS.2.1 m hm hX
    obtain rfl | h := (by simpa using hSsub hrS : r = p ∨ r ∈ C ∧ r ∉ viol prem C m)
    exacts [hrS, absurd hr h.2]

end Cascade.Support.Transversals
