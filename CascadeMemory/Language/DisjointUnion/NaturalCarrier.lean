import CascadeMemory.Language.DisjointUnion.PositiveExistential
import CascadeMemory.Language.Preservation.HomomorphismPreservation

/-!
# Generic points on the natural numbers

In the topology of positive existential sentences the irreducible families are the nonempty positive existentially
directed ones (`isIrreducible_iff_directed`).  Over a countable signature, every irreducible closed set of
interpretations on `ℕ` has a generic point (`quasiSober_interp_nat`), so the coproduct of a nonempty directed family
of them satisfies the same positive existential sentences as some interpretation on `ℕ`.  If there are countably many
formulas, a countable part of any family has the same possible sentences (`exists_countable_subfamily`).
-/

set_option autoImplicit false

namespace Cascade.Language.DisjointUnion

open Definability TopologicalSpace

variable {σ : Signature} {E : Type}

theorem isIrreducible_iff_directed {Γ : Set (Interp σ E)} :
    IsIrreducible Γ ↔ Γ.Nonempty ∧ DisjointUnion.Directed Γ := by
  refine and_congr_right fun _ => ⟨fun h φ ψ hφ hψ => h _ _ (isOpen_posEx hφ) (isOpen_posEx hψ), ?_⟩
  rintro h U V hU hV ⟨I, hI, hIU⟩ ⟨J, hJ, hJV⟩
  obtain ⟨_, ⟨φ, hφ, rfl⟩, h1, hU⟩ := isTopologicalBasis_posEx.exists_subset_of_mem_open hIU hU
  obtain ⟨_, ⟨ψ, hψ, rfl⟩, h2, hV⟩ := isTopologicalBasis_posEx.exists_subset_of_mem_open hJV hV
  obtain ⟨K, hK, h1, h2⟩ := h φ ψ hφ hψ ⟨I, hI, h1⟩ ⟨J, hJ, h2⟩
  exact ⟨K, hK, hU h1, hV h2⟩

theorem quasiSober_interp_nat [Countable σ.sort] [Countable σ.rel] : QuasiSober (Interp σ ℕ) where
  sober {Γ} hi hc := by
    classical
    obtain ⟨hne, hD⟩ := isIrreducible_iff_directed.1 hi
    let P (φ : Formula σ) := ∃ I ∈ Γ, sat I Assign.empty φ
    obtain ⟨J, -, hJ⟩ := exists_model_of_finite (ψ := .tt)
      (θ := fun φ : {φ : Formula σ // φ.PosEx} => if P φ then φ.1 else .not φ.1) fun L => by
        obtain ⟨I, hI, h⟩ := joint hne hD ((L.toList.filter (P ·.1)).attach.map fun φ =>
          (⟨_, (of_decide_eq_true (List.mem_filter.1 φ.2).2).choose_spec.1⟩, φ.1.1)) (by
            simp only [List.mem_map]
            rintro _ ⟨φ, -, rfl⟩
            exact ⟨φ.1.2, (of_decide_eq_true (List.mem_filter.1 φ.2).2).choose_spec.2⟩)
        refine ⟨I, trivial, fun φ hφ => ?_⟩
        split_ifs with hp
        · exact h _ (List.mem_map.2 ⟨⟨φ, List.mem_filter.2 ⟨Finset.mem_toList.2 hφ, by simpa using hp⟩⟩, List.mem_attach .., rfl⟩)
        · exact fun hs => hp ⟨I, hI, hs⟩
    refine ⟨J, ?_⟩
    rw [← hc.closure_eq, ← decides_iff_isGenericPoint]
    intro φ hφ
    have := hJ ⟨φ, hφ⟩
    split_ifs at this with hp
    · exact iff_of_true hp this
    · exact iff_of_false hp this

theorem exists_countable_subfamily [Countable (Formula σ)] (Γ : Set (Interp σ E)) :
    ∃ Γ' ⊆ Γ, Γ'.Countable ∧ ∀ φ : Formula σ, (∃ I ∈ Γ', sat I Assign.empty φ) ↔ ∃ I ∈ Γ, sat I Assign.empty φ := by
  let f (φ : {φ : Formula σ // ∃ I ∈ Γ, sat I Assign.empty φ}) := φ.2.choose
  refine ⟨Set.range f, ?_, Set.countable_range f, fun φ => ⟨?_, fun h => ⟨_, ⟨⟨φ, h⟩, rfl⟩, h.choose_spec.2⟩⟩⟩
  · rintro _ ⟨φ, rfl⟩; exact φ.2.choose_spec.1
  · rintro ⟨_, ⟨ψ, rfl⟩, h⟩; exact ⟨_, ψ.2.choose_spec.1, h⟩

end Cascade.Language.DisjointUnion
