import CascadeMemory.Withdrawal.Exclusion
import Mathlib.Data.Set.Finite.Lattice

/-!
# Premises as an information system

Premises that each hold somewhere in the background form an information system in Scott's sense: a finite set is
consistent when some situation satisfies it, and entails the premises that hold wherever it does.  This presentation
sees finite sets only.  That a set of premises with consistent finite parts is satisfied somewhere is an extra
property, compactness of the exclusion of every situation, and it can fail; so results on finite supports or finite
witnesses do not follow from the presentation.  For the exclusion of `X` alone, take as background the situations
answering in `X`.
-/

set_option autoImplicit false

namespace Cascade.Support.Catalogues

open Withdrawal

/-- An information system: finite consistent sets of tokens and what they entail. -/
structure InformationSystem (P : Type) where
  Con : Set P → Prop
  Entails : Set P → P → Prop
  finite {u : Set P} : Con u → u.Finite
  mono {u v : Set P} : Con v → u ⊆ v → Con u
  single (p : P) : Con {p}
  insert_entailed {u : Set P} {p : P} : Con u → Entails u p → Con (insert p u)
  refl {u : Set P} {p : P} : Con u → p ∈ u → Entails u p
  trans {u v : Set P} {p : P} : Con u → (∀ r ∈ v, Entails u r) → Entails v p → Entails u p

variable {M A P : Type} {base : Set M} {prem : P → M → Prop}

/-- The information system of premises that each hold in some situation of the background. -/
def InformationSystem.ofPremises (h : ∀ p, ∃ m ∈ base, prem p m) : InformationSystem P where
  Con u := u.Finite ∧ (fam base prem u).Nonempty
  Entails u p := ∀ m ∈ fam base prem u, prem p m
  finite h := h.1
  mono h huv := ⟨h.1.subset huv, h.2.mono (fam_anti huv)⟩
  single p := ⟨Set.finite_singleton p, (h p).imp fun _ hm => ⟨hm.1, fun _ hr => hr ▸ hm.2⟩⟩
  insert_entailed := fun ⟨hf, m, hm⟩ he => ⟨hf.insert _, m, hm.1, Set.forall_mem_insert.2 ⟨he m hm, hm.2⟩⟩
  refl _ hp _ hm := hm.2 _ hp
  trans _ hv he m hm := he m ⟨hm.1, fun r hr => hv r hr m hm⟩

theorem satisfiable_of_finite_iff_compact (q : M → A) :
    (∀ S : Set P, (∀ u ⊆ S, u.Finite → (fam base prem u).Nonempty) → (fam base prem S).Nonempty) ↔
      Compact (Excluding base prem q Set.univ) := by
  refine forall_congr' fun S => ?_
  simp only [Excluding, Set.mem_ofPred_eq, excludes_univ_iff, ← Set.not_nonempty_iff_eq_empty]
  rw [← not_imp_not]
  push Not
  rfl

theorem Limits.finite_parts_satisfiable :
    (∀ u : Set ℕ, u.Finite → (fam Set.univ Infinite.prem u).Nonempty) ∧ fam Set.univ Infinite.prem Set.univ = ∅ :=
  ⟨fun _ hu => hu.bddAbove.imp fun _ hm => ⟨trivial, fun _ hp => hm hp⟩, excludes_univ_iff.1 Infinite.catalogue_excludes⟩

end Cascade.Support.Catalogues
