import CascadeMemory.ChoiceSystem.Simulation.Transports
import CascadeMemory.ChoiceSystem.Simulation.WellStructured

/-!
# Finding an invariant by search

When admission is decidable and a computation lists, at each state, finitely many choices that serve for all
and their finite response sets, a search refutes every start outside the kernel
(`ComputableBasis.rePred_not_mem_V`).
Finding certificates that can be checked by a computation is then no weaker than deciding viability: a
computable family of sets with a decidable test for invariance, in which every viable start lies in some
invariant, exists exactly when viability is decidable, and then the kernel itself will do.  By
`isSim_star_iff` the invariants are the simulations from the adjoined self-loop alone.

Without the check it can be weaker.  Let the states be `ℕ`, all admitted, with one choice at `n`, leading to
`n + 1` and enabled as long as program `e` has not halted by step `n`.  If any start is viable the program never
halts and the whole space is an invariant, so one constant answer is right for every viable start, although
viability is undecidable.

The equivalence names no class of systems in which such a family exists.  One is given by
`computablePred_mem_V`: a decidable transitive simulation under which finitely many viable states lie below
all the viable ones.
-/

set_option autoImplicit false

namespace Cascade.ChoiceSystem.Simulation

open Predecessor

theorem viability_search_tfae {M : ℕ → ChoiceSys ℕ ℕ} (B : ComputableBasis M) :
    [REPred fun a : ℕ × ℕ => a.2 ∈ V (M a.1),
      ComputablePred fun a : ℕ × ℕ => a.2 ∈ V (M a.1),
      ∃ I : ℕ → ℕ → Set ℕ, (ComputablePred fun a : (ℕ × ℕ) × ℕ => a.2 ∈ I a.1.1 a.1.2) ∧
        (ComputablePred fun a : ℕ × ℕ => I a.1 a.2 ⊆ P (M a.1) (I a.1 a.2)) ∧
        ∀ e, ∀ s ∈ V (M e), ∃ i, s ∈ I e i ∧ I e i ⊆ P (M e) (I e i)].TFAE := by
  classical
  have hi : Computable fun x : (ℕ × ℕ) × ℕ => (x.1.1, x.2) := (Computable.fst.comp .fst).pair .snd
  tfae_have 1 → 2 := fun h => ComputablePred.computable_iff_re_compl_re'.2
    ⟨h, B.rePred_not_mem_V⟩
  tfae_have 2 → 3 := fun h => by
    have hV : ∀ e, V (M e) ⊆ P (M e) (V (M e)) := fun e => (P (M e)).map_gfp.ge
    refine ⟨fun e _ => V (M e), ?_, ?_, fun e s hs => ⟨0, hs, hV e⟩⟩
    · exact Computable.computablePred (by simpa only using h.decide.comp hi)
    · exact Computable.computablePred (by simpa only [hV, decide_true] using Computable.const true)
  tfae_have 3 → 1 := fun ⟨I, hI, hP, h⟩ => by
    refine rePred_iff_exists_computablePred.2 ⟨fun a i => a.2 ∈ I a.1 i ∧ I a.1 i ⊆ P (M a.1) (I a.1 i),
      Computable.computablePred ?_, fun a => ⟨h a.1 a.2, fun ⟨_, hs, hi⟩ => (P (M a.1)).le_gfp hi hs⟩⟩
    simpa using Primrec.and.to_comp.comp (hI.decide.comp (hi.pair (Computable.snd.comp .fst)))
      (hP.decide.comp hi)
  tfae_finish

end Cascade.ChoiceSystem.Simulation
