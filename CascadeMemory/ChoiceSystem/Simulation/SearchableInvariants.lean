import CascadeMemory.ChoiceSystem.Simulation.Transports
import CascadeMemory.ChoiceSystem.Simulation.WellStructured

/-!
# Finding an invariant by search

When admission is decidable and a computation lists, at each state, finitely many choices that serve for all
and their finite response sets, these are equivalent (`viability_search_tfae`): viability is recursively
enumerable; viability is decidable; there is a computable family of sets with a decidable test for
invariance, in which every viable start lies in some invariant.  By `isSim_star_iff` the invariants are the
simulations from the adjoined self-loop alone.

Without the decidable test for invariance the last is weaker: there is such a family of systems in which
viability is undecidable and the whole space is an invariant wherever some start is viable
(`exists_invariant_univ_not_computablePred`).

For a family with a computable finite basis (`ComputableBasis`), a decidable transitive relation that is a
simulation in the sense of `IsSimAdm`, under which in each system finitely many viable states lie below all the
viable ones, makes viability decidable (`computablePred_mem_V`).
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

theorem exists_invariant_univ_not_computablePred :
    ∃ M : ℕ → ChoiceSys ℕ ℕ, Nonempty (ComputableBasis M) ∧
      (¬ ComputablePred fun a : ℕ × ℕ => a.2 ∈ V (M a.1)) ∧
      ∀ e, (V (M e)).Nonempty → Set.univ ⊆ P (M e) Set.univ := by
  -- system `e` admits step `k` when program `e` has not halted on input `0` within `k` steps
  let c (e : ℕ) : Nat.Partrec.Code := Denumerable.ofNat Nat.Partrec.Code e
  let M (e : ℕ) : ChoiceSys ℕ ℕ :=
    ⟨{k | Nat.Partrec.Code.evaln k (c e) 0 = none}, fun _ c => c = 0, fun k _ => {k + 1}⟩
  have hinv (e : ℕ) (h : (V (M e)).Nonempty) : Set.univ ⊆ P (M e) Set.univ := by
    obtain ⟨s, hs⟩ := h
    have hk (k : ℕ) : s + k ∈ V (M e) := by
      induction k with
      | zero => exact hs
      | succ k ih =>
        obtain ⟨-, _, -, hr⟩ := (P (M e)).map_gfp.ge ih
        exact hr rfl
    refine fun k _ => ⟨Option.eq_none_iff_forall_not_mem.2 fun x hx => ?_, 0, rfl, Set.subset_univ _⟩
    have h0 : Nat.Partrec.Code.evaln (s + k) (c e) 0 = none := V_sub_adm _ (hk k)
    have h1 := Nat.Partrec.Code.evaln_mono (Nat.le_add_left k s) hx
    rw [h0] at h1
    exact absurd h1 (by simp)
  refine ⟨M, ⟨⟨fun _ => [0], fun a => [a.1.2 + 1], ?_, .const _, ?_, by simp [M], by simp [M], by simp [M]⟩⟩,
    fun h => ?_, hinv⟩
  · have hc : Computable fun a : ℕ × ℕ => Nat.Partrec.Code.evaln a.2 (c a.1) 0 :=
      (Nat.Partrec.Code.primrec_evaln.comp
        ((Primrec.snd.pair ((Primrec.ofNat _).comp .fst)).pair (.const 0))).to_comp
    refine Computable.computablePred ((Primrec.option_isSome.to_comp.comp hc |> Primrec.not.to_comp.comp).of_eq
      fun a => ?_)
    rw [Bool.eq_iff_iff]
    simp [M]
  · exact (Primrec.list_cons.comp (Primrec.succ.comp (Primrec.snd.comp .fst)) (.const [])).to_comp
  · refine ComputablePred.halting_problem 0 ?_
    have h' : ComputablePred fun d : Nat.Partrec.Code => 0 ∈ V (M (Encodable.encode d)) :=
      ComputablePred.comp h (f := fun d : Nat.Partrec.Code => (Encodable.encode d, 0))
        (Computable.encode.pair (.const 0))
    refine h'.not.of_eq fun d => ?_
    have hd : c (Encodable.encode d) = d := Denumerable.ofNat_encode d
    constructor
    · intro h0
      by_contra hn
      refine h0 ((P _).le_gfp (a := Set.univ) (fun k _ => ⟨?_, 0, rfl, Set.subset_univ _⟩) trivial)
      refine Option.eq_none_iff_forall_not_mem.2 fun x hx => hn ?_
      rw [hd] at hx
      exact Part.dom_iff_mem.2 ⟨x, Nat.Partrec.Code.evaln_sound hx⟩
    · intro hdom h0
      obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 hdom
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.1 hx
      have h1 : Nat.Partrec.Code.evaln k (c (Encodable.encode d)) 0 = none :=
        (hinv _ ⟨0, h0⟩ (Set.mem_univ k)).1
      rw [hd] at h1
      rw [h1] at hk
      exact absurd hk (by simp)

end Cascade.ChoiceSystem.Simulation
