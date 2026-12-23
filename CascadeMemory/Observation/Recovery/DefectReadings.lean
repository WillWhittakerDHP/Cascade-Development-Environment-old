import Cascade.Observation
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic

/-!
# What several potential assignments say about junction defects

A closed account leaves a defect `d x` at each junction, with sum `0`.  Pairing the same defects with potentials
`σ k` gives the values `∑ x, σ k x * d x`.  They determine exactly the linear questions spanned by the potentials
and the constants.  So the defect at a junction `x` is localized iff the indicator of `x` lies in that span, and all
defects are determined iff the span is everything, which needs at least `|V| - 1` potentials.

This takes one defect `d` for all the potentials.  If the defects change with the operating state and nothing links
them, each value restricts only the defects of its own state.  For a law that links them see `ConstrainedReadings`.
-/

set_option autoImplicit false

namespace Cascade.Observation.Recovery.PotentialReadings

theorem defect_question_iff {K V ι : Type} [Field K] [Fintype V] (σ : ι → V → K) (f : V → K) :
    Resolves {d : V → K | ∑ x, d x = 0} (fun d k => ∑ x, σ k x * d x) (fun d => ∑ x, f x * d x) ↔
      f ∈ Submodule.span K (insert 1 (Set.range σ)) := by
  classical
  let e := dotProductEquiv K V
  have he : ∀ a d : V → K, e a d = ∑ x, a x * d x := fun a d => rfl
  simp only [← he]
  constructor
  · intro h
    have := FiniteDimensional.mem_span_of_iInf_ker_le_ker (L := fun o : Option ι => e (o.elim 1 σ)) (K := e f)
      fun d hd => by
        simp only [Submodule.mem_iInf, LinearMap.mem_ker, Option.forall] at hd
        simpa using h d (by simpa [he] using hd.1) 0 (by simp) (funext fun k => by simpa using hd.2 k)
    rw [show (fun o : Option ι => e (o.elim 1 σ)) = e ∘ fun o => o.elim 1 σ from rfl, Set.range_comp,
      ← LinearEquiv.coe_coe, Submodule.span_image, Submodule.mem_map_equiv, Option.range_elim] at this
    simpa using this
  · intro hf d hd d' hd' h
    induction hf using Submodule.span_induction with
    | mem a ha =>
      rcases ha with rfl | ⟨k, rfl⟩
      · simpa [he] using hd.trans hd'.symm
      · exact congrFun h k
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [ha]

theorem defect_at_iff {K V ι : Type} [Field K] [Fintype V] [DecidableEq V] (σ : ι → V → K) (x : V) :
    Resolves {d : V → K | ∑ x, d x = 0} (fun d k => ∑ x, σ k x * d x) (fun d => d x) ↔
      Pi.single x 1 ∈ Submodule.span K (insert 1 (Set.range σ)) := by
  simpa [Pi.single_apply] using defect_question_iff σ (Pi.single x 1)

theorem defects_determined_iff {K V ι : Type} [Field K] [Fintype V] (σ : ι → V → K) :
    Resolves {d : V → K | ∑ x, d x = 0} (fun d k => ∑ x, σ k x * d x) id ↔
      Submodule.span K (insert 1 (Set.range σ)) = ⊤ := by
  classical
  constructor
  · intro h
    rw [eq_top_iff, ← (Pi.basisFun K V).span_eq, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    rw [Pi.basisFun_apply]
    exact (defect_at_iff σ x).1 fun d hd d' hd' e => congrFun (h d hd d' hd' e) x
  · intro h d hd d' hd' e
    exact funext fun x => (defect_at_iff σ x).2 (h ▸ Submodule.mem_top) d hd d' hd' e

theorem card_le_of_defects_determined {K V ι : Type} [Field K] [Fintype V] [Fintype ι] (σ : ι → V → K)
    (h : Resolves {d : V → K | ∑ x, d x = 0} (fun d k => ∑ x, σ k x * d x) id) :
    Fintype.card V ≤ Fintype.card ι + 1 := by
  classical
  have := finrank_span_le_card (R := K) (insert (1 : V → K) (Set.range σ))
  rw [(defects_determined_iff σ).1 h, finrank_top, Module.finrank_fintype_fun_eq_card, Set.toFinset_insert,
    Set.toFinset_range] at this
  exact this.trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le))

end Cascade.Observation.Recovery.PotentialReadings
