import CascadeMemory.Answer.Coarse.CoarseRecordFields

/-!
# What the sign of drop times flow gives on a graph and over a step

On a finite directed graph with node potentials, drop times flow summed over the parts is potential times net outflow
summed over the nodes (`sum_drop_mul_flow`).  So if the listed flows balance at every node, and drop times flow is
positive in each part that carries flow, no part carries any (`flow_eq_zero_of_balanced`).  Given the potentials and the
members' laws, a nonzero listed flow therefore refutes balance at some node.  The product need not be a power.

In a conserving step a difference `d` between two stores falls by the amount transferred times `x + y`, their level
changes per unit.  Under a sign-passive law, a step that takes no more than the stored difference does not reverse it,
and lowers it whenever something flows (`step_iff`).  The premises are of four kinds: the sign of the flow; a content law
with conservation, which gives the form of the new difference; no retained flow, so that the law reads the present
difference; and the bound on the step.
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

open Answer.Coarse

section Graph
variable {R V E : Type*} [CommRing R] [Fintype V] [Fintype E] [DecidableEq V] (src tgt : E → V) (σ : V → R) (i : E → R)

theorem sum_drop_mul_flow :
    ∑ e, (σ (src e) - σ (tgt e)) * i e = ∑ x, σ x * (∑ e with src e = x, i e - ∑ e with tgt e = x, i e) := by
  have h (f : E → V) : ∑ x, σ x * ∑ e with f e = x, i e = ∑ e, σ (f e) * i e := by
    simp only [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, h]

variable {src tgt σ i}

theorem flow_eq_zero_of_balanced [PartialOrder R] [IsOrderedRing R]
    (hb : ∀ x, ∑ e with src e = x, i e = ∑ e with tgt e = x, i e)
    (hi : ∀ e, i e ≠ 0 → 0 < (σ (src e) - σ (tgt e)) * i e) (e : E) : i e = 0 := by
  have h0 := sum_drop_mul_flow src tgt σ i
  simp only [hb, sub_self, mul_zero, Finset.sum_const_zero] at h0
  by_contra h
  refine (hi e h).ne' ((Finset.sum_eq_zero_iff_of_nonneg fun e _ => ?_).1 h0 e (Finset.mem_univ e))
  by_cases h : i e = 0
  · simp [h]
  · exact (hi e h).le

end Graph

theorem step_iff {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {L : K → K → Prop} (hL : SignPassive L)
    {d i x y : K} (hd : 0 < d) (h : L d i) (hx : 0 < x) (hy : 0 < y) (hstep : i * (x + y) ≤ d) :
    0 ≤ d - i * (x + y) ∧ d - i * (x + y) ≤ d ∧ (d - i * (x + y) < d ↔ i ≠ 0) := by
  have hi : 0 ≤ i := nonneg_of_mul_nonneg_right (hL.2 d i h) hd
  have hxy := add_pos hx hy
  refine ⟨sub_nonneg.2 hstep, sub_le_self _ (mul_nonneg hi hxy.le), ?_⟩
  rw [sub_lt_self_iff, mul_pos_iff_of_pos_right hxy, hi.lt_iff_ne']

end Cascade.Assembly.Ports
