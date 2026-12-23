import CascadeMemory.Assembly.Ports.AffineLoads
import CascadeMemory.Assembly.Ports.MonotoneJunctions

/-!
# What the existence of an operating point needs

A closed junction of continuous nondecreasing real laws, one strictly increasing, each with a zero, has one state
(`existsUnique_junction`).  This uses completeness: over the rationals the members `i = v ^ 3` and `i = v - 1` meet
these conditions and their junction has no state (`cubic_junction_rat_empty`).  Other results ask less.  The laws of
hold and slip sets need a linearly ordered commutative ring at most (`Answer.Coarse.hold_parallel`,
`Answer.Coarse.slip_series`).  An affine source and a proportional reader have one state over any field when their
determinant is nonzero (`AffineWriterReader.Cons_eq_singleton`); over the integers a source with two loads may have
none (`AffineWriterReader.no_integer_operating_point`).  There it is division that fails, not density: the potential
would be `72 / 11`, which the densely ordered ring `ℤ[1/2]` lacks too.  None of the general results named here uses
discreteness of the integers.  The general identities of `Junctions`, such as `port_image_junction`, use only an
additive commutative monoid of flows, with no order, division or completeness.  So in a statement about a family of
assemblies, that each has an operating point is a premise of its own.
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

theorem cubic_junction_rat_empty :
    let g : Fin 2 → ℚ → ℚ := ![fun v => v ^ 3, fun v => v - 1]
    (∀ k, StrictMono (g k) ∧ Continuous (g k) ∧ ∃ r, g k r = 0) ∧
      Junction {p | p.2 = 0} (fun k => {p | p.2 = g k p.1}) = ∅ := by
  refine ⟨fun k => ?_, Set.eq_empty_of_forall_notMem fun ⟨v, j⟩ ⟨h, hj⟩ => ?_⟩
  · fin_cases k
    · exact ⟨Odd.strictMono_pow (by decide), continuous_pow 3, 0, by simp⟩
    · exact ⟨fun a b h => sub_lt_sub_right h 1, continuous_id.sub continuous_const, 1, by simp⟩
  · have h0 : j 0 = v ^ 3 := hj 0
    have h1 : j 1 = v - 1 := hj 1
    simp only [Set.mem_setOf_eq, Fin.sum_univ_two, h0, h1] at h
    have hz : v.num ^ 3 + v.num * v.den ^ 2 = (v.den : ℤ) ^ 3 := by
      have hd : (v.den : ℚ) ≠ 0 := by exact_mod_cast v.den_nz
      rw [← Rat.num_div_den v] at h
      field_simp at h
      exact_mod_cast (by linear_combination h : (v.num : ℚ) ^ 3 + v.num * v.den ^ 2 = v.den ^ 3)
    -- numerator and denominator would both be even
    have hp := congrArg Even hz
    have hc := v.reduced
    simp only [Int.even_add, Int.even_mul, Int.even_pow, Int.even_coe_nat, eq_iff_iff] at hp
    have h2 : Even v.num ∧ Even v.den := by simp at hp; tauto
    exact Nat.not_coprime_of_dvd_of_dvd one_lt_two (Int.natAbs_even.2 h2.1).two_dvd h2.2.two_dvd hc

end Cascade.Assembly.Ports
