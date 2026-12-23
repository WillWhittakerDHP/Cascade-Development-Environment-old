import CascadeMemory.Assembly.Ports.MonotoneRelations

/-!
# Loads of constant power

A load of constant power draws a positive flow `i` at the value `v` with `v * i = P`.  For `P > 0` this law is not
nondecreasing (`constantPower_not_nondecreasing`).  A supply `v = E - R * i` with `R > 0` meets it in no state when
`E ≤ 0` or `E ^ 2 < 4 * R * P`, and otherwise in the two states given by the roots of a quadratic equation, which
coincide when `E ^ 2 = 4 * R * P` (`constantPower_states`, `constantPower_states_nonempty_iff`).

With such a load connected, a further member that is nondecreasing and admits value and flow zero can raise the value
(`connected_value_raised`): in `connected_value_le` the members connected before must be nondecreasing.
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports

/-- Positive flows `i` at the value `v` with `v * i = P`. -/
def constantPower (P : ℝ) : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.1 * p.2 = P}

variable {E R P : ℝ}

theorem constantPower_not_nondecreasing (hP : 0 < P) : ¬ Nondecreasing (constantPower P) := fun h => by
  have := h (P / 2, 2) ⟨two_pos, by simp⟩ (P, 1) ⟨one_pos, by simp⟩ (by simpa using hP)
  norm_num at this

theorem constantPower_states_nonempty_iff (hR : 0 < R) (hP : 0 < P) :
    ({p | p.1 = E - R * p.2} ∩ constantPower P).Nonempty ↔ 0 < E ∧ 4 * R * P ≤ E ^ 2 := by
  constructor
  · rintro ⟨⟨v, i⟩, hv, hi, h⟩
    simp only [Set.mem_setOf_eq] at hv hi h
    subst hv
    have hv : 0 < E - R * i := pos_of_mul_pos_left (h ▸ hP) hi.le
    exact ⟨by linarith [mul_pos hR hi], by nlinarith [sq_nonneg (E - 2 * R * i)]⟩
  · rintro ⟨hE, h⟩
    have hs := Real.sq_sqrt (sub_nonneg.2 h)
    refine ⟨((E - √(E ^ 2 - 4 * R * P)) / 2, (E + √(E ^ 2 - 4 * R * P)) / (2 * R)), ?_, by positivity, ?_⟩
    · simp only [Set.mem_setOf_eq]
      field_simp
      ring
    · field_simp
      linear_combination -hs

theorem constantPower_states (hR : 0 < R) (hP : 0 < P) (hE : 0 < E) (h : 4 * R * P ≤ E ^ 2) :
    let s := √(E ^ 2 - 4 * R * P)
    {p | p.1 = E - R * p.2} ∩ constantPower P =
      {((E - s) / 2, (E + s) / (2 * R)), ((E + s) / 2, (E - s) / (2 * R))} := by
  intro s
  have hs : s ^ 2 = E ^ 2 - 4 * R * P := Real.sq_sqrt (sub_nonneg.2 h)
  have hsE : s < E := lt_of_pow_lt_pow_left₀ 2 hE.le (by nlinarith [mul_pos hR hP])
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  ext ⟨v, i⟩
  simp only [constantPower, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, -, h⟩
    have : (2 * R * i - E - s) * (2 * R * i - E + s) = 0 := by linear_combination -4 * R * h - hs
    rcases mul_eq_zero.1 this with h | h
    · exact .inl ⟨by linear_combination -h / 2, by field_simp; linear_combination h⟩
    · exact .inr ⟨by linear_combination -h / 2, by field_simp; linear_combination h⟩
  · have hm : 0 < E - s := sub_pos.2 hsE
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨by field_simp; ring, by positivity, ?_⟩ <;> field_simp <;>
      linear_combination -hs

theorem connected_value_raised :
    let W : Set (ℝ × ℝ) := {p | p.1 = 8 - p.2}
    let S : Bool → Set (ℝ × ℝ) := fun b => if b then constantPower 12 ∪ {(0, 0)} else {p | p.2 = p.1 / 3}
    Nonincreasing W ∧ W.InjOn Prod.snd ∧ Nondecreasing (S false) ∧ (∀ k, (0, 0) ∈ S k) ∧
      (2, fun b => if b then 6 else 0) ∈ Junction W (connected S {true}) ∧
      (3, fun b => if b then 4 else 1) ∈ Junction W (connected S Set.univ) := by
  refine ⟨fun p hp q hq h => ?_, fun p hp q hq h => ?_, fun p hp q hq h => ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [Set.mem_setOf_eq] at hp hq
    linarith
  · exact Prod.ext (by rw [show p.1 = _ from hp, show q.1 = _ from hq, h]) h
  · simp only [Bool.false_eq_true, if_false, Set.mem_setOf_eq] at hp hq
    linarith
  · simp
  · norm_num
  · simp [connected, constantPower]; norm_num
  · norm_num
  · simp [connected, constantPower]; norm_num

end Cascade.Assembly.Ports
