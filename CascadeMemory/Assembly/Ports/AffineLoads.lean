import CascadeMemory.Assembly.Ports.AffineWriterReader
import CascadeMemory.Assembly.Ports.Junctions

/-!
# What an affine writer's loads settle

Proportional readers in parallel load an affine writer as one reader of their total conductance (`mem_junction_Rd_iff`).
What a reader draws belongs to the arrangement (`draw_eq_zero_iff`), and the assembled family shows whether the writer
is at its unloaded port state but not whether it kept its unloaded value (`wport_eq_unloaded_iff`,
`value_not_of_family`).  The two port laws and the balance together fix the value when `1 + R g ≠ 0`; for `R ≠ 0` no
two of them bound it (`value_open_without_each`, `value_eq_of_storage`).  Dividing by it is needed: over the integers a
source with two loads can have no operating point (`no_integer_operating_point`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Ports.AffineWriterReader

variable {K : Type} [Field K] {E R g : K} {m : St K}

theorem mem_junction_Rd_iff {κ : Type*} [Fintype κ] {g : κ → K} {m : K × (κ → K)} :
    m ∈ Junction (W E R) (fun k => Rd (g k)) ↔
      (m.1, ∑ k, m.2 k, ∑ k, m.2 k) ∈ Cons E R (∑ k, g k) ∧ m.2 = fun k => g k * m.1 := by
  rw [mem_Cons, funext_iff, Finset.sum_mul]
  exact ⟨fun ⟨h, hS⟩ => ⟨⟨h, Finset.sum_congr rfl fun k _ => hS k, rfl⟩, hS⟩, fun ⟨h, hS⟩ => ⟨h.1, hS⟩⟩

theorem wport_eq_unloaded_iff (hm : m ∈ Cons E R g) : wport m = (E, 0) ↔ m.2.1 = 0 :=
  ⟨congrArg Prod.snd, fun h => Prod.ext (by simpa [h, wport] using (mem_Cons.1 hm).1) h⟩

theorem draw_eq_zero_iff (h : 1 + R * g ≠ 0) (hm : m ∈ Cons E R g) : m.2.1 = 0 ↔ E * g = 0 := by
  rw [(mem_Cons_iff h m).1 hm]
  simp [h, or_comm]

theorem value_not_of_family [LinearOrder K] [IsStrictOrderedRing K] :
    Cons (2 : K) 1 1 = Cons 1 0 1 ∧ (∀ m ∈ Cons (1 : K) 0 1, m.1 = 1) ∧ ∀ m ∈ Cons (2 : K) 1 1, m.1 ≠ 2 := by
  have h : Cons (2 : K) 1 1 = Cons 1 0 1 := by
    rw [Cons_eq_singleton (by norm_num), Cons_eq_singleton (by norm_num)]; norm_num
  have h1 : ∀ m ∈ Cons (1 : K) 0 1, m.1 = 1 := by simp [ideal_writer_loaded]
  exact ⟨h, h1, fun m hm => by rw [h1 m (h ▸ hm)]; norm_num⟩

/-- The writer's law and the balance, the reader's law and the balance, and the two laws, each without the third. -/
theorem value_open_without_each (hR : R ≠ 0) (v : K) :
    (∃ i j, (v, i) ∈ W E R ∧ i = j) ∧ (∃ i j, (v, j) ∈ Rd g ∧ i = j) ∧ ∃ i j, (v, i) ∈ W E R ∧ (v, j) ∈ Rd g := by
  have h : (v, (E - v) / R) ∈ W E R := by simp [W, mul_div_cancel₀ _ hR]
  have h' : (v, g * v) ∈ Rd g := rfl
  exact ⟨⟨_, _, h, rfl⟩, ⟨_, _, h', rfl⟩, _, _, h, h'⟩

/-- `i - j` is what a store at the connection takes up; the balance `i = j` says that there is none. -/
theorem value_eq_of_storage (h : 1 + R * g ≠ 0) (hm : m ∈ Amal E R g) :
    m.1 = (E - R * (m.2.1 - m.2.2)) / (1 + R * g) := by
  obtain ⟨h1, h2⟩ := mem_Amal.1 hm
  rw [eq_div_iff h]
  linear_combination h1 - R * h2

theorem no_integer_operating_point :
    (¬ ∃ v i j : ℤ, 12 - v = i + j ∧ v = 2 * i ∧ v = 3 * j) ∧
      ∀ v i j : ℚ, 12 - v = i + j ∧ v = 2 * i ∧ v = 3 * j ↔ v = 72 / 11 ∧ i = 36 / 11 ∧ j = 24 / 11 := by
  refine ⟨by omega, fun v i j => ⟨fun h => ?_, ?_⟩⟩
  · refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨rfl, rfl, rfl⟩; norm_num

end Cascade.Assembly.Ports.AffineWriterReader
