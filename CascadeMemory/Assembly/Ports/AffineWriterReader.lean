import Cascade.Assembly
import CascadeMemory.Observation.FibreConstancy.Resolution
import Mathlib

/-!
# Reader loading of an affine writer

Port state of the writer: `(v, i)`, value `v` and current `i` drawn out of the writer.
Port state of a reader: `(v, j)`, current `j` drawn into the reader.

* Writer law (affine source): `W E R = {(v,i) | v = E - R*i}`.
* Reader law of conductance `g`: `Rd g = {(v,j) | j = g*v}`.
* Conserving assembly: `{(v,i,j) | (v,i) ∈ W, (v,j) ∈ Rd, i = j}`.
* Amalgam along the value: `{(v,i,j) | (v,i) ∈ W, (v,j) ∈ Rd}` (no balance).

A "fixed-drop" writer is read as `R = 0` (value independent of current); a "zero-flow" reader as
`g = 0`.
-/

namespace Cascade.Assembly.Ports.AffineWriterReader

open Cascade.Assembly

variable {K : Type} [Field K]

/-- Writer family of an affine source: `v = E - R i`. -/
def W (E R : K) : Set (K × K) := {p | p.1 = E - R * p.2}

/-- Reader family of conductance `g`: `j = g v`. -/
def Rd (g : K) : Set (K × K) := {p | p.2 = g * p.1}

/-- States `(v, i, j)` of a writer–reader assembly. -/
abbrev St (K : Type) := K × K × K

/-- Writer port state of an assembly state. -/
def wport (m : St K) : K × K := (m.1, m.2.1)
/-- Reader port state of an assembly state. -/
def rport (m : St K) : K × K := (m.1, m.2.2)

/-- Conserving assembly (balance `i = j` at the junction). -/
def Cons (E R g : K) : Set (St K) :=
  {m | wport m ∈ W E R ∧ rport m ∈ Rd g ∧ m.2.1 = m.2.2}

/-- Amalgam of the parts' families along the value (no balance). -/
def Amal (E R g : K) : Set (St K) :=
  {m | wport m ∈ W E R ∧ rport m ∈ Rd g}

lemma mem_Cons {E R g : K} {m : St K} :
    m ∈ Cons E R g ↔ m.1 = E - R * m.2.1 ∧ m.2.2 = g * m.1 ∧ m.2.1 = m.2.2 := Iff.rfl

lemma mem_Amal {E R g : K} {m : St K} :
    m ∈ Amal E R g ↔ m.1 = E - R * m.2.1 ∧ m.2.2 = g * m.1 := Iff.rfl

/-! ## Unique operating point -/

theorem mem_Cons_iff {E R g : K} (h : 1 + R * g ≠ 0) (m : St K) :
    m ∈ Cons E R g ↔ m = (E / (1 + R * g), g * (E / (1 + R * g)), g * (E / (1 + R * g))) := by
  obtain ⟨v, i, j⟩ := m
  simp only [mem_Cons, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    subst h3
    have hv : v = E / (1 + R * g) := by
      rw [eq_div_iff h]; rw [h2] at h1; linear_combination h1
    exact ⟨hv, by rw [h2, hv], by rw [h2, hv]⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨?_, rfl, rfl⟩
    field_simp
    ring

theorem Cons_eq_singleton {E R g : K} (h : 1 + R * g ≠ 0) :
    Cons E R g = {(E / (1 + R * g), g * (E / (1 + R * g)), g * (E / (1 + R * g)))} := by
  ext m; rw [mem_Cons_iff h]; rfl

/-! ## Operating-point preservation -/

theorem value_eq_E_iff {E R g : K} (h : 1 + R * g ≠ 0) {m : St K} (hm : m ∈ Cons E R g) :
    m.1 = E ↔ E * (R * g) = 0 := by
  rw [(mem_Cons_iff h m).mp hm]
  simp only
  rw [div_eq_iff h]
  constructor
  · intro h'; linear_combination -h'
  · intro h'; linear_combination -h'

theorem value_eq_E_iff_of_ne {E R g : K} (hE : E ≠ 0) (h : 1 + R * g ≠ 0) {m : St K}
    (hm : m ∈ Cons E R g) : m.1 = E ↔ R * g = 0 := by
  rw [value_eq_E_iff h hm, mul_eq_zero, or_iff_right hE]

theorem opPoint_mem {E R g : K} (h : 1 + R * g ≠ 0) :
    (E / (1 + R * g), g * (E / (1 + R * g)), g * (E / (1 + R * g))) ∈ Cons E R g :=
  (mem_Cons_iff h _).mpr rfl

/-- `1 + R g ≠ 0` cannot be dropped from `value_eq_E_iff`:
at `E = 0, R = 1, g = -1` the state `(1, -1, -1)` is conserving, `E * (R * g) = 0`, yet `v ≠ E`. -/
theorem value_eq_E_iff_boundary :
    ((1 : K), (-1 : K), (-1 : K)) ∈ Cons (0 : K) 1 (-1) ∧ (0 : K) * (1 * -1) = 0 ∧ (1 : K) ≠ 0 := by
  refine ⟨⟨?_, ?_, rfl⟩, by ring, one_ne_zero⟩ <;> simp [wport, rport, W, Rd]

section Ordered
variable [LinearOrder K] [IsStrictOrderedRing K]

lemma one_add_mul_pos {R g : K} (hR : 0 ≤ R) (hg : 0 ≤ g) : 0 < 1 + R * g := by
  have := mul_nonneg hR hg; linarith

/-- A conserving state exists (`opPoint_mem`), so the left side is not vacuous. -/
theorem preserved_iff {E R g : K} (hR : 0 ≤ R) (hg : 0 ≤ g) (hE : E ≠ 0) :
    (∀ m ∈ Cons E R g, m.1 = E) ↔ R * g = 0 := by
  have h := (one_add_mul_pos hR hg).ne'
  constructor
  · intro hall; exact (value_eq_E_iff_of_ne hE h (opPoint_mem h)).mp (hall _ (opPoint_mem h))
  · intro hRg m hm; exact (value_eq_E_iff_of_ne hE h hm).mpr hRg

/-- Loading without a change of the value: an ideal writer (`R = 0`) with a
loading reader `g = 1`: the unique conserving state is `(E, E, E)`; the value is `E`, and the
reader draws `j = E`, nonzero when `E ≠ 0`. Preservation of the value does not imply a
zero-flow reader. -/
theorem ideal_writer_loaded (E : K) :
    Cons E 0 1 = {(E, E, E)} := by
  rw [Cons_eq_singleton (by simp)]; simp

end Ordered

/-! ## Amalgamation does not detect loading -/

/-- The conserving assembly as a pre-surgery: inside = writer port `(v,i)`, outside = reader
port `(v,j)`, interface = value `v`. -/
def consPS (E R g : K) : PreSurgery (Cons E R g) (K × K) (K × K) K where
  ins := wport
  out := rport
  ι := Prod.fst
  κ := Prod.fst
  compat := fun _ _ => rfl

/-- The amalgam as a pre-surgery, same ports and interface. -/
def amalPS (E R g : K) : PreSurgery (Amal E R g) (K × K) (K × K) K where
  ins := wport
  out := rport
  ι := Prod.fst
  κ := Prod.fst
  compat := fun _ _ => rfl

/-- In the conserving assembly the value determines the state (`i = j = g v`). -/
theorem consPS_amalg (E R g : K) : Amalg (consPS E R g) := by
  refine Observation.FibreConstancy.amalg_of_fd _ ?_
  rintro ⟨v, i, j⟩ ⟨-, h2, -⟩ ⟨v', i', j'⟩ ⟨-, h2', -⟩ (hv : v = v')
  simp only [consPS, rport, Rd, Set.mem_ofPred_eq] at h2 h2' ⊢
  rw [h2, h2', hv]

/-- The unbalanced amalgam also satisfies `Amalg` (it is the fibre product along `v`). -/
theorem amalPS_amalg (E R g : K) : Amalg (amalPS E R g) := by
  rintro ⟨v, i, j⟩ ⟨h1, h2⟩ ⟨v', i', j'⟩ ⟨h1', h2'⟩ hv
  simp only [amalPS, wport, rport, W, Rd, Set.mem_setOf_eq] at *
  subst hv
  exact ⟨(v, i, j'), ⟨h1, h2'⟩, rfl, rfl⟩

/-- `Amalg` does not imply non-loading: at `E = R = g = 1` the conserving pre-surgery
satisfies `Amalg`, a conserving state exists, and in every conserving state the reader draws
nonzero current and the value differs from `E`. -/
theorem amalg_not_nonloading [LinearOrder K] [IsStrictOrderedRing K] :
    Amalg (consPS (1 : K) 1 1) ∧ (Cons (1 : K) 1 1).Nonempty ∧
      ∀ m ∈ Cons (1 : K) 1 1, m.2.2 ≠ 0 ∧ m.1 ≠ 1 := by
  have h : (1 : K) + 1 * 1 ≠ 0 := by norm_num
  refine ⟨consPS_amalg _ _ _, ⟨_, opPoint_mem h⟩, ?_⟩
  intro m hm
  rw [(mem_Cons_iff h m).mp hm]
  norm_num

/-! ## A zero-flow reader restricts the writer's admitted responses -/

theorem writer_realized_zeroFlow (E R : K) : wport '' Cons E R 0 = {(E, 0)} := by
  ext ⟨v, i⟩
  simp only [Set.mem_image, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨v', i', j'⟩, ⟨h1, h2, h3⟩, he⟩
    simp only [wport, rport, W, Rd, Set.mem_setOf_eq, Prod.mk.injEq, zero_mul] at *
    obtain ⟨rfl, rfl⟩ := he
    subst h2; subst h3
    exact ⟨by simpa using h1, rfl⟩
  · rintro ⟨hv, hi⟩
    exact ⟨(E, 0, 0), ⟨by simp [wport, W], by simp [rport, Rd], rfl⟩, by simp [wport, hv, hi]⟩

theorem writer_realized_zeroFlow_ssubset (E R : K) : wport '' Cons E R 0 ⊂ W E R := by
  rw [writer_realized_zeroFlow]
  refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · rintro p rfl; simp [W]
  · intro he
    have : ((E - R, 1) : K × K) ∈ W E R := by simp [W]
    rw [← he] at this
    simp at this

/-! ## Balance as a restriction, for the full state and for the value alone -/

theorem Cons_eq_Amal_iff (E R g : K) : Cons E R g = Amal E R g ↔ g * R = -1 ∧ g * E = 0 := by
  constructor
  · intro he
    have m0 : ((E, 0, g * E) : St K) ∈ Amal E R g := ⟨by simp [wport, W], by simp [rport, Rd]⟩
    have m1 : ((E - R, 1, g * (E - R)) : St K) ∈ Amal E R g := ⟨by simp [wport, W], by simp [rport, Rd]⟩
    rw [← he] at m0 m1
    have e0 : (0 : K) = g * E := m0.2.2
    have e1 : (1 : K) = g * (E - R) := m1.2.2
    exact ⟨by linear_combination e1 - e0, e0.symm⟩
  · rintro ⟨hR, hE⟩
    ext ⟨v, i, j⟩
    simp only [mem_Cons, mem_Amal]
    constructor
    · rintro ⟨h1, h2, -⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, h2, ?_⟩
      rw [h2, h1]; linear_combination -hE + i * hR

theorem Cons_ne_Amal [LinearOrder K] [IsStrictOrderedRing K] {E R g : K} (hR : 0 ≤ R)
    (hg : 0 ≤ g) : Cons E R g ≠ Amal E R g := by
  intro he
  have := ((Cons_eq_Amal_iff E R g).mp he).1
  nlinarith [mul_nonneg hg hR]

/-- With a zero-flow reader, `(E - R, 1, 0)` is in the amalgam but not in the
conserving assembly, for every `E, R` (including a fixed-drop writer `R = 0`). -/
theorem zeroFlow_witness (E R : K) :
    ((E - R, 1, 0) : St K) ∈ Amal E R 0 ∧ ((E - R, 1, 0) : St K) ∉ Cons E R 0 := by
  refine ⟨⟨by simp [wport, W], by simp [rport, Rd]⟩, ?_⟩
  rintro ⟨-, -, h⟩
  exact one_ne_zero h

/-- Value set of an assembly. -/
def vals (S : Set (St K)) : Set K := Prod.fst '' S

lemma mem_vals_Cons {E R g v : K} : v ∈ vals (Cons E R g) ↔ v * (1 + R * g) = E := by
  constructor
  · rintro ⟨⟨v', i, j⟩, ⟨h1, h2, h3⟩, rfl⟩
    simp only [wport, rport, W, Rd, Set.mem_setOf_eq] at *
    subst h3; rw [h2] at h1; linear_combination h1
  · intro h
    exact ⟨(v, g * v, g * v), ⟨by simp [wport, W]; linear_combination h, by simp [rport, Rd], rfl⟩, rfl⟩

lemma mem_vals_Amal {E R g v : K} : v ∈ vals (Amal E R g) ↔ ∃ i, v = E - R * i := by
  constructor
  · rintro ⟨⟨v', i, j⟩, ⟨h1, -⟩, rfl⟩; exact ⟨i, h1⟩
  · rintro ⟨i, h⟩
    exact ⟨(v, i, g * v), ⟨h, by simp [rport, Rd]⟩, rfl⟩

theorem vals_eq_iff (E R g : K) :
    vals (Cons E R g) = vals (Amal E R g) ↔ R = 0 ∨ (R * g = -1 ∧ E = 0) := by
  constructor
  · intro he
    by_cases hR : R = 0
    · exact Or.inl hR
    · right
      have hall : ∀ v : K, v * (1 + R * g) = E := by
        intro v
        have : v ∈ vals (Amal E R g) :=
          mem_vals_Amal.mpr ⟨(E - v) / R, by field_simp; ring⟩
        rw [← he] at this
        exact mem_vals_Cons.mp this
      have h0 := hall 0
      have h1 := hall 1
      refine ⟨by linear_combination h1 - h0, by linear_combination -h0⟩
  · rintro (hR | ⟨hRg, hE⟩)
    · ext v; rw [mem_vals_Cons, mem_vals_Amal]; subst hR
      simp only [zero_mul, add_zero, mul_one, sub_zero, exists_const]
    · ext v; rw [mem_vals_Cons, mem_vals_Amal]
      have hR : R ≠ 0 := by rintro rfl; simp at hRg
      constructor
      · intro _; exact ⟨-v / R, by rw [hE]; field_simp; ring⟩
      · intro _; rw [hRg, hE]; ring

/-- The reader's conductance plays no role: whether it draws nothing does not matter. -/
theorem vals_eq_iff_fixedDrop [LinearOrder K] [IsStrictOrderedRing K] {E R g : K}
    (hR : 0 ≤ R) (hg : 0 ≤ g) :
    vals (Cons E R g) = vals (Amal E R g) ↔ R = 0 := by
  rw [vals_eq_iff]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h
    · nlinarith [mul_nonneg hR hg]
  · exact Or.inl

theorem vals_Cons_zeroFlow (E R : K) : vals (Cons E R 0) = {E} := by
  ext v; rw [mem_vals_Cons]; simp

theorem vals_Amal_univ {E R : K} (g : K) (hR : R ≠ 0) : vals (Amal E R g) = Set.univ := by
  ext v; simp only [Set.mem_univ, iff_true]
  exact mem_vals_Amal.mpr ⟨(E - v) / R, by field_simp; ring⟩

/-! ## Two temperatures: a node with source and sink, and a second node with its own sink -/

theorem thermal_unique (T1 T2 : ℚ) :
    (15 - T1 = 2 * T1 + (T1 - T2) ∧ T1 - T2 = 4 * T2) ↔ (T1 = 75 / 19 ∧ T2 = 15 / 19) := by
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨rfl, rfl⟩; constructor <;> norm_num

/-- The readout values `(5, 1)` do not solve the assembled system; they solve it with the
hot-leg term `T1 - T2 = 4` omitted from the first node's balance. -/
theorem thermal_readout :
    ¬ ((15 : ℚ) - 5 = 2 * 5 + (5 - 1) ∧ (5 : ℚ) - 1 = 4 * 1) ∧
      ((15 : ℚ) - 5 = 2 * 5 ∧ (5 : ℚ) - 1 = 4 * 1 ∧ (5 : ℚ) - 1 = 4) := by
  norm_num

end Cascade.Assembly.Ports.AffineWriterReader
