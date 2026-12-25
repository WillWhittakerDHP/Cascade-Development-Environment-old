import Cascade.Alternatives
import Inquiry.Schema
import Organization.ProductMeaning
import Organization.Supplier
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# What the four structural relations of an organization do not carry

* A finding over any class of organizations is a constraint over the class of their suppliers
  (`exists_field_iff_of_class`).  No property of the organizations is used.
* The laws that suppliers of well-formed organizations obey (`law`) are independent (`law_independent`), and each is a
  law of one whole: suppliers that obey them can be combined whole by whole (`law_glue`), so no fact about one whole
  bears on another through them.  That a whole with a member has no bearer in a component holds of every organization,
  well-formed or not (`not_inComponent_of_member`).
* A bearer is in a component of a whole only if the organization has three blobs (`three_le_of_inComponent`), so with
  the number of blobs known the suppliers of organizations obey further laws.
* **Modes.**  A mode of an organization exercises some of its edges.  Over all modes of one organization, whether a
  bearer reaches a whole within `ℓ` steps can be yes iff it does with every edge exercised, and can be no iff the
  bearer is no constituent of the whole (`mode_reaches_iff`, `mode_not_reaches_iff`).
* Two organizations can agree on every relation to a whole, at every bearer, length and component, while a mode of one
  connects one bearer to the whole and not the other, and no mode of the other does (`modes_not_from_atoms`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Supplier.BeyondAtoms

open Cascade Cascade.Reference Cascade.FinHigraph

/-! ## Findings -/

theorem exists_field_iff_of_class (𝒪 : Set Org) (I : Input) (q : Question) (m : Inquiry.Obs) (a : Ans) (o : ℕ) :
    (∃ O ∈ 𝒪, Inquiry.Field (Alternatives.withOrg I O) q m a o) ↔
      o < m.outs.length ∧ PossibleAnsOver {A | ∃ O ∈ 𝒪, A = O.atoms}
        { I.toA with constraints := I.constraints ++ [m.out o] } q a := by
  have key (O : Org) (ho : o < m.outs.length) : Inquiry.Field (Alternatives.withOrg I O) q m a o ↔
      PossibleAnsA O.atoms { I.toA with constraints := I.constraints ++ [m.out o] } q a := by
    rw [Inquiry.field_iff_cond _ _ _ _ ho]
    exact exists_congr fun W => and_congr (Organization.Atoms.admissible_iff _ W)
      (by rw [Organization.Atoms.answerOf_eq]; rfl)
  constructor
  · rintro ⟨O, hO, h⟩
    have ho : o < m.outs.length := by obtain ⟨_, _, _, h, _⟩ := h; exact h
    exact ⟨ho, _, ⟨O, hO, rfl⟩, (key O ho).1 h⟩
  · rintro ⟨ho, _, ⟨O, hO, rfl⟩, h⟩
    exact ⟨O, hO, (key O ho).2 h⟩

/-! ## The laws -/

/-- Laws of the four structural relations of a well-formed organization. -/
def law (A : Atoms) : Fin 7 → Prop
  | 0 => ∀ X b, A.reaches b X 0 ↔ A.constituent X b
  | 1 => ∀ X b ℓ, A.reaches b X ℓ → A.reaches b X (ℓ + 1)
  | 2 => ∀ X b, A.member X b → A.constituent X b
  | 3 => ∀ X c b b', A.inComponent X c b → ¬ A.member X b'
  | 4 => ∀ X c b b', A.inComponent X c b → A.constituent X b' → ∃ c', A.inComponent X c' b'
  | 5 => ∀ X c b, A.inComponent X c b → A.constituent X b
  | 6 => ∀ X b c₁ c₂ c₃, A.inComponent X c₁ b → A.inComponent X c₂ b → A.inComponent X c₃ b →
      c₁ = c₂ ∨ c₁ = c₃ ∨ c₂ = c₃

theorem law_independent (i : Fin 7) : ∃ A, (∀ j, j ≠ i → law A j) ∧ ¬ law A i := by
  match i with
  | 0 =>
    refine ⟨⟨fun _ _ => False, fun _ _ => False, fun _ _ _ => False, fun _ _ _ => True⟩, fun j hj => ?_,
      fun h => (h 0 0).1 trivial⟩
    match j with
    | 0 => exact absurd rfl hj
    | 1 => exact fun _ _ _ h => h
    | 2 => exact fun _ _ h => h
    | 3 => exact fun _ _ _ _ h => h.elim
    | 4 => exact fun _ _ _ _ h => h.elim
    | 5 => exact fun _ _ _ h => h
    | 6 => exact fun _ _ _ _ _ h => h.elim
  | 1 =>
    refine ⟨⟨fun _ _ => True, fun _ _ => False, fun _ _ _ => False, fun _ _ ℓ => ℓ = 0⟩, fun j hj => ?_,
      fun h => one_ne_zero (h 0 0 0 rfl)⟩
    match j with
    | 0 => exact fun _ _ => iff_of_true rfl trivial
    | 1 => exact absurd rfl hj
    | 2 => exact fun _ _ h => h.elim
    | 3 => exact fun _ _ _ _ h => h.elim
    | 4 => exact fun _ _ _ _ h => h.elim
    | 5 => exact fun _ _ _ h => h.elim
    | 6 => exact fun _ _ _ _ _ h => h.elim
  | 2 =>
    refine ⟨⟨fun _ _ => False, fun _ _ => True, fun _ _ _ => False, fun _ _ _ => False⟩, fun j hj => ?_,
      fun h => h 0 0 trivial⟩
    match j with
    | 0 => exact fun _ _ => Iff.rfl
    | 1 => exact fun _ _ _ h => h
    | 2 => exact absurd rfl hj
    | 3 => exact fun _ _ _ _ h => h.elim
    | 4 => exact fun _ _ _ _ h => h.elim
    | 5 => exact fun _ _ _ h => h
    | 6 => exact fun _ _ _ _ _ h => h.elim
  | 3 =>
    refine ⟨⟨fun _ _ => True, fun _ _ => True, fun _ c _ => c = 0, fun _ _ _ => True⟩, fun j hj => ?_,
      fun h => h 0 0 0 0 rfl trivial⟩
    match j with
    | 0 => exact fun _ _ => Iff.rfl
    | 1 => exact fun _ _ _ h => h
    | 2 => exact fun _ _ h => h
    | 3 => exact absurd rfl hj
    | 4 => exact fun _ _ _ _ _ _ => ⟨0, rfl⟩
    | 5 => exact fun _ _ _ _ => trivial
    | 6 => exact fun _ _ _ _ _ h h' _ => .inl (h.trans h'.symm)
  | 4 =>
    refine ⟨⟨fun _ _ => True, fun _ _ => False, fun _ c b => c = 0 ∧ b = 0, fun _ _ _ => True⟩, fun j hj => ?_,
      fun h => let ⟨_, _, h⟩ := h 0 0 0 1 ⟨rfl, rfl⟩ trivial; one_ne_zero h⟩
    match j with
    | 0 => exact fun _ _ => Iff.rfl
    | 1 => exact fun _ _ _ h => h
    | 2 => exact fun _ _ h => h.elim
    | 3 => exact fun _ _ _ _ _ h => h
    | 4 => exact absurd rfl hj
    | 5 => exact fun _ _ _ _ => trivial
    | 6 => exact fun _ _ _ _ _ h h' _ => .inl (h.1.trans h'.1.symm)
  | 5 =>
    refine ⟨⟨fun _ _ => False, fun _ _ => False, fun _ c _ => c = 0, fun _ _ _ => False⟩, fun j hj => ?_,
      fun h => h 0 0 0 rfl⟩
    match j with
    | 0 => exact fun _ _ => Iff.rfl
    | 1 => exact fun _ _ _ h => h
    | 2 => exact fun _ _ h => h
    | 3 => exact fun _ _ _ _ _ h => h
    | 4 => exact fun _ _ _ _ _ h => h.elim
    | 5 => exact absurd rfl hj
    | 6 => exact fun _ _ _ _ _ h h' _ => .inl (h.trans h'.symm)
  | 6 =>
    refine ⟨⟨fun _ _ => True, fun _ _ => False, fun _ _ _ => True, fun _ _ _ => True⟩, fun j hj => ?_,
      fun h => absurd (h 0 0 0 1 2 trivial trivial trivial) (by decide)⟩
    match j with
    | 0 => exact fun _ _ => Iff.rfl
    | 1 => exact fun _ _ _ h => h
    | 2 => exact fun _ _ h => h.elim
    | 3 => exact fun _ _ _ _ _ h => h
    | 4 => exact fun _ _ _ _ _ _ => ⟨0, trivial⟩
    | 5 => exact fun _ _ _ h => h
    | 6 => exact absurd rfl hj

/-- The supplier that says of each whole `X` what `A X` says of it. -/
def glue (A : ℕ → Atoms) : Atoms :=
  ⟨fun X => (A X).constituent X, fun X => (A X).member X, fun X => (A X).inComponent X, fun b X => (A X).reaches b X⟩

theorem law_glue {A : ℕ → Atoms} {i : Fin 7} (h : ∀ X, law (A X) i) : law (glue A) i := by
  fin_cases i <;> exact fun X => h X X

theorem not_inComponent_of_member {O : Org} {X c b b' : ℕ} (h : O.atoms.member X b) :
    ¬ O.atoms.inComponent X c b' :=
  fun ⟨_, hp, _⟩ => not_means_atom_of_partitioned O.H O.μ hp b h.2

/-! ## A known number of blobs -/

theorem three_le_of_inComponent {O : Org} (hc : O.H.acyclicCheck = true) {X c b : ℕ}
    (h : O.atoms.inComponent X c b) : 3 ≤ O.n := by
  obtain ⟨hX, hp, -⟩ := h
  have hl : (O.H.labels ⟨X, hX⟩).length = ((O.H.sub ⟨X, hX⟩).map (O.H.comp ⟨X, hX⟩)).toFinset.card := by
    rw [List.card_toFinset]; rfl
  rw [partitioned, decide_eq_true_iff, hl, ← Nat.lt_iff_add_one_le, Finset.one_lt_card] at hp
  obtain ⟨_, hy, _, hz, hne⟩ := hp
  simp only [List.mem_toFinset, List.mem_map] at hy hz
  obtain ⟨y, hy, rfl⟩ := hy
  obtain ⟨z, hz, rfl⟩ := hz
  have ne {w} (hw : w ∈ O.H.sub ⟨X, hX⟩) : (⟨X, hX⟩ : Fin O.n) ≠ w := by
    intro e
    exact O.H.acyclic_of_check hc _ (.single (show O.H.SubRel ⟨X, hX⟩ ⟨X, hX⟩ by rw [e] at hw ⊢; exact hw))
  have hyz : y ≠ z := fun e => hne (by rw [e])
  have : ({⟨X, hX⟩, y, z} : Finset (Fin O.n)).card = 3 := by
    rw [Finset.card_eq_three]; exact ⟨_, _, _, ne hy, ne hz, hyz, rfl⟩
  calc 3 = _ := this.symm
    _ ≤ Fintype.card (Fin O.n) := Finset.card_le_univ _
    _ = O.n := Fintype.card_fin _

/-! ## Modes -/

/-- The organization with the edges `E` in effect. -/
def exercise (O : Org) (E : List (Fin O.n × Fin O.n)) : Org := ⟨O.n, ⟨O.H.sub, O.H.comp, E⟩, O.μ⟩

theorem walk_mono {O : Org} {E : List (Fin O.n × Fin O.n)} (hE : E ⊆ O.H.edge) {k : ℕ} {x y : Fin O.n}
    (h : (exercise O E).H.Walk k x y) : O.H.Walk k x y := by
  induction h with
  | nil x => exact .nil x
  | snoc _ he ih => exact .snoc ih (hE he)

theorem reaches_mono {O : Org} {E : List (Fin O.n × Fin O.n)} (hE : E ⊆ O.H.edge) {b X ℓ : ℕ}
    (h : (exercise O E).atoms.reaches b X ℓ) : O.atoms.reaches b X ℓ := by
  obtain ⟨hX, y, a, h1, h2, h3, k, hk, hw⟩ := h
  exact ⟨hX, y, a, h1, h2, h3, k, hk, walk_mono hE hw⟩

theorem mode_reaches_iff (O : Org) (b X ℓ : ℕ) :
    (∃ E ⊆ O.H.edge, (exercise O E).atoms.reaches b X ℓ) ↔ O.atoms.reaches b X ℓ :=
  ⟨fun ⟨_, hE, h⟩ => reaches_mono hE h, fun h => ⟨_, List.Subset.refl _, h⟩⟩

theorem mode_not_reaches_iff (O : Org) (b X ℓ : ℕ) :
    (∃ E ⊆ O.H.edge, ¬ (exercise O E).atoms.reaches b X ℓ) ↔ ¬ O.atoms.constituent X b := by
  constructor
  · rintro ⟨E, -, h⟩ ⟨hX, y, hs, hy, hb⟩
    exact h ⟨hX, y, _, hy, hb, hs, 0, Nat.zero_le _, .nil _⟩
  · refine fun h => ⟨[], List.nil_subset _, ?_⟩
    rintro ⟨hX, y, a, hy, hb, hs, k, -, hw⟩
    cases hw with
    | nil => exact h ⟨hX, y, hs, hy, hb⟩
    | snoc _ he => exact absurd he List.not_mem_nil

/-- Atomic blobs with the given bearers and edges. -/
def flat (n : ℕ) (μ : Fin n → List ℕ) (E : List (Fin n × Fin n)) : Org := ⟨n, ⟨fun _ => [], fun _ _ => 0, E⟩, μ⟩

theorem flat_reaches {n : ℕ} {μ : Fin (n + 1) → List ℕ} {E : List (Fin (n + 1) × Fin (n + 1))} (h0 : μ 0 = [])
    (hE : ∀ e ∈ E, e.1 ≠ 0 ∧ e.2 = 0) (b ℓ : ℕ) :
    (flat (n + 1) μ E).atoms.reaches b 0 ℓ ↔ 1 ≤ ℓ ∧ ∃ a, (a, 0) ∈ E ∧ b ∈ μ a := by
  constructor
  · rintro ⟨hX, y, a, -, hb, hs, k, hk, hw⟩
    obtain rfl : a = y := by
      rcases Relation.ReflTransGen.cases_head hs with e | ⟨z, hz, -⟩
      · exact e
      · exact absurd hz List.not_mem_nil
    generalize hz : (⟨0, hX⟩ : Fin (flat (n + 1) μ E).n) = z at hw
    cases hw with
    | nil =>
      subst hz
      exact absurd (show b ∈ μ 0 from hb) (by rw [h0]; exact List.not_mem_nil)
    | @snoc j _ y' _ hw' he =>
      subst hz
      refine ⟨by omega, a, ?_, hb⟩
      have hy' := (hE _ he).1
      generalize hz' : y' = z' at hw'
      cases hw' with
      | nil => subst hz'; exact he
      | snoc _ he' => exact absurd (hz'.trans (hE _ he').2) hy'
  · rintro ⟨hℓ, a, he, hb⟩
    exact ⟨Nat.succ_pos n, a, a, rfl, hb, .refl, 1, hℓ, .snoc (.nil a) he⟩

theorem flat_holds {n : ℕ} {μ : Fin (n + 1) → List ℕ} {E : List (Fin (n + 1) × Fin (n + 1))} (h0 : μ 0 = [])
    (hE : ∀ e ∈ E, e.1 ≠ 0 ∧ e.2 = 0) (k : Key) (hk : k.whole = 0) (b : ℕ) :
    (flat (n + 1) μ E).atoms.holds k b ↔ (∃ ℓ, k = .reaches 0 ℓ ∧ 1 ≤ ℓ) ∧ ∃ a, (a, 0) ∈ E ∧ b ∈ μ a := by
  cases k with
  | constituent X =>
    obtain rfl : X = 0 := hk
    simp only [reduceCtorEq, false_and, exists_false, iff_false]
    rintro ⟨hX, y, hs, -, hb⟩
    rcases Relation.ReflTransGen.cases_head hs with e | ⟨z, hz, -⟩
    · subst e; exact absurd (show b ∈ μ 0 from hb) (by rw [h0]; exact List.not_mem_nil)
    · exact absurd hz List.not_mem_nil
  | member X =>
    obtain rfl : X = 0 := hk
    simp only [reduceCtorEq, false_and, exists_false, iff_false]
    rintro ⟨hX, hm⟩
    obtain ⟨d, hd, -⟩ := (ordMeans_atomic_iff _ _ rfl _).1 hm
    exact absurd (show d ∈ μ 0 from hd) (by rw [h0]; exact List.not_mem_nil)
  | inComponent X c =>
    simp only [reduceCtorEq, false_and, exists_false, iff_false]
    rintro ⟨hX, hp, -⟩
    rw [partitioned_false_of_sub_nil _ rfl] at hp; cases hp
  | reaches X ℓ =>
    obtain rfl : X = 0 := hk
    rw [show (flat (n + 1) μ E).atoms.holds (.reaches 0 ℓ) b ↔ _ from flat_reaches h0 hE b ℓ]
    simp

/-- Bearers `0` and `1` in one blob, with one edge to whole `0`. -/
abbrev pooled : Org := flat 2 ![[], [0, 1]] [(1, 0)]
/-- Bearers `0` and `1` in two blobs, each with an edge to whole `0`. -/
abbrev apart : Org := flat 3 ![[], [0], [1]] [(1, 0), (2, 0)]

theorem modes_not_from_atoms :
    (pooled.wellFormed = true ∧ apart.wellFormed = true) ∧
      (∀ k : Key, k.whole = 0 → ∀ b, (pooled.atoms.holds k b ↔ apart.atoms.holds k b)) ∧
      (∀ E ⊆ pooled.H.edge, ∀ ℓ,
        ((exercise pooled E).atoms.reaches 0 0 ℓ ↔ (exercise pooled E).atoms.reaches 1 0 ℓ)) ∧
      ∃ E ⊆ apart.H.edge, (exercise apart E).atoms.reaches 0 0 1 ∧ ¬ (exercise apart E).atoms.reaches 1 0 1 := by
  refine ⟨⟨by decide, by decide⟩, fun k hk b => ?_, fun E hE ℓ => ?_,
    ([(1, 0)] : List (Fin 3 × Fin 3)), ?_, ?_, ?_⟩
  · refine (flat_holds (n := 1) (μ := ![[], [0, 1]]) (E := [(1, 0)]) rfl (by decide) k hk b).trans
      (Iff.trans ?_ (flat_holds (n := 2) (μ := ![[], [0], [1]]) (E := [(1, 0), (2, 0)]) rfl (by decide) k hk b).symm)
    simp
  · have h (b : ℕ) : (exercise pooled E).atoms.reaches b 0 ℓ ↔ _ :=
      flat_reaches (n := 1) (μ := ![[], [0, 1]]) (E := E) rfl
        (fun e he => (by decide : ∀ e ∈ ([(1, 0)] : List (Fin 2 × Fin 2)), e.1 ≠ 0 ∧ e.2 = 0) e (hE he)) b ℓ
    rw [h, h]
    refine and_congr_right fun _ => exists_congr fun a => and_congr_right fun _ => ?_
    fin_cases a <;> simp
  · exact fun e he => List.mem_singleton.1 he ▸ List.mem_cons_self
  · exact (flat_reaches (n := 2) (μ := ![[], [0], [1]]) (E := [(1, 0)]) rfl (by decide) 0 1).2 (by decide)
  · exact fun h => absurd ((flat_reaches (n := 2) (μ := ![[], [0], [1]]) (E := [(1, 0)]) rfl (by decide) 1 1).1 h)
      (by decide)

end Cascade.Organization.Supplier.BeyondAtoms
