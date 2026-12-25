import CascadeMemory.Organization.Supplier.BeyondAtoms
import CascadeMemory.State.Present.FreeBeyondOrganization
import Mathlib.Data.Nat.Pairing

/-!
# Records of what reaches a whole in several modes of one organization

* **The order alone.**  A finite record of what reached and what did not, by state, bearer, whole and number of steps,
  fits some reading that grows with the state and the steps and does not depend on the state at `0` steps, iff no
  positive entry forces a negative one (`exists_reading_iff`).  No organization is mentioned.
* **One organization.**  Nested modes of one well-formed organization fit exactly the same records
  (`records_in_modes_iff`).  The organization is explicit: a chain of blobs for each positive entry.
* The equipped edges put no condition on nested modes: they can be taken to be all pairs (`equipped_idle`).  Every
  family of modes is nested for some preorder of the states (`nested_for_some_order`).
* **`State.Present`.**  Choosing which edges are in effect is a mode of the present whose links are the edges, and a
  bearer reaches a whole in some number of steps iff the relation in effect joins a blob that has it to the whole
  (`exists_reaches_iff_effective`).
* **Shared load** (`Examples.SharedLoad.same_readings_different_joint`).  Two organizations whose modes correspond, in
  both directions and in order, with the same bearers reaching whole `0` within the same steps.  One carries both
  bearers on disjoint edges and the other never does.
-/

set_option autoImplicit false

namespace Cascade.State.Present.RecordsInModes

open Relation (ReflTransGen)
open Cascade.Reference Cascade.FinHigraph Cascade.Organization.Supplier.BeyondAtoms

/-! ## The order alone -/

theorem exists_reading_iff {I : Type} [Preorder I] (P Q : List (I × ℕ × ℕ × ℕ)) :
    (∃ r : I → ℕ → ℕ → ℕ → Prop, (∀ i j b X, r i b X 0 → r j b X 0) ∧
        (∀ i j b X ℓ ℓ', i ≤ j → ℓ ≤ ℓ' → r i b X ℓ → r j b X ℓ') ∧
        (∀ x ∈ P, r x.1 x.2.1 x.2.2.1 x.2.2.2) ∧ ∀ x ∈ Q, ¬ r x.1 x.2.1 x.2.2.1 x.2.2.2) ↔
      ¬ ∃ i j b X ℓ ℓ', (i, b, X, ℓ) ∈ P ∧ (j, b, X, ℓ') ∈ Q ∧ (ℓ = 0 ∨ i ≤ j ∧ ℓ ≤ ℓ') := by
  constructor
  · rintro ⟨r, h0, hm, hP, hQ⟩ ⟨i, j, b, X, ℓ, ℓ', h1, h2, h⟩
    refine hQ _ h2 ?_
    rcases h with rfl | ⟨hij, hℓ⟩
    · exact hm j j b X 0 ℓ' le_rfl (Nat.zero_le _) (h0 i j b X (hP _ h1))
    · exact hm i j b X ℓ ℓ' hij hℓ (hP _ h1)
  · intro hno
    refine ⟨fun k b X m => (∃ i, (i, b, X, 0) ∈ P) ∨ ∃ i ℓ, (i, b, X, ℓ) ∈ P ∧ i ≤ k ∧ ℓ ≤ m, ?_, ?_, ?_, ?_⟩
    · rintro i j b X (h | ⟨i', ℓ, h, -, hℓ⟩)
      · exact .inl h
      · obtain rfl : ℓ = 0 := by omega
        exact .inl ⟨i', h⟩
    · rintro i j b X ℓ ℓ' hij hℓ (h | ⟨i', m, h, h1, h2⟩)
      · exact .inl h
      · exact .inr ⟨i', m, h, h1.trans hij, h2.trans hℓ⟩
    · exact fun x hx => .inr ⟨x.1, x.2.2.2, hx, le_rfl, le_rfl⟩
    · rintro x hx (⟨i, h⟩ | ⟨i, ℓ, h, h1, h2⟩)
      · exact hno ⟨i, x.1, _, _, 0, _, h, hx, .inl rfl⟩
      · exact hno ⟨i, x.1, _, _, ℓ, _, h, hx, .inr ⟨h1, h2⟩⟩

/-! ## The explicit organization -/

section Chains
variable {I : Type} (P : List (I × ℕ × ℕ × ℕ)) (M R : ℕ)

/-- The `m`-th blob from the whole on the chain of the `t`-th entry `x`; the last one holds the bearer. -/
def nd (t : ℕ) (x : I × ℕ × ℕ × ℕ) (m : ℕ) : ℕ :=
  if m = 0 then x.2.2.1 else if m = x.2.2.2 then M + x.2.1 else M + R + Nat.pair t m

/-- An edge of the chain of an entry made in a state of `S`. -/
def Step (S : I → Prop) (u v : ℕ) : Prop :=
  ∃ t x m, P[t]? = some x ∧ S x.1 ∧ m < x.2.2.2 ∧ u = nd M R t x (m + 1) ∧ v = nd M R t x m

/-- The blob of a bearer lies in a whole that some entry says it reaches in `0` steps. -/
def Child (v w : ℕ) : Prop := v < M ∧ ∃ i b, (i, b, v, 0) ∈ P ∧ w = M + b

open Classical in
noncomputable def edges (n : ℕ) (S : I → Prop) : List (Fin n × Fin n) :=
  (Finset.univ.filter fun e : Fin n × Fin n => Step P M R S e.1 e.2).toList

open Classical in
noncomputable def org (n : ℕ) (S : I → Prop) : Org where
  n := n
  H :=
    { sub := fun v => (Finset.univ.filter fun w : Fin n => Child P M v w).toList
      comp := fun _ _ => 0
      edge := edges P M R n S }
  μ := fun v => if M ≤ v.val ∧ v.val < M + R then [v.val - M] else []

variable {P M R} {n : ℕ} {S : I → Prop}

theorem mem_edges {e : Fin n × Fin n} : e ∈ edges P M R n S ↔ Step P M R S e.1 e.2 := by
  classical simp [edges]

theorem mem_sub {v w : Fin n} : w ∈ (org P M R n S).H.sub v ↔ Child P M v w := by
  classical exact Finset.mem_toList.trans (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))

theorem mem_mu {v : Fin n} {b : ℕ} : b ∈ (org P M R n S).μ v ↔ v.val = M + b ∧ b < R := by
  show b ∈ (if M ≤ v.val ∧ v.val < M + R then [v.val - M] else []) ↔ _
  split_ifs with h
  · rw [List.mem_singleton]; omega
  · simp only [List.not_mem_nil, false_iff]; omega

theorem nd_ge {t : ℕ} {x : I × ℕ × ℕ × ℕ} {m : ℕ} (hm : 0 < m) : M ≤ nd M R t x m := by
  unfold nd; split_ifs <;> omega

theorem nd_mid {t : ℕ} {x : I × ℕ × ℕ × ℕ} {m : ℕ} (hm : 0 < m) (h : m < x.2.2.2) :
    nd M R t x m = M + R + Nat.pair t m := by
  unfold nd; rw [if_neg (by omega), if_neg (by omega)]

theorem nd_last {t : ℕ} {x : I × ℕ × ℕ × ℕ} (h : 0 < x.2.2.2) : nd M R t x x.2.2.2 = M + x.2.1 := by
  unfold nd; rw [if_neg (by omega), if_pos rfl]

theorem walk_spec (hP : ∀ x ∈ P, x.2.2.1 < M ∧ x.2.1 < R) {j : ℕ} {a z : Fin n}
    (hw : (org P M R n S).H.Walk j a z) :
    (z.val < M → (j = 0 ∧ a = z) ∨ ∃ t x, P[t]? = some x ∧ S x.1 ∧ 1 ≤ j ∧ j ≤ x.2.2.2 ∧ x.2.2.1 = z.val ∧
        a.val = nd M R t x j) ∧
      ∀ t x m, P[t]? = some x → 0 < m → m ≤ x.2.2.2 → z.val = nd M R t x m →
        a.val = nd M R t x (m + j) ∧ m + j ≤ x.2.2.2 := by
  induction hw with
  | nil z => exact ⟨fun _ => .inl ⟨rfl, rfl⟩, fun t x m _ _ h e => ⟨e, h⟩⟩
  | @snoc j a y z _ he ih =>
    obtain ⟨t', x', m', hx', hS, hm', hy, hz⟩ := mem_edges.1 he
    simp only at hy hz
    obtain ⟨h1, h2⟩ := ih.2 t' x' (m' + 1) hx' (Nat.succ_pos _) hm' hy
    have hb' := hP _ (List.mem_of_getElem? hx')
    constructor
    · intro hzM
      obtain rfl : m' = 0 := by
        by_contra h0
        have := nd_ge (M := M) (R := R) (t := t') (x := x') (Nat.pos_of_ne_zero h0)
        omega
      refine .inr ⟨t', x', hx', hS, by omega, by omega, ?_, ?_⟩
      · rw [hz]; simp [nd]
      · rw [h1]; congr 1; omega
    · intro t x m hx h0 hm e
      have hb := hP _ (List.mem_of_getElem? hx)
      have hge := nd_ge (M := M) (R := R) (t := t) (x := x) h0
      have h0' : 0 < m' := by
        by_contra h
        obtain rfl : m' = 0 := by omega
        have : nd M R t' x' 0 = x'.2.2.1 := by simp [nd]
        omega
      have e' := nd_mid (M := M) (R := R) (t := t') h0' hm'
      have hlt : m < x.2.2.2 := by
        rcases hm.lt_or_eq with h | rfl
        · exact h
        · have := nd_last (M := M) (R := R) (t := t) h0
          omega
      have e'' := nd_mid (M := M) (R := R) (t := t) h0 hlt
      obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 (show Nat.pair t m = Nat.pair t' m' by omega)
      obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
      rw [show m + (j + 1) = m + 1 + j by omega]
      exact ⟨h1, h2⟩

theorem entry_of_reaches (hP : ∀ x ∈ P, x.2.2.1 < M ∧ x.2.1 < R) {b X ℓ : ℕ} (hX : X < M)
    (h : (org P M R n S).atoms.reaches b X ℓ) :
    (∃ i, (i, b, X, 0) ∈ P) ∨ ∃ i m, (i, b, X, m) ∈ P ∧ S i ∧ m ≤ ℓ := by
  obtain ⟨hXn, y, a, -, hb, hs, j, hj, hw⟩ := h
  obtain ⟨hy, hbR⟩ := mem_mu.1 hb
  have ha : a.val = y.val ∨ (a.val < M ∧ ∃ i, (i, b, a.val, 0) ∈ P) := by
    rcases ReflTransGen.cases_head hs with rfl | ⟨c, hc, hcy⟩
    · exact .inl rfl
    · obtain ⟨haM, i, b', hi, e⟩ := mem_sub.1 hc
      rcases ReflTransGen.cases_head hcy with rfl | ⟨d, hd, -⟩
      · obtain rfl : b' = b := by omega
        exact .inr ⟨haM, i, hi⟩
      · have := (mem_sub.1 hd).1
        omega
  rcases (walk_spec hP hw).1 hX with ⟨-, rfl⟩ | ⟨t, x, hx, hS, h1, h2, hxX, hax⟩
  · rcases ha with ha | ⟨-, ha⟩
    · simp only at ha; omega
    · exact .inl ha
  · have hmem := List.mem_of_getElem? hx
    have hge := nd_ge (M := M) (R := R) (t := t) (x := x) h1
    have ha : a.val = y.val := ha.resolve_right fun h => by omega
    obtain rfl : j = x.2.2.2 := by
      rcases h2.lt_or_eq with h | h
      · have := nd_mid (M := M) (R := R) (t := t) h1 h
        omega
      · exact h
    have hl := nd_last (M := M) (R := R) (t := t) h1
    obtain ⟨i, b', X', m⟩ := x
    simp only at hxX hl h1 hax hj hS
    obtain rfl : b' = b := by omega
    subst hxX
    exact .inr ⟨i, m, hmem, hS, hj⟩

theorem chain_walk {t : ℕ} {x : I × ℕ × ℕ × ℕ} (hx : P[t]? = some x) (hS : S x.1)
    (hn : ∀ m ≤ x.2.2.2, nd M R t x m < n) : ∀ (j m : ℕ) (a z : Fin n), m + j ≤ x.2.2.2 →
      a.val = nd M R t x (m + j) → z.val = nd M R t x m → (org P M R n S).H.Walk j a z := by
  intro j
  induction j with
  | zero => intro m a z _ ha hz; obtain rfl : a = z := Fin.ext (ha.trans hz.symm); exact .nil a
  | succ j ih =>
    intro m a z hm ha hz
    refine .snoc (ih (m + 1) a ⟨_, hn (m + 1) (by omega)⟩ (by omega) (by rw [ha]; congr 1; omega) rfl) ?_
    exact mem_edges.2 ⟨t, x, m, hx, hS, by omega, rfl, hz⟩

theorem reaches_of_entry (hP : ∀ x ∈ P, x.2.2.1 < M ∧ x.2.1 < R) (hMR : M + R ≤ n) {t : ℕ}
    {x : I × ℕ × ℕ × ℕ} (hx : P[t]? = some x) (hS : S x.1) (hn : ∀ m ≤ x.2.2.2, nd M R t x m < n) :
    (org P M R n S).atoms.reaches x.2.1 x.2.2.1 x.2.2.2 := by
  have hmem := List.mem_of_getElem? hx
  obtain ⟨h1, h2⟩ := hP _ hmem
  let y : Fin n := ⟨M + x.2.1, by omega⟩
  have hy : (org P M R n S).H.sub y = [] := List.eq_nil_iff_forall_not_mem.2 fun w hw => by
    have := (mem_sub.1 hw).1
    simp only [y] at this; omega
  have hby : x.2.1 ∈ (org P M R n S).μ y := mem_mu.2 ⟨rfl, h2⟩
  have hXn : x.2.2.1 < n := by omega
  rcases Nat.eq_zero_or_pos x.2.2.2 with h0 | h0
  · refine ⟨hXn, y, ⟨x.2.2.1, hXn⟩, hy, hby, .single ?_, 0, Nat.zero_le _, .nil _⟩
    exact mem_sub.2 ⟨h1, x.1, x.2.1, by rw [← h0]; exact hmem, rfl⟩
  · refine ⟨hXn, y, y, hy, hby, .refl, x.2.2.2, le_rfl, chain_walk hx hS hn _ 0 _ _ (by omega) ?_ ?_⟩
    · rw [Nat.zero_add, nd_last h0]
    · simp [nd]

theorem org_wellFormed : (org P M R n S).wellFormed = true := by
  simp only [Org.wellFormed, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · refine (org P M R n S).H.check_of_acyclic
      ((org P M R n S).H.acyclic_of_rank (r := fun v => if v.val < M then 1 else 0) fun v w hw => ?_)
    obtain ⟨h, i, b, -, e⟩ := mem_sub.1 hw
    have : ¬ w.val < M := by omega
    simp only [h, this, if_true, if_false]; exact Nat.zero_lt_one
  · simp only [disjointSource, decide_eq_true_eq]
    exact fun x y _ z _ hne => absurd rfl hne
  · simp only [List.all_eq_true, List.mem_finRange, true_implies]
    intro x y
    by_cases hxy : x = y
    · simp [hxy]
    · rw [Bool.or_eq_true]
      right
      refine List.all_eq_true.2 fun b h1 => ?_
      have h2 : b ∉ (org P M R n S).μ y := fun h2 =>
        hxy (Fin.ext ((mem_mu.1 h1).1.trans (mem_mu.1 h2).1.symm))
      rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem]
      exact h2

end Chains

/-! ## Records -/

theorem reaches_zero_iff {O : Org} (E : List (Fin O.n × Fin O.n)) (b X : ℕ) :
    (exercise O E).atoms.reaches b X 0 ↔ O.atoms.constituent X b := by
  constructor
  · rintro ⟨hX, y, a, hy, hb, hs, k, hk, hw⟩
    obtain rfl : k = 0 := by omega
    cases hw
    exact ⟨hX, y, hs, hy, hb⟩
  · rintro ⟨hX, y, hs, hy, hb⟩
    exact ⟨hX, y, _, hy, hb, hs, 0, le_rfl, .nil _⟩

theorem reaches_grow {O : Org} {E E' : List (Fin O.n × Fin O.n)} (hE : E ⊆ E') {b X ℓ ℓ' : ℕ} (hℓ : ℓ ≤ ℓ')
    (h : (exercise O E).atoms.reaches b X ℓ) : (exercise O E').atoms.reaches b X ℓ' := by
  obtain ⟨hX, y, a, h1, h2, h3, k, hk, hw⟩ :=
    Organization.Supplier.BeyondAtoms.reaches_mono (O := exercise O E') (E := E) hE h
  exact ⟨hX, y, a, h1, h2, h3, k, hk.trans hℓ, hw⟩

theorem records_in_modes_iff {I : Type} [Preorder I] (P Q : List (I × ℕ × ℕ × ℕ)) (N : ℕ) :
    (∃ (O : Org) (E : I → List (Fin O.n × Fin O.n)), O.wellFormed = true ∧ N ≤ O.n ∧ (∀ i, E i ⊆ O.H.edge) ∧
        (∀ i j, i ≤ j → E i ⊆ E j) ∧
        (∀ x ∈ P, (exercise O (E x.1)).atoms.reaches x.2.1 x.2.2.1 x.2.2.2) ∧
        ∀ x ∈ Q, ¬ (exercise O (E x.1)).atoms.reaches x.2.1 x.2.2.1 x.2.2.2) ↔
      ¬ ∃ i j b X ℓ ℓ', (i, b, X, ℓ) ∈ P ∧ (j, b, X, ℓ') ∈ Q ∧ (ℓ = 0 ∨ i ≤ j ∧ ℓ ≤ ℓ') := by
  constructor
  · rintro ⟨O, E, -, -, -, hm, hP, hQ⟩
    exact (exists_reading_iff P Q).1 ⟨fun i => (exercise O (E i)).atoms.reaches,
      fun i j b X h => (reaches_zero_iff _ b X).2 ((reaches_zero_iff _ b X).1 h),
      fun i j b X ℓ ℓ' hij hℓ => reaches_grow (hm i j hij) hℓ, hP, hQ⟩
  · intro hno
    let M := ((P ++ Q).map (·.2.2.1)).sum + 1
    let R := (P.map (·.2.1)).sum + 1
    let K := P.length + (P.map (·.2.2.2)).sum + 1
    let n := M + R + K ^ 2 + N
    have hM : ∀ x ∈ P ++ Q, x.2.2.1 < M := fun x hx =>
      Nat.lt_succ_of_le (List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := (·.2.2.1)) hx))
    have hP : ∀ x ∈ P, x.2.2.1 < M ∧ x.2.1 < R := fun x hx => ⟨hM x (List.mem_append_left _ hx),
      Nat.lt_succ_of_le (List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := (·.2.1)) hx))⟩
    have hn : ∀ {t x}, P[t]? = some x → ∀ m ≤ x.2.2.2, nd M R t x m < n := fun {t x} hx m hm => by
      have hmem := List.mem_of_getElem? hx
      have h1 := hP x hmem
      have ht : t < P.length := (List.getElem?_eq_some_iff.1 hx).1
      have h2 : x.2.2.2 ≤ (P.map (·.2.2.2)).sum :=
        List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := (·.2.2.2)) hmem)
      have h3 : Nat.pair t m < K ^ 2 := (Nat.pair_lt_max_add_one_sq t m).trans_le
        (Nat.pow_le_pow_left (by simp only [K]; omega) 2)
      simp only [n]
      unfold nd; split_ifs <;> omega
    refine ⟨org P M R n fun _ => True, fun i => edges P M R n (· ≤ i), org_wellFormed, ?_, fun i e he => ?_,
      fun i j hij e he => ?_, fun x hx => ?_, fun x hx h => ?_⟩
    · exact Nat.le_add_left N (M + R + K ^ 2)
    · obtain ⟨t, x, m, h1, -, h⟩ := mem_edges.1 he
      exact mem_edges.2 ⟨t, x, m, h1, trivial, h⟩
    · obtain ⟨t, x, m, h1, h2, h⟩ := mem_edges.1 he
      exact mem_edges.2 ⟨t, x, m, h1, h2.trans hij, h⟩
    · obtain ⟨t, ht⟩ := List.getElem?_of_mem hx
      exact reaches_of_entry (n := n) (S := (· ≤ x.1)) hP (show M + R ≤ M + R + K ^ 2 + N by omega) ht le_rfl (hn ht)
    · rcases entry_of_reaches (S := (· ≤ x.1)) hP (hM x (List.mem_append_right _ hx)) h with
        ⟨i, h⟩ | ⟨i, ℓ, h, h1, h2⟩
      · exact hno ⟨i, x.1, _, _, 0, _, h, hx, .inl rfl⟩
      · exact hno ⟨i, x.1, _, _, ℓ, _, h, hx, .inr ⟨h1, h2⟩⟩

/-! ## Conditions that are idle -/

theorem exercise_wellFormed {O : Org} (w : O.wellFormed = true) (E : List (Fin O.n × Fin O.n)) :
    (exercise O E).wellFormed = true := by
  have hc : (exercise O E).H.acyclicCheck = true :=
    (exercise O E).H.check_of_acyclic fun x hx => O.H.acyclic_of_check (O.acyclic_of_wellFormed w) x hx
  have hd (x a : Fin O.n) : a ∈ (exercise O E).H.desc x ↔ a ∈ O.H.desc x :=
    ((exercise O E).H.mem_desc_iff hc x a).trans (O.H.mem_desc_iff (O.acyclic_of_wellFormed w) x a).symm
  simp only [Org.wellFormed, Bool.and_eq_true, disjointSource, decide_eq_true_eq] at w ⊢
  exact ⟨⟨hc, fun x y hy z hz hne a ha ha' => w.1.2 x y hy z hz hne a ((hd y a).1 ha) ((hd z a).1 ha')⟩, w.2⟩

theorem equipped_idle {I : Type} {O : Org} (w : O.wellFormed = true) (E : I → List (Fin O.n × Fin O.n)) :
    let O' := exercise O (List.finRange O.n ×ˢ List.finRange O.n)
    O'.wellFormed = true ∧ (∀ i, E i ⊆ O'.H.edge) ∧ ∀ i, exercise O' (E i) = exercise O (E i) :=
  ⟨exercise_wellFormed w _, fun _ e _ => List.mem_product.2 ⟨List.mem_finRange e.1, List.mem_finRange e.2⟩, fun _ => rfl⟩

theorem nested_for_some_order {I α : Type} (E : I → List α) :
    ∃ _ : Preorder I, ∀ i j : I, i ≤ j → E i ⊆ E j :=
  ⟨Preorder.lift fun i => {e | e ∈ E i}, fun _ _ h => h⟩

/-! ## `State.Present` -/

/-- The present whose links are the edges of an organization. -/
def toPresent (O : Org) (m : Fin O.n → Fin O.n → Bool) : Present (Fin O.n) := ⟨⟨fun a b => (a, b) ∈ O.H.edge⟩, m⟩

/-- The edges that a mode puts in effect. -/
def inEffect (O : Org) (m : Fin O.n → Fin O.n → Bool) : List (Fin O.n × Fin O.n) :=
  O.H.edge.filter fun e => m e.1 e.2

theorem mem_inEffect {O : Org} {m : Fin O.n → Fin O.n → Bool} {a b : Fin O.n} :
    (a, b) ∈ inEffect O m ↔ effective (toPresent O m) a b := List.mem_filter

theorem exists_mode {O : Org} {E : List (Fin O.n × Fin O.n)} (hE : E ⊆ O.H.edge) :
    ∃ m, ∀ e, e ∈ inEffect O m ↔ e ∈ E :=
  ⟨fun a b => decide ((a, b) ∈ E), fun e => List.mem_filter.trans
    ⟨fun h => of_decide_eq_true h.2, fun h => ⟨hE h, decide_eq_true h⟩⟩⟩

theorem exists_walk_iff_effective {O : Org} {m : Fin O.n → Fin O.n → Bool} {a z : Fin O.n} :
    (∃ k, (exercise O (inEffect O m)).H.Walk k a z) ↔ ReflTransGen (effective (toPresent O m)) a z := by
  constructor
  · rintro ⟨k, h⟩
    induction h with
    | nil => exact .refl
    | snoc _ he ih => exact ih.tail (mem_inEffect.1 he)
  · intro h
    induction h with
    | refl => exact ⟨0, .nil _⟩
    | tail _ he ih => exact ih.elim fun k hk => ⟨k + 1, .snoc hk (mem_inEffect.2 he)⟩

theorem exists_reaches_iff_effective {O : Org} {m : Fin O.n → Fin O.n → Bool} {b X : ℕ} :
    (∃ ℓ, (exercise O (inEffect O m)).atoms.reaches b X ℓ) ↔
      ∃ (h : X < O.n) (a : Fin O.n), ConstituentOf O.H O.μ a b ∧
        ReflTransGen (effective (toPresent O m)) a ⟨X, h⟩ := by
  constructor
  · rintro ⟨_, hX, y, a, hy, hb, hs, k, -, hw⟩
    exact ⟨hX, a, ⟨y, hs, hy, hb⟩, exists_walk_iff_effective.1 ⟨k, hw⟩⟩
  · rintro ⟨hX, a, ⟨y, hs, hy, hb⟩, h⟩
    obtain ⟨k, hw⟩ := exists_walk_iff_effective.2 h
    exact ⟨k, hX, y, a, hy, hb, hs, k, le_rfl, hw⟩

/-! ## Shared load -/

namespace Examples.SharedLoad

/-- With the links `E` in effect and each used for one bearer only, both bearers reach the whole. -/
def CarriesBoth (O : Org) (E : List (Fin O.n × Fin O.n)) (b b' X ℓ : ℕ) : Prop :=
  ∃ E₁ E₂, E₁ ⊆ E ∧ E₂ ⊆ E ∧ (∀ e ∈ E₁, e ∉ E₂) ∧ (exercise O E₁).atoms.reaches b X ℓ ∧
    (exercise O E₂).atoms.reaches b' X ℓ

/-- Both bearers in blob `1`, one path through `2` to whole `0`. -/
abbrev single : Org := flat 3 ![[], [0, 1], []] [(1, 2), (2, 0)]
/-- Both bearers in blob `1`, a path through `2` and one through `3` to whole `0`. -/
abbrev double : Org := flat 4 ![[], [0, 1], [], []] [(1, 2), (2, 0), (1, 3), (3, 0)]

theorem layered {n : ℕ} {μ : Fin (n + 2) → List ℕ} {E : List (Fin (n + 2) × Fin (n + 2))}
    (hμ : ∀ a, a ≠ 1 → μ a = [])
    (hE : ∀ e ∈ E, (e.1 = 1 ∧ 2 ≤ e.2.val) ∨ (2 ≤ e.1.val ∧ e.2 = 0)) (b ℓ : ℕ) :
    (flat (n + 2) μ E).atoms.reaches b 0 ℓ ↔ b ∈ μ 1 ∧ 2 ≤ ℓ ∧ ∃ m, (1, m) ∈ E ∧ (m, 0) ∈ E := by
  have v1 : (1 : Fin (n + 2)).val = 1 := rfl
  have v0 : (0 : Fin (n + 2)).val = 0 := rfl
  constructor
  · rintro ⟨hX, y, a, -, hb, hs, k, hk, hw⟩
    obtain rfl : a = y := by
      rcases ReflTransGen.cases_head hs with e | ⟨z, hz, -⟩
      · exact e
      · exact absurd hz List.not_mem_nil
    have ha : a = (1 : Fin (n + 2)) := by
      by_contra h
      exact absurd (show b ∈ μ a from hb) (by rw [hμ a h]; exact List.not_mem_nil)
    have key : ∀ {k : ℕ} {a z : Fin (n + 2)}, (flat (n + 2) μ E).H.Walk k a z → a = 1 →
        (z.val = 1 → k = 0) ∧ (2 ≤ z.val → k = 1 ∧ (1, z) ∈ E) ∧
          (z.val = 0 → k = 2 ∧ ∃ m, (1, m) ∈ E ∧ (m, 0) ∈ E) := by
      intro k a z h ha
      induction h with
      | nil z => subst ha; exact ⟨fun _ => rfl, fun h => by omega, fun h => by omega⟩
      | @snoc k a y z _ he ih =>
        have ih := ih ha
        have he : (y, z) ∈ E := he
        rcases hE _ he with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only at h1 h2
          subst h1
          obtain rfl := ih.1 rfl
          exact ⟨fun h => by omega, fun _ => ⟨rfl, he⟩, fun h => by omega⟩
        · simp only at h1 h2
          subst h2
          obtain ⟨rfl, h3⟩ := ih.2.1 h1
          exact ⟨fun h => by omega, fun h => by omega, fun _ => ⟨rfl, y, h3, he⟩⟩
    obtain ⟨rfl, h⟩ := (key hw ha).2.2 rfl
    subst ha
    exact ⟨hb, hk, h⟩
  · rintro ⟨hb, hℓ, m, h1, h2⟩
    exact ⟨Nat.succ_pos _, (1 : Fin (n + 2)), (1 : Fin (n + 2)), rfl, hb, .refl, 2, hℓ,
      .snoc (.snoc (.nil _) h1) h2⟩

theorem reads_single {E : List (Fin 3 × Fin 3)} (hE : E ⊆ [(1, 2), (2, 0)]) (b ℓ : ℕ) :
    (exercise single E).atoms.reaches b 0 ℓ ↔ b ∈ [0, 1] ∧ 2 ≤ ℓ ∧ ∃ m, (1, m) ∈ E ∧ (m, 0) ∈ E :=
  layered (n := 1) (μ := ![[], [0, 1], []]) (by decide) (fun e he =>
    (by decide : ∀ e ∈ ([(1, 2), (2, 0)] : List (Fin 3 × Fin 3)),
      (e.1 = 1 ∧ 2 ≤ e.2.val) ∨ (2 ≤ e.1.val ∧ e.2 = 0)) e (hE he)) b ℓ

theorem reads_double {E : List (Fin 4 × Fin 4)} (hE : E ⊆ [(1, 2), (2, 0), (1, 3), (3, 0)]) (b ℓ : ℕ) :
    (exercise double E).atoms.reaches b 0 ℓ ↔ b ∈ [0, 1] ∧ 2 ≤ ℓ ∧ ∃ m, (1, m) ∈ E ∧ (m, 0) ∈ E :=
  layered (n := 2) (μ := ![[], [0, 1], [], []]) (by decide) (fun e he =>
    (by decide : ∀ e ∈ ([(1, 2), (2, 0), (1, 3), (3, 0)] : List (Fin 4 × Fin 4)),
      (e.1 = 1 ∧ 2 ≤ e.2.val) ∨ (2 ≤ e.1.val ∧ e.2 = 0)) e (hE he)) b ℓ

open Classical in
/-- All the edges `F` if `E` has a path, and none otherwise. -/
noncomputable def whole {n k : ℕ} (F : List (Fin (k + 2) × Fin (k + 2))) (E : List (Fin (n + 2) × Fin (n + 2))) :
    List (Fin (k + 2) × Fin (k + 2)) := if ∃ m, (1, m) ∈ E ∧ (m, 0) ∈ E then F else []

theorem whole_subset {n k : ℕ} (F : List (Fin (k + 2) × Fin (k + 2))) (E : List (Fin (n + 2) × Fin (n + 2))) :
    whole F E ⊆ F := by
  unfold whole; split_ifs
  · exact List.Subset.refl _
  · exact List.nil_subset _

theorem whole_mono {n k : ℕ} (F : List (Fin (k + 2) × Fin (k + 2))) {E E' : List (Fin (n + 2) × Fin (n + 2))}
    (h : E ⊆ E') : whole F E ⊆ whole F E' := by
  unfold whole
  split_ifs with h1 h2
  · exact List.Subset.refl _
  · exact absurd (h1.imp fun _ hm => ⟨h hm.1, h hm.2⟩) h2
  · exact List.nil_subset _
  · exact List.nil_subset _

theorem whole_path {n k : ℕ} {F : List (Fin (k + 2) × Fin (k + 2))} (hF : ∃ m, (1, m) ∈ F ∧ (m, 0) ∈ F)
    (E : List (Fin (n + 2) × Fin (n + 2))) :
    (∃ m, (1, m) ∈ whole F E ∧ (m, 0) ∈ whole F E) ↔ ∃ m, (1, m) ∈ E ∧ (m, 0) ∈ E := by
  unfold whole
  split_ifs with h
  · exact iff_of_true hF h
  · exact iff_of_false (fun ⟨_, h, _⟩ => List.not_mem_nil h) h

theorem same_readings_different_joint :
    (single.wellFormed = true ∧ double.wellFormed = true) ∧
      (∃ f : List (Fin 3 × Fin 3) → List (Fin 4 × Fin 4), (∀ E, f E ⊆ double.H.edge) ∧
        (∀ E E', E ⊆ E' → f E ⊆ f E') ∧ ∀ E ⊆ single.H.edge, ∀ b ℓ,
          ((exercise single E).atoms.reaches b 0 ℓ ↔ (exercise double (f E)).atoms.reaches b 0 ℓ)) ∧
      (∃ g : List (Fin 4 × Fin 4) → List (Fin 3 × Fin 3), (∀ E, g E ⊆ single.H.edge) ∧
        (∀ E E', E ⊆ E' → g E ⊆ g E') ∧ ∀ E ⊆ double.H.edge, ∀ b ℓ,
          ((exercise double E).atoms.reaches b 0 ℓ ↔ (exercise single (g E)).atoms.reaches b 0 ℓ)) ∧
      CarriesBoth double double.H.edge 0 1 0 2 ∧ ∀ E ⊆ single.H.edge, ∀ ℓ, ¬ CarriesBoth single E 0 1 0 ℓ := by
  refine ⟨⟨by decide, by decide⟩,
    ⟨whole (n := 1) (k := 2) [(1, 2), (2, 0), (1, 3), (3, 0)], whole_subset _, fun _ _ => whole_mono _,
      fun E hE b ℓ => ?_⟩,
    ⟨whole (n := 2) (k := 1) [(1, 2), (2, 0)], whole_subset _, fun _ _ => whole_mono _, fun E hE b ℓ => ?_⟩,
    ⟨([(1, 2), (2, 0)] : List (Fin 4 × Fin 4)), ([(1, 3), (3, 0)] : List (Fin 4 × Fin 4)), ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (reads_single hE b ℓ).trans (Iff.trans (and_congr_right fun _ => and_congr_right fun _ =>
      (whole_path (n := 1) (k := 2) ⟨2, by decide⟩ E).symm) (reads_double (whole_subset (n := 1) (k := 2) _ E) b ℓ).symm)
  · exact (reads_double hE b ℓ).trans (Iff.trans (and_congr_right fun _ => and_congr_right fun _ =>
      (whole_path (n := 2) (k := 1) ⟨2, by decide⟩ E).symm) (reads_single (whole_subset (n := 2) (k := 1) _ E) b ℓ).symm)
  · exact (by decide : ([(1, 2), (2, 0)] : List (Fin 4 × Fin 4)) ⊆ [(1, 2), (2, 0), (1, 3), (3, 0)])
  · exact (by decide : ([(1, 3), (3, 0)] : List (Fin 4 × Fin 4)) ⊆ [(1, 2), (2, 0), (1, 3), (3, 0)])
  · exact (by decide : ∀ e ∈ ([(1, 2), (2, 0)] : List (Fin 4 × Fin 4)), e ∉ ([(1, 3), (3, 0)] : List _))
  · exact (reads_double (by decide) 0 2).2 ⟨by decide, le_rfl, 2, by decide⟩
  · exact (reads_double (by decide) 1 2).2 ⟨by decide, le_rfl, 3, by decide⟩
  · rintro E hE ℓ ⟨E₁, E₂, h1, h2, hd, r1, r2⟩
    have two : ∀ m : Fin 3, (1, m) ∈ ([(1, 2), (2, 0)] : List (Fin 3 × Fin 3)) → m = 2 := by decide
    obtain ⟨-, -, m, hm, -⟩ := (reads_single (List.Subset.trans h1 hE) 0 ℓ).1 r1
    obtain ⟨-, -, m', hm', -⟩ := (reads_single (List.Subset.trans h2 hE) 1 ℓ).1 r2
    obtain rfl := two m (hE (h1 hm))
    obtain rfl := two m' (hE (h2 hm'))
    exact hd _ hm hm'

end Examples.SharedLoad

end Cascade.State.Present.RecordsInModes
