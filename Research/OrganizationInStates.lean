import CascadeMemory.Organization.Supplier.Realization
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.ENat.Lattice

/-!
# One unknown organization in several states

An organization is equipped with its edges; in a state some of them are in effect (`inMode`), and what reaches a whole
is read along those.  The states carry a preorder, `i ≤ j` meaning that every edge in effect in `i` is in effect in `j`.
Under stress the order runs against the demand: more demand, fewer edges in effect.

* **Realization** (`exists_org_modes`).  Suppliers for the equipped organization and for finitely many states are, at
  finitely many keys and bearers, one well-formed organization and nested modes of it as soon as each is lawful, they
  share constituents, members and components, a state reaches no more than the equipped organization, and reach is
  monotone in the order.  These conditions hold of every well-formed organization with nested modes (`modes_lawful`).
  With no states this is `Realization.exists_org_agree`.  The proof uses that theorem and not its construction:
  well-formedness does not read the edges, so they can be laid anew, a chain for each whole and state.
* **Records** (`one_organization_in_states_iff`).  A finite record of what did and did not reach what, in which state and
  within how many steps, is that of one organization iff no bearer is found reaching a whole and then not, where the
  first reading is of length `0` or is made in a lower state within no more steps.
* So reaching in one state settles reaching in another exactly in those cases (`reach_settles_iff`), and not reaching in
  a state leaves open whether the equipped organization reaches (`failure_leaves_equipped_open`).
* **Capacities** (`antitone_iff_capacity`).  Sets of links that shrink as an amount in `ℕ` grows, all links being there
  at amount `0`, are the sets of links whose capacity is at least the amount, for some capacities in `ℕ∞`.
-/

set_option autoImplicit false

namespace Cascade.State.Present.OrganizationInStates
open Cascade.Reference Cascade.FinHigraph Cascade.Organization.Supplier.Realization

/-- The organization with the edges `E` in effect. -/
def inMode (O : Org) (E : List (Fin O.n × Fin O.n)) : Org := ⟨O.n, ⟨O.H.sub, O.H.comp, E⟩, O.μ⟩

/-- The supplier `A` with reach `r`. -/
def withReach (A : Atoms) (r : ℕ → ℕ → ℕ → Prop) : Atoms := ⟨A.constituent, A.member, A.inComponent, r⟩

/-! ## What a mode leaves as it is -/

theorem means_of_means {n : ℕ} {sub : Fin n → List (Fin n)} {comp : Fin n → Fin n → ℕ} {E E' : List (Fin n × Fin n)}
    {μ : Fin n → List ℕ} {x : Fin n} {v : Value ℕ} (h : OrdMeans ⟨sub, comp, E⟩ μ x v) :
    OrdMeans ⟨sub, comp, E'⟩ μ x v := by
  induction h using OrdMeans.rec (motive_2 := fun x cs vs _ => OrdMeansTup ⟨sub, comp, E'⟩ μ x cs vs) with
  | atom h1 h2 => exact .atom h1 h2
  | union h1 h2 h3 _ ih => exact .union h1 h2 h3 ih
  | prod h1 _ ih => exact .prod h1 ih
  | nil => exact .nil
  | cons h1 _ _ ih1 ih2 => exact .cons h1 ih1 ih2

theorem inMode_atoms (O : Org) (E : List (Fin O.n × Fin O.n)) :
    (inMode O E).atoms = withReach O.atoms (inMode O E).atoms.reaches := by
  have hm : (inMode O E).atoms.member = O.atoms.member := by
    funext X b
    exact propext ⟨fun ⟨h, m⟩ => ⟨h, means_of_means m⟩, fun ⟨h, m⟩ => ⟨h, means_of_means m⟩⟩
  show (⟨_, (inMode O E).atoms.member, _, _⟩ : Atoms) = _
  rw [hm]; rfl

theorem inMode_acyclic {O : Org} (h : O.wellFormed = true) (E : List (Fin O.n × Fin O.n)) :
    (inMode O E).H.acyclicCheck = true :=
  (inMode O E).H.check_of_acyclic fun x hx => O.H.acyclic_of_check (O.acyclic_of_wellFormed h) x hx

theorem mem_desc_inMode {O : Org} (h : O.wellFormed = true) (E : List (Fin O.n × Fin O.n)) (x a : Fin O.n) :
    a ∈ (inMode O E).H.desc x ↔ a ∈ O.H.desc x :=
  ((inMode O E).H.mem_desc_iff (inMode_acyclic h E) x a).trans
    (O.H.mem_desc_iff (O.acyclic_of_wellFormed h) x a).symm

theorem inMode_wellFormed {O : Org} (h : O.wellFormed = true) (E : List (Fin O.n × Fin O.n)) :
    (inMode O E).wellFormed = true := by
  have hd := mem_desc_inMode h E
  have hc := inMode_acyclic h E
  simp only [Org.wellFormed, Bool.and_eq_true, disjointSource, decide_eq_true_eq] at h ⊢
  exact ⟨⟨hc, fun x y hy z hz hne a ha ha' => h.1.2 x y hy z hz hne a ((hd y a).1 ha) ((hd z a).1 ha')⟩, h.2⟩

theorem inMode_disjointStar {O : Org} (h : O.wellFormed = true) (hs : O.H.disjointStar = true)
    (E : List (Fin O.n × Fin O.n)) : (inMode O E).H.disjointStar = true := by
  have hd := mem_desc_inMode h E
  simp only [disjointStar, decide_eq_true_eq] at hs ⊢
  exact fun x y hy z hz hne a ha ha' => hs x y hy z hz hne a
    (List.mem_cons.2 ((List.mem_cons.1 ha).imp_right (hd y a).1))
    (List.mem_cons.2 ((List.mem_cons.1 ha').imp_right (hd z a).1))

theorem reaches_of_subset {O : Org} {E E' : List (Fin O.n × Fin O.n)} (hE : E ⊆ E') {b X ℓ : ℕ}
    (h : (inMode O E).atoms.reaches b X ℓ) : (inMode O E').atoms.reaches b X ℓ := by
  have hw : ∀ {k x y}, (inMode O E).H.Walk k x y → (inMode O E').H.Walk k x y := by
    intro k x y h
    induction h with
    | nil x => exact .nil x
    | snoc _ he ih => exact .snoc ih (hE he)
  obtain ⟨hX, y, a, h1, h2, h3, k, hk, h⟩ := h
  exact ⟨hX, y, a, h1, h2, h3, k, hk, hw h⟩

theorem modes_lawful {I : Type} [Preorder I] {O : Org} (w : O.wellFormed = true) {E : I → List (Fin O.n × Fin O.n)}
    (hE : ∀ i, E i ⊆ O.H.edge) (hm : ∀ i j, i ≤ j → E i ⊆ E j) :
    let r := fun i => (inMode O (E i)).atoms.reaches
    Organizational O.atoms ∧ (∀ i, Organizational (withReach O.atoms (r i))) ∧
      (∀ i b X ℓ, r i b X ℓ → O.atoms.reaches b X ℓ) ∧ ∀ i j, i ≤ j → ∀ b X ℓ, r i b X ℓ → r j b X ℓ :=
  ⟨organizational_atoms w, fun i => inMode_atoms O (E i) ▸ organizational_atoms (inMode_wellFormed w (E i)),
    fun i _ _ _ h => reaches_of_subset (hE i) h, fun i j h _ _ _ => reaches_of_subset (hm i j h)⟩

/-! ## Laying the edges anew -/

section Chains
variable {J : Type} (code : ℕ → J → ℕ → ℕ) (M L : ℕ)

/-- A step down the chain of the whole `X` and an index in `P`, or from its last blob to `X`. -/
def Step (P : J → Prop) (u v : ℕ) : Prop :=
  ∃ X j m, X < M ∧ m < L ∧ P j ∧ u = code X j m ∧ ((m = 0 ∧ v = X) ∨ ∃ m', m = m' + 1 ∧ v = code X j m')

open Classical in
noncomputable def edges (O : Org) (P : J → Prop) : List (Fin O.n × Fin O.n) :=
  (Finset.univ.filter fun e : Fin O.n × Fin O.n => Step code M L P e.1 e.2).toList

variable {code M L}

theorem mem_edges {O : Org} {P : J → Prop} {e : Fin O.n × Fin O.n} :
    e ∈ edges code M L O P ↔ Step code M L P e.1 e.2 := by
  classical simp [edges]

theorem edges_mono {O : Org} {P P' : J → Prop} (h : ∀ j, P j → P' j) : edges code M L O P ⊆ edges code M L O P' := by
  intro e he
  obtain ⟨X, j, m, h1, h2, h3, h4⟩ := mem_edges.1 he
  exact mem_edges.2 ⟨X, j, m, h1, h2, h _ h3, h4⟩

variable (hge : ∀ X j m, M ≤ code X j m)
  (inj : ∀ {X j m X' j' m'}, code X j m = code X' j' m' → X = X' ∧ j = j' ∧ m = m')
include hge inj

theorem walk_chain {O : Org} {P : J → Prop} {k a z} (hw : (inMode O (edges code M L O P)).H.Walk k a z) :
    (z.val < M → (k = 0 ∧ a = z) ∨ ∃ j m, P j ∧ m < L ∧ k = m + 1 ∧ a.val = code z.val j m) ∧
      ∀ X j m, z.val = code X j m → (k = 0 ∧ a = z) ∨ (a.val = code X j (m + k) ∧ m + k < L) := by
  induction hw with
  | nil => exact ⟨fun _ => .inl ⟨rfl, rfl⟩, fun _ _ _ _ => .inl ⟨rfl, rfl⟩⟩
  | @snoc ℓ a y z _ he ih =>
    obtain ⟨X, j, m, hX, hm, hP, hy, hz⟩ := mem_edges.1 he
    simp only at hy hz
    have ha : a.val = code X j (m + ℓ) ∧ m + ℓ < L := by
      rcases ih.2 X j m hy with ⟨rfl, rfl⟩ | h
      · exact ⟨hy, hm⟩
      · exact h
    rcases hz with ⟨rfl, hz⟩ | ⟨m', rfl, hz⟩
    · refine ⟨fun _ => .inr ⟨j, ℓ, hP, by omega, rfl, ?_⟩, fun X' j' m' h => ?_⟩
      · rw [hz, ha.1, Nat.zero_add]
      · have := hge X' j' m'; omega
    · refine ⟨fun h => ?_, fun X' j' m'' h => .inr ?_⟩
      · have := hge X j m'; omega
      · obtain ⟨rfl, rfl, rfl⟩ := inj (hz.symm.trans h)
        rw [show m' + (ℓ + 1) = m' + 1 + ℓ by omega]; exact ha

omit hge inj in
theorem chain_walk {O : Org} {P : J → Prop} {X : ℕ} {j : J} (hX : X < M) (hP : P j)
    (hn : ∀ m < L, code X j m < O.n) : ∀ (k m : ℕ) (a z : Fin O.n), m + k < L → a.val = code X j (m + k) →
      z.val = code X j m → (inMode O (edges code M L O P)).H.Walk k a z := by
  intro k
  induction k with
  | zero => intro m a z _ ha hz; obtain rfl : a = z := Fin.ext (ha.trans hz.symm); exact .nil a
  | succ k ih =>
    intro m a z hL ha hz
    refine .snoc (ih (m + 1) a ⟨_, hn (m + 1) (by omega)⟩ (by omega) (by rw [ha]; congr 1; omega) rfl) ?_
    exact mem_edges.2 ⟨X, j, m + 1, hX, by omega, hP, rfl, .inr ⟨m, rfl, hz⟩⟩

theorem reaches_iff {O : Org} {P : J → Prop} {X : ℕ} (hX : X < M) (hXn : X < O.n)
    (hn : ∀ j, ∀ m < L, code X j m < O.n) (b ℓ : ℕ) :
    (inMode O (edges code M L O P)).atoms.reaches b X ℓ ↔ O.atoms.constituent X b ∨
      ∃ j m, P j ∧ m < L ∧ m + 1 ≤ ℓ ∧ O.atoms.constituent (code X j m) b := by
  constructor
  · rintro ⟨_, y, a, h1, h2, h3, k, hk, hw⟩
    rcases (walk_chain hge inj hw).1 hX with ⟨-, rfl⟩ | ⟨j, m, hP, hm, rfl, ha⟩
    · exact .inl ⟨hXn, y, h3, h1, h2⟩
    · obtain ⟨a, ha'⟩ := a
      obtain rfl : a = _ := ha
      exact .inr ⟨j, m, hP, hm, hk, ha', y, h3, h1, h2⟩
  · rintro (⟨_, y, h3, h1, h2⟩ | ⟨j, m, hP, hm, hk, h, y, h3, h1, h2⟩)
    · exact ⟨hXn, y, _, h1, h2, h3, 0, Nat.zero_le _, .nil _⟩
    · refine ⟨hXn, y, _, h1, h2, h3, m + 1, hk, .snoc (y := ⟨code X j 0, hn j 0 (by omega)⟩)
        (chain_walk hX hP (hn j) m 0 _ _ (by omega) (by rw [Nat.zero_add]) rfl) ?_⟩
      exact mem_edges.2 ⟨X, j, 0, hX, by omega, hP, rfl, .inl ⟨rfl, rfl⟩⟩

end Chains

/-! ## Realization -/

theorem exists_org_modes {I : Type} [Preorder I] {A : Atoms} {r : I → ℕ → ℕ → ℕ → Prop} (hA : Organizational A)
    (hr : ∀ i, Organizational (withReach A (r i))) (hle : ∀ i b X ℓ, r i b X ℓ → A.reaches b X ℓ)
    (hmono : ∀ i j, i ≤ j → ∀ b X ℓ, r i b X ℓ → r j b X ℓ)
    (states : List I) (keys : List Key) (bearers : List ℕ) (N : ℕ) :
    ∃ (O : Org) (E : I → List (Fin O.n × Fin O.n)), O.wellFormed = true ∧ N ≤ O.n ∧
      (ComponentsDisjoint A → O.H.disjointStar = true) ∧ (∀ i, E i ⊆ O.H.edge) ∧ (∀ i j, i ≤ j → E i ⊆ E j) ∧
      (∀ k ∈ keys, ∀ b ∈ bearers, (O.atoms.holds k b ↔ A.holds k b)) ∧
      ∀ i ∈ states, ∀ k ∈ keys, ∀ b ∈ bearers,
        ((inMode O (E i)).atoms.holds k b ↔ (withReach A (r i)).holds k b) := by
  classical
  let J := Option {i // i ∈ states}
  have : Finite {i // i ∈ states} := (List.finite_toSet states).to_subtype
  have : Fintype J := Fintype.ofFinite J
  let e : J → ℕ := fun j => (Fintype.equivFin J j).val
  have he : Function.Injective e := Fin.val_injective.comp (Fintype.equivFin J).injective
  let rr : J → ℕ → ℕ → ℕ → Prop := fun j => match j with | none => A.reaches | some i => r i
  let len : Key → ℕ := fun k => match k with | .reaches _ ℓ => ℓ | _ => 0
  let M := (keys.map Key.whole).sum + 1
  let L := (keys.map len).sum
  have hM : ∀ k ∈ keys, k.whole < M := fun k hk =>
    Nat.lt_succ_of_le (List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := Key.whole) hk))
  have hL : ∀ k ∈ keys, len k ≤ L := fun k hk =>
    List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := len) hk)
  let code : ℕ → J → ℕ → ℕ := fun X j m => M + Nat.pair X (Nat.pair (e j) m)
  have hge : ∀ X j m, M ≤ code X j m := fun _ _ _ => Nat.le_add_right _ _
  have inj : ∀ {X j m X' j' m'}, code X j m = code X' j' m' → X = X' ∧ j = j' ∧ m = m' := fun h => by
    obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 (Nat.add_left_cancel h)
    obtain ⟨h2, h3⟩ := Nat.pair_eq_pair.1 h2
    exact ⟨h1, he h2, h3⟩
  let T := M + (Finset.univ : Finset (Fin M × J × Fin L)).sup (fun x => code x.1 x.2.1 x.2.2) + 1
  have hT : ∀ {X j m}, X < M → m < L → code X j m < T := fun {X j m} hX hm => by
    have := Finset.le_sup (f := fun x : Fin M × J × Fin L => code x.1 x.2.1 x.2.2)
      (Finset.mem_univ (⟨X, hX⟩, j, ⟨m, hm⟩))
    simp only at this
    omega
  -- the wholes as they are, and a whole for each blob of a chain
  let B : Atoms := ⟨fun Y b => (Y < M ∧ A.constituent Y b) ∨ ∃ X j m, Y = code X j m ∧ rr j b X (m + 1),
    fun Y b => Y < M ∧ A.member Y b, fun Y c b => Y < M ∧ A.inComponent Y c b,
    fun b Y _ => (Y < M ∧ A.constituent Y b) ∨ ∃ X j m, Y = code X j m ∧ rr j b X (m + 1)⟩
  have hB : Organizational B := by
    refine ⟨fun _ _ => Iff.rfl, fun _ _ _ h => h, fun X b h => .inl ⟨h.1, hA.constituent_of_member X b h.2⟩, ?_,
      fun X b _ _ _ h₁ h₂ h₃ => hA.overlap X b _ _ _ h₁.2 h₂.2 h₃.2⟩
    rintro X ⟨c, b₀, hX, h⟩ b
    have hc := hA.components X ⟨c, b₀, h⟩ b
    refine ⟨fun h' => hc.1 h'.2, ?_, fun ⟨c', _, h'⟩ => .inl ⟨hX, hc.2.2 ⟨c', h'⟩⟩⟩
    rintro (⟨-, h'⟩ | ⟨X', j, m, e, -⟩)
    · exact (hc.2.1 h').elim fun c' h' => ⟨c', hX, h'⟩
    · have := hge X' j m; omega
  obtain ⟨O, w, hN, hstar, ag⟩ := exists_org_agree hB (keys ++ (List.range T).map .constituent) bearers (N + T)
  have agc : ∀ {Y b}, Y < T → b ∈ bearers → (O.atoms.constituent Y b ↔ B.constituent Y b) := fun hY hb =>
    ag (.constituent _) (List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_range.2 hY, rfl⟩)) _ hb
  have port : ∀ {X b}, X < M → b ∈ bearers → (O.atoms.constituent X b ↔ A.constituent X b) := fun {X b} hX hb => by
    refine (agc (by omega) hb).trans ⟨?_, fun h => .inl ⟨hX, h⟩⟩
    rintro (h | ⟨X', j, m, e, -⟩)
    · exact h.2
    · have := hge X' j m; omega
  have node : ∀ {X j m b}, X < M → m < L → b ∈ bearers →
      (O.atoms.constituent (code X j m) b ↔ rr j b X (m + 1)) := fun {X j m b} hX hm hb => by
    refine (agc (hT hX hm) hb).trans ⟨?_, fun h => .inr ⟨X, j, m, rfl, h⟩⟩
    rintro (h | ⟨X', j', m', e, h⟩)
    · have := hge X j m; omega
    · obtain ⟨rfl, rfl, rfl⟩ := inj e; exact h
  -- a set of chains reads the reach `r'` if it holds the chain of `r'` and no chain says more
  have key : ∀ (P : J → Prop) (r' : ℕ → ℕ → ℕ → Prop), Organizational (withReach A r') →
      (∃ j, P j ∧ rr j = r') → (∀ j, P j → ∀ b X ℓ, rr j b X ℓ → r' b X ℓ) → ∀ k ∈ keys, ∀ b ∈ bearers,
        ((inMode O (edges code M L O P)).atoms.holds k b ↔ (withReach A r').holds k b) := by
    intro P r' h' ⟨j₀, hj₀, e₀⟩ hmax k hk b hb
    have hX := hM k hk
    rw [inMode_atoms]
    cases k with
    | constituent X => exact port hX hb
    | member X =>
      exact (ag _ (List.mem_append_left _ hk) b hb).trans ⟨fun h => h.2, fun h => ⟨hX, h⟩⟩
    | inComponent X c =>
      exact (ag _ (List.mem_append_left _ hk) b hb).trans ⟨fun h => h.2, fun h => ⟨hX, h⟩⟩
    | reaches X ℓ =>
      have hℓ : ℓ ≤ L := hL _ hk
      have hX : X < M := hX
      refine (reaches_iff hge inj hX (by omega) (fun j m hm => lt_of_lt_of_le (hT hX hm) (by omega)) b ℓ).trans ?_
      rw [port hX hb]
      constructor
      · rintro (h | ⟨j, m, hP, hm, hmℓ, h⟩)
        · exact reaches_mono h' (Nat.zero_le ℓ) ((h'.reaches_zero X b).2 h)
        · exact reaches_mono h' hmℓ (hmax j hP _ _ _ ((node hX hm hb).1 h))
      · intro h
        rcases ℓ with _ | m
        · exact .inl ((h'.reaches_zero X b).1 h)
        · refine .inr ⟨j₀, m, hj₀, hℓ, le_rfl, (node hX hℓ hb).2 ?_⟩
          rw [e₀]; exact h
  refine ⟨inMode O (edges code M L O fun _ => True),
    fun i => edges code M L O fun j => ∃ i', j = some i' ∧ i'.1 ≤ i,
    inMode_wellFormed w _, ?_, fun hd => ?_, fun i => ?_, fun i j hij => ?_,
    ?_, fun i hi => ?_⟩
  · show N ≤ O.n; omega
  · exact inMode_disjointStar w (hstar fun X b _ _ h₁ h₂ => hd X b _ _ h₁.2 h₂.2) _
  · exact edges_mono fun _ _ => trivial
  · exact edges_mono fun _ ⟨i', h, h'⟩ => ⟨i', h, h'.trans hij⟩
  · refine key _ A.reaches hA ⟨none, trivial, rfl⟩ ?_
    rintro (_ | j) - b X ℓ h
    · exact h
    · exact hle _ _ _ _ h
  · refine key _ (r i) (hr i) ⟨some ⟨i, hi⟩, ⟨_, rfl, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨i', rfl, h'⟩ b X ℓ h
    exact hmono _ _ h' _ _ _ h

/-- `Realization.exists_org_agree` is the case of no states. -/
example {A : Atoms} (h : Organizational A) (keys : List Key) (bearers : List ℕ) (N : ℕ) :
    ∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧ (ComponentsDisjoint A → O.H.disjointStar = true) ∧
      ∀ k ∈ keys, ∀ b ∈ bearers, (O.atoms.holds k b ↔ A.holds k b) :=
  let ⟨O, _, w, hN, hs, _, _, ag, _⟩ := exists_org_modes (I := Empty) (r := fun i => i.elim) h (fun i => i.elim)
    (fun i => i.elim) (fun i => i.elim) [] keys bearers N
  ⟨O, w, hN, hs, ag⟩

/-! ## Records made in several states -/

section Records
variable {I : Type} [Preorder I]

/-- `P` lists what was found to reach and `Q` what was found not to: state, bearer, whole, number of steps. -/
theorem one_organization_in_states_iff (P Q : List (I × ℕ × ℕ × ℕ)) (N : ℕ) :
    (∃ (O : Org) (E : I → List (Fin O.n × Fin O.n)), O.wellFormed = true ∧ N ≤ O.n ∧ (∀ i, E i ⊆ O.H.edge) ∧
        (∀ i j, i ≤ j → E i ⊆ E j) ∧
        (∀ x ∈ P, (inMode O (E x.1)).atoms.reaches x.2.1 x.2.2.1 x.2.2.2) ∧
        ∀ x ∈ Q, ¬ (inMode O (E x.1)).atoms.reaches x.2.1 x.2.2.1 x.2.2.2) ↔
      ¬ ∃ i j b X ℓ ℓ', (i, b, X, ℓ) ∈ P ∧ (j, b, X, ℓ') ∈ Q ∧ (ℓ = 0 ∨ i ≤ j ∧ ℓ ≤ ℓ') := by
  constructor
  · rintro ⟨O, E, w, -, hE, hm, hP, hQ⟩ ⟨i, j, b, X, ℓ, ℓ', h1, h2, h⟩
    obtain ⟨-, hr, -, hmono⟩ := modes_lawful w hE hm
    refine hQ _ h2 ?_
    rcases h with rfl | ⟨hij, hℓ⟩
    · exact reaches_mono (hr j) (Nat.zero_le ℓ') (((hr j).reaches_zero X b).2 (((hr i).reaches_zero X b).1 (hP _ h1)))
    · exact reaches_mono (hr j) hℓ (hmono i j hij _ _ _ (hP _ h1))
  · intro hno
    let c : ℕ → ℕ → Prop := fun X b => ∃ i, (i, b, X, 0) ∈ P
    let A : Atoms := ⟨c, fun _ _ => False, fun _ _ _ => False, fun b X m => c X b ∨ ∃ i ℓ, (i, b, X, ℓ) ∈ P ∧ ℓ ≤ m⟩
    let r : I → ℕ → ℕ → ℕ → Prop := fun k b X m => c X b ∨ ∃ i ℓ, (i, b, X, ℓ) ∈ P ∧ i ≤ k ∧ ℓ ≤ m
    have law : ∀ r' : ℕ → ℕ → ℕ → Prop, (∀ X b, r' b X 0 ↔ c X b) → (∀ X b ℓ, r' b X ℓ → r' b X (ℓ + 1)) →
        Organizational (withReach A r') := fun r' h0 hs =>
      ⟨h0, hs, fun _ _ h => h.elim, fun _ ⟨_, _, h⟩ => h.elim, fun _ _ _ _ _ h => h.elim⟩
    have hA : Organizational A := law A.reaches
      (fun X b => ⟨Or.rec id fun ⟨i, ℓ, h, hℓ⟩ => ⟨i, Nat.le_zero.1 hℓ ▸ h⟩, .inl⟩)
      fun X b ℓ => Or.imp_right fun ⟨i, ℓ', h, hℓ⟩ => ⟨i, ℓ', h, by omega⟩
    have hr : ∀ k, Organizational (withReach A (r k)) := fun k => law (r k)
      (fun X b => ⟨Or.rec id fun ⟨i, ℓ, h, _, hℓ⟩ => ⟨i, Nat.le_zero.1 hℓ ▸ h⟩, .inl⟩)
      fun X b ℓ => Or.imp_right fun ⟨i, ℓ', h, hi, hℓ⟩ => ⟨i, ℓ', h, hi, by omega⟩
    obtain ⟨O, E, w, hN, -, hE, hm, -, ag⟩ := exists_org_modes hA hr
      (fun k b X ℓ => Or.imp_right fun ⟨i, ℓ', h, _, hℓ⟩ => ⟨i, ℓ', h, hℓ⟩)
      (fun k k' hk b X ℓ => Or.imp_right fun ⟨i, ℓ', h, hi, hℓ⟩ => ⟨i, ℓ', h, hi.trans hk, hℓ⟩)
      ((P ++ Q).map (·.1)) ((P ++ Q).map fun x => .reaches x.2.2.1 x.2.2.2) ((P ++ Q).map (·.2.1)) N
    have ag' : ∀ x ∈ P ++ Q, ((inMode O (E x.1)).atoms.reaches x.2.1 x.2.2.1 x.2.2.2 ↔ r x.1 x.2.1 x.2.2.1 x.2.2.2) :=
      fun x hx => ag x.1 (List.mem_map_of_mem (f := (·.1)) hx) _
        (List.mem_map_of_mem (f := fun x : I × ℕ × ℕ × ℕ => Key.reaches x.2.2.1 x.2.2.2) hx) _
        (List.mem_map_of_mem (f := fun x : I × ℕ × ℕ × ℕ => x.2.1) hx)
    refine ⟨O, E, w, hN, hE, hm, fun x hx => (ag' x (List.mem_append_left _ hx)).2 (.inr ⟨x.1, _, hx, le_rfl, le_rfl⟩),
      fun x hx h => ?_⟩
    rcases (ag' x (List.mem_append_right _ hx)).1 h with ⟨i, h⟩ | ⟨i, ℓ, h, hi, hℓ⟩
    · exact hno ⟨i, x.1, _, _, 0, _, h, hx, .inl rfl⟩
    · exact hno ⟨i, x.1, _, _, ℓ, _, h, hx, .inr ⟨hi, hℓ⟩⟩

theorem reach_settles_iff (i j : I) (b X ℓ ℓ' N : ℕ) :
    (∀ (O : Org) (E : I → List (Fin O.n × Fin O.n)), O.wellFormed = true → N ≤ O.n → (∀ i, E i ⊆ O.H.edge) →
        (∀ i j, i ≤ j → E i ⊆ E j) → (inMode O (E i)).atoms.reaches b X ℓ → (inMode O (E j)).atoms.reaches b X ℓ') ↔
      ℓ = 0 ∨ i ≤ j ∧ ℓ ≤ ℓ' := by
  have h := one_organization_in_states_iff [(i, b, X, ℓ)] [(j, b, X, ℓ')] N
  constructor
  · intro hall
    by_contra hn
    obtain ⟨O, E, w, hN, hE, hm, hP, hQ⟩ := h.2 (by
      rintro ⟨i', j', b', X', m, m', h1, h2, h3⟩
      simp only [List.mem_singleton, Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, -, -, rfl⟩ := h1
      obtain ⟨rfl, -, -, rfl⟩ := h2
      exact hn h3)
    exact hQ _ (List.mem_singleton.2 rfl) (hall O E w hN hE hm (hP _ (List.mem_singleton.2 rfl)))
  · intro hs O E w hN hE hm hr
    by_contra hn
    exact h.1 ⟨O, E, w, hN, hE, hm, by simpa using hr, by simpa using hn⟩
      ⟨i, j, b, X, ℓ, ℓ', List.mem_singleton.2 rfl, List.mem_singleton.2 rfl, hs⟩

end Records

theorem failure_leaves_equipped_open {ℓ : ℕ} (hℓ : ℓ ≠ 0) (b X N : ℕ) (p : Prop) :
    ∃ (O : Org) (E : List (Fin O.n × Fin O.n)), O.wellFormed = true ∧ N ≤ O.n ∧ E ⊆ O.H.edge ∧
      ¬ (inMode O E).atoms.reaches b X ℓ ∧ (O.atoms.reaches b X ℓ ↔ p) := by
  have hA : Organizational ⟨fun _ _ => False, fun _ _ => False, fun _ _ _ => False, fun _ _ m => p ∧ m ≠ 0⟩ :=
    ⟨fun _ _ => by simp, fun _ _ _ h => ⟨h.1, by simp⟩, fun _ _ h => h, fun _ ⟨_, _, h⟩ => h.elim,
      fun _ _ _ _ _ h => h.elim⟩
  obtain ⟨O, E, w, hN, -, hE, -, ag, ag'⟩ := exists_org_modes (I := Unit) (r := fun _ _ _ _ => False) hA
    (fun _ => ⟨fun _ _ => Iff.rfl, fun _ _ _ h => h, fun _ _ h => h, fun _ ⟨_, _, h⟩ => h.elim,
      fun _ _ _ _ _ h => h.elim⟩) (fun _ _ _ _ h => h.elim) (fun _ _ _ _ _ _ h => h) [()] [.reaches X ℓ] [b] N
  exact ⟨O, E (), w, hN, hE (), fun h => (ag' () (by simp) (.reaches X ℓ) (by simp) b (by simp)).1 h,
    (ag (.reaches X ℓ) (by simp) b (by simp)).trans (and_iff_left hℓ)⟩

/-! ## Capacities -/

theorem antitone_iff_capacity {α : Type} (E : ℕ → Set α) :
    (Antitone E ∧ ∀ e, e ∈ E 0) ↔ ∃ c : α → ℕ∞, ∀ q e, e ∈ E q ↔ (q : ℕ∞) ≤ c e := by
  constructor
  · rintro ⟨h, h0⟩
    refine ⟨fun e => ⨆ q : {q // e ∈ E q}, (q.1 : ℕ∞), fun q e => ⟨fun hq => le_iSup_of_le ⟨q, hq⟩ le_rfl, fun hq => ?_⟩⟩
    by_contra hn
    rcases q with _ | q
    · exact hn (h0 e)
    · have : (⨆ q : {q // e ∈ E q}, (q.1 : ℕ∞)) ≤ q := iSup_le fun ⟨q', h'⟩ => by
        have : q' ≤ q := by by_contra hlt; exact hn (h (by omega) h')
        exact_mod_cast this
      have := hq.trans this
      norm_cast at this
      omega
  · rintro ⟨c, hc⟩
    exact ⟨fun q q' h e he => (hc q e).2 (le_trans (by exact_mod_cast h) ((hc q' e).1 he)), fun e => (hc 0 e).2 (by simp)⟩

end Cascade.State.Present.OrganizationInStates
