import CascadeMemory.Reorganization.Refinement.Subhierarchy
import Cascade.Correspondence.Harel
import Organization.Supplier
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Basic.Countable.Basic

/-!
# When one organization accounts for what was read at several bearers

At finitely many bearers some structural relations were read to hold and others to fail.  One well-formed organization
accounts for all the readings exactly when each bearer's readings are possible by themselves and no whole that has one
of the bearers as a member is read to have a component containing one of them (`exists_org_iff`).  So a thing followed
through an unknown organization, at bearers not recorded, shows that the organization changed only by such a pair of
readings, once each date's readings are possible at all (`movement_accounts_iff`).  When the bearers are recorded, the
readings at one bearer must be possible together (`recorded_bearers_iff`).

The exclusion holds because a whole with components has tuples, and no bearer, as members (`not_inComponent_of_member`).
It relates different bearers, so tables of values chosen for each bearer separately miss it: membership of a whole at
one date and presence in a component of it at another are each possible, and a table allows both, but no movement
through one organization gives them (`member_then_component`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.VisitedRecords

open FinHigraph Reference

/-- At the bearer `b` of `O` the relations in `pos` hold and those in `neg` fail. -/
def Fits (O : Org) (b : ℕ) (pos neg : Set Key) : Prop :=
  (∀ k ∈ pos, O.atoms.holds k b) ∧ ∀ k ∈ neg, ¬ O.atoms.holds k b

theorem not_inComponent_of_member {O : Org} {X c b b' : ℕ} (h : O.atoms.holds (.member X) b) :
    ¬ O.atoms.holds (.inComponent X c) b' :=
  fun ⟨_, hp, _⟩ => h.elim fun _ h => not_means_atom_of_partitioned _ _ hp b h

private theorem partitioned_iff {n : ℕ} (H : FinHigraph n) (x : Fin n) :
    H.partitioned x = true ↔ ∃ y ∈ H.sub x, ∃ z ∈ H.sub x, H.comp x y ≠ H.comp x z := by
  rw [← _root_.Cascade.Correspondence.Harel.partitioned_iff]
  exact ⟨fun ⟨y, z, h⟩ => ⟨y.1, y.2, z.1, z.2, h⟩, fun ⟨y, hy, z, hz, h⟩ => ⟨⟨y, hy⟩, ⟨z, hz⟩, h⟩⟩

private theorem path_of_means {n : ℕ} {H : FinHigraph n} {μ : Fin n → List ℕ} {b : ℕ} :
    ∀ {x : Fin n} {v : Value ℕ}, OrdMeans H μ x v → v = .atom b →
      ∃ a, Relation.ReflTransGen (fun x y => H.partitioned x = false ∧ y ∈ H.sub x) x a ∧ H.sub a = [] ∧ b ∈ μ a
  | _, _, .atom hs hd, e => by cases e; exact ⟨_, .refl, hs, hd⟩
  | _, _, .union _ h2 h3 h4, e => by
    obtain ⟨a, h, h'⟩ := path_of_means h4 e
    exact ⟨a, .head ⟨h2, h3⟩ h, h'⟩

private theorem means_iff {n : ℕ} {H : FinHigraph n} {μ : Fin n → List ℕ} {b : ℕ} {x : Fin n} :
    OrdMeans H μ x (.atom b) ↔
      ∃ a, Relation.ReflTransGen (fun x y => H.partitioned x = false ∧ y ∈ H.sub x) x a ∧ H.sub a = [] ∧ b ∈ μ a := by
  refine ⟨fun h => path_of_means h rfl, ?_⟩
  rintro ⟨a, h, hs, hb⟩
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .atom hs hb
  | head h _ ih => exact .union (List.ne_nil_of_mem h.2) h.1 h.2 ih

private theorem path_lift {A B : Type} {r : A → A → Prop} {s : B → B → Prop} {f : A → B}
    (h : ∀ a w, s (f a) w ↔ ∃ a', w = f a' ∧ r a a') {a : A} {w : B} :
    Relation.ReflTransGen s (f a) w ↔ ∃ a', w = f a' ∧ Relation.ReflTransGen r a a' := by
  constructor
  · intro hw
    induction hw with
    | refl => exact ⟨a, rfl, .refl⟩
    | tail _ hs ih =>
      obtain ⟨c, rfl, hc⟩ := ih
      obtain ⟨d, rfl, hd⟩ := (h _ _).1 hs
      exact ⟨d, rfl, hc.tail hd⟩
  · rintro ⟨a', rfl, ha⟩
    exact Relation.ReflTransGen.lift f (fun x y hxy => (h x _).2 ⟨y, rfl, hxy⟩) _ _ ha

/-! ### Gluing the organizations of the bearers along the named wholes -/

section glue
variable {ι : Type} [Fintype ι] (O : ι → Org) (b β : ι → ℕ) (N : ℕ) (P : ℕ → Prop) (L : ℕ)

/-- The wholes named below `N`, and a copy of the blobs of each organization. -/
private abbrev Blob := Fin N ⊕ Σ i, Fin (O i).n

/-- The named whole `X` is to have components, and has them in the organization of `i`. -/
private def Opened (X : ℕ) (i : ι) : Prop := P X ∧ ∃ h : X < (O i).n, (O i).H.partitioned ⟨X, h⟩ = true

open Classical in
/-- A named whole contains, from each copy, the parts of its namesake if it is `Opened` there, and else the namesake. -/
private noncomputable def sub : Blob O N → List (Blob O N)
  | .inr ⟨i, x⟩ => ((O i).H.sub x).map fun y => .inr ⟨i, y⟩
  | .inl X => (Finset.univ : Finset ι).toList.flatMap fun i =>
      if h : X.1 < (O i).n then
        if Opened O P X i then ((O i).H.sub ⟨X, h⟩).map fun y => .inr ⟨i, y⟩ else [.inr ⟨i, ⟨X, h⟩⟩]
      else []

open Classical in
private noncomputable def comp : Blob O N → Blob O N → ℕ
  | .inr ⟨i, x⟩, .inr ⟨_, y⟩ => if h : y.1 < (O i).n then (O i).H.comp x ⟨y.1, h⟩ else 0
  | .inl X, .inr ⟨i, y⟩ => if P X then (if h : Opened O P X i then (O i).H.comp ⟨X, h.2.fst⟩ y else L) else 0
  | _, .inl _ => 0

private noncomputable def edges : List (Blob O N × Blob O N) :=
  (Finset.univ : Finset ι).toList.flatMap fun i => (O i).H.edge.flatMap fun e =>
    (.inr ⟨i, e.1⟩, .inr ⟨i, e.2⟩) :: if h : e.2.1 < N then [(.inr ⟨i, e.1⟩, .inl ⟨e.2.1, h⟩)] else []

private def bearers : Blob O N → List ℕ
  | .inr ⟨i, x⟩ => if b i ∈ (O i).μ x then [β i] else []
  | .inl _ => []

private noncomputable def index : Fin (N + Fintype.card (Σ i, Fin (O i).n)) ≃ Blob O N :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _).symm)

private noncomputable def glued : Org where
  n := N + Fintype.card (Σ i, Fin (O i).n)
  H :=
    { sub := fun x => (sub O N P (index O N x)).map (index O N).symm
      comp := fun x y => comp O N P L (index O N x) (index O N y)
      edge := (edges O N).map fun p => ((index O N).symm p.1, (index O N).symm p.2) }
  μ := fun x => bearers O b β N (index O N x)

/-- What each blob of the glued organization stands for. -/
private noncomputable def ix : Fin (glued O b β N P L).n ≃ Blob O N := index O N

local notation "φ" => ix O b β N P L

variable {O b β N P L}

private theorem glued_comp (x y : Fin (glued O b β N P L).n) :
    (glued O b β N P L).H.comp x y = comp O N P L (φ x) (φ y) := rfl

private theorem glued_mu (x : Fin (glued O b β N P L).n) : (glued O b β N P L).μ x = bearers O b β N (φ x) := rfl

private theorem index_named {X : ℕ} (h : X < N) (h' : X < (glued O b β N P L).n) : φ ⟨X, h'⟩ = .inl ⟨X, h⟩ := by
  change Sum.map id _ (finSumFinEquiv.symm (Fin.castAdd _ ⟨X, h⟩)) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

private theorem mem_sub_inr {i : ι} {x : Fin (O i).n} {w : Blob O N} :
    w ∈ sub O N P (.inr ⟨i, x⟩) ↔ ∃ y, w = .inr ⟨i, y⟩ ∧ y ∈ (O i).H.sub x := by
  simp [sub, eq_comm, and_comm]

private theorem mem_sub_inl {X : Fin N} {w : Blob O N} :
    w ∈ sub O N P (.inl X) ↔ ∃ i, ∃ h : X.1 < (O i).n,
      (Opened O P X i ∧ ∃ y ∈ (O i).H.sub ⟨X, h⟩, w = .inr ⟨i, y⟩) ∨
        (¬ Opened O P X i ∧ w = .inr ⟨i, ⟨X, h⟩⟩) := by
  simp only [sub, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
  refine exists_congr fun i => ?_
  by_cases h : X.1 < (O i).n
  · by_cases ho : Opened O P X i <;> simp [h, ho, eq_comm]
  · simp [h]

private theorem mem_glued_sub {x y : Fin (glued O b β N P L).n} :
    y ∈ (glued O b β N P L).H.sub x ↔ φ y ∈ sub O N P (φ x) := by
  rw [show (glued O b β N P L).H.sub x = (sub O N P (φ x)).map (φ).symm from rfl, List.mem_map]
  exact ⟨fun ⟨a, ha, h⟩ => by rw [← h, Equiv.apply_symm_apply]; exact ha, fun h => ⟨_, h, Equiv.symm_apply_apply _ _⟩⟩

private theorem glued_sub_nil {x : Fin (glued O b β N P L).n} :
    (glued O b β N P L).H.sub x = [] ↔ sub O N P (φ x) = [] := List.map_eq_nil_iff

private theorem star_iff {x y : Fin (glued O b β N P L).n} : (glued O b β N P L).H.SubStar x y ↔
    Relation.ReflTransGen (fun v w => w ∈ sub O N P v) (φ x) (φ y) := by
  constructor
  · exact fun h => Relation.ReflTransGen.lift (φ) (fun _ _ h => mem_glued_sub.1 h) _ _ h
  · intro h
    have h' : Relation.ReflTransGen (glued O b β N P L).H.SubRel ((φ).symm (φ x)) ((φ).symm (φ y)) :=
      Relation.ReflTransGen.lift (r := fun v w => w ∈ sub O N P v) (p := (glued O b β N P L).H.SubRel)
        (φ).symm (fun v w h => mem_glued_sub.2 (by simpa using h)) _ _ h
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'

private theorem star_inr {i : ι} {x : Fin (O i).n} {w : Blob O N} :
    Relation.ReflTransGen (fun v w => w ∈ sub O N P v) (.inr ⟨i, x⟩) w ↔
      ∃ y, w = .inr ⟨i, y⟩ ∧ (O i).H.SubStar x y :=
  path_lift (f := fun y : Fin (O i).n => (.inr ⟨i, y⟩ : Blob O N)) fun _ _ => mem_sub_inr

private theorem plus_inr {i : ι} {x : Fin (O i).n} {w : Blob O N}
    (h : Relation.TransGen (fun v w => w ∈ sub O N P v) (.inr ⟨i, x⟩) w) :
    ∃ y, w = .inr ⟨i, y⟩ ∧ (O i).H.SubPlus x y := by
  obtain ⟨c, hc, hcw⟩ := Relation.TransGen.head'_iff.1 h
  obtain ⟨d, rfl, hd⟩ := mem_sub_inr.1 hc
  obtain ⟨y, rfl, hy⟩ := star_inr.1 hcw
  exact ⟨y, rfl, .head' hd hy⟩

private theorem plus_index {x y : Fin (glued O b β N P L).n} (h : (glued O b β N P L).H.SubPlus x y) :
    Relation.TransGen (fun v w => w ∈ sub O N P v) (φ x) (φ y) :=
  Relation.TransGen.lift (φ) (fun _ _ h => mem_glued_sub.1 h) _ _ h

omit [Fintype ι] in
private theorem mem_bearers {i : ι} {x : Fin (O i).n} {c : ℕ} :
    c ∈ bearers O b β N (.inr ⟨i, x⟩) ↔ b i ∈ (O i).μ x ∧ c = β i := by
  by_cases h : b i ∈ (O i).μ x <;> simp [bearers, h]

private theorem sub_inr_nil {i : ι} {x : Fin (O i).n} :
    sub O N P (.inr ⟨i, x⟩) = [] ↔ (O i).H.sub x = [] := List.map_eq_nil_iff

/-- Constituency read on `Blob`. -/
private def Con (O : ι → Org) (b β : ι → ℕ) (N : ℕ) (P : ℕ → Prop) (v : Blob O N) (c : ℕ) : Prop :=
  ∃ a, Relation.ReflTransGen (fun v w => w ∈ sub O N P v) v a ∧ sub O N P a = [] ∧ c ∈ bearers O b β N a

private theorem constituent_iff {x : Fin (glued O b β N P L).n} {c : ℕ} :
    ConstituentOf (glued O b β N P L).H (glued O b β N P L).μ x c ↔ Con O b β N P (φ x) c := by
  constructor
  · rintro ⟨a, h, hs, hb⟩
    exact ⟨_, star_iff.1 h, glued_sub_nil.1 hs, hb⟩
  · rintro ⟨a, h, hs, hb⟩
    obtain ⟨a, rfl⟩ := (φ).surjective a
    exact ⟨a, star_iff.2 h, glued_sub_nil.2 hs, hb⟩

private theorem con_inr (hβ : Function.Injective β) {i j : ι} {x : Fin (O i).n} :
    Con O b β N P (.inr ⟨i, x⟩) (β j) ↔ i = j ∧ ConstituentOf (O i).H (O i).μ x (b i) := by
  constructor
  · rintro ⟨a, h, hs, hb⟩
    obtain ⟨y, rfl, hy⟩ := star_inr.1 h
    obtain ⟨hb, he⟩ := mem_bearers.1 hb
    exact ⟨(hβ he).symm, y, hy, sub_inr_nil.1 hs, hb⟩
  · rintro ⟨rfl, y, hy, hs, hb⟩
    exact ⟨_, star_inr.2 ⟨y, rfl, hy⟩, sub_inr_nil.2 hs, mem_bearers.2 ⟨hb, rfl⟩⟩

private theorem con_inl (hβ : Function.Injective β) {j : ι} {X : Fin N} :
    Con O b β N P (.inl X) (β j) ↔
      ∃ h : X.1 < (O j).n, ConstituentOf (O j).H (O j).μ ⟨X, h⟩ (b j) := by
  constructor
  · rintro ⟨a, h, hs, hb⟩
    obtain rfl | ⟨v, hv, hva⟩ := Relation.ReflTransGen.cases_head h
    · simp [bearers] at hb
    obtain ⟨i, hX, ⟨-, y, hy, rfl⟩ | ⟨-, rfl⟩⟩ := mem_sub_inl.1 hv
    · obtain ⟨rfl, z, hz, h'⟩ := (con_inr hβ).1 ⟨a, hva, hs, hb⟩
      exact ⟨hX, z, .head hy hz, h'⟩
    · obtain ⟨rfl, h'⟩ := (con_inr hβ).1 ⟨a, hva, hs, hb⟩
      exact ⟨hX, h'⟩
  · rintro ⟨hX, h'⟩
    by_cases ho : Opened O P X j
    · obtain ⟨a, ha, hs, hb⟩ := h'
      obtain rfl | ⟨y, hy, hya⟩ := Relation.ReflTransGen.cases_head ha
      · obtain ⟨y, hy, -⟩ := (partitioned_iff _ _).1 ho.2.snd
        rw [hs] at hy; cases hy
      · obtain ⟨c, hc, h⟩ := (con_inr (O := O) (N := N) (P := P) hβ).2 ⟨rfl, a, hya, hs, hb⟩
        exact ⟨c, .head (mem_sub_inl.2 ⟨j, hX, .inl ⟨ho, y, hy, rfl⟩⟩) hc, h⟩
    · obtain ⟨c, hc, h⟩ := (con_inr (O := O) (N := N) (P := P) hβ).2 ⟨rfl, h'⟩
      exact ⟨c, .head (mem_sub_inl.2 ⟨j, hX, .inr ⟨ho, rfl⟩⟩) hc, h⟩

private theorem partitioned_glued {x : Fin (glued O b β N P L).n} :
    (glued O b β N P L).H.partitioned x = true ↔ ∃ v ∈ sub O N P (φ x), ∃ w ∈ sub O N P (φ x),
      comp O N P L (φ x) v ≠ comp O N P L (φ x) w := by
  rw [partitioned_iff]
  constructor
  · rintro ⟨y, hy, z, hz, h⟩
    exact ⟨_, mem_glued_sub.1 hy, _, mem_glued_sub.1 hz, h⟩
  · rintro ⟨v, hv, w, hw, h⟩
    obtain ⟨v, rfl⟩ := (φ).surjective v
    obtain ⟨w, rfl⟩ := (φ).surjective w
    exact ⟨v, mem_glued_sub.2 hv, w, mem_glued_sub.2 hw, h⟩

private theorem partitioned_inr {x : Fin (glued O b β N P L).n} {i : ι} {y : Fin (O i).n}
    (hx : φ x = .inr ⟨i, y⟩) : (glued O b β N P L).H.partitioned x = (O i).H.partitioned y := by
  rw [Bool.eq_iff_iff, partitioned_glued, hx, partitioned_iff]
  constructor
  · rintro ⟨v, hv, w, hw, h⟩
    obtain ⟨v, rfl, hv'⟩ := mem_sub_inr.1 hv
    obtain ⟨w, rfl, hw'⟩ := mem_sub_inr.1 hw
    exact ⟨v, hv', w, hw', by simpa [comp] using h⟩
  · rintro ⟨v, hv, w, hw, h⟩
    exact ⟨_, mem_sub_inr.2 ⟨v, rfl, hv⟩, _, mem_sub_inr.2 ⟨w, rfl, hw⟩, by simpa [comp] using h⟩

private theorem not_partitioned_inl {x : Fin (glued O b β N P L).n} {X : Fin N} (hx : φ x = .inl X)
    (hP : ¬ P X) : (glued O b β N P L).H.partitioned x = false := by
  rw [← Bool.not_eq_true, partitioned_glued, hx]
  rintro ⟨v, hv, w, hw, h⟩
  obtain ⟨i, _, ⟨_, y, _, rfl⟩ | ⟨_, rfl⟩⟩ := mem_sub_inl.1 hv <;>
  obtain ⟨j, _, ⟨_, z, _, rfl⟩ | ⟨_, rfl⟩⟩ := mem_sub_inl.1 hw <;> simp [comp, hP] at h

private theorem partitioned_inl {x : Fin (glued O b β N P L).n} {X : Fin N} (hx : φ x = .inl X) {i : ι}
    (ho : Opened O P X i) : (glued O b β N P L).H.partitioned x = true := by
  obtain ⟨y, hy, z, hz, h⟩ := (partitioned_iff _ _).1 ho.2.snd
  rw [partitioned_glued, hx]
  exact ⟨_, mem_sub_inl.2 ⟨i, ho.2.fst, .inl ⟨ho, y, hy, rfl⟩⟩, _, mem_sub_inl.2 ⟨i, ho.2.fst, .inl ⟨ho, z, hz, rfl⟩⟩,
    by simpa [comp, ho, ho.1] using h⟩

private theorem means_inr (hβ : Function.Injective β) {x : Fin (glued O b β N P L).n} {i j : ι} {y : Fin (O i).n}
    (hx : φ x = .inr ⟨i, y⟩) : OrdMeans (glued O b β N P L).H (glued O b β N P L).μ x (.atom (β j)) ↔
      i = j ∧ OrdMeans (O i).H (O i).μ y (.atom (b i)) := by
  have hf : ∀ (a : Fin (O i).n) (w : Fin (glued O b β N P L).n),
      ((glued O b β N P L).H.partitioned ((φ).symm (.inr ⟨i, a⟩)) = false ∧
        w ∈ (glued O b β N P L).H.sub ((φ).symm (.inr ⟨i, a⟩))) ↔
      ∃ a', w = (φ).symm (.inr ⟨i, a'⟩) ∧ (O i).H.partitioned a = false ∧ a' ∈ (O i).H.sub a := by
    intro a w
    rw [partitioned_inr (Equiv.apply_symm_apply _ _), mem_glued_sub, Equiv.apply_symm_apply, mem_sub_inr]
    constructor
    · rintro ⟨h, a', h', ha⟩
      exact ⟨a', by rw [← h', Equiv.symm_apply_apply], h, ha⟩
    · rintro ⟨a', rfl, h, ha⟩
      exact ⟨h, a', Equiv.apply_symm_apply _ _, ha⟩
  obtain rfl : x = (φ).symm (.inr ⟨i, y⟩) := by rw [← hx, Equiv.symm_apply_apply]
  rw [means_iff, means_iff]
  constructor
  · rintro ⟨a, h, hs, hb⟩
    obtain ⟨z, rfl, hz⟩ := (path_lift (f := fun a : Fin (O i).n => (φ).symm (.inr ⟨i, a⟩)) hf).1 h
    rw [glued_sub_nil, Equiv.apply_symm_apply] at hs
    rw [glued_mu, Equiv.apply_symm_apply] at hb
    obtain ⟨hb, he⟩ := mem_bearers.1 hb
    exact ⟨(hβ he).symm, z, hz, sub_inr_nil.1 hs, hb⟩
  · rintro ⟨rfl, z, hz, hs, hb⟩
    refine ⟨_, (path_lift (f := fun a : Fin (O i).n => (φ).symm (.inr ⟨i, a⟩)) hf).2 ⟨z, rfl, hz⟩, ?_, ?_⟩
    · rw [glued_sub_nil, Equiv.apply_symm_apply]; exact sub_inr_nil.2 hs
    · rw [glued_mu, Equiv.apply_symm_apply]; exact mem_bearers.2 ⟨hb, rfl⟩

private theorem means_inl (hβ : Function.Injective β) {x : Fin (glued O b β N P L).n} {j : ι} {X : Fin N}
    (hx : φ x = .inl X) (hP : ¬ P X) :
    OrdMeans (glued O b β N P L).H (glued O b β N P L).μ x (.atom (β j)) ↔
      ∃ h : X.1 < (O j).n, OrdMeans (O j).H (O j).μ ⟨X, h⟩ (.atom (b j)) := by
  have hc (i : ι) : ¬ Opened O P X i := fun h => hP h.1
  constructor
  · intro h
    obtain ⟨hs, d, hd, -⟩ | ⟨-, -, y, hy, h⟩ | ⟨hp, -⟩ := ordMeans_cases _ _ h
    · simp [glued_mu, hx, bearers] at hd
    · rw [mem_glued_sub, hx] at hy
      obtain ⟨i, hX, ⟨ho, -⟩ | ⟨-, hy⟩⟩ := mem_sub_inl.1 hy
      · exact (hc i ho).elim
      · obtain ⟨rfl, h'⟩ := (means_inr hβ hy).1 h
        exact ⟨hX, h'⟩
    · rw [not_partitioned_inl hx hP] at hp; cases hp
  · rintro ⟨hX, h⟩
    have hm : (φ).symm (.inr ⟨j, ⟨X, hX⟩⟩) ∈ (glued O b β N P L).H.sub x := by
      rw [mem_glued_sub, hx, Equiv.apply_symm_apply]
      exact mem_sub_inl.2 ⟨j, hX, .inr ⟨hc j, rfl⟩⟩
    exact .union (List.ne_nil_of_mem hm) (not_partitioned_inl hx hP) hm
      ((means_inr hβ (Equiv.apply_symm_apply _ _)).2 ⟨rfl, h⟩)

private theorem edge_iff {x y : Fin (glued O b β N P L).n} : (x, y) ∈ (glued O b β N P L).H.edge ↔
    ∃ i, ∃ u v : Fin (O i).n, (u, v) ∈ (O i).H.edge ∧ φ x = .inr ⟨i, u⟩ ∧
      (φ y = .inr ⟨i, v⟩ ∨ ∃ h : v.1 < N, φ y = .inl ⟨v, h⟩) := by
  have hm {p : Blob O N × Blob O N} : p ∈ edges O N ↔ ∃ i, ∃ u v : Fin (O i).n, (u, v) ∈ (O i).H.edge ∧
      p.1 = .inr ⟨i, u⟩ ∧ (p.2 = .inr ⟨i, v⟩ ∨ ∃ h : v.1 < N, p.2 = .inl ⟨v, h⟩) := by
    simp only [edges, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and, Prod.exists]
    refine exists_congr fun i => exists_congr fun u => exists_congr fun v => and_congr_right fun _ => ?_
    by_cases h : v.1 < N <;> simp [h, Prod.ext_iff, and_or_left]
  rw [show (glued O b β N P L).H.edge = (edges O N).map fun p => ((φ).symm p.1, (φ).symm p.2) from rfl, List.mem_map]
  constructor
  · rintro ⟨p, hp, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hm.1 hp
  · intro h
    exact ⟨(φ x, φ y), hm.2 h, by rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]⟩

private theorem walk_back {k : ℕ} {x y : Fin (glued O b β N P L).n} (w : (glued O b β N P L).H.Walk k x y) :
    ∀ {i : ι} {v : Fin (O i).n}, φ y = .inr ⟨i, v⟩ →
      ∃ u, φ x = .inr ⟨i, u⟩ ∧ (O i).H.Walk k u v := by
  induction w with
  | nil => exact fun h => ⟨_, h, .nil _⟩
  | snoc _ e ih =>
    intro i v h
    obtain ⟨j, u, v', he, hu, hv | ⟨_, hv⟩⟩ := edge_iff.1 e
    · rw [h, Sum.inr.injEq, Sigma.mk.injEq] at hv
      obtain ⟨rfl, hv⟩ := hv
      obtain rfl := eq_of_heq hv
      obtain ⟨z, hz, w⟩ := ih hu
      exact ⟨z, hz, .snoc w he⟩
    · rw [h] at hv; cases hv

private theorem walk_copy {k : ℕ} {i : ι} {u v : Fin (O i).n} (w : (O i).H.Walk k u v) :
    (glued O b β N P L).H.Walk k ((φ).symm (.inr ⟨i, u⟩)) ((φ).symm (.inr ⟨i, v⟩)) := by
  induction w with
  | nil => exact .nil _
  | snoc _ e ih => exact .snoc ih (edge_iff.2 ⟨i, _, _, e, Equiv.apply_symm_apply _ _, .inl (Equiv.apply_symm_apply _ _)⟩)

private theorem reaches_iff (hβ : Function.Injective β) {j : ι} {X : ℕ} (hX : X < N) (ℓ : ℕ) :
    (glued O b β N P L).atoms.reaches (β j) X ℓ ↔ (O j).atoms.reaches (b j) X ℓ := by
  constructor
  · rintro ⟨hY, y, a, hs, hb, ha, k, hk, w⟩
    have hx := index_named (O := O) (b := b) (β := β) (P := P) (L := L) hX hY
    cases w with
    | nil =>
      obtain ⟨h, z, hz, hs', hb'⟩ := (con_inl hβ).1 (hx ▸ constituent_iff.1 ⟨y, ha, hs, hb⟩)
      exact ⟨h, z, _, hs', hb', hz, 0, Nat.zero_le _, .nil _⟩
    | snoc w e =>
      obtain ⟨i, u, v, he, hu, hv | ⟨_, hv⟩⟩ := edge_iff.1 e
      · rw [hx] at hv; cases hv
      rw [hx, Sum.inl.injEq, Fin.mk.injEq] at hv
      subst hv
      obtain ⟨z, hz, w⟩ := walk_back w hu
      rw [star_iff, hz] at ha
      obtain ⟨y', hy', hzy⟩ := star_inr.1 ha
      rw [glued_sub_nil, hy', sub_inr_nil] at hs
      rw [glued_mu, hy'] at hb
      obtain ⟨hb, hij⟩ := mem_bearers.1 hb
      obtain rfl := hβ hij
      exact ⟨v.2, y', z, hs, hb, hzy, _, hk, .snoc w he⟩
  · rintro ⟨hY, y, a, hs, hb, ha, k, hk, w⟩
    have hY' : X < (glued O b β N P L).n := Nat.lt_add_right _ hX
    have hx := index_named (O := O) (b := b) (β := β) (P := P) (L := L) hX hY'
    cases w with
    | nil =>
      have hc : ConstituentOf (glued O b β N P L).H (glued O b β N P L).μ ⟨X, hY'⟩ (β j) := by
        rw [constituent_iff, hx]
        exact (con_inl hβ).2 ⟨hY, y, ha, hs, hb⟩
      obtain ⟨z, hz, hs', hb'⟩ := hc
      exact ⟨hY', z, _, hs', hb', hz, 0, Nat.zero_le _, .nil _⟩
    | snoc w e =>
      refine ⟨hY', (φ).symm (.inr ⟨j, y⟩), (φ).symm (.inr ⟨j, a⟩), ?_, ?_, ?_, _, hk,
        .snoc (walk_copy w) (edge_iff.2 ⟨j, _, _, e, Equiv.apply_symm_apply _ _, .inr ⟨hX, hx⟩⟩)⟩
      · rw [glued_sub_nil, Equiv.apply_symm_apply]; exact sub_inr_nil.2 hs
      · rw [glued_mu, Equiv.apply_symm_apply]; exact mem_bearers.2 ⟨hb, rfl⟩
      · rw [star_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact star_inr.2 ⟨y, rfl, ha⟩

private theorem glued_wellFormed (hβ : Function.Injective β) (hw : ∀ i, (O i).wellFormed = true) :
    (glued O b β N P L).wellFormed = true := by
  have hw i := (Reorganization.Refinement.wellFormed_iff (O i)).1 (hw i)
  refine (Reorganization.Refinement.wellFormed_iff _).2 ⟨fun x h => ?_, fun x y hy z hz hne a hya hza => ?_,
    fun x y c hx hy hc hc' => ?_⟩
  · have h := plus_index h
    rcases hx : φ x with X | ⟨i, u⟩
    · rw [hx] at h
      obtain ⟨v, hv, h⟩ := Relation.TransGen.head'_iff.1 h
      obtain ⟨i, u, rfl⟩ : ∃ i u, v = .inr ⟨i, u⟩ := by
        obtain ⟨i, _, ⟨_, y, _, h⟩ | ⟨_, h⟩⟩ := mem_sub_inl.1 hv <;> exact ⟨_, _, h⟩
      obtain ⟨_, h, _⟩ := star_inr.1 h
      cases h
    · rw [hx] at h
      obtain ⟨y, hy, h⟩ := plus_inr h
      cases hy
      exact (hw i).1 _ h
  · have hya := plus_index hya
    have hza := plus_index hza
    rw [mem_glued_sub] at hy hz
    rw [glued_comp, glued_comp] at hne
    rcases hx : φ x with X | ⟨i, u⟩ <;> rw [hx] at hy hz hne
    · obtain ⟨i, hX, hy⟩ := mem_sub_inl.1 hy
      obtain ⟨j, hX', hz⟩ := mem_sub_inl.1 hz
      obtain ⟨y', hy'⟩ : ∃ u, φ y = .inr ⟨i, u⟩ := by
        obtain ⟨_, u, _, h⟩ | ⟨_, h⟩ := hy <;> exact ⟨_, h⟩
      obtain ⟨z', hz'⟩ : ∃ u, φ z = .inr ⟨j, u⟩ := by
        obtain ⟨_, u, _, h⟩ | ⟨_, h⟩ := hz <;> exact ⟨_, h⟩
      rw [hy'] at hya hy hne
      rw [hz'] at hza hz hne
      obtain ⟨a₁, ha₁, hya⟩ := plus_inr hya
      obtain ⟨a₂, ha₂, hza⟩ := plus_inr hza
      rw [ha₁, Sum.inr.injEq, Sigma.mk.injEq] at ha₂
      obtain ⟨rfl, ha₂⟩ := ha₂
      obtain rfl := eq_of_heq ha₂
      by_cases ho : Opened O P X i
      · obtain ⟨_, u, hu, h⟩ | ⟨h, _⟩ := hy
        swap; · exact h ho
        obtain ⟨_, v, hv, h'⟩ | ⟨h', _⟩ := hz
        swap; · exact h' ho
        cases h; cases h'
        exact (hw i).2.1 _ _ hu _ hv (by simpa [comp, ho, ho.1] using hne) _ hya hza
      · simp [comp, ho] at hne
    · obtain ⟨y', hy', hy⟩ := mem_sub_inr.1 hy
      obtain ⟨z', hz', hz⟩ := mem_sub_inr.1 hz
      rw [hy'] at hya hne
      rw [hz'] at hza hne
      obtain ⟨a₁, ha₁, hya⟩ := plus_inr hya
      obtain ⟨a₂, ha₂, hza⟩ := plus_inr hza
      rw [ha₁] at ha₂
      cases ha₂
      exact (hw i).2.1 _ _ hy _ hz (by simpa [comp] using hne) _ hya hza
  · apply (φ).injective
    rw [glued_sub_nil] at hx hy
    rw [glued_mu] at hc hc'
    rcases hx' : φ x with X | ⟨i, u⟩ <;> rw [hx'] at hx hc
    · simp [bearers] at hc
    rcases hy' : φ y with Y | ⟨j, v⟩ <;> rw [hy'] at hy hc'
    · simp [bearers] at hc'
    obtain ⟨hu, rfl⟩ := mem_bearers.1 hc
    obtain ⟨hv, he⟩ := mem_bearers.1 hc'
    obtain rfl := hβ he
    rw [(hw i).2.2 u v _ (sub_inr_nil.1 hx) (sub_inr_nil.1 hy) hu hv]

private theorem glued_holds (hβ : Function.Injective β) (hP : ∀ X, P X → ∃ i, Opened O P X i) {i : ι} {k : Key}
    (hk : k.whole < N) (hL : ∀ X c, k = .inComponent X c → c ≠ L)
    (hm : ∀ X, k = .member X → P X → ¬ (O i).atoms.holds k (b i))
    (hc : ∀ X c, k = .inComponent X c → ¬ P X → ¬ (O i).atoms.holds k (b i)) :
    (glued O b β N P L).atoms.holds k (β i) ↔ (O i).atoms.holds k (b i) := by
  have hn {X : ℕ} (hX : X < N) : X < (glued O b β N P L).n := Nat.lt_add_right _ hX
  have hx {X : ℕ} (hX : X < N) := index_named (O := O) (b := b) (β := β) (P := P) (L := L) hX (hn hX)
  cases k with
  | constituent X =>
    have hk : X < N := hk
    have hx := hx hk
    have hn := hn hk
    refine Iff.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨hn, h⟩⟩ (constituent_iff.trans ?_)
    rw [hx]
    exact con_inl hβ
  | member X =>
    have hk : X < N := hk
    have hx := hx hk
    have hn := hn hk
    by_cases h : P X
    · obtain ⟨j, ho⟩ := hP X h
      exact iff_of_false (fun ⟨_, h'⟩ => not_means_atom_of_partitioned _ _ (partitioned_inl hx ho) _ h') (hm X rfl h)
    · exact Iff.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨hn, h⟩⟩ (means_inl hβ hx h)
  | reaches Y ℓ => exact reaches_iff hβ hk ℓ
  | inComponent X c =>
    have hk : X < N := hk
    have hx := hx hk
    have hn := hn hk
    by_cases h : P X
    swap
    · refine iff_of_false (fun ⟨_, hp, _⟩ => ?_) (hc X c rfl h)
      rw [not_partitioned_inl hx h] at hp
      cases hp
    constructor
    · rintro ⟨_, -, y, hy, h'⟩
      obtain ⟨hy, hyc⟩ := (mem_component_iff _ _ _ _).1 hy
      rw [mem_glued_sub, hx] at hy
      rw [glued_comp, hx] at hyc
      rw [constituent_iff] at h'
      obtain ⟨j, hj, ⟨ho, z, hz, hyz⟩ | ⟨ho, hyz⟩⟩ := mem_sub_inl.1 hy <;> rw [hyz] at hyc h'
      · obtain ⟨rfl, h''⟩ := (con_inr hβ).1 h'
        exact ⟨hj, ho.2.snd, z, (mem_component_iff _ _ _ _).2 ⟨hz, by simpa [comp, h, ho] using hyc⟩, h''⟩
      · exact (hL X c rfl (by simpa [comp, h, ho] using hyc.symm)).elim
    · rintro ⟨hj, hp, z, hz, h'⟩
      have ho : Opened O P X i := ⟨h, hj, hp⟩
      obtain ⟨hz, hzc⟩ := (mem_component_iff _ _ _ _).1 hz
      refine ⟨hn, partitioned_inl hx ho, (φ).symm (.inr ⟨i, z⟩), (mem_component_iff _ _ _ _).2 ⟨?_, ?_⟩, ?_⟩
      · rw [mem_glued_sub, hx, Equiv.apply_symm_apply]
        exact mem_sub_inl.2 ⟨i, hj, .inl ⟨ho, z, hz, rfl⟩⟩
      · rw [glued_comp, hx, Equiv.apply_symm_apply]
        simpa [comp, h, ho] using hzc
      · rw [constituent_iff, Equiv.apply_symm_apply]
        exact (con_inr hβ).2 ⟨rfl, h'⟩

end glue

variable {ι : Type} {pos neg : ι → Set Key}

theorem exists_org_iff [Finite ι] {β : ι → ℕ} (hβ : Function.Injective β) (hf : ∀ i, (pos i ∪ neg i).Finite) :
    (∃ O : Org, O.wellFormed = true ∧ ∀ i, Fits O (β i) (pos i) (neg i)) ↔
      (∀ i, ∃ O : Org, O.wellFormed = true ∧ ∃ b, Fits O b (pos i) (neg i)) ∧
        ∀ i j X c, .member X ∈ pos i → .inComponent X c ∉ pos j := by
  constructor
  · rintro ⟨O, hw, h⟩
    exact ⟨fun i => ⟨O, hw, _, h i⟩, fun i j X c hi hj =>
      not_inComponent_of_member ((h i).1 _ hi) ((h j).1 _ hj)⟩
  · rintro ⟨h, hc⟩
    cases nonempty_fintype ι
    choose O hw b hfit using h
    have hfin := Set.finite_iUnion hf
    obtain ⟨M, hM⟩ := (hfin.image Key.whole).bddAbove
    obtain ⟨K, hK⟩ := (hfin.image fun k => match k with | .inComponent _ c => c | _ => 0).bddAbove
    let P (X : ℕ) : Prop := ∃ i c, .inComponent X c ∈ pos i
    have hN {i : ι} {k : Key} (hk : k ∈ pos i ∪ neg i) : k.whole < M + 1 :=
      Nat.lt_succ_of_le (hM ⟨k, Set.mem_iUnion.2 ⟨i, hk⟩, rfl⟩)
    have hL {i : ι} {k : Key} (hk : k ∈ pos i ∪ neg i) (X c : ℕ) (h : k = .inComponent X c) : c ≠ K + 1 := by
      subst h
      have : c ≤ K := hK ⟨_, Set.mem_iUnion.2 ⟨i, hk⟩, rfl⟩
      omega
    have hopen (X : ℕ) (hP : P X) : ∃ i, Opened O P X i := by
      obtain ⟨i, c, hi⟩ := hP
      obtain ⟨h, hp, -⟩ := (hfit i).1 _ hi
      exact ⟨i, ⟨i, c, hi⟩, h, hp⟩
    refine ⟨glued O b β (M + 1) P (K + 1), glued_wellFormed hβ hw, fun i => ⟨fun k hk => ?_, fun k hk => ?_⟩⟩
    · refine (glued_holds hβ hopen (hN (.inl hk)) (hL (.inl hk)) ?_ ?_).2 ((hfit i).1 k hk)
      · rintro X rfl ⟨j, c, hj⟩
        exact (hc i j X c hk hj).elim
      · rintro X c rfl hP
        exact (hP ⟨i, c, hk⟩).elim
    · exact fun h => (hfit i).2 k hk ((glued_holds hβ hopen (hN (.inr hk)) (hL (.inr hk))
        (fun _ _ _ => (hfit i).2 k hk) fun _ _ _ _ => (hfit i).2 k hk).1 h)

theorem movement_accounts_iff [Finite ι] (hf : ∀ i, (pos i ∪ neg i).Finite) :
    (∃ O : Org, O.wellFormed = true ∧ ∃ b : ι → ℕ, ∀ i, Fits O (b i) (pos i) (neg i)) ↔
      (∀ i, ∃ O : Org, O.wellFormed = true ∧ ∃ b, Fits O b (pos i) (neg i)) ∧
        ∀ i j X c, .member X ∈ pos i → .inComponent X c ∉ pos j := by
  constructor
  · rintro ⟨O, hw, b, h⟩
    exact ⟨fun i => ⟨O, hw, _, h i⟩, fun i j X c hi hj =>
      not_inComponent_of_member ((h i).1 _ hi) ((h j).1 _ hj)⟩
  · intro h
    obtain ⟨β, hβ⟩ := Countable.exists_injective_nat ι
    obtain ⟨O, hw, h⟩ := (exists_org_iff hβ hf).2 h
    exact ⟨O, hw, β, h⟩

theorem recorded_bearers_iff [Finite ι] (b : ι → ℕ) (hf : ∀ i, (pos i ∪ neg i).Finite) :
    (∃ O : Org, O.wellFormed = true ∧ ∀ i, Fits O (b i) (pos i) (neg i)) ↔
      (∀ i, ∃ O : Org, O.wellFormed = true ∧ ∃ b', ∀ j, b j = b i → Fits O b' (pos j) (neg j)) ∧
        ∀ i j X c, .member X ∈ pos i → .inComponent X c ∉ pos j := by
  constructor
  · rintro ⟨O, hw, h⟩
    exact ⟨fun i => ⟨O, hw, b i, fun j hj => hj ▸ h j⟩, fun i j X c hi hj =>
      not_inComponent_of_member ((h i).1 _ hi) ((h j).1 _ hj)⟩
  · rintro ⟨h, hc⟩
    have key := (exists_org_iff (ι := Set.range b) (β := Subtype.val) Subtype.val_injective
      (pos := fun n => ⋃ j : {j // b j = n.1}, pos j) (neg := fun n => ⋃ j : {j // b j = n.1}, neg j) fun n =>
        (Set.finite_iUnion fun j : {j // b j = n.1} => hf j.1).subset (by
          rw [← Set.iUnion_union_distrib])).2 ⟨?_, ?_⟩
    · obtain ⟨O, hw, h⟩ := key
      exact ⟨O, hw, fun i => ⟨fun k hk => (h ⟨b i, i, rfl⟩).1 k (Set.mem_iUnion.2 ⟨⟨i, rfl⟩, hk⟩),
        fun k hk => (h ⟨b i, i, rfl⟩).2 k (Set.mem_iUnion.2 ⟨⟨i, rfl⟩, hk⟩)⟩⟩
    · rintro ⟨_, i, rfl⟩
      obtain ⟨O, hw, b', h⟩ := h i
      refine ⟨O, hw, b', fun k hk => ?_, fun k hk => ?_⟩ <;> obtain ⟨⟨j, hj⟩, hk⟩ := Set.mem_iUnion.1 hk
      exacts [(h j hj).1 k hk, (h j hj).2 k hk]
    · intro m n X c hm hn
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hm
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hn
      exact hc i j X c hi hj

/-- One whole holding the bearer `0`. -/
def plain : Org := ⟨1, ⟨fun _ => [], fun _ _ => 0, []⟩, fun _ => [0]⟩

/-- A whole with two components, the first holding the bearer `0`. -/
def divided : Org :=
  ⟨3, ⟨fun x => if x = 0 then [1, 2] else [], fun _ y => y.1 - 1, []⟩, fun x => if x = 1 then [0] else []⟩

theorem member_then_component :
    (plain.wellFormed = true ∧ plain.atoms.holds (.member 0) 0) ∧
      (divided.wellFormed = true ∧ divided.atoms.holds (.inComponent 0 0) 0) ∧
        (∀ (O : Org) (b b' : ℕ), ¬ (O.atoms.holds (.member 0) b ∧ O.atoms.holds (.inComponent 0 0) b')) ∧
          ∃ A : Atoms, A.holds (.member 0) 0 ∧ A.holds (.inComponent 0 0) 1 := by
  refine ⟨⟨by decide +kernel, ⟨Nat.one_pos, .atom rfl (by simp [plain])⟩⟩, ⟨by decide +kernel, ?_⟩,
    fun O b b' h => not_inComponent_of_member h.1 h.2,
    ⟨fun _ _ => True, fun _ _ => True, fun _ _ _ => True, fun _ _ _ => True⟩, trivial, trivial⟩
  exact ⟨by decide, by decide +kernel, (1 : Fin 3),
    (mem_component_iff _ _ _ _).2 ⟨show (1 : Fin 3) ∈ [1, 2] by decide, rfl⟩, (1 : Fin 3), .refl, rfl,
    show 0 ∈ [0] by decide⟩

end Cascade.Organization.Occupancy.VisitedRecords
