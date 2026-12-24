import CascadeMemory.Organization.Supplier.Realization

/-!
# Gluing the organizations of several dates into one

A proof of `one_organization_iff` of `ChangeOfUnknownOrganization.lean` that does not use the laws of a supplier
(`Organizational`) or their realization (`exists_org_agree`); from `Realization.lean` it takes only general lemmas on
finite higraphs.  The one organization holds a copy of the organization of each date, with only the bearer of that date
left in it, and a new blob for each whole, above the copies of that whole.  A whole read to have the thing in a
component at some date takes the parts of its partitioned copies as its own, each with its label, and the other copies
under a label that no reading names.
-/

set_option autoImplicit false

namespace Cascade.State.Present.UnknownOrganization.Glue
open Cascade.Reference Cascade.FinHigraph Cascade.Organization.Supplier.Realization

variable {T : Type} [Fintype T] (O : T → Org) (s : T → ℕ) (M L : ℕ) (P : ℕ → Prop)

abbrev Blob := Fin M ⊕ Σ t, Fin (O t).n

/-- The whole `X` is partitioned at the date `t`. -/
def Part (X : ℕ) (t : T) : Prop := ∃ h : X < (O t).n, (O t).H.partitioned ⟨X, h⟩ = true

def child : Blob O M → Blob O M → Prop
  | .inl X, .inr q => ∃ h : X.1 < (O q.1).n, (P X ∧ Part O X q.1 ∧ q.2 ∈ (O q.1).H.sub ⟨X, h⟩) ∨
      (¬ (P X ∧ Part O X q.1) ∧ q.2 = ⟨X, h⟩)
  | .inr p, .inr q => ∃ y, q = ⟨p.1, y⟩ ∧ y ∈ (O p.1).H.sub p.2
  | _, .inl _ => False

open Classical in
noncomputable def lab : Blob O M → Blob O M → ℕ
  | .inl X, .inr q => if P X then
      (if Part O X q.1 then (if h : X.1 < (O q.1).n then (O q.1).H.comp ⟨X, h⟩ q.2 else 0) else L) else 0
  | .inr p, .inr q => if e : q.1 = p.1 then (O p.1).H.comp p.2 (e ▸ q.2) else 0
  | _, .inl _ => 0

def step : Blob O M → Blob O M → Prop
  | .inr p, .inr q => ∃ y, q = ⟨p.1, y⟩ ∧ (p.2, y) ∈ (O p.1).H.edge
  | .inr p, .inl X => ∃ h : X.1 < (O p.1).n, (p.2, ⟨X, h⟩) ∈ (O p.1).H.edge
  | .inl _, _ => False

def mu : Blob O M → List ℕ
  | .inr p => if s p.1 ∈ (O p.1).μ p.2 then [s p.1] else []
  | .inl _ => []

noncomputable def ix : Blob O M ≃ Fin (M + Fintype.card (Σ t, Fin (O t).n)) :=
  (Equiv.sumCongr (Equiv.refl _) (Fintype.equivFin _)).trans finSumFinEquiv

theorem ix_inl (X : Fin M) : (ix O M (.inl X)).val = X := by simp [ix]

open Classical in
noncomputable def org : Org where
  n := M + Fintype.card (Σ t, Fin (O t).n)
  H :=
    { sub := fun x => (Finset.univ.filter fun y => child O M P ((ix O M).symm x) ((ix O M).symm y)).toList
      comp := fun x y => lab O M L P ((ix O M).symm x) ((ix O M).symm y)
      edge := (Finset.univ.filter fun p : _ × _ => step O M ((ix O M).symm p.1) ((ix O M).symm p.2)).toList }
  μ := fun x => mu O s M ((ix O M).symm x)

noncomputable def ox : Blob O M ≃ Fin (org O s M L P).n := ix O M

local notation "G" => org O s M L P
local notation "ι" => ox O s M L P

theorem ox_symm (x : Blob O M) : (ix O M).symm (ι x) = x := (ix O M).symm_apply_apply x

theorem mem_sub (x y : Blob O M) : ι y ∈ (G).H.sub (ι x) ↔ child O M P x y := by
  classical
  exact Finset.mem_toList.trans <| Finset.mem_filter.trans <| (and_iff_right (Finset.mem_univ _)).trans <|
    iff_of_eq (congrArg₂ (child O M P) (ox_symm ..) (ox_symm ..))

theorem ex_sub (x : Blob O M) (p : Fin (G).n → Prop) :
    (∃ y ∈ (G).H.sub (ι x), p y) ↔ ∃ y, child O M P x y ∧ p (ι y) :=
  ⟨fun ⟨y, hy, h⟩ => by obtain ⟨y, rfl⟩ := (ι).surjective y; exact ⟨y, (mem_sub ..).1 hy, h⟩,
    fun ⟨y, hy, h⟩ => ⟨_, (mem_sub ..).2 hy, h⟩⟩

theorem comp_eq (x y : Blob O M) : (G).H.comp (ι x) (ι y) = lab O M L P x y :=
  congrArg₂ (lab O M L P) (ox_symm ..) (ox_symm ..)

theorem mu_eq (x : Blob O M) : (G).μ (ι x) = mu O s M x := congrArg (mu O s M) (ox_symm ..)

theorem mem_edge (x y : Blob O M) : (ι x, ι y) ∈ (G).H.edge ↔ step O M x y := by
  classical
  exact Finset.mem_toList.trans <| Finset.mem_filter.trans <| (and_iff_right (Finset.mem_univ _)).trans <|
    iff_of_eq (congrArg₂ (step O M) (ox_symm ..) (ox_symm ..))

/-! ### Inside a copy -/

/-- The copy at `t` of a blob. -/
noncomputable def cp (t : T) (x : Fin (O t).n) : Fin (G).n := ι (.inr ⟨t, x⟩)
local notation "κ" => cp O s M L P

theorem cp_inj {t : T} {x y : Fin (O t).n} (h : κ t x = κ t y) : x = y := by
  simpa using (ι).injective h

theorem cp_date {t t' : T} {x : Fin (O t).n} {y : Fin (O t').n} (h : κ t x = κ t' y) : t = t' :=
  congrArg Sigma.fst (Sum.inr.inj ((ι).injective h))

theorem sub_cp (t : T) (x : Fin (O t).n) (z) : z ∈ (G).H.sub (κ t x) ↔ ∃ y ∈ (O t).H.sub x, z = κ t y := by
  obtain ⟨z, rfl⟩ := (ι).surjective z
  rw [cp, mem_sub]
  rcases z with z | z
  · simp [child, cp]
  · simp only [child, cp, (ι).injective.eq_iff, Sum.inr.injEq]
    exact exists_congr fun y => and_comm

theorem sub_cp_nil (t : T) (x : Fin (O t).n) : (G).H.sub (κ t x) = [] ↔ (O t).H.sub x = [] := by
  simp only [List.eq_nil_iff_forall_not_mem, sub_cp]
  exact ⟨fun h y hy => h _ ⟨y, hy, rfl⟩, fun h z ⟨y, hy, _⟩ => h y hy⟩

theorem comp_cp (t : T) (x y : Fin (O t).n) : (G).H.comp (κ t x) (κ t y) = (O t).H.comp x y := by
  rw [cp, cp, comp_eq]; simp [lab]

theorem mem_mu_cp (t : T) (x : Fin (O t).n) (b : ℕ) : b ∈ (G).μ (κ t x) ↔ b = s t ∧ s t ∈ (O t).μ x := by
  rw [cp, mu_eq]; simp only [mu]; split <;> simp_all

theorem part_cp (t : T) (x : Fin (O t).n) : (G).H.partitioned (κ t x) = (O t).H.partitioned x := by
  rw [Bool.eq_iff_iff, partitioned_iff, partitioned_iff]
  constructor
  · rintro ⟨_, h1, _, h2, h⟩
    obtain ⟨y, hy, rfl⟩ := (sub_cp ..).1 h1
    obtain ⟨z, hz, rfl⟩ := (sub_cp ..).1 h2
    rw [comp_cp, comp_cp] at h
    exact ⟨y, hy, z, hz, h⟩
  · rintro ⟨y, hy, z, hz, h⟩
    exact ⟨_, (sub_cp ..).2 ⟨y, hy, rfl⟩, _, (sub_cp ..).2 ⟨z, hz, rfl⟩, by rwa [comp_cp, comp_cp]⟩

theorem star_cp (t : T) (x : Fin (O t).n) (z) : (G).H.SubStar (κ t x) z ↔ ∃ y, z = κ t y ∧ (O t).H.SubStar x y := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨x, rfl, .refl⟩
    | tail _ h ih =>
      obtain ⟨y, rfl, hy⟩ := ih
      obtain ⟨z, hz, rfl⟩ := (sub_cp ..).1 h
      exact ⟨z, rfl, hy.tail hz⟩
  · rintro ⟨y, rfl, h⟩
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail ((sub_cp ..).2 ⟨_, h, rfl⟩)

theorem plus_cp (t : T) (x : Fin (O t).n) (z) : (G).H.SubPlus (κ t x) z ↔ ∃ y, z = κ t y ∧ (O t).H.SubPlus x y := by
  constructor
  · intro h
    obtain ⟨w, hw, h⟩ := Relation.TransGen.head'_iff.1 h
    obtain ⟨w, hw', rfl⟩ := (sub_cp ..).1 hw
    obtain ⟨y, rfl, h'⟩ := (star_cp ..).1 h
    exact ⟨y, rfl, Relation.TransGen.head'_iff.2 ⟨w, hw', h'⟩⟩
  · rintro ⟨y, rfl, h⟩
    obtain ⟨w, hw, h⟩ := Relation.TransGen.head'_iff.1 h
    exact Relation.TransGen.head'_iff.2 ⟨_, (sub_cp ..).2 ⟨w, hw, rfl⟩, (star_cp ..).2 ⟨y, rfl, h⟩⟩

variable {s} in
theorem const_cp (hs : Function.Injective s) (t t' : T) (x : Fin (O t).n) :
    ConstituentOf (G).H (G).μ (κ t x) (s t') ↔ t = t' ∧ ConstituentOf (O t).H (O t).μ x (s t) := by
  constructor
  · rintro ⟨a, h, h1, h2⟩
    obtain ⟨a, rfl, h'⟩ := (star_cp ..).1 h
    obtain ⟨e, h2'⟩ := (mem_mu_cp ..).1 h2
    exact ⟨(hs e).symm, a, h', (sub_cp_nil ..).1 h1, h2'⟩
  · rintro ⟨rfl, a, h, h1, h2⟩
    exact ⟨_, (star_cp ..).2 ⟨a, rfl, h⟩, (sub_cp_nil ..).2 h1, (mem_mu_cp ..).2 ⟨rfl, h2⟩⟩

theorem means_cp (t : T) (x : Fin (O t).n) :
    OrdMeans (G).H (G).μ (κ t x) (.atom (s t)) ↔ OrdMeans (O t).H (O t).μ x (.atom (s t)) := by
  constructor
  · suffices key : ∀ z (v : Value ℕ), OrdMeans (G).H (G).μ z v → ∀ x, z = κ t x → v = .atom (s t) →
        OrdMeans (O t).H (O t).μ x (.atom (s t)) from fun h => key _ _ h x rfl rfl
    intro z v hv
    induction hv using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
    | atom h1 h2 =>
      rintro x rfl e; cases e
      exact .atom ((sub_cp_nil ..).1 h1) ((mem_mu_cp ..).1 h2).2
    | union h1 h2 hy _ ih =>
      rintro x rfl e
      obtain ⟨y, hy', rfl⟩ := (sub_cp ..).1 hy
      exact .union (List.ne_nil_of_mem hy') (by rwa [part_cp] at h2) hy' (ih y rfl e)
    | prod _ _ _ => rintro _ _ ⟨⟩
    | nil => trivial
    | cons _ _ _ _ _ => trivial
  · suffices key : ∀ x (v : Value ℕ), OrdMeans (O t).H (O t).μ x v → v = .atom (s t) →
        OrdMeans (G).H (G).μ (κ t x) (.atom (s t)) from fun h => key _ _ h rfl
    intro x v hv
    induction hv using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
    | atom h1 h2 => intro e; cases e; exact .atom ((sub_cp_nil ..).2 h1) ((mem_mu_cp ..).2 ⟨rfl, h2⟩)
    | union h1 h2 hy _ ih =>
      intro e
      have hy' := (sub_cp O s M L P t _ _).2 ⟨_, hy, rfl⟩
      exact .union (List.ne_nil_of_mem hy') (by rwa [part_cp]) hy' (ih e)
    | prod _ _ _ => rintro ⟨⟩
    | nil => trivial
    | cons _ _ _ _ _ => trivial

/-! ### The wholes -/

variable (X : Fin M)
local notation "π" => ox O s M L P (Sum.inl X)

theorem sub_port (z) : z ∈ (G).H.sub π ↔ ∃ t, ∃ h : X.1 < (O t).n,
    (P X ∧ Part O X t ∧ ∃ y ∈ (O t).H.sub ⟨X, h⟩, z = κ t y) ∨ (¬ (P X ∧ Part O X t) ∧ z = κ t ⟨X, h⟩) := by
  obtain ⟨z, rfl⟩ := (ι).surjective z
  rw [mem_sub]
  rcases z with z | ⟨t, z⟩
  · simp [child, cp]
  · simp only [child]
    constructor
    · rintro ⟨h, ⟨h1, h2, h3⟩ | ⟨h1, h2⟩⟩
      · exact ⟨t, h, .inl ⟨h1, h2, z, h3, rfl⟩⟩
      · exact ⟨t, h, .inr ⟨h1, by rw [h2]; rfl⟩⟩
    · rintro ⟨t', h, ⟨h1, h2, y, h3, e⟩ | ⟨h1, e⟩⟩ <;> obtain rfl := cp_date O s M L P e <;>
        obtain rfl := cp_inj O s M L P e
      · exact ⟨h, .inl ⟨h1, h2, h3⟩⟩
      · exact ⟨h, .inr ⟨h1, rfl⟩⟩

theorem lab_open {t : T} (hP : P X) {h : X.1 < (O t).n} (hp : Part O X t) (y) :
    (G).H.comp π (κ t y) = (O t).H.comp ⟨X, h⟩ y := by
  rw [cp, comp_eq]; simp [lab, hP, hp, h]

theorem lab_closed {t : T} (hP : P X) (hp : ¬ Part O X t) (y) : (G).H.comp π (κ t y) = L := by
  rw [cp, comp_eq]; simp [lab, hP, hp]

theorem lab_zero (hP : ¬ P X) (z) : (G).H.comp π z = 0 := by
  obtain ⟨z, rfl⟩ := (ι).surjective z
  rw [comp_eq]; rcases z with z | z <;> simp [lab, hP]

theorem part_port (hP : P X → ∃ t, Part O X t) : (G).H.partitioned π = true ↔ P X := by
  rw [partitioned_iff]
  constructor
  · rintro ⟨y, -, z, -, h⟩
    by_contra hn
    exact h (by rw [lab_zero O s M L P X hn, lab_zero O s M L P X hn])
  · intro h
    obtain ⟨t, hX, hp⟩ := hP h
    obtain ⟨y, hy, z, hz, hne⟩ := (partitioned_iff _ _).1 hp
    refine ⟨κ t y, (sub_port ..).2 ⟨t, hX, .inl ⟨h, ⟨hX, hp⟩, y, hy, rfl⟩⟩,
      κ t z, (sub_port ..).2 ⟨t, hX, .inl ⟨h, ⟨hX, hp⟩, z, hz, rfl⟩⟩, ?_⟩
    rwa [lab_open O s M L P X h ⟨hX, hp⟩, lab_open O s M L P X h ⟨hX, hp⟩]

variable {s} in
theorem const_port (hs : Function.Injective s) (t : T) :
    ConstituentOf (G).H (G).μ π (s t) ↔ (O t).atoms.constituent X (s t) := by
  rw [constituentOf_iff, mu_eq]
  simp only [mu, List.not_mem_nil, and_false, false_or]
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨t', hX, ⟨-, -, y, hy, rfl⟩ | ⟨-, rfl⟩⟩ := (sub_port ..).1 hz <;>
      obtain ⟨rfl, h'⟩ := (const_cp O M L P hs ..).1 h
    · exact ⟨hX, (constituentOf_iff _ _ _ _).2 (.inr ⟨y, hy, h'⟩)⟩
    · exact ⟨hX, h'⟩
  · rintro ⟨hX, h⟩
    by_cases hp : P X ∧ Part O X t
    · rcases (constituentOf_iff _ _ _ _).1 h with ⟨h0, -⟩ | ⟨y, hy, h⟩
      · obtain ⟨_, hp⟩ := hp.2
        rw [(O t).H.partitioned_false_of_sub_nil h0] at hp; cases hp
      · exact ⟨_, (sub_port ..).2 ⟨t, hX, .inl ⟨hp.1, hp.2, y, hy, rfl⟩⟩, (const_cp O M L P hs ..).2 ⟨rfl, h⟩⟩
    · exact ⟨_, (sub_port ..).2 ⟨t, hX, .inr ⟨hp, rfl⟩⟩, (const_cp O M L P hs ..).2 ⟨rfl, h⟩⟩

theorem date_of_means {t t' : T} {x : Fin (O t').n} (hs : Function.Injective s)
    (h : OrdMeans (G).H (G).μ (κ t' x) (.atom (s t))) : t' = t := by
  suffices key : ∀ z (v : Value ℕ), OrdMeans (G).H (G).μ z v → ∀ x, z = κ t' x → v = .atom (s t) → t' = t from
    key _ _ h x rfl rfl
  intro z v hv
  induction hv using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
  | atom h1 h2 => rintro x rfl e; cases e; exact (hs ((mem_mu_cp ..).1 h2).1).symm
  | union h1 h2 hy _ ih =>
    rintro x rfl e
    obtain ⟨y, hy, rfl⟩ := (sub_cp ..).1 hy
    exact ih y rfl e
  | prod _ _ _ => rintro _ _ ⟨⟩
  | nil => trivial
  | cons _ _ _ _ _ => trivial

theorem member_port (hs : Function.Injective s) (hP : ¬ P X) (t : T) :
    OrdMeans (G).H (G).μ π (.atom (s t)) ↔ (O t).atoms.member X (s t) := by
  have hp : (G).H.partitioned π = false := by
    rw [← Bool.not_eq_true, part_port O s M L P X fun h => absurd h hP]; exact hP
  rw [ordMeans_atom_iff, mu_eq]
  simp only [mu, List.not_mem_nil, and_false, false_or, hp, true_and]
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨t', hX, ⟨h1, -⟩ | ⟨-, rfl⟩⟩ := (sub_port ..).1 hz
    · exact absurd h1 hP
    · obtain rfl := date_of_means O s M L P hs h
      exact ⟨hX, (means_cp ..).1 h⟩
  · rintro ⟨hX, h⟩
    exact ⟨_, (sub_port ..).2 ⟨t, hX, .inr ⟨fun h => hP h.1, rfl⟩⟩, (means_cp ..).2 h⟩

theorem comp_port (hs : Function.Injective s) (hP : P X) (hP' : ∃ t, Part O X t) {c : ℕ} (hc : c ≠ L) (t : T) :
    ((G).H.partitioned π = true ∧ ∃ y ∈ (G).H.component π c, ConstituentOf (G).H (G).μ y (s t)) ↔
      (O t).atoms.inComponent X c (s t) := by
  rw [part_port O s M L P X fun _ => hP', and_iff_right hP]
  constructor
  · rintro ⟨z, hz, h⟩
    obtain ⟨hz, hl⟩ := ((G).H.mem_component_iff _ _ _).1 hz
    obtain ⟨t', hX, ⟨-, hp, y, hy, rfl⟩ | ⟨hn, rfl⟩⟩ := (sub_port ..).1 hz <;>
      obtain ⟨rfl, h'⟩ := (const_cp O M L P hs ..).1 h
    · rw [lab_open O s M L P X hP (h := hX) hp] at hl
      exact ⟨hX, hp.2, y, ((O t').H.mem_component_iff _ _ _).2 ⟨hy, hl⟩, h'⟩
    · rw [lab_closed O s M L P X hP fun h => hn ⟨hP, h⟩] at hl
      exact absurd hl.symm hc
  · rintro ⟨hX, hp, y, hy, h⟩
    obtain ⟨hy, hl⟩ := ((O t).H.mem_component_iff _ _ _).1 hy
    refine ⟨κ t y, ((G).H.mem_component_iff _ _ _).2 ⟨(sub_port ..).2 ⟨t, hX, .inl ⟨hP, ⟨hX, hp⟩, y, hy, rfl⟩⟩, ?_⟩,
      (const_cp O M L P hs ..).2 ⟨rfl, h⟩⟩
    rw [lab_open O s M L P X hP (h := hX) ⟨hX, hp⟩, hl]

/-! ### Walks -/

theorem walk_cp {k : ℕ} {a z} (hw : (G).H.Walk k a z) : ∀ {t y}, z = κ t y → ∃ x, a = κ t x ∧ (O t).H.Walk k x y := by
  induction hw with
  | nil => rintro t y rfl; exact ⟨y, rfl, .nil _⟩
  | @snoc _ _ w _ _ he ih =>
    rintro t y rfl
    obtain ⟨w, rfl⟩ := (ι).surjective w
    rw [cp, mem_edge] at he
    rcases w with w | w <;> simp only [step] at he
    obtain ⟨y', e, he⟩ := he
    obtain ⟨t', w⟩ := w
    simp only [Sigma.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    obtain rfl := eq_of_heq e
    obtain ⟨x, rfl, h⟩ := ih rfl
    exact ⟨x, rfl, h.snoc he⟩

theorem cp_walk {t : T} {k : ℕ} {x y : Fin (O t).n} (hw : (O t).H.Walk k x y) : (G).H.Walk k (κ t x) (κ t y) := by
  induction hw with
  | nil => exact .nil _
  | snoc _ he ih => exact ih.snoc ((mem_edge ..).2 ⟨_, rfl, he⟩)

theorem reach_port (hs : Function.Injective s) (t : T) (ℓ : ℕ) :
    (∃ y a : Fin (G).n, (G).H.sub y = [] ∧ s t ∈ (G).μ y ∧ (G).H.SubStar a y ∧ ∃ k ≤ ℓ, (G).H.Walk k a π) ↔
      (O t).atoms.reaches (s t) X ℓ := by
  constructor
  · rintro ⟨y, a, h1, h2, h3, k, hk, hw⟩
    generalize hz : π = z at hw
    cases hw with
    | nil =>
      subst hz
      obtain ⟨hX, y, h3, h1, h2⟩ := (const_port O M L P X hs t).1 ⟨y, h3, h1, h2⟩
      exact ⟨hX, y, _, h1, h2, h3, 0, Nat.zero_le _, .nil _⟩
    | @snoc _ _ w _ hw he =>
      subst hz
      obtain ⟨w, rfl⟩ := (ι).surjective w
      rw [mem_edge] at he
      rcases w with w | ⟨t', w⟩ <;> simp only [step] at he
      obtain ⟨hX, he⟩ := he
      obtain ⟨a, rfl, hw'⟩ := walk_cp O s M L P hw (t := t') (y := w) rfl
      obtain ⟨y, rfl, h3'⟩ := (star_cp ..).1 h3
      obtain ⟨e, h2'⟩ := (mem_mu_cp ..).1 h2
      obtain rfl := hs e
      exact ⟨hX, y, a, (sub_cp_nil ..).1 h1, h2', h3', _, hk, hw'.snoc he⟩
  · rintro ⟨hX, y, a, h1, h2, h3, k, hk, hw⟩
    generalize hz : (⟨X, hX⟩ : Fin (O t).n) = z at hw
    cases hw with
    | nil =>
      subst hz
      obtain ⟨y, h3, h1, h2⟩ := (const_port O M L P X hs t).2 ⟨hX, y, h3, h1, h2⟩
      exact ⟨y, _, h1, h2, h3, 0, Nat.zero_le _, .nil _⟩
    | snoc hw he =>
      subst hz
      exact ⟨κ t y, κ t a, (sub_cp_nil ..).2 h1, (mem_mu_cp ..).2 ⟨rfl, h2⟩, (star_cp ..).2 ⟨y, rfl, h3⟩, _, hk,
        (cp_walk O s M L P hw).snoc ((mem_edge ..).2 ⟨hX, he⟩)⟩

/-! ### Well-formedness -/

omit X in
theorem wellFormed (hs : Function.Injective s) (hO : ∀ t, (O t).wellFormed = true) : (G).wellFormed = true := by
  have hac : (G).H.acyclicCheck = true := by
    refine (G).H.check_of_acyclic fun x h => ?_
    obtain ⟨x, rfl⟩ := (ι).surjective x
    rcases x with X | ⟨t, x⟩
    · obtain ⟨w, hw, h⟩ := Relation.TransGen.head'_iff.1 h
      obtain ⟨t, hX, ⟨-, -, y, -, rfl⟩ | ⟨-, rfl⟩⟩ := (sub_port ..).1 hw <;>
      · obtain ⟨z, e, -⟩ := (star_cp ..).1 h
        exact absurd ((ι).injective e) (by simp)
    · obtain ⟨y, e, h⟩ := (plus_cp ..).1 h
      obtain rfl := cp_inj O s M L P e
      exact (O t).H.acyclic_of_check ((O t).acyclic_of_wellFormed (hO t)) _ h
  have hd : ∀ t {x y z a : Fin (O t).n}, y ∈ (O t).H.sub x → z ∈ (O t).H.sub x → (O t).H.comp x y ≠ (O t).H.comp x z →
      (O t).H.SubPlus y a → ¬ (O t).H.SubPlus z a := by
    intro t x y z a hy hz hne h1 h2
    have hc := (O t).acyclic_of_wellFormed (hO t)
    have h := hO t
    simp only [Org.wellFormed, Bool.and_eq_true, disjointSource, decide_eq_true_eq] at h
    exact h.1.2 x y hy z hz hne a (((O t).H.mem_desc_iff hc _ _).2 h1) (((O t).H.mem_desc_iff hc _ _).2 h2)
  simp only [Org.wellFormed, Bool.and_eq_true]
  refine ⟨⟨hac, ?_⟩, ?_⟩
  · simp only [disjointSource, decide_eq_true_eq]
    intro x y hy z hz hne a ha ha'
    have ha := ((G).H.mem_desc_iff hac _ _).1 ha
    have ha' := ((G).H.mem_desc_iff hac _ _).1 ha'
    obtain ⟨x, rfl⟩ := (ι).surjective x
    rcases x with X | ⟨t, x⟩
    · obtain ⟨t, hX, hy⟩ := (sub_port ..).1 hy
      obtain ⟨t', hX', hz⟩ := (sub_port ..).1 hz
      have ht : t = t' := by
        obtain ⟨_, _, y, _, rfl⟩ | ⟨_, rfl⟩ := hy <;> obtain ⟨_, _, z, _, rfl⟩ | ⟨_, rfl⟩ := hz <;>
        · obtain ⟨a, rfl, -⟩ := (plus_cp ..).1 ha
          obtain ⟨a', e, -⟩ := (plus_cp ..).1 ha'
          exact cp_date O s M L P e
      subst ht
      obtain ⟨hP, hp, y, hy', rfl⟩ | ⟨hn, rfl⟩ := hy <;> obtain ⟨hP', hp', z, hz', rfl⟩ | ⟨hn', rfl⟩ := hz
      · rw [lab_open O s M L P X hP (h := hX) hp, lab_open O s M L P X hP (h := hX) hp] at hne
        obtain ⟨a, rfl, h1⟩ := (plus_cp ..).1 ha
        obtain ⟨a', e, h2⟩ := (plus_cp ..).1 ha'
        obtain rfl := cp_inj O s M L P e
        exact hd t hy' hz' hne h1 h2
      · exact hn' ⟨hP, hp⟩
      · exact hn ⟨hP', hp'⟩
      · exact hne rfl
    · obtain ⟨y, hy', rfl⟩ := (sub_cp ..).1 hy
      obtain ⟨z, hz', rfl⟩ := (sub_cp ..).1 hz
      have hne' : (O t).H.comp x y ≠ (O t).H.comp x z := by
        have := hne; rwa [← cp, comp_cp, comp_cp] at this
      obtain ⟨a, rfl, h1⟩ := (plus_cp ..).1 ha
      obtain ⟨a', e, h2⟩ := (plus_cp ..).1 ha'
      obtain rfl := cp_inj O s M L P e
      exact hd t hy' hz' hne' h1 h2
  · have key : ∀ x y, x ≠ y → (G).H.sub x = [] → (G).H.sub y = [] → ∀ b, b ∈ (G).μ x → b ∉ (G).μ y := by
      intro x y hne h1 h2 b hb hb'
      obtain ⟨x, rfl⟩ := (ι).surjective x
      obtain ⟨y, rfl⟩ := (ι).surjective y
      rcases x with x | ⟨t, x⟩
      · rw [mu_eq] at hb; simp [mu] at hb
      rcases y with y | ⟨t', y⟩
      · rw [mu_eq] at hb'; simp [mu] at hb'
      obtain ⟨rfl, hc⟩ := (mem_mu_cp ..).1 hb
      obtain ⟨e, hc'⟩ := (mem_mu_cp ..).1 hb'
      obtain rfl := hs e
      exact (O t).atomic_disjoint (hO t) (fun e => hne (by rw [e])) ((sub_cp_nil ..).1 h1) ((sub_cp_nil ..).1 h2) hc hc'
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    intro x y
    by_cases hxy : x = y
    · simp [hxy]
    by_cases h1 : (G).H.sub x = [] <;> by_cases h2 : (G).H.sub y = [] <;> simp [hxy, h1, h2]
    exact key x y hxy h1 h2

/-! ### The theorem -/

omit X in
theorem one_organization_iff {K : T → List Key} {p : T → Key → Prop} {s : T → ℕ} (hs : Function.Injective s)
    (h : ∀ t, ∃ O : Org, O.wellFormed = true ∧ ∀ k ∈ K t, (O.atoms.holds k (s t) ↔ p t k)) (N : ℕ) :
    (∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧ ∀ t, ∀ k ∈ K t, (O.atoms.holds k (s t) ↔ p t k)) ↔
      ¬ ∃ X c t t', (.member X ∈ K t ∧ p t (.member X)) ∧ .inComponent X c ∈ K t' ∧ p t' (.inComponent X c) := by
  classical
  constructor
  · rintro ⟨O, -, -, hO⟩ ⟨X, c, t, t', ⟨h1, h2⟩, h3, h4⟩
    obtain ⟨_, hm⟩ := (hO t _ h1).2 h2
    obtain ⟨_, hp, -⟩ := (hO t' _ h3).2 h4
    exact not_means_atom_of_partitioned O.H O.μ hp _ hm
  intro hno
  choose O hO hE using h
  let keys := Finset.univ.toList.flatMap K
  have hk : ∀ {t k}, k ∈ K t → k ∈ keys := fun h => List.mem_flatMap.2 ⟨_, by simp, h⟩
  let lab : Key → ℕ := fun k => match k with | .inComponent _ c => c | _ => 0
  let L := (keys.map lab).sum + 1
  let M := N + (keys.map Key.whole).sum + 1
  have hL : ∀ {t X c}, .inComponent X c ∈ K t → c ≠ L := fun {t X c} h => by
    have := List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := lab) (hk h))
    exact (Nat.lt_succ_of_le this).ne
  have hM : ∀ {t k}, k ∈ K t → k.whole < M := fun h => by
    have := List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := Key.whole) (hk h)); omega
  let P : ℕ → Prop := fun X => ∃ c t, .inComponent X c ∈ K t ∧ p t (.inComponent X c)
  have hP : ∀ X, P X → ∃ t, Part O X t := fun X ⟨c, t, h1, h2⟩ => by
    obtain ⟨hX, hp, -⟩ := (hE t _ h1).2 h2; exact ⟨t, hX, hp⟩
  have key : ∀ (X : ℕ) (hX : X < M) (hX' : X < (org O s M L P).n),
      (⟨X, hX'⟩ : Fin (org O s M L P).n) = ox O s M L P (.inl ⟨X, hX⟩) :=
    fun X hX hX' => Fin.ext (ix_inl O M ⟨X, hX⟩).symm
  refine ⟨org O s M L P, wellFormed O s M L P hs hO, ?_, fun t k h => Iff.trans ?_ (hE t k h)⟩
  · show N ≤ M + _; omega
  have hX := hM h
  have hX' : k.whole < (org O s M L P).n := Nat.lt_of_lt_of_le hX (Nat.le_add_right _ _)
  cases k with
  | constituent X =>
    change (∃ _ : X < _, _) ↔ _
    rw [exists_prop_of_true (show X < _ from hX'), key X hX hX']
    exact const_port O M L P ⟨X, hX⟩ hs t
  | member X =>
    change (∃ _ : X < _, _) ↔ _
    rw [exists_prop_of_true (show X < _ from hX'), key X hX hX']
    by_cases hPX : P X
    · obtain ⟨c, t', h1, h2⟩ := id hPX
      refine iff_of_false (not_means_atom_of_partitioned _ _ ((part_port O s M L P ⟨X, hX⟩ fun _ => hP X hPX).2 hPX) _)
        fun h' => hno ⟨X, c, t, t', ⟨h, (hE t _ h).1 h'⟩, h1, h2⟩
    · exact member_port O s M L P ⟨X, hX⟩ hs hPX t
  | inComponent X c =>
    change (∃ _ : X < _, _) ↔ _
    rw [exists_prop_of_true (show X < _ from hX'), key X hX hX']
    by_cases hPX : P X
    · exact comp_port O s M L P ⟨X, hX⟩ hs hPX (hP X hPX) (hL h) t
    · refine iff_of_false (fun h' => hPX ((part_port O s M L P ⟨X, hX⟩ fun h => absurd h hPX).1 h'.1))
        fun h' => hPX ⟨c, t, h, (hE t _ h).1 h'⟩
  | reaches X ℓ =>
    change (∃ _ : X < _, _) ↔ _
    rw [exists_prop_of_true (show X < _ from hX'), key X hX hX']
    exact reach_port O s M L P ⟨X, hX⟩ hs t ℓ

end Cascade.State.Present.UnknownOrganization.Glue
