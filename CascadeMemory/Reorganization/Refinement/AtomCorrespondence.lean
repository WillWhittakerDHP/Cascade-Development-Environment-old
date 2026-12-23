import CascadeMemory.Reorganization.Refinement.Directional

/-!
# Correspondence for all four organizational atoms

The correspondences for the four organizational atoms bundled, with their composition, and weaker premises than those of `Directional`.
Orthogonality beneath an old atomic place matters for membership only where an old bearer is placed.  Edges matter only through the walks
into old blobs from blobs that contain an old bearer.  Component labels may be transported by an injective map at each blob.
-/

set_option autoImplicit false

namespace Cascade.Reorganization.Refinement

open FinHigraph

/-- All four organizational atoms correspond along `g` on the bearers `bs`, component labels kept. -/
structure AtomCorrespondence (O O' : Org) (g : ℕ → ℕ) (bs : ℕ → Prop) : Prop where
  constituent : ConstituencyCorrespondence O O' g bs
  member : MemberCorrespondence O O' g bs
  inComponent : InComponentCorrespondence O O' g bs
  reach : ReachCorrespondence O O' g bs

theorem AtomCorrespondence.comp {O O' O'' : Org} {g g' : ℕ → ℕ} {bs : ℕ → Prop} (h : AtomCorrespondence O O' g bs)
    (h' : AtomCorrespondence O' O'' g' bs) : AtomCorrespondence O O'' (g' ∘ g) bs where
  constituent X b hb := (h'.constituent (g X) b hb).trans (h.constituent X b hb)
  member X b hb := (h'.member (g X) b hb).trans (h.member X b hb)
  inComponent X c b hb := (h'.inComponent (g X) c b hb).trans (h.inComponent X c b hb)
  reach Y l b hb := (h'.reach (g Y) l b hb).trans (h.reach Y l b hb)

variable {O O' : Org} {g : ℕ → ℕ} {hr : ∀ X, X < O.n → g X < O'.n} {bs : ℕ → Prop}

/-! ## Membership -/

theorem memberCorrespondence_iff_atomic (hcc : ConstituencyCorrespondence O O' g bs) (hout : ∀ X, O.n ≤ X → O'.n ≤ g X)
    (h2 : KeepsChildren O O' g hr) (h3 : KeepsPartitioned O O' g hr) :
    MemberCorrespondence O O' g bs ↔
      ∀ X : Fin O.n, O.H.sub X = [] → ∀ b ∈ O.μ X, bs b → OrdMeans O'.H O'.μ (gF g hr X) (.atom b) := by
  refine ⟨fun h X hX b hb hbs => ((h X b hbs).2 ⟨X.2, .atom hX hb⟩).2, fun h1 X b hb => ?_⟩
  by_cases hX : X < O.n
  · refine ⟨fun ⟨_, h⟩ => ⟨hX, member_back hcc h2 h3 ⟨X, hX⟩ hb h⟩, fun ⟨_, h⟩ => ⟨hr X hX, ?_⟩⟩
    suffices key : ∀ X v, OrdMeans O.H O.μ X v → v = .atom b → OrdMeans O'.H O'.μ (gF g hr X) (.atom b) from
      key ⟨X, hX⟩ _ h rfl
    intro X v hv
    induction hv using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
    | atom hs hd => rintro ⟨⟩; exact h1 _ hs _ hd hb
    | @union x y v hne hpf hy _ ih =>
      intro e
      have hy' : gF g hr y ∈ O'.H.sub (gF g hr x) := by rw [h2 x hne]; exact List.mem_map_of_mem hy
      exact .union (List.ne_nil_of_mem hy') (by rw [h3 x hne]; exact hpf) hy' (ih e)
    | prod => rintro ⟨⟩
    | nil => trivial
    | cons => trivial
  · have := hout X (by omega)
    exact ⟨fun ⟨h, _⟩ => absurd h (by omega), fun ⟨h, _⟩ => absurd h hX⟩

theorem memberCorrespondence_of_occupied (hcc : ConstituencyCorrespondence O O' g bs) (hout : ∀ X, O.n ≤ X → O'.n ≤ g X)
    (h1 : ∀ X : Fin O.n, O.H.sub X = [] → (∃ b ∈ O.μ X, bs b) →
      ∀ y, O'.H.SubStar (gF g hr X) y → O'.H.partitioned y = false)
    (h2 : KeepsChildren O O' g hr) (h3 : KeepsPartitioned O O' g hr) : MemberCorrespondence O O' g bs :=
  (memberCorrespondence_iff_atomic hcc hout h2 h3).2 fun X hX b hb hbs =>
    (means_atom_iff_constituent_of_unpartitioned _ _ (h1 X hX ⟨b, hb, hbs⟩)).2 ((cc_fin hcc X hbs).2 ⟨X, .refl, hX, hb⟩)

/-! ## Components, with labels transported -/

theorem inComponent_iff_of_relabel {lam : ℕ → ℕ → ℕ} (hlam : ∀ X, Function.Injective (lam X))
    (hcc : ConstituencyCorrespondence O O' g bs) (hout : ∀ X, O.n ≤ X → O'.n ≤ g X) (h1 : NoNewOrthogonality O O' g hr)
    (h2 : KeepsChildren O O' g hr)
    (h4 : ∀ X : Fin O.n, ∀ Y ∈ O.H.sub X, O'.H.comp (gF g hr X) (gF g hr Y) = lam X (O.H.comp X Y))
    (X c b : ℕ) (hb : bs b) :
    (∃ h : g X < O'.n, O'.H.partitioned ⟨g X, h⟩ = true ∧
        ∃ y ∈ O'.H.component ⟨g X, h⟩ (lam X c), ConstituentOf O'.H O'.μ y b) ↔
      ∃ h : X < O.n, O.H.partitioned ⟨X, h⟩ = true ∧ ∃ y ∈ O.H.component ⟨X, h⟩ c, ConstituentOf O.H O.μ y b := by
  let R : Org := ⟨O.n, { O.H with comp := fun x y => lam x (O.H.comp x y) }, O.μ⟩
  refine (inComponentCorrespondence_of (O := R) (hr := hr) hcc hout h1 h2 (fun X _ => h4 X) X (lam X c) b hb).trans
    (exists_congr fun h => and_congr ?_ (exists_congr fun y => and_congr ?_ Iff.rfl))
  · have : R.H.labels ⟨X, h⟩ = (O.H.labels ⟨X, h⟩).map (lam X) := by
      simp only [labels, ← List.dedup_map_of_injective (hlam X), List.map_map]; rfl
    simp only [partitioned, this, List.length_map]
  · simp only [mem_component_iff]; exact and_congr Iff.rfl (hlam X).eq_iff

/-! ## Reachability -/

theorem reachCorrespondence_iff_walks (hout : ∀ X, O.n ≤ X → O'.n ≤ g X) :
    ReachCorrespondence O O' g bs ↔ ∀ (Y : Fin O.n) (b : ℕ), bs b →
      (∀ k a, O'.H.Walk k a (gF g hr Y) → ConstituentOf O'.H O'.μ a b →
        ∃ j ≤ k, ∃ A, O.H.Walk j A Y ∧ ConstituentOf O.H O.μ A b) ∧
      ∀ k A, O.H.Walk k A Y → ConstituentOf O.H O.μ A b →
        ∃ j ≤ k, ∃ a, O'.H.Walk j a (gF g hr Y) ∧ ConstituentOf O'.H O'.μ a b := by
  constructor
  · refine fun h Y b hb => ⟨fun k a hw ⟨y, hy, h0, hby⟩ => ?_, fun k A hw ⟨y, hy, h0, hby⟩ => ?_⟩
    · obtain ⟨_, z, A, h0, hz, hA, j, hj, hw⟩ := (h Y k b hb).1 ⟨_, y, a, h0, hby, hy, k, le_rfl, hw⟩
      exact ⟨j, hj, A, hw, z, hA, h0, hz⟩
    · obtain ⟨_, z, a, h0, hz, ha, j, hj, hw⟩ := (h Y k b hb).2 ⟨Y.2, y, A, h0, hby, hy, k, le_rfl, hw⟩
      exact ⟨j, hj, a, hw, z, ha, h0, hz⟩
  · intro h Y l b hb
    by_cases hY : Y < O.n
    · constructor
      · rintro ⟨_, y, a, h0, hby, hy, k, hk, hw⟩
        obtain ⟨j, hj, A, hw, z, hA, h0, hz⟩ := (h ⟨Y, hY⟩ b hb).1 k a hw ⟨y, hy, h0, hby⟩
        exact ⟨hY, z, A, h0, hz, hA, j, hj.trans hk, hw⟩
      · rintro ⟨_, y, A, h0, hby, hy, k, hk, hw⟩
        obtain ⟨j, hj, a, hw, z, ha, h0, hz⟩ := (h ⟨Y, hY⟩ b hb).2 k A hw ⟨y, hy, h0, hby⟩
        exact ⟨hr Y hY, z, a, h0, hz, ha, j, hj.trans hk, hw⟩
    · have := hout Y (by omega)
      exact ⟨fun ⟨h, _⟩ => absurd h (by omega), fun ⟨h, _⟩ => absurd h hY⟩

/-- The edges of `O'` into the image of an old blob are exactly the images of the edges into that blob.  Edges that end at new
blobs are free: no walk to an old blob uses them. -/
def KeepsEdgesInto (O O' : Org) (g : ℕ → ℕ) (hr : ∀ X, X < O.n → g X < O'.n) : Prop :=
  ∀ (u : Fin O'.n) (Y : Fin O.n), (u, gF g hr Y) ∈ O'.H.edge ↔ ∃ X, (X, Y) ∈ O.H.edge ∧ u = gF g hr X

theorem walk_iff_of_edgesInto (hE : KeepsEdgesInto O O' g hr) {k : ℕ} {a : Fin O'.n} {Y : Fin O.n} :
    O'.H.Walk k a (gF g hr Y) ↔ ∃ A, a = gF g hr A ∧ O.H.Walk k A Y := by
  constructor
  · generalize hz : gF g hr Y = z
    intro h
    induction h generalizing Y with
    | nil x => exact ⟨Y, hz.symm, .nil _⟩
    | snoc _ he ih =>
      subst hz
      obtain ⟨X, hX, e⟩ := (hE _ _).1 he
      obtain ⟨A, hA, hw⟩ := ih e.symm
      exact ⟨A, hA, .snoc hw hX⟩
  · rintro ⟨A, rfl, h⟩
    induction h with
    | nil => exact .nil _
    | snoc _ he ih => exact .snoc ih ((hE _ _).2 ⟨_, he, rfl⟩)

theorem atomCorrespondence_of (hcc : ConstituencyCorrespondence O O' g bs) (hout : ∀ X, O.n ≤ X → O'.n ≤ g X)
    (h1 : NoNewOrthogonality O O' g hr) (h2 : KeepsChildren O O' g hr) (h4 : KeepsLabels O O' g hr)
    (h5 : KeepsEdgesInto O O' g hr) : AtomCorrespondence O O' g bs where
  constituent := hcc
  member := memberCorrespondence_of hcc hout h1 h2 (keepsPartitioned_of_keeps h2 h4)
  inComponent := inComponentCorrespondence_of hcc hout h1 h2 h4
  reach := (reachCorrespondence_iff_walks (hr := hr) hout).2 fun _ _ hb =>
    ⟨fun k _ hw hc => by
      obtain ⟨A, rfl, hA⟩ := (walk_iff_of_edgesInto h5).1 hw
      exact ⟨k, le_rfl, A, hA, (cc_fin hcc A hb).1 hc⟩,
    fun k A hw hc => ⟨k, le_rfl, _, (walk_iff_of_edgesInto h5).2 ⟨A, rfl, hw⟩, (cc_fin hcc A hb).2 hc⟩⟩

end Cascade.Reorganization.Refinement
