import Mathlib

/-!
# What fixes contact in the plane and above

Tiles are closed sets; they are in contact when they have a common point, along an edge when they have more than one
(for convex tiles in the plane).

* The incidences of a cell decomposition fix contact: closed cells meet when they have a common face
  (`closedCells_meet_iff`).
* Parthood and the shared-edge graph do not, even for convex tiles filling a square
  (`edges_do_not_determine_contact`).
* Convex tiles, at most three to a point, share a facet wherever they meet, in every dimension (`facet_of_three`), so
  there the shared-facet graph fixes contact.
-/

set_option autoImplicit false

namespace Cascade.Contact.Tilings.CellContact

open Set Filter Topology

/-- `cell` are the open cells and `K` the closed ones.  The hypotheses hold in a regular cell complex, where the open
cells partition the space and every closed cell is a union of them; `cell g ⊆ K e` is then the face order. -/
theorem closedCells_meet_iff {X ι : Type*} {cell K : ι → Set X} (hne : ∀ g, (cell g).Nonempty)
    (hcov : ⋃ g, cell g = univ) (hface : ∀ g e, (cell g ∩ K e).Nonempty → cell g ⊆ K e) (e f : ι) :
    (K e ∩ K f).Nonempty ↔ ∃ g, cell g ⊆ K e ∧ cell g ⊆ K f := by
  refine ⟨fun ⟨x, he, hf⟩ => ?_, fun ⟨g, he, hf⟩ => (hne g).mono (subset_inter he hf)⟩
  obtain ⟨g, hg⟩ := mem_iUnion.mp (hcov.ge (mem_univ x))
  exact ⟨g, hface g e ⟨x, hg, he⟩, hface g f ⟨x, hg, hf⟩⟩

/-! ### Eight convex tiles in a square -/

/-- The sign of a side. -/
def sgn (s : Bool) : ℝ := cond s 1 (-1)

/-- The square `[-2, 2]²` cut by the axes and by `|x| + |y| = 1`.  The first index says inside (`false`) or outside
(`true`), the others the quadrant.  The four inner tiles stand like a `2 × 2` grid, all meeting at the origin; the four
outer tiles go round an annulus. -/
def tile (i : Bool × Bool × Bool) : Set (ℝ × ℝ) :=
  {p | (|p.1| ≤ 2 ∧ |p.2| ≤ 2) ∧ 0 ≤ sgn i.2.1 * p.1 ∧ 0 ≤ sgn i.2.2 * p.2 ∧
    0 ≤ sgn i.1 * (sgn i.2.1 * p.1 + sgn i.2.2 * p.2 - 1)}

theorem tile_convex (i : Bool × Bool × Bool) : Convex ℝ (tile i) := by
  rintro p ⟨⟨h1, h2⟩, h3, h4, h5⟩ q ⟨⟨k1, k2⟩, k3, k4, k5⟩ s t hs ht hst
  rw [abs_le] at h1 h2 k1 k2
  obtain rfl : t = 1 - s := by linarith
  refine ⟨⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩, ?_, ?_, ?_⟩ <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> nlinarith

theorem tile_cover : ⋃ i, tile i = {p | |p.1| ≤ 2 ∧ |p.2| ≤ 2} := by
  refine Subset.antisymm (iUnion_subset fun i p h => h.1) fun p hp => mem_iUnion.mpr ?_
  have key (x : ℝ) : ∃ s, 0 ≤ sgn s * x := by
    rcases le_total 0 x with h | h
    · exact ⟨true, by simpa [sgn] using h⟩
    · exact ⟨false, by simpa [sgn] using h⟩
  obtain ⟨s, hs⟩ := key p.1
  obtain ⟨t, ht⟩ := key p.2
  obtain ⟨r, hr⟩ := key (sgn s * p.1 + sgn t * p.2 - 1)
  exact ⟨(r, s, t), hp, hs, ht, hr⟩

theorem tile_edge_iff (i j : Bool × Bool × Bool) : (tile i ∩ tile j).Nontrivial ↔
    i.2 = j.2 ∨ i.1 = j.1 ∧ (i.2.1 = j.2.1 ∨ i.2.2 = j.2.2) := by
  constructor
  · have key {s s' : Bool} {x : ℝ} (h : s ≠ s') (h1 : 0 ≤ sgn s * x) (h2 : 0 ≤ sgn s' * x) : x = 0 := by
      cases s <;> cases s' <;> simp [sgn] at h h1 h2 <;> linarith
    have inj {s : Bool} {x y : ℝ} (h1 : sgn s * x - 1 = 0) (h2 : sgn s * y - 1 = 0) : x = y := by
      cases s <;> simp only [sgn, cond] at h1 h2 <;> linarith
    obtain ⟨r, s, t⟩ := i
    obtain ⟨r', s', t'⟩ := j
    rintro ⟨⟨x, y⟩, ⟨⟨-, p1, p2, p3⟩, -, q1, q2, q3⟩, ⟨x', y'⟩, ⟨⟨-, r1, r2, r3⟩, -, s1, s2, s3⟩, hpq⟩
    dsimp only at *
    by_cases hs : s = s' <;> by_cases ht : t = t'
    · exact .inl (by rw [hs, ht])
    · refine or_iff_not_imp_right.mpr fun hr => absurd ?_ hpq
      obtain rfl := key ht p2 q2
      obtain rfl := key ht r2 s2
      subst hs
      simp only [mul_zero, add_zero] at p3 q3 r3 s3
      rw [inj (key (fun h => hr ⟨h, .inl rfl⟩) p3 q3) (key (fun h => hr ⟨h, .inl rfl⟩) r3 s3)]
    · refine or_iff_not_imp_right.mpr fun hr => absurd ?_ hpq
      obtain rfl := key hs p1 q1
      obtain rfl := key hs r1 s1
      subst ht
      simp only [mul_zero, zero_add] at p3 q3 r3 s3
      rw [inj (key (fun h => hr ⟨h, .inr rfl⟩) p3 q3) (key (fun h => hr ⟨h, .inr rfl⟩) r3 s3)]
    · exact absurd (by rw [key hs p1 q1, key hs r1 s1, key ht p2 q2, key ht r2 s2]) hpq
  · obtain ⟨r, s, t⟩ := i
    obtain ⟨r', s', t'⟩ := j
    rintro (h | ⟨rfl, rfl | rfl⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨(sgn s, 0), ?_, (0, sgn t), ?_, ?_⟩ <;>
        cases r <;> cases r' <;> cases s <;> cases t <;> norm_num [tile, sgn]
    · refine ⟨(sgn s, 0), ?_, (cond r 2 0 * sgn s, 0), ?_, ?_⟩ <;>
        cases r <;> cases s <;> cases t <;> cases t' <;> norm_num [tile, sgn]
    · refine ⟨(0, sgn t), ?_, (0, cond r 2 0 * sgn t), ?_, ?_⟩ <;>
        cases r <;> cases s <;> cases s' <;> cases t <;> norm_num [tile, sgn]

/-- Exchanging inside and outside keeps the inclusions between unions of tiles and the shared edges, and changes which
tiles touch: opposite inner tiles meet and opposite outer tiles do not. -/
theorem edges_do_not_determine_contact :
    (∀ S T : Set (Bool × Bool × Bool), ⋃ i ∈ S, tile i ⊆ ⋃ i ∈ T, tile i ↔ S ⊆ T) ∧
    (∀ r r' x y, (tile (r, x) ∩ tile (r', y)).Nontrivial ↔ (tile (!r, x) ∩ tile (!r', y)).Nontrivial) ∧
    ∀ s t, (tile (false, s, t) ∩ tile (false, !s, !t)).Nonempty ∧ ¬ (tile (true, s, t) ∩ tile (true, !s, !t)).Nonempty := by
  refine ⟨fun S T => ⟨fun h i hi => ?_, fun h => biUnion_subset_biUnion_left h⟩, fun r r' x y => ?_, fun s t => ⟨?_, ?_⟩⟩
  · let p : ℝ × ℝ := (cond i.1 1 (1 / 4) * sgn i.2.1, cond i.1 1 (1 / 4) * sgn i.2.2)
    have hp : ∀ j, p ∈ tile j ↔ j = i := by
      obtain ⟨r, s, t⟩ := i
      rintro ⟨r', s', t'⟩
      cases r <;> cases r' <;> cases s <;> cases s' <;> cases t <;> cases t' <;> norm_num [p, tile, sgn, abs_le]
    simpa [hp] using h (mem_biUnion hi ((hp i).mpr rfl))
  · simp [tile_edge_iff]
  · exact ⟨0, by simp [tile, sgn], by simp [tile, sgn]⟩
  · rintro ⟨p, ⟨-, h1, h2, h3⟩, -, k1, k2, k3⟩
    cases s <;> cases t <;> simp [sgn] at * <;> linarith

/-! ### At most three tiles to a point -/

/-- If two convex tiles meet at `v` and at most one further tile is needed to surround `v`, they share a facet through
`v`: a hyperplane `f = 0` near `v` lies, up to reflection in `v`, in both.  In the plane this is a shared edge. -/
theorem facet_of_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B C : Set E}
    (hA : Convex ℝ A) (hB : Convex ℝ B) (hC : Convex ℝ C) (cA : IsClosed A) (cC : IsClosed C)
    (nA : (interior A).Nonempty) (nC : (interior C).Nonempty) (dAB : Disjoint (interior A) (interior B))
    (dBC : Disjoint (interior B) (interior C)) (dAC : Disjoint (interior A) (interior C)) {v : E}
    (vA : v ∈ A) (vC : v ∈ C) (hN : A ∪ B ∪ C ∈ 𝓝 v) :
    ∃ f : E →L[ℝ] ℝ, f ≠ 0 ∧ ∀ᶠ u in 𝓝 0, f u = 0 → v + u ∈ A ∩ C ∨ v - u ∈ A ∩ C := by
  obtain ⟨f, s, fA, fC⟩ := geometric_hahn_banach_open_open hA.interior isOpen_interior hC.interior isOpen_interior dAC
  obtain ⟨a, ha⟩ := nA
  obtain ⟨c, hc⟩ := nC
  have lA {x} (hx : x ∈ A) : f x ≤ s := closure_minimal (fun y hy => (fA y hy).le)
    (isClosed_le f.continuous continuous_const) (hA.closure_subset_closure_interior_of_nonempty_interior ⟨a, ha⟩ (subset_closure hx))
  have lC {x} (hx : x ∈ C) : s ≤ f x := closure_minimal (fun y hy => (fC y hy).le)
    (isClosed_le continuous_const f.continuous) (hC.closure_subset_closure_interior_of_nonempty_interior ⟨c, hc⟩ (subset_closure hx))
  have fv : f v = s := le_antisymm (lA vA) (lC vC)
  have vB : v ∉ interior B := disjoint_left.mp (dAB.closure_left isOpen_interior)
    (hA.closure_subset_closure_interior_of_nonempty_interior ⟨a, ha⟩ (subset_closure vA))
  have inB {x} (hx : A ∪ B ∪ C ∈ 𝓝 x) (h1 : x ∉ A) (h2 : x ∉ C) : x ∈ interior B := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hx, cA.isOpen_compl.mem_nhds h1, cC.isOpen_compl.mem_nhds h2] with y hy h1 h2
    exact (hy.resolve_right h2).resolve_left h1
  have side {x} (hx : A ∪ B ∪ C ∈ 𝓝 x) (fx : f x = s) (hn : x ∉ A ∩ C) :
      (∀ w, 0 < f w → ∀ᶠ ε in 𝓝[>] (0 : ℝ), x + ε • w ∈ interior B) ∨
      ∀ w, 0 < f w → ∀ᶠ ε in 𝓝[>] (0 : ℝ), x - ε • w ∈ interior B := by
    have lim (w : E) : Tendsto (fun ε : ℝ => x + ε • w) (𝓝[>] 0) (𝓝 x) :=
      (Continuous.tendsto' (by fun_prop) 0 x (by simp)).mono_left nhdsWithin_le_nhds
    by_cases h : x ∈ A
    · refine .inl fun w hw => ?_
      filter_upwards [self_mem_nhdsWithin, lim w (eventually_mem_nhds_iff.mpr hx),
        lim w (cC.isOpen_compl.mem_nhds fun h' => hn ⟨h, h'⟩)] with ε hε h1 h2
      refine inB h1 (fun h => ?_) h2
      have := lA h
      simp only [map_add, map_smul, smul_eq_mul, fx] at this
      linarith [mul_pos (show 0 < ε from hε) hw]
    · refine .inr fun w hw => ?_
      filter_upwards [self_mem_nhdsWithin, lim (-w) (eventually_mem_nhds_iff.mpr hx),
        lim (-w) (cA.isOpen_compl.mem_nhds h)] with ε hε h1 h2
      simp only [smul_neg, ← sub_eq_add_neg] at h1 h2
      refine inB h1 h2 fun h => ?_
      have := lC h
      simp only [map_sub, map_smul, smul_eq_mul, fx] at this
      linarith [mul_pos (show 0 < ε from hε) hw]
  have mid {x y z : E} (hx : x ∈ interior B) (hy : y ∈ interior B) (h : (2 : ℝ) • z = x + y) : z ∈ interior B := by
    have := hB.interior.midpoint_mem hx hy
    rwa [midpoint_eq_smul_add, ← h, smul_smul, invOf_mul_self, one_smul] at this
  have small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  have wa : 0 < f (v - a) := by rw [map_sub, fv]; linarith [fA a ha]
  have wc : 0 < f (c - v) := by rw [map_sub, fv]; linarith [fC c hc]
  refine ⟨f, fun h => by simp [h] at wa, ?_⟩
  filter_upwards [(Continuous.tendsto' (f := fun u => v + u) (by fun_prop) 0 v (by simp)) (eventually_mem_nhds_iff.mpr hN),
    (Continuous.tendsto' (f := fun u => v - u) (by fun_prop) 0 v (by simp)) (eventually_mem_nhds_iff.mpr hN)] with u h1 h2 fu
  by_contra! hu
  rcases side h1 (by simp [fv, fu]) hu.1 with p | p <;> rcases side h2 (by simp [fv, fu]) hu.2 with q | q
  · obtain ⟨ε, hp, hq, hε⟩ := ((p _ wc).and ((q _ wc).and small)).exists
    exact disjoint_left.mp dBC (mid (z := v + ε • (c - v)) hp hq (by module))
      (hC.add_smul_sub_mem_interior vC hc hε)
  · obtain ⟨ε, hp, hq⟩ := ((p _ wc).and (q _ wc)).exists
    exact vB (mid hp hq (by module))
  · obtain ⟨ε, hp, hq⟩ := ((p _ wc).and (q _ wc)).exists
    exact vB (mid hp hq (by module))
  · obtain ⟨ε, hp, hq, hε⟩ := ((p _ wa).and ((q _ wa).and small)).exists
    exact disjoint_left.mp dAB (hA.add_smul_sub_mem_interior vA ha hε)
      (mid (z := v + ε • (a - v)) hp hq (by module))

end Cascade.Contact.Tilings.CellContact
