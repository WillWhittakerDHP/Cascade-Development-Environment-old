import CascadeMemory.Form.Graph.Certificates.CutsAndBundlesLimits

/-!
# Forbidden bundles: maximal installations, simple paths, forbidden pairs

The maximal installations between known edges and a pool containing them are the pool minus a minimal set
of optional edges that meets every bundle lying in the pool. A single bundle in the pool with two optional
edges therefore leaves no greatest installation, and the installations are not an interval.
The walk criteria hold with simple paths, and with a cap on the number of optional edges. A walk avoiding forbidden
pairs of vertices is an installation avoiding forbidden pairs of edges in the network with every vertex split, and
splitting keeps a network acyclic, so possible reach under two-edge bundles is NP-complete given the cited hardness of
the vertex problem. The profile at every set of available sources is exactly what endpoint answers need through
acceptances and changes of source. A constraint containing another that rests on at least the same sources is
redundant.

Possible reach is polynomial in these cases, also with known edges `K`.
* No bundles, with a cap on the optional edges: a shortest path in the pool with weight 0 on `K` and 1 elsewhere.
* A fixed number of finite bundles: delete from the pool one edge outside `K` of each bundle lying in it, in every
  way; with a cap, a shortest path after each deletion.
* A finite chain of bundles: its least member decides alone (`models_insert_of_subset`).
* Pairs that do not cross along an order of an acyclic pool, nested pairs among them: a table over pairs of ends
  (`SafeRoute`).

Without a cap, a fixed number of bundles and a chain have a deletion test as exact as that of one bundle, with
polynomially many deletions. With a cap of `k` the maximal installations are too many to list when `k` grows, though
the shortest path still decides reach. Pairs that do not cross have no short test for all monotone questions: `n`
disjoint pairs of optional edges have `2 ^ n` minimal hitting sets, and the test must list them all
(`monotone_test_exact_iff`). For endpoint questions a short exact list always exists, one route for each pair of ends
that can be joined, so what separates the classes is finding it. Which further classes of bundles make possible reach
polynomial is open here, as is which of them have a polynomial deletion test for all monotone questions.
-/

set_option autoImplicit false

namespace Cascade.Form.Graph.Certificates.CutsAndBundles

open Relation

variable {V : Type*}

theorem models_insert_of_subset {Src : Type*} (U : Set (V × V)) {P : Set (Set (V × V) × Set Src)}
    {B B' : Set (V × V)} {S S' : Set Src} (h : (B, S) ∈ P) (hB : B ⊆ B') (hS : S' ⊆ S)
    (A : Set Src) : Models U (insert (B', S') P) A = Models U P A := by
  ext F
  refine and_congr_right fun _ => ⟨fun hF C ⟨T, hT, hA⟩ => hF C ⟨T, .inr hT, hA⟩, ?_⟩
  rintro hF C ⟨T, hT | hT, hA⟩ hC
  · cases hT
    exact hF B ⟨S, h, hA.mono (Set.inter_subset_inter_left _ hS)⟩ (hB.trans hC)
  · exact hF C ⟨T, hT, hA⟩ hC

theorem verdicts_exact_iff_profile_models {Src : Type*} (U U' : Set (V × V))
    (P P' : Set (Set (V × V) × Set Src)) :
    (∀ A l ψ, (Possible ψ (acceptAll l (Models U P A)) ↔ Possible ψ (acceptAll l (Models U' P' A))) ∧
      (Necessary ψ (acceptAll l (Models U P A)) ↔ Necessary ψ (acceptAll l (Models U' P' A)))) ↔
      ∀ A, Profile (Models U P A) = Profile (Models U' P' A) := by
  refine ⟨fun h A => Set.ext fun ρ => ?_, fun h A => verdicts_after_acceptAll (h A)⟩
  simpa [acceptAll, possible_iff_profile] using (h A [] (· = ρ)).1

/-! ## Maximal installations -/

theorem maximal_between_iff {K U : Set (V × V)} (hKU : K ⊆ U) (Bs : Set (Set (V × V)))
    (F : Set (V × V)) :
    Maximal (· ∈ Between K U Bs) F ↔
      ∃ H, Minimal (fun H => H ⊆ U \ K ∧ ∀ B ∈ Bs, B ⊆ U → (B ∩ H).Nonempty) H ∧ F = U \ H := by
  have fwd : ∀ {F}, F ∈ Between K U Bs →
      U \ F ⊆ U \ K ∧ ∀ B ∈ Bs, B ⊆ U → (B ∩ (U \ F)).Nonempty := fun ⟨hK, _, hA⟩ =>
    ⟨Set.sdiff_subset_sdiff_right hK, fun B hB hBU =>
      let ⟨e, he, heF⟩ := Set.not_subset.1 (hA B hB)
      ⟨e, he, hBU he, heF⟩⟩
  have bwd : ∀ {H}, (H ⊆ U \ K ∧ ∀ B ∈ Bs, B ⊆ U → (B ∩ H).Nonempty) → U \ H ∈ Between K U Bs :=
    fun ⟨hH, hB⟩ => ⟨fun _ he => ⟨hKU he, fun h => (hH h).2 he⟩, Set.sdiff_subset, fun B hBs hBH =>
      let ⟨_, he, heH⟩ := hB B hBs (hBH.trans Set.sdiff_subset)
      (hBH he).2 heH⟩
  constructor
  · refine fun hF => ⟨U \ F, ⟨fwd hF.prop, fun H hH hle e he => ?_⟩,
      (Set.sdiff_sdiff_cancel_left hF.prop.2.1).symm⟩
    by_contra heH
    exact he.2 (hF.le_of_ge (bwd hH) (fun x hx => ⟨hF.prop.2.1 hx, fun h => (hle h).2 hx⟩) ⟨he.1, heH⟩)
  · rintro ⟨H, hH, rfl⟩
    refine ⟨bwd hH.prop, fun G hG hle e he => ⟨hG.2.1 he, fun heH => ?_⟩⟩
    exact (hH.le_of_le (fwd hG) (fun x hx => by_contra fun h => hx.2 (hle ⟨hx.1, h⟩)) heH).2 he

theorem maximal_between_sdiff_singleton {K U B : Set (V × V)} (hKU : K ⊆ U) (hBU : B ⊆ U)
    {e : V × V} (he : e ∈ B \ K) : Maximal (· ∈ Between K U {B}) (U \ {e}) := by
  refine (maximal_between_iff hKU _ _).2 ⟨{e}, ⟨⟨by simpa using ⟨hBU he.1, he.2⟩, ?_⟩, ?_⟩, rfl⟩
  · rintro _ rfl _
    exact ⟨e, he.1, rfl⟩
  · rintro H ⟨_, hH⟩ hle _ rfl
    obtain ⟨x, _, hx⟩ := hH B rfl hBU
    exact hle hx ▸ hx

theorem not_isGreatest_between {K U B : Set (V × V)} (hKU : K ⊆ U) (hBU : B ⊆ U) {e e' : V × V}
    (he : e ∈ B \ K) (he' : e' ∈ B \ K) (hne : e ≠ e') (M : Set (V × V)) :
    ¬ IsGreatest (Between K U {B}) M := fun hM => by
  have h := hM.2 (maximal_between_sdiff_singleton hKU hBU he).prop
  have h' := hM.2 (maximal_between_sdiff_singleton hKU hBU he').prop
  refine hM.1.2.2 B rfl fun x hx => ?_
  by_cases hxe : x = e
  · exact h' ⟨hBU hx, fun h => hne (hxe.symm.trans h)⟩
  · exact h ⟨hBU hx, hxe⟩

theorem between_ne_Icc {K U B : Set (V × V)} (hKU : K ⊆ U) (hBU : B ⊆ U) {e e' : V × V}
    (he : e ∈ B \ K) (he' : e' ∈ B \ K) (hne : e ≠ e') (L M : Set (V × V)) :
    Between K U {B} ≠ Set.Icc L M := fun h => by
  have hm := h ▸ (maximal_between_sdiff_singleton hKU hBU he).prop
  exact not_isGreatest_between hKU hBU he he' hne M (h ▸ isGreatest_Icc (hm.1.trans hm.2))

theorem not_downClosed_between_of_nonempty {K U : Set (V × V)} {Bs : Set (Set (V × V))}
    (hK : K.Nonempty) (h : (Between K U Bs).Nonempty) : ¬ DownClosed (Between K U Bs) :=
  fun hd => hK.not_subset_empty (hd _ ∅ (Set.empty_subset _) h.some_mem).1

/-! ## Simple paths -/

/-- The vertices of a walk, in order. -/
def Walk.support {x y : V} : Walk x y → List V
  | .nil v => [v]
  | .cons a p => a :: p.support

theorem Walk.exists_nodup {x y : V} (p : Walk x y) :
    ∃ q : Walk x y, q.support.Nodup ∧ q.edges ⊆ p.edges := by
  have cut : ∀ {a x y : V} (q : Walk x y), a ∈ q.support → q.support.Nodup →
      ∃ r : Walk a y, r.support.Nodup ∧ r.edges ⊆ q.edges := by
    intro a x y q
    induction q with
    | nil v => intro ha hq; cases List.mem_singleton.1 ha; exact ⟨_, hq, subset_rfl⟩
    | cons b q ih =>
      intro ha hq
      obtain rfl | ha := List.mem_cons.1 ha
      · exact ⟨_, hq, subset_rfl⟩
      · obtain ⟨r, hr, hs⟩ := ih ha (List.nodup_cons.1 hq).2
        exact ⟨r, hr, hs.trans (Set.subset_insert _ _)⟩
  induction p with
  | nil v => exact ⟨.nil v, by simp [Walk.support], subset_rfl⟩
  | cons a p ih =>
    obtain ⟨q, hq, hs⟩ := ih
    by_cases ha : a ∈ q.support
    · obtain ⟨r, hr, hrs⟩ := cut q ha hq
      exact ⟨r, hr, (hrs.trans hs).trans (Set.subset_insert _ _)⟩
    · exact ⟨.cons a q, List.nodup_cons.2 ⟨ha, hq⟩, Set.insert_subset_insert hs⟩

/-- `A` need be closed only under the removal of edges outside `K`. -/
theorem exists_reach_iff_simple_of_known {A : Set (Set (V × V))} {K : Set (V × V)}
    (hA : ∀ F G, K ⊆ G → G ⊆ F → F ∈ A → G ∈ A) (s t : V) :
    (∃ F ∈ A, K ⊆ F ∧ Reach F s t) ↔ ∃ p : Walk s t, p.support.Nodup ∧ K ∪ p.edges ∈ A := by
  constructor
  · rintro ⟨F, hF, hK, h⟩
    obtain ⟨p, hp⟩ := h.exists_walk
    obtain ⟨q, hq, hs⟩ := p.exists_nodup
    exact ⟨q, hq, hA _ _ Set.subset_union_left (Set.union_subset hK (hs.trans hp)) hF⟩
  · rintro ⟨p, _, hp⟩
    exact ⟨_, hp, Set.subset_union_left, p.reach.mono Set.subset_union_right⟩

theorem exists_reach_iff_exists_simple {A : Set (Set (V × V))} (hA : DownClosed A) (s t : V) :
    (∃ F ∈ A, Reach F s t) ↔ ∃ p : Walk s t, p.support.Nodup ∧ p.edges ∈ A := by
  simpa using exists_reach_iff_simple_of_known (K := ∅) (fun F G _ => hA F G) s t

/-- At most `k` optional edges; take `k = ⊤` for no cap. -/
theorem exists_capped_reach_iff_simple (K U : Set (V × V)) (Bs : Set (Set (V × V))) (k : ℕ∞) (s t : V) :
    (∃ F ∈ Between K U Bs, (F \ K).encard ≤ k ∧ Reach F s t) ↔
      ∃ p : Walk s t, p.support.Nodup ∧ K ∪ p.edges ∈ Between K U Bs ∧ (p.edges \ K).encard ≤ k := by
  have h := exists_reach_iff_simple_of_known (K := K) (A := {F ∈ Between K U Bs | (F \ K).encard ≤ k})
    (fun F G hK hG hF => ⟨⟨hK, hG.trans hF.1.2.1, fun B hB h => hF.1.2.2 B hB (h.trans hG)⟩,
      (Set.encard_le_encard (Set.sdiff_subset_sdiff_left hG)).trans hF.2⟩) s t
  simp only [Set.mem_ofPred_eq, Set.union_sdiff_left] at h
  rw [← h]
  exact ⟨fun ⟨F, hF, hk, hr⟩ => ⟨F, ⟨hF, hk⟩, hF.1, hr⟩, fun ⟨F, hF, _, hr⟩ => ⟨F, hF.1, hF.2, hr⟩⟩

theorem exists_between_reach_iff_simple (K U : Set (V × V)) (Bs : Set (Set (V × V))) (s t : V) :
    (∃ F ∈ Between K U Bs, Reach F s t) ↔
      ∃ p : Walk s t, p.support.Nodup ∧ K ∪ p.edges ∈ Between K U Bs := by
  simpa using exists_capped_reach_iff_simple K U Bs ⊤ s t

/-! ## Which tests are exact -/

/-- `A` is a family of installations and `T` a list of installations to test. Testing `T` answers every
monotone question about `A` iff each member of `T` lies in a member of `A` and `T` has every maximal member of
`A`. For `A = Between K U Bs` these are the pool less a minimal set of optional edges meeting every bundle in
the pool (`maximal_between_iff`), so a deletion test for all monotone questions is at least as long as the list of those
sets; for one bundle in the pool they are its single edges outside `K`. A question about one pair of ends may
need fewer. -/
theorem monotone_test_exact_iff {α : Type*} [PartialOrder α] {A : Set α} (hA : A.Finite) (T : Set α) :
    (∀ q : α → Prop, Monotone q → ((∃ F ∈ A, q F) ↔ ∃ G ∈ T, q G)) ↔
      (∀ G ∈ T, ∃ F ∈ A, G ≤ F) ∧ ∀ F, Maximal (· ∈ A) F → F ∈ T := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ q hq => ⟨fun ⟨F, hF, hqF⟩ => ?_, fun ⟨G, hG, hqG⟩ => ?_⟩⟩
  · have h1 : ∀ G ∈ T, ∃ F ∈ A, G ≤ F := fun G hG =>
      (h (G ≤ ·) fun _ _ h h' => h'.trans h).2 ⟨G, hG, le_rfl⟩
    refine ⟨h1, fun F hF => ?_⟩
    obtain ⟨G, hG, hFG⟩ := (h (F ≤ ·) fun _ _ h h' => h'.trans h).1 ⟨F, hF.prop, le_rfl⟩
    obtain ⟨F', hF', hGF⟩ := h1 G hG
    exact hFG.antisymm (hGF.trans (hF.le_of_ge hF' (hFG.trans hGF))) ▸ hG
  · obtain ⟨M, hM, hmax⟩ := hA.exists_le_maximal hF
    exact ⟨M, h2 M hmax, hq hM hqF⟩
  · obtain ⟨F, hF, hle⟩ := h1 G hG
    exact ⟨F, hF, hq hle hqG⟩

/-! ## Forbidden pairs of vertices -/

/-- The edge that stands for passing through `v` once `v` is split into an entrance `(v, false)` and an
exit `(v, true)`. -/
def through (v : V) : (V × Bool) × (V × Bool) := ((v, false), (v, true))

/-- The pool `R` with every vertex split. -/
def splitPool (R : Set (V × V)) : Set ((V × Bool) × (V × Bool)) :=
  Set.range through ∪ (fun e => ((e.1, true), (e.2, false))) '' R

/-- Forbidden pairs of vertices reduce to bundles of two edges. The left side asks for a set `W` of
vertices with no forbidden pair inside it that contains a route from `s` to `t`. So deciding possible
reach under two-edge bundles is at least as hard as finding a path that avoids forbidden pairs of vertices,
also on acyclic networks (`splitPool_acyclic`). That problem is NP-complete even on acyclic networks (Gabow,
Maheshwari and Osterweil 1976; Garey and Johnson, problem GT54; cited, not proved here). For a finite pool
and a finite list of bundles a simple path is a short witness (`exists_between_reach_iff_simple`), so possible
reach under two-edge bundles is NP-complete too, already on acyclic pools. Unless P = NP it has no decision
by one search, unlike a presentation without bundles, where evaluating the top completion decides it
(`Form.Pres.possYes_iff`). -/
theorem exists_avoiding_pairs_iff_splitPool (R Q : Set (V × V)) (s t : V) :
    (∃ W : Set V, (∀ q ∈ Q, ¬ (q.1 ∈ W ∧ q.2 ∈ W)) ∧ s ∈ W ∧ Reach (R ∩ W ×ˢ W) s t) ↔
      ∃ F ⊆ splitPool R, F ∈ AllowedBy ((fun q => {through q.1, through q.2}) '' Q) ∧
        Reach F (s, false) (t, true) := by
  constructor
  · rintro ⟨W, hQ, hs, h⟩
    refine ⟨through '' W ∪ (fun e => ((e.1, true), (e.2, false))) '' (R ∩ W ×ˢ W),
      Set.union_subset_union (Set.image_subset_range _ _) (Set.image_mono Set.inter_subset_left),
      ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩ hB
      have mem : ∀ v, through v ∈ through '' W ∪
          (fun e => ((e.1, true), (e.2, false))) '' (R ∩ W ×ˢ W) → v ∈ W := by
        simp [through]
      exact hQ q hq ⟨mem _ (hB (by simp)), mem _ (hB (by simp))⟩
    · induction h with
      | refl => exact .single (.inl ⟨s, hs, rfl⟩)
      | tail _ e ih => exact (ih.tail (.inr ⟨_, e, rfl⟩)).tail (.inl ⟨_, e.2.2, rfl⟩)
  · rintro ⟨F, hF, hB, h⟩
    refine ⟨{v | through v ∈ F}, fun q hq hW => hB _ ⟨q, hq, rfl⟩ (Set.pair_subset hW.1 hW.2), ?_⟩
    have := rtg_invariant {x : V × Bool | (x.2 = false ∧ (x.1 = s ∨ ∃ u, (u, x.1) ∈ R ∧ through s ∈ F ∧
        through u ∈ F ∧ Reach (R ∩ {v | through v ∈ F} ×ˢ {v | through v ∈ F}) s u)) ∨
        (x.2 = true ∧ through s ∈ F ∧ through x.1 ∈ F ∧
          Reach (R ∩ {v | through v ∈ F} ×ˢ {v | through v ∈ F}) s x.1)} ?_ h (.inl ⟨rfl, .inl rfl⟩)
    · obtain ⟨h, _⟩ | ⟨_, hs, _, hr⟩ := this
      · cases h
      · exact ⟨hs, hr⟩
    · intro x y e hx
      obtain ⟨v, hv⟩ | ⟨⟨u, v⟩, hR, hv⟩ := hF e <;> cases hv
      · obtain ⟨_, rfl | ⟨u, hR, hs, hu, hr⟩⟩ | ⟨h, _⟩ := hx
        · exact .inr ⟨rfl, e, e, .refl⟩
        · exact .inr ⟨rfl, hs, e, hr.tail ⟨hR, hu, e⟩⟩
        · cases h
      · obtain ⟨h, _⟩ | ⟨_, hs, hu, hr⟩ := hx
        · cases h
        · exact .inl ⟨rfl, .inr ⟨u, hR, hs, hu, hr⟩⟩

theorem splitPool_acyclic {R : Set (V × V)} (h : ∀ v, ¬ TransGen (fun a b => (a, b) ∈ R) v v)
    (x : V × Bool) : ¬ TransGen (fun a b => (a, b) ∈ splitPool R) x x := by
  suffices ∀ y, TransGen (fun a b => (a, b) ∈ splitPool R) x y →
      TransGen (fun a b => (a, b) ∈ R) x.1 y.1 ∨ x.1 = y.1 ∧ x.2 = false ∧ y.2 = true from fun hx =>
    (this x hx).elim (h _) fun ⟨_, h0, h1⟩ => by simp [h0] at h1
  intro y hy
  induction hy with
  | single e =>
    obtain ⟨v, hv⟩ | ⟨⟨u, v⟩, hR, hv⟩ := e <;> cases hv
    exacts [.inr ⟨rfl, rfl, rfl⟩, .inl (.single hR)]
  | tail _ e ih =>
    obtain ⟨v, hv⟩ | ⟨⟨u, v⟩, hR, hv⟩ := e <;> cases hv
    · exact ih.elim .inl fun ⟨_, _, h⟩ => by cases h
    · exact .inl (ih.elim (·.tail hR) fun ⟨h, _⟩ => .single (h ▸ hR))

/-! ## Forbidden pairs that do not cross -/

/-- There is a route of `R` from `s` to `t` that never passes through both vertices of a pair in `Q`.

Let the steps of `R` go up in a linear order, let the pairs be written in increasing order, and let no two of
them cross (`a < c < b < d` for pairs `(a, b)` and `(c, d)`); nested pairs, disjoint pairs and pairs with a
common end are allowed. Then the safe routes are found in polynomial time, by filling a table over pairs of ends.
There is none from `s` to `t` when `(s, t)` is forbidden. Otherwise, if `s` has a forbidden partner below `t`,
take the greatest, `x`: a safe route is a step over `x` between two safe routes (`safeRoute_iff_of_partner`).
If it has none, `safeRoute_iff_of_no_partner` takes the first step.

For forbidden pairs of edges of an acyclic pool, take the edges as the vertices, the consecutive edges as `R`, and
a linear order of the edges in which each comes before those that can follow it on a route. Known edges `K` reduce to
this first: a pair inside `K` leaves no installation, a pair with one edge in `K` deletes the other edge from the
pool, and only pairs of optional edges remain. Crossing cannot be allowed in general: the problem stays NP-complete
when no two pairs are nested (Kováč 2013, *Complexity of the path avoiding forbidden pairs problem revisited*; cited,
not proved here). -/
def SafeRoute (R Q : Set (V × V)) (s t : V) : Prop :=
  ∃ p : Walk s t, p.edges ⊆ R ∧ ∀ q ∈ Q, ¬ (q.1 ∈ p.support ∧ q.2 ∈ p.support)

section NonCrossing

variable [LinearOrder V] {R Q : Set (V × V)}

omit [LinearOrder V] in
theorem Walk.start_mem_support {x y : V} (p : Walk x y) : x ∈ p.support := by
  cases p <;> simp [Walk.support]

theorem Walk.le_of_mem_support (hR : ∀ e ∈ R, e.1 < e.2) {s t : V} (p : Walk s t) (hp : p.edges ⊆ R) :
    ∀ w ∈ p.support, s ≤ w ∧ w ≤ t := by
  induction p with
  | nil v => simp [Walk.support]
  | @cons b c a p ih =>
    obtain ⟨he, hp⟩ := Set.insert_subset_iff.1 hp
    have hb : b ∈ p.support := p.start_mem_support
    have hab : a < b := hR _ he
    intro w hw
    obtain (hw : w = a) | hw := List.mem_cons.1 hw
    · exact ⟨hw.ge, hw.le.trans (hab.le.trans (ih hp b hb).2)⟩
    · exact ⟨hab.le.trans (ih hp w hw).1, (ih hp w hw).2⟩

theorem safeRoute_iff_of_no_partner (hR : ∀ e ∈ R, e.1 < e.2) (hQ : ∀ q ∈ Q, q.1 < q.2) {s t : V}
    (hs : ∀ y, (s, y) ∈ Q → t < y) :
    SafeRoute R Q s t ↔ s = t ∨ ∃ w, (s, w) ∈ R ∧ SafeRoute R Q w t := by
  constructor
  · rintro ⟨p, hp, hq⟩
    cases p with
    | nil => exact .inl rfl
    | cons a p =>
      obtain ⟨he, hp⟩ := Set.insert_subset_iff.1 hp
      exact .inr ⟨_, he, p, hp, fun q h hh => hq q h
        ⟨List.mem_cons_of_mem _ hh.1, List.mem_cons_of_mem _ hh.2⟩⟩
  · rintro (rfl | ⟨w, he, p, hp, hq⟩)
    · refine ⟨.nil s, by simp [Walk.edges], fun q h hh => (hQ q h).ne ?_⟩
      simp only [Walk.support, List.mem_singleton] at hh
      exact hh.1.trans hh.2.symm
    · have hle := p.le_of_mem_support hR hp
      have hsw : s < w := hR _ he
      refine ⟨.cons s p, Set.insert_subset he hp, fun ⟨a, b⟩ h ⟨ha, hb⟩ => ?_⟩
      have hab : a < b := hQ _ h
      obtain (ha : a = s) | ha := List.mem_cons.1 ha <;> obtain (hb : b = s) | hb := List.mem_cons.1 hb
      · exact hab.ne (ha.trans hb.symm)
      · exact (hs b (ha ▸ h)).not_ge (hle b hb).2
      · exact (hab.trans (hb ▸ hsw)).not_ge (hle a ha).1
      · exact hq _ h ⟨ha, hb⟩

theorem safeRoute_iff_of_partner (hR : ∀ e ∈ R, e.1 < e.2) (hQ : ∀ q ∈ Q, q.1 < q.2)
    (hcross : ∀ q ∈ Q, ∀ q' ∈ Q, ¬ (q.1 < q'.1 ∧ q'.1 < q.2 ∧ q.2 < q'.2)) {s x t : V}
    (hx : (s, x) ∈ Q) (hxt : x < t) (hmax : ∀ y, (s, y) ∈ Q → y ≤ x ∨ t < y) :
    SafeRoute R Q s t ↔
      ∃ a b, (a, b) ∈ R ∧ a < x ∧ x < b ∧ SafeRoute R Q s a ∧ SafeRoute R Q b t := by
  have split : ∀ {s t : V} (p : Walk s t), p.edges ⊆ R → x ∉ p.support → s < x → x < t →
      ∃ a b, (a, b) ∈ R ∧ a < x ∧ x < b ∧ ∃ (p₁ : Walk s a) (p₂ : Walk b t), p₁.edges ⊆ R ∧ p₂.edges ⊆ R ∧
        p₁.support ⊆ p.support ∧ p₂.support ⊆ p.support := by
    intro s t p
    induction p with
    | nil v => exact fun _ _ h h' => absurd (h.trans h') (lt_irrefl _)
    | @cons b c a p ih =>
      intro hp hxp hs ht
      obtain ⟨he, hp⟩ := Set.insert_subset_iff.1 hp
      have hxp' : x ∉ p.support := fun h => hxp (List.mem_cons_of_mem _ h)
      have hb : b ∈ p.support := p.start_mem_support
      obtain hbx | hbx := lt_or_gt_of_ne (fun h : b = x => hxp' (h ▸ hb))
      · obtain ⟨u, v, hR', hu, hv, p₁, p₂, h1, h2, h3, h4⟩ := ih hp hxp' hbx ht
        exact ⟨u, v, hR', hu, hv, .cons a p₁, p₂, Set.insert_subset he h1, h2,
          List.cons_subset_cons _ h3, fun _ h => List.mem_cons_of_mem _ (h4 h)⟩
      · exact ⟨a, b, he, hs, hbx, .nil a, p, by simp [Walk.edges], hp, by simp [Walk.support],
          fun _ h => List.mem_cons_of_mem _ h⟩
  have join : ∀ {s a b t : V} (p₁ : Walk s a) (p₂ : Walk b t), (a, b) ∈ R → p₁.edges ⊆ R → p₂.edges ⊆ R →
      ∃ p : Walk s t, p.edges ⊆ R ∧ ∀ w ∈ p.support, w ∈ p₁.support ∨ w ∈ p₂.support := by
    intro s a b t p₁ p₂ he h1 h2
    induction p₁ with
    | nil v => exact ⟨.cons v p₂, Set.insert_subset he h2, by simp [Walk.support]⟩
    | cons c p₁ ih =>
      obtain ⟨hc, h1⟩ := Set.insert_subset_iff.1 h1
      obtain ⟨p, hp, hs⟩ := ih he h1
      refine ⟨.cons c p, Set.insert_subset hc hp, fun w hw => ?_⟩
      obtain rfl | hw := List.mem_cons.1 hw
      · exact .inl List.mem_cons_self
      · exact (hs w hw).imp_left (List.mem_cons_of_mem _)
  constructor
  · rintro ⟨p, hp, hq⟩
    have hs : s ∈ p.support := p.start_mem_support
    obtain ⟨a, b, he, ha, hb, p₁, p₂, h1, h2, h3, h4⟩ :=
      split p hp (fun h => hq _ hx ⟨hs, h⟩) (hQ _ hx) hxt
    exact ⟨a, b, he, ha, hb, ⟨p₁, h1, fun q h hh => hq q h ⟨h3 hh.1, h3 hh.2⟩⟩,
      p₂, h2, fun q h hh => hq q h ⟨h4 hh.1, h4 hh.2⟩⟩
  · rintro ⟨a, b, he, ha, hb, ⟨p₁, h1, hq1⟩, p₂, h2, hq2⟩
    obtain ⟨p, hp, hs⟩ := join p₁ p₂ he h1 h2
    refine ⟨p, hp, fun ⟨c, d⟩ h ⟨hc, hd⟩ => ?_⟩
    have hcd : c < d := hQ _ h
    obtain hc | hc := hs c hc <;> obtain hd | hd := hs d hd
    · exact hq1 _ h ⟨hc, hd⟩
    · have hc' := p₁.le_of_mem_support hR h1 c hc
      have hd' := p₂.le_of_mem_support hR h2 d hd
      have hxd : x < d := hb.trans_le hd'.1
      obtain rfl | hsc := hc'.1.eq_or_lt
      · exact (hmax d h).elim hxd.not_ge hd'.2.not_gt
      · exact hcross _ hx _ h ⟨hsc, hc'.2.trans_lt ha, hxd⟩
    · exact (((p₁.le_of_mem_support hR h1 d hd).2.trans_lt ha).trans hb).not_ge
        ((p₂.le_of_mem_support hR h2 c hc).1.trans hcd.le)
    · exact hq2 _ h ⟨hc, hd⟩

end NonCrossing

end Cascade.Form.Graph.Certificates.CutsAndBundles
