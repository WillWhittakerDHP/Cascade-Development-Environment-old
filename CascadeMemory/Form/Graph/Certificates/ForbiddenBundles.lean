import CascadeMemory.Form.Graph.Certificates.CutsAndBundlesLimits

/-!
# Forbidden bundles: maximal installations, simple paths, forbidden pairs

The maximal installations between known edges and a pool containing them are the pool minus a minimal set
of optional edges that meets every bundle lying in the pool. A single bundle in the pool with two optional
edges therefore leaves no greatest installation, and the installations are not an interval.
The walk criteria hold with simple paths. A walk avoiding forbidden pairs of vertices is an
installation avoiding forbidden pairs of edges in the network with every vertex split, and splitting keeps
a network acyclic. A constraint containing another that rests on at least the same sources is redundant.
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

theorem exists_reach_iff_exists_simple {A : Set (Set (V × V))} (hA : DownClosed A) (s t : V) :
    (∃ F ∈ A, Reach F s t) ↔ ∃ p : Walk s t, p.support.Nodup ∧ p.edges ∈ A := by
  rw [exists_reach_iff_exists_walk hA]
  exact ⟨fun ⟨p, hp⟩ => let ⟨q, hq, hs⟩ := p.exists_nodup; ⟨q, hq, hA _ _ hs hp⟩,
    fun ⟨p, _, hp⟩ => ⟨p, hp⟩⟩

theorem exists_between_reach_iff_simple (K U : Set (V × V)) (Bs : Set (Set (V × V))) (s t : V) :
    (∃ F ∈ Between K U Bs, Reach F s t) ↔
      ∃ p : Walk s t, p.support.Nodup ∧ K ∪ p.edges ∈ Between K U Bs := by
  rw [exists_between_reach_iff_walk]
  refine ⟨fun ⟨p, _, hU, hB⟩ => ?_, fun ⟨p, _, hp⟩ => ⟨p, hp⟩⟩
  obtain ⟨q, hq, hs⟩ := p.exists_nodup
  have h := Set.union_subset_union_right K hs
  exact ⟨q, hq, Set.subset_union_left, h.trans hU, fun B hBs hBq => hB B hBs (hBq.trans h)⟩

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
also on acyclic networks (`splitPool_acyclic`). -/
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

end Cascade.Form.Graph.Certificates.CutsAndBundles
