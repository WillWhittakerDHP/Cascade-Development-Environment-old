import CascadeMemory.Abstraction.Bridges.LabelledQuotient
import CascadeMemory.Abstraction.Bridges.Examples.FiniteControls

/-!
# Limits of the quotient criterion for unmediated steps, and overlapping regions

1. In a partial order the unmediated steps of `<` are the covering pairs (`adjUnmediated_lt_iff_covBy`), that is, the
   arcs of the transitive reduction where there is one.
2. For the coarse edge to be a bridge, the block of `v` has to be connected too (the example `C5`).
3. Overlapping regions `ρ : V → β → Prop`:
   * an unmediated coarse step still gives an unmediated fine step if the regions cover `V`
     (`adjUnmediated_of_coarseO`), and need not if they do not (the example `O2`);
   * an unmediated fine step can become mediated even if every region is connected and the crossing is unique
     (the example `O1`, on the path 0—1—2);
   * it stays unmediated if `u` and `v` each lie in one region only and the regions reached from that of `u` by the
     other coarse steps are strongly connected (`coarseO_adjUnmediated_of_adjUnmediated`).
-/

namespace Cascade.Abstraction.Bridges

open Relation

universe u w
variable {V : Type u} {β : Type w}

/-! ## 1. Partial orders -/

theorem adjUnmediated_lt_iff_covBy {α : Type*} [PartialOrder α] (x y : α) :
    AdjUnmediated (· < ·) x y ↔ x ⋖ y := by
  rw [AdjUnmediated, mediated_iff_exists]
  constructor
  · rintro ⟨_, hxy, hm⟩
    exact ⟨hxy, fun ⦃c⦄ hxc hcy =>
      hm ⟨c, hxc.ne', hcy.ne, .single ⟨hxc, hxc.ne', hcy.ne⟩, hcy⟩⟩
  · rintro ⟨hxy, h⟩
    refine ⟨hxy.ne, hxy, ?_⟩
    rintro ⟨c, hcx, _, hxc, hcy'⟩
    have hle : ∀ z, ReflTransGen (StepIn (· < ·) (avoid x y)) x z → x ≤ z := by
      intro z hz
      induction hz with
      | refl => exact le_rfl
      | tail _ h ih => exact ih.trans h.1.le
    exact h (lt_of_le_of_ne (hle c hxc) (Ne.symm hcx)) hcy'

/-! ## 2. The block of `v` has to be connected
Edges 0—1, 0—2, 2—3; blocks {0}, {1,3}, {2}. Fine 0—1 bridge, unique crossing,
blocks {0} and {2} connected, block {1,3} (the block of `v`) disconnected, coarse triangle. -/

def G5 : SimpleGraph (Fin 4) :=
  finGraph {(0, 1), (1, 0), (0, 2), (2, 0), (2, 3), (3, 2)} (by decide) (by decide)

instance : DecidableRel G5.Adj := fun a b => by unfold G5; infer_instance

def f5 : Fin 4 → Fin 3 := fun i => if i = 0 then 0 else if i = 2 then 2 else 1

theorem C5_fine_bridge : G5.IsBridge s(0, 1) := by
  refine ((adjUnmediated_iff_isBridge _ _ _).1 ?_).2
  rw [adjUnmediated_iff_not_rtg_delArc]
  refine ⟨by decide, by decide,
    not_rtg_of_closed (fun z => z = 0 ∨ z = 2 ∨ z = 3) (Or.inl rfl) (by decide) ?_⟩
  have : ∀ a b : Fin 4, (a = 0 ∨ a = 2 ∨ a = 3) → DelArc G5.Adj 0 1 a b →
      (b = 0 ∨ b = 2 ∨ b = 3) := by decide
  exact this

theorem C5_unique : UniqueCrossing G5.Adj f5 0 1 := by decide

theorem C5_other_blocks : ∀ b, b ≠ f5 1 → BlockStrong G5.Adj f5 b := by
  intro b hb
  apply blockStrong_of_complete
  revert b
  decide

theorem C5_vblock_disconnected : ¬ BlockStrong G5.Adj f5 (f5 1) := by
  intro h
  refine not_rtg_of_closed (r := InBlock G5.Adj f5 1) (fun z => z = 1) rfl (by decide) ?_
    (h 1 3 (by decide) (by decide))
  have : ∀ a b : Fin 4, a = 1 → InBlock G5.Adj f5 1 a b → b = 1 := by decide
  exact this

theorem C5_coarse_not_bridge : ¬ (coarseGraph G5 f5).IsBridge s(f5 0, f5 1) := by
  intro hb
  have hA : (coarseGraph G5 f5).Adj (f5 0) (f5 1) := by decide
  have h := (adjUnmediated_iff_isBridge _ _ _).2 ⟨hA, hb⟩
  rw [adjUnmediated_iff_not_rtg_delArc] at h
  apply h.2.2
  have h1 : DelArc (coarseGraph G5 f5).Adj (f5 0) (f5 1) (f5 0) 2 := by decide
  have h2 : DelArc (coarseGraph G5 f5).Adj (f5 0) (f5 1) 2 (f5 1) := by decide
  exact (ReflTransGen.single h1).tail h2

/-! ## 3. Overlapping regions -/

/-- Coarse relation for a membership relation `ρ w b` ("`w` lies in region `b`"): transport of `R` along `ρ`
(`Organization.Correspondence.transR ρ R`) off the diagonal. -/
def CoarseO (R : V → V → Prop) (ρ : V → β → Prop) (b c : β) : Prop :=
  b ≠ c ∧ ∃ p q, ρ p b ∧ ρ q c ∧ R p q

def UniqueCrossingO (R : V → V → Prop) (ρ : V → β → Prop) (A B : β) (u v : V) : Prop :=
  ∀ p q, R p q → ρ p A → ρ q B → p = u ∧ q = v

def InRegion (R : V → V → Prop) (ρ : V → β → Prop) (b : β) (p q : V) : Prop :=
  R p q ∧ ρ p b ∧ ρ q b

def RegionStrong (R : V → V → Prop) (ρ : V → β → Prop) (b : β) : Prop :=
  ∀ p q, ρ p b → ρ q b → ReflTransGen (InRegion R ρ b) p q

theorem adjUnmediated_of_coarseO {R : V → V → Prop} {ρ : V → β → Prop} {u v : V} {A B : β}
    (hu : ρ u A) (hv : ρ v B) (hR : R u v) (huv : u ≠ v) (hcov : ∀ w, ∃ b, ρ w b)
    (hQ : AdjUnmediated (CoarseO R ρ) A B) (huniq : UniqueCrossingO R ρ A B u v) :
    AdjUnmediated R u v := by
  rw [adjUnmediated_iff_not_rtg_delArc] at hQ ⊢
  obtain ⟨_, _, hQ⟩ := hQ
  refine ⟨huv, hR, fun h => hQ ?_⟩
  have step : ∀ w q r r', DelArc R u v w q → ρ w r → ρ q r' →
      ReflTransGen (DelArc (CoarseO R ρ) A B) A r →
      ReflTransGen (DelArc (CoarseO R ρ) A B) A r' := by
    intro w q r r' hwq hr hr' hreach
    by_cases hrr : r = r'
    · exact hrr ▸ hreach
    · refine hreach.tail ⟨⟨hrr, w, q, hr, hr', hwq.1⟩, ?_⟩
      rintro ⟨e1, e2⟩
      subst e1; subst e2
      exact hwq.2 (huniq w q hwq.1 hr hr')
  have key : ∀ w, ReflTransGen (DelArc R u v) u w →
      w = u ∨ ∀ r, ρ w r → ReflTransGen (DelArc (CoarseO R ρ) A B) A r := by
    intro w hw
    induction hw with
    | refl => exact Or.inl rfl
    | @tail a c _ hac ih =>
      right
      intro r' hr'
      rcases ih with rfl | ih
      · exact step _ _ _ _ hac hu hr' .refl
      · obtain ⟨r, hr⟩ := hcov a
        exact step _ _ _ _ hac hr hr' (ih r hr)
  rcases key v h with h' | h'
  · exact absurd h'.symm huv
  · exact h' B hv

theorem rtg_inRegion_delArc {R : V → V → Prop} {ρ : V → β → Prop} {u v : V} {A B b : β}
    (hAB : A ≠ B) (hu1 : ∀ b, ρ u b → b = A) (hv1 : ∀ b, ρ v b → b = B) {p q : V}
    (h : ReflTransGen (InRegion R ρ b) p q) : ReflTransGen (DelArc R u v) p q :=
  ReflTransGen.mono (fun a c hac => ⟨hac.1, fun ⟨ha, hc⟩ => hAB (by
    subst ha; subst hc; exact (hu1 _ hac.2.1).symm.trans (hv1 _ hac.2.2))⟩) _ _ h

/-- Vertices other than `u` and `v` may lie in several regions. -/
theorem coarseO_adjUnmediated_of_adjUnmediated {R : V → V → Prop} {ρ : V → β → Prop}
    {u v : V} {A B : β}
    (hAB : A ≠ B) (hu : ρ u A) (hv : ρ v B)
    (hu1 : ∀ b, ρ u b → b = A) (hv1 : ∀ b, ρ v b → b = B)
    (hconn : ∀ b, ReflTransGen (DelArc (CoarseO R ρ) A B) A b → RegionStrong R ρ b)
    (h : AdjUnmediated R u v) : AdjUnmediated (CoarseO R ρ) A B := by
  rw [adjUnmediated_iff_not_rtg_delArc] at h ⊢
  obtain ⟨_, hR, h⟩ := h
  refine ⟨hAB, ⟨hAB, u, v, hu, hv, hR⟩, fun hq => h ?_⟩
  have key : ∀ b, ReflTransGen (DelArc (CoarseO R ρ) A B) A b →
      ∀ w, ρ w b → ReflTransGen (DelArc R u v) u w := by
    intro b hb
    induction hb with
    | refl =>
      intro w hw
      exact rtg_inRegion_delArc hAB hu1 hv1 (hconn _ .refl u w hu hw)
    | @tail b c hb hbc ih =>
      intro w hw
      have hc : ReflTransGen (DelArc (CoarseO R ρ) A B) A c := hb.tail hbc
      obtain ⟨⟨_, p, q, hp, hq, hpq⟩, hnot⟩ := hbc
      have h1 := ih p hp
      have h2 : DelArc R u v p q :=
        ⟨hpq, fun ⟨e1, e2⟩ => hnot ⟨by subst e1; exact hu1 _ hp, by subst e2; exact hv1 _ hq⟩⟩
      have h3 := rtg_inRegion_delArc hAB hu1 hv1 (hconn c hc q w hq hw)
      exact (h1.tail h2).trans h3
  exact key _ hq v hv

instance {V β : Type*} [Fintype V] [DecidableEq β] (R : V → V → Prop) [DecidableRel R]
    (ρ : V → β → Prop) [∀ v b, Decidable (ρ v b)] : DecidableRel (CoarseO R ρ) :=
  fun b c => by unfold CoarseO; infer_instance

theorem regionStrong_of_complete {R : V → V → Prop} {ρ : V → β → Prop} {b : β}
    (h : ∀ p q, ρ p b → ρ q b → p = q ∨ R p q) : RegionStrong R ρ b := by
  intro p q hp hq
  rcases h p q hp hq with rfl | h
  · exact .refl
  · exact .single ⟨h, hp, hq⟩

/-! ### O1. With overlap an unmediated step can become mediated.
Path 0—1—2 (`pathG`). Regions: 0 = {0}, 1 = {1,2}, 2 = {1}. Every region is connected
(region 1 by the edge 1—2, which is not the edge 0—1), the only arc from region 0 into
region 1 is 0→1, and 0—1 is a bridge; yet the coarse edge 0—1 is mediated by region 2,
because the single fine edge 0—1 witnesses both coarse edges 0—1 and 0—2. -/

def ρP : Fin 3 → Fin 3 → Prop :=
  fun v b => (v, b) ∈ ({(0, 0), (1, 1), (2, 1), (1, 2)} : Finset (Fin 3 × Fin 3))

instance : ∀ v b, Decidable (ρP v b) := fun v b => by unfold ρP; infer_instance


theorem O1_regions : ∀ b, RegionStrong pathG.Adj ρP b := by
  intro b
  apply regionStrong_of_complete
  revert b
  decide

theorem O1_unique : UniqueCrossingO pathG.Adj ρP 0 1 0 1 := by
  unfold UniqueCrossingO; decide

theorem O1_cover : ∀ w, ∃ b, ρP w b := by decide

theorem O1_coarse_mediated : ¬ AdjUnmediated (CoarseO pathG.Adj ρP) 0 1 := by
  rw [adjUnmediated_iff_not_rtg_delArc]
  rintro ⟨_, _, h⟩
  apply h
  have h1 : DelArc (CoarseO pathG.Adj ρP) 0 1 0 2 := by decide
  have h2 : DelArc (CoarseO pathG.Adj ρP) 0 1 2 1 := by decide
  exact (ReflTransGen.single h1).tail h2

/-- The endpoint `v = 1` lies in two regions; this is what `coarseO_adjUnmediated_of_adjUnmediated`
forbids. -/
theorem O1_v_in_two : ρP 1 1 ∧ ρP 1 2 := by decide

/-! ### O2. Without a cover, an unmediated coarse step does not make the fine step unmediated.
Triangle on Fin 3; regions 0 = {0}, 1 = {1}; vertex 2 in no region.  No edge of the triangle is unmediated
(`triangle_not_adjUnmediated`). -/

def ρN : Fin 3 → Fin 2 → Prop :=
  fun v b => (v, b) ∈ ({(0, 0), (1, 1)} : Finset (Fin 3 × Fin 2))

instance : ∀ v b, Decidable (ρN v b) := fun v b => by unfold ρN; infer_instance

theorem O2_coarse_unmediated : AdjUnmediated (CoarseO (⊤ : SimpleGraph (Fin 3)).Adj ρN) 0 1 := by
  rw [adjUnmediated_iff_not_rtg_delArc]
  refine ⟨by decide, by decide, not_rtg_of_closed (fun z => z = 0) rfl (by decide) ?_⟩
  have : ∀ a b : Fin 2, a = 0 →
      DelArc (CoarseO (⊤ : SimpleGraph (Fin 3)).Adj ρN) 0 1 a b → b = 0 := by decide
  exact this

theorem O2_unique : UniqueCrossingO (⊤ : SimpleGraph (Fin 3)).Adj ρN 0 1 0 1 := by
  unfold UniqueCrossingO; decide

theorem O2_regions : ∀ b, RegionStrong (⊤ : SimpleGraph (Fin 3)).Adj ρN b := by
  intro b
  apply regionStrong_of_complete
  revert b
  decide

end Cascade.Abstraction.Bridges
