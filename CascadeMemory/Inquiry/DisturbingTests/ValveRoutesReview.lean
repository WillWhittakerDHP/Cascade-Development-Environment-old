import CascadeMemory.Settling.Remedies.ChangingAccess
import CascadeMemory.Settling.Obstructions.Inseparability

/-!
# Checks on routes through valves

The first definitions repeat those of `ValveRoutes` word for word.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.ValveRoutesReview

open SimpleGraph (fromEdgeSet fromEdgeSet_mono reachable_fromEdgeSet_eq_reflTransGen_toRel)
open _root_.Inquiry.Resolution
open Settling Settling.Remedies
open BoundedDisturbance (Tree)

variable {V E : Type} {ends : E → Sym2 V} {A A' B : Set E} {a b u v w : V}

abbrev Route (ends : E → Sym2 V) (A : Set E) (u v : V) : Prop := (fromEdgeSet (ends '' A)).Reachable u v

theorem route_of_mem {e : E} (he : e ∈ A) (h : ends e = s(u, v)) : Route ends A u v := by
  rw [Route, reachable_fromEdgeSet_eq_reflTransGen_toRel]
  exact .single ⟨e, he, h⟩

theorem Route.mem {W : Set V} (h : Route ends A u v)
    (hW : ∀ e ∈ A, ∀ x y, ends e = s(x, y) → x ∈ W → y ∈ W) (hu : u ∈ W) : v ∈ W := by
  rw [Route, reachable_fromEdgeSet_eq_reflTransGen_toRel] at h
  induction h with
  | refl => exact hu
  | tail _ hbc ih =>
    obtain ⟨e, he, hp⟩ := hbc
    exact hW e he _ _ hp ih

def after (r x : Set E × Set E) : Set E := r.2 ∩ (r.1 \ x.2) ∪ x.1 \ (r.1 \ x.2)

def joined (ends : E → Sym2 V) (i : (Set E × Set E) × V × V) (x : Set E × Set E) : Prop :=
  Route ends (after i.1 x) i.2.1 i.2.2

def accessible (ends : E → Sym2 V) (s d : V) (q : Set E × Set (Set E × Set E)) : Set ((Set E × Set E) × V × V) :=
  {i | q.1 ⊆ i.1.1 ∧ ∀ x ∈ q.2, Route ends (after i.1 x) s d}

def SettleableUnderSupply {Y : Type} (R : Set E × Set E → Y → Prop) (ends : E → Sym2 V) (s d : V) (T : Set E) (n : ℕ)
    (Γ : Set (Set E × Set E)) : Prop :=
  SettleableFrom R (joined ends) (accessible ends s d) (fun q i o => (i.1.1, cell (joined ends) q.2 i o)) (T, Γ) n Γ

variable {s d : V} {r r₀ x x' : Set E × Set E} {T T' : Set E}
variable {Y : Type} {R : Set E × Set E → Y → Prop} {n : ℕ} {Γ Δ : Set (Set E × Set E)}

/-! ## Premises that can be dropped -/

theorem nonempty_of_tree {ι : Type} (σ : Tree ι Prop Y) : Nonempty Y := by
  induction σ with
  | done y => exact ⟨y⟩
  | ask i k ih => exact ih True

theorem mem_mentionSome (h : SettleableUnderSupply R ends s d T n Γ) (hΔ : Δ ⊆ Γ)
    (hs : Inseparable (joined ends) (accessible ends s d (T, Δ)) Δ) : Δ ∈ mentionSome R := by
  obtain ⟨σ, hw, hσ⟩ := h
  have := nonempty_of_tree σ
  obtain rfl | ⟨x, hx⟩ := Δ.eq_empty_or_nonempty
  · exact ⟨Classical.arbitrary Y, fun _ h => h.elim⟩
  induction σ generalizing T Γ n with
  | done y => exact ⟨y, fun z hz => hσ z (hΔ hz)⟩
  | ask i k ih =>
    cases n with
    | zero => exact hw.elim
    | succ n =>
      have hi : i ∈ accessible ends s d (T, Δ) := ⟨hw.1.1, fun z hz => hw.1.2 z (hΔ hz)⟩
      exact ih (joined ends i x) (Γ := cell (joined ends) Γ i (joined ends i x))
        (fun z hz => ⟨hΔ hz, hs i hi z hz x hx⟩)
        (fun j hj => hs j ⟨hw.1.1.trans hj.1, hj.2⟩) (hw.2 _) (hσ _)

theorem mono (hT : T ⊆ T') (hΔ : Δ ⊆ Γ) (h : SettleableUnderSupply R ends s d T' n Γ) :
    SettleableUnderSupply R ends s d T n Δ := by
  obtain ⟨σ, hw, hs⟩ := h
  exact ⟨σ, Tree.WithinFrom.mono (Q := (Set E × Set (Set E × Set E))ᵒᵈ) (acc := accessible ends s d)
    (next := fun q i o => (i.1.1, cell (joined ends) q.2 i o))
    (fun q q' h _ hi => by
      have h : q'.1 ⊆ q.1 ∧ q'.2 ⊆ q.2 := h
      exact ⟨h.1.trans hi.1, fun x hx => hi.2 x (h.2 hx)⟩)
    (fun i o q q' h => by
      have h : q'.1 ⊆ q.1 ∧ q'.2 ⊆ q.2 := h
      exact show i.1.1 ⊆ i.1.1 ∧ cell (joined ends) q'.2 i o ⊆ cell (joined ends) q.2 i o from
        ⟨subset_rfl, fun _ hx => ⟨h.2 hx.1, hx.2⟩⟩)
    (show T ⊆ T' ∧ Δ ⊆ Γ from ⟨hT, hΔ⟩) hw, settles_mono R _ σ hΔ hs⟩

theorem finite_of_order {order : Set E × Set E → List E} (ho : ∀ r e, e ∈ order r ↔ e ∈ r.1) : Finite E :=
  Set.finite_univ_iff.1 ((List.finite_toSet (order (Set.univ, ∅))).subset fun e _ => (ho _ e).2 trivial)

theorem pair_settleable_one (hx : ∃ y, R x y) (hx' : ∃ y, R x' y) {p q : V} (hT : T ⊆ r.1)
    (h1 : Route ends (after r x) s d) (h2 : Route ends (after r x') s d)
    (hne : ¬ (Route ends (after r x) p q ↔ Route ends (after r x') p q)) :
    SettleableUnderSupply R ends s d T 1 {x, x'} := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨y', hy'⟩ := hx'
  classical
  refine ⟨.ask (r, p, q) fun o => .done (if joined ends (r, p, q) x = o then y else y'),
    ⟨⟨hT, by rintro _ (rfl | rfl); exacts [h1, h2]⟩, fun _ => trivial⟩, ?_⟩
  rintro o _ ⟨rfl | rfl, h⟩
  · simpa [h] using hy
  · have : joined ends (r, p, q) x ≠ o := fun ho => hne (iff_of_eq (ho.trans h.symm))
    simpa [this] using hy'

theorem before_settled_stuck_known {Q : Set E → Prop} (T : Set E) (x : Set E × Set E)
    (h : ∀ x', x'.2 = x.2 → (∀ r, T ⊆ r.1 → after r x' = after r x) → (Q x'.1 ↔ Q x.1)) :
    Q (after (T, ∅) x) ∨ ¬ Q (after (T, Set.univ) x) := by
  have aa {r₀ r : Set E × Set E} (h : r₀.1 ⊆ r.1) : after r (after r₀ x, x.2) = after r x := by
    ext e
    have := @h e
    simp only [after, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  by_cases hx : Q x.1
  · exact .inl ((h (after (T, ∅) x, x.2) rfl fun _ hr => aa hr).2 hx)
  · exact .inr fun h' => hx ((h (after (T, Set.univ) x, x.2) rfl fun _ hr => aa hr).1 h')

/-! ## A ring main whose valve `1` does not answer -/

def ring : Fin 4 → Sym2 (Fin 4) := ![s(0, 1), s(1, 2), s(0, 3), s(3, 2)]

/-- The main and the branch valve `2` are open at the start and `3` is shut.  The valve `3` answers, `2` is out of
reach, `1` is stuck, and `0` is stuck if `m`. -/
def case (m : Bool) : Set (Fin 4) × Set (Fin 4) := ({0, 1, 2}, {e | e = 1 ∨ e = 2 ∨ e = 0 ∧ m = true})

theorem main_not_settleable_of_one_stuck {T : Set (Fin 4)} (n : ℕ) :
    ¬ SettleableUnderSupply (fun x (y : Prop) => y ↔ 0 ∈ x.2) ring 0 2 T n {x | ∃ m, x = case m} := by
  intro h
  obtain ⟨y, hy⟩ := mem_mentionSome h subset_rfl fun i hi => by
    have h1 (m : Bool) : (1 : Fin 4) ∈ after i.1 (case m) := by simp [after, case]
    have h2 (m : Bool) : (2 : Fin 4) ∈ after i.1 (case m) := by simp [after, case]
    have h3 (m : Bool) : (3 : Fin 4) ∈ after i.1 (case m) ↔ 3 ∈ i.1.1 ∧ 3 ∈ i.1.2 := by
      simp [after, case, and_comm]
    have h0 : (0 : Fin 4) ∈ after i.1 (case true) := by simp [after, case]
    have same : joined ring i (case true) = joined ring i (case false) := by
      by_cases h0' : (0 : Fin 4) ∈ after i.1 (case false)
      · have : after i.1 (case true) = after i.1 (case false) := by
          ext e
          fin_cases e
          · exact iff_of_true h0 h0'
          · exact iff_of_true (h1 _) (h1 _)
          · exact iff_of_true (h2 _) (h2 _)
          · exact (h3 _).trans (h3 _).symm
        simp only [joined, this]
      · have h3' : (3 : Fin 4) ∈ after i.1 (case false) := by
          by_contra h3'
          have := Route.mem (W := {0, 3}) (hi.2 _ ⟨false, rfl⟩) (by
            intro e he p q hpq hp
            fin_cases e
            · exact (h0' he).elim
            · rcases Sym2.eq_iff.1 (show s((1 : Fin 4), 2) = s(p, q) from hpq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                simp at hp
            · rcases Sym2.eq_iff.1 (show s((0 : Fin 4), 3) = s(p, q) from hpq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
            · exact (h3' he).elim) (by simp)
          simp at this
        have all (m : Bool) (v : Fin 4) : Route ring (after i.1 (case m)) 0 v := by
          have r2 : Route ring (after i.1 (case m)) 0 3 := route_of_mem (h2 m) rfl
          have r3 : Route ring (after i.1 (case m)) 3 2 := route_of_mem ((h3 m).2 ((h3 _).1 h3')) rfl
          have r1 : Route ring (after i.1 (case m)) 1 2 := route_of_mem (h1 m) rfl
          fin_cases v
          exacts [.refl _, (r2.trans r3).trans r1.symm, r2.trans r3, r2]
        exact propext (iff_of_true ((all _ _).symm.trans (all _ _)) ((all _ _).symm.trans (all _ _)))
    rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩
    cases m <;> cases m'
    exacts [rfl, same.symm, same, rfl]
  have ht := hy _ ⟨true, rfl⟩
  have hf := hy _ ⟨false, rfl⟩
  simp [case] at ht hf
  exact hf ht

/-! ## The condition on parts is not sufficient although the outlet is supplied at the start in every case -/

def three : Fin 3 → Sym2 (Fin 3) := ![s(0, 1), s(0, 1), s(0, 2)]

theorem route_three (C : Set (Fin 3)) : Route three C 0 1 ↔ 0 ∈ C ∨ 1 ∈ C := by
  constructor
  · intro h
    by_contra! hn
    have := Route.mem (W := {0, 2}) h (by
      intro e he p q hpq hp
      fin_cases e
      · exact (hn.1 he).elim
      · exact (hn.2 he).elim
      · rcases Sym2.eq_iff.1 (show s((0 : Fin 3), 2) = s(p, q) from hpq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
      (by simp)
    simp at this
  · rintro (h | h)
    exacts [route_of_mem h rfl, route_of_mem h rfl]

theorem image_three {C D : Set (Fin 3)} (hC : 0 ∈ C ∨ 1 ∈ C) (hD : 0 ∈ D ∨ 1 ∈ D) (h : 2 ∈ C ↔ 2 ∈ D) :
    three '' C = three '' D := by
  have key {C D : Set (Fin 3)} (hD : 0 ∈ D ∨ 1 ∈ D) (h : 2 ∈ C → 2 ∈ D) : three '' C ⊆ three '' D := by
    rintro _ ⟨e, he, rfl⟩
    fin_cases e
    · exact hD.elim (fun h => ⟨0, h, rfl⟩) fun h => ⟨1, h, rfl⟩
    · exact hD.elim (fun h => ⟨0, h, rfl⟩) fun h => ⟨1, h, rfl⟩
    · exact ⟨2, h he, rfl⟩
  exact (key hD h.1).antisymm (key hC h.2)

def fam : Set (Set (Fin 3) × Set (Fin 3)) := {({0, 1, 2}, ∅), ({0, 2}, ∅), ({1, 2}, ∅)}

theorem fam_supplied : ∀ x ∈ fam, Route three x.1 0 2 := by
  rintro _ (rfl | rfl | rfl) <;> exact route_of_mem (e := 2) (by simp) rfl

theorem fam_parts (Δ : Set (Set (Fin 3) × Set (Fin 3))) (hΔ : Δ ⊆ fam) (hne : Δ.Nonempty)
    (hs : Inseparable (joined three) (accessible three 0 2 (∅, Δ)) Δ) : Δ ∈ mentionSome Eq := by
  obtain ⟨z, hz⟩ := hne
  have t (j : Fin 3) (hj : j ≠ 2) := hs ((({j}, ∅) : Set (Fin 3) × Set (Fin 3)), 0, 1) ⟨Set.empty_subset _, fun x hx =>
    route_of_mem (e := 2) (by rcases hΔ hx with rfl | rfl | rfl <;> simp [after, hj.symm]) rfl⟩
  have t0 := t 0 (by decide)
  have t1 := t 1 (by decide)
  simp only [joined, route_three] at t0 t1
  refine ⟨z, fun x hx => ?_⟩
  have h0 := t0 x hx z hz
  have h1 := t1 x hx z hz
  rcases hΔ hx with rfl | rfl | rfl <;> rcases hΔ hz with rfl | rfl | rfl <;>
    first | rfl | simp [after] at h0; done | simp [after] at h1; done

theorem fam_not_settleable (n : ℕ) : ¬ SettleableUnderSupply Eq three 0 2 ∅ n fam := by
  have n1 : (({0, 1, 2}, ∅) : Set (Fin 3) × Set (Fin 3)) ≠ ({0, 2}, ∅) := fun h => by
    have := (Set.ext_iff.1 (congrArg Prod.fst h) 1).1 (by simp)
    simp at this
  have n0 : (({0, 1, 2}, ∅) : Set (Fin 3) × Set (Fin 3)) ≠ ({1, 2}, ∅) := fun h => by
    have := (Set.ext_iff.1 (congrArg Prod.fst h) 0).1 (by simp)
    simp at this
  -- once a valve is commanded, two cases that differ only in it stand alike
  have lost {T : Set (Fin 3)} {n : ℕ} {Γ : Set (Set (Fin 3) × Set (Fin 3))} {x x' : Set (Fin 3) × Set (Fin 3)}
      (h : SettleableUnderSupply Eq three 0 2 T n Γ) (hx : x ∈ Γ) (hx' : x' ∈ Γ) (hne : x ≠ x')
      (ha : ∀ r : Set (Fin 3) × Set (Fin 3), T ⊆ r.1 → after r x = after r x') : False := by
    obtain ⟨y, hy⟩ := mem_mentionSome h (Δ := {x, x'}) (by rintro _ (rfl | rfl) <;> assumption) fun i hi => by
      have e : joined three i x = joined three i x' := by simp only [joined, ha _ hi.1]
      rintro _ (rfl | rfl) _ (rfl | rfl)
      exacts [rfl, e, e.symm, rfl]
    exact hne ((hy _ (.inl rfl)).trans (hy _ (.inr rfl)).symm)
  have eq0 (r : Set (Fin 3) × Set (Fin 3)) (h : 0 ∈ r.1) : after r ({0, 1, 2}, ∅) = after r ({1, 2}, ∅) := by
    ext e
    by_cases he : e = 0
    · subst he; simp [after, h]
    · simp [after, he]
  have eq1 (r : Set (Fin 3) × Set (Fin 3)) (h : 1 ∈ r.1) : after r ({0, 1, 2}, ∅) = after r ({0, 2}, ∅) := by
    ext e
    by_cases he : e = 1
    · subst he; simp [after, h]
    · simp [after, he]
  rintro ⟨σ, hw, hs⟩
  generalize (∅ : Set (Fin 3)) = T at hw
  induction σ generalizing T n with
  | done y => exact n1 ((hs _ (.inl rfl)).trans (hs _ (.inr (.inl rfl))).symm)
  | ask i k ih =>
    cases n with
    | zero => exact hw
    | succ n =>
      have sub (o : Prop) : SettleableUnderSupply Eq three 0 2 i.1.1 n (cell (joined three) fam i o) :=
        ⟨k o, hw.2 o, hs o⟩
      by_cases h0 : 0 ∈ i.1.1
      · exact lost (sub (joined three i ({0, 1, 2}, ∅))) ⟨.inl rfl, rfl⟩
          ⟨.inr (.inr rfl), by simp only [joined, eq0 _ h0]⟩ n0 fun r hr => eq0 r (hr h0)
      by_cases h1 : 1 ∈ i.1.1
      · exact lost (sub (joined three i ({0, 1, 2}, ∅))) ⟨.inl rfl, rfl⟩
          ⟨.inr (.inl rfl), by simp only [joined, eq1 _ h1]⟩ n1 fun r hr => eq1 r (hr h1)
      have hc : cell (joined three) fam i (joined three i ({0, 1, 2}, ∅)) = fam := by
        refine Set.Subset.antisymm (fun _ h => h.1) fun x hx => ⟨hx, ?_⟩
        have : three '' after i.1 x = three '' after i.1 ({0, 1, 2}, ∅) := by
          refine image_three ?_ ?_ ?_ <;> rcases hx with rfl | rfl | rfl <;> simp [after, h0, h1]
        simp only [joined, Route, this]
      have hw' := hw.2 (joined three i ({0, 1, 2}, ∅))
      have hs' := hs (joined three i ({0, 1, 2}, ∅))
      have hs'' : settles Eq (joined three) (k (joined three i ({0, 1, 2}, ∅))) fam := by
        simpa only [hc] using (show settles Eq (joined three) (k (joined three i ({0, 1, 2}, ∅)))
          (cell (joined three) fam i (joined three i ({0, 1, 2}, ∅))) from hs')
      exact ih _ _ hs'' i.1.1 (by simpa only [hc] using hw')

end Cascade.Inquiry.DisturbingTests.ValveRoutesReview
