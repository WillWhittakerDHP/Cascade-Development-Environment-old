import Cascade.FinHigraph
import Cascade.Language.Sandwich
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# One higraph for the certain and the possible routes of a resolved presentation

The certain routes of a structurally sound, resolved presentation are the routes of its least completion and the possible
ones those of its greatest (`Cascade.Language.Completions.sandwich`).  One higraph shows both.  Each referent is a blob
containing its leaves in the two completions, the edges are the connections of the completions, and one further blob
`known` contains the leaves of the least completion.  A route is possible iff a walk joins the interiors of the two
blobs, and certain iff such a walk starts inside `known` (`exists_higraph_routes`).

The higraph draws the two completions and has no orthogonal components; containment between referents, open interiors,
closed boundaries and exclusions appear only through the leaves and connections of the completions.  For unresolved
presentations no higraph gives the certain routes in this way, since no reachability does
(`Form.Pres.Open.Unresolved.no_single_reading`).  That obstruction lies in lists of several targets.  For one source and one
target the certain routes trivially are a relation; whether a higraph gives that relation is not settled here.
-/

set_option autoImplicit false

namespace Cascade.Form.Pres
open _root_.Form _root_.Form.Pres FinHigraph

/-- A walk of `1 … ℓ` edges from a blob strictly inside `X` where `start` holds to a blob strictly inside `Y`. -/
def BlobRoute {n : ℕ} (H : FinHigraph n) (start : Fin n → Prop) (X Y : Fin n) (ℓ : ℕ) : Prop :=
  ∃ x y k, start x ∧ H.SubPlus X x ∧ H.SubPlus Y y ∧ 1 ≤ k ∧ k ≤ ℓ ∧ H.Walk k x y

theorem exists_higraph_ans {P : Pres} (hs : P.struct = true) {G : Bool → Comp} (hG : ∀ c, P.Completes (G c)) :
    ∃ (n : ℕ) (H : FinHigraph n) (place : ℕ → Fin n) (known : Fin n), H.Acyclic ∧ ∀ S T ℓ,
      (P.Ans (G false) S T ℓ ↔ ∃ s ∈ S, ∃ t ∈ T, BlobRoute H (H.SubPlus known) (place s) (place t) ℓ) ∧
      ((∃ c, P.Ans (G c) S T ℓ) ↔ ∃ s ∈ S, ∃ t ∈ T, BlobRoute H (fun _ => True) (place s) (place t) ℓ) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, ∀ a ∈ P.refs ++ (G false).leaves ++ (G true).leaves, a < m + 1 :=
    ⟨_, fun a ha => Nat.lt_succ_of_le (List.le_sum_of_mem ha)⟩
  have hl : ∀ c, ∀ a ∈ (G c).leaves, a < m + 1 := by
    rintro (_ | _) a ha <;> exact hm a (by simp [ha])
  let B := Fin (m + 1) ⊕ (Bool × Fin (m + 1)) ⊕ Unit
  let e : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
  let Q : B → B → Prop := fun
    | .inl x, .inr (.inl (c, a)) => a.1 ∈ (G c).leaves ∧ P.den (G c) x a
    | .inr (.inr _), .inr (.inl (c, _)) => c = false
    | _, _ => False
  let R : B → B → Prop := fun
    | .inr (.inl (c, a)), .inr (.inl (d, b)) => c = d ∧ (a.1, b.1) ∈ (G c).E
    | _, _ => False
  let H : FinHigraph (Fintype.card B) :=
    ⟨fun i => (List.finRange _).filter fun j => Q (e i) (e j), fun _ _ => 0,
      (List.finRange _ ×ˢ List.finRange _).filter fun p => R (e p.1) (e p.2)⟩
  have hsub : ∀ i j, H.SubRel i j ↔ Q (e i) (e j) := fun i j => by simp [SubRel, H]
  have hedge : ∀ i j, (i, j) ∈ H.edge ↔ R (e i) (e j) := fun i j => by simp [H]
  have hplus : ∀ i j, H.SubPlus i j ↔ Q (e i) (e j) := fun i j => by
    refine ⟨fun h => ?_, fun h => .single ((hsub i j).2 h)⟩
    rcases Relation.TransGen.head'_iff.1 h with ⟨k, hk, hkj⟩
    rcases hkj.cases_head with rfl | ⟨l, hl, -⟩
    · exact (hsub _ _).1 hk
    · have h1 := (hsub _ _).1 hk
      have h2 := (hsub _ _).1 hl
      revert h1 h2
      rcases e i with _ | _ | _ <;> rcases e k with _ | _ | _ <;> rcases e l with _ | _ | _ <;> simp [Q]
  let leaf : Bool → Fin (m + 1) → Fin (Fintype.card B) := fun c a => e.symm (.inr (.inl (c, a)))
  let place : ℕ → Fin (Fintype.card B) := fun s =>
    if h : s < m + 1 then e.symm (.inl ⟨s, h⟩) else leaf true 0
  let known : Fin (Fintype.card B) := e.symm (.inr (.inr ()))
  have hplace : ∀ s i, H.SubPlus (place s) i ↔ ∃ c a, i = leaf c a ∧ a.1 ∈ (G c).leaves ∧ P.den (G c) s a := by
    intro s i
    obtain ⟨b, rfl⟩ := e.symm.surjective i
    rw [hplus]
    by_cases h : s < m + 1
    · simp only [place, leaf, h, dite_true, Equiv.apply_symm_apply, EmbeddingLike.apply_eq_iff_eq]
      rcases b with _ | ⟨c, a⟩ | _
      · exact ⟨False.elim, by rintro ⟨_, _, ⟨⟩, _⟩⟩
      · exact ⟨fun h => ⟨c, a, rfl, h⟩, by rintro ⟨_, _, ⟨⟩, h⟩; exact h⟩
      · exact ⟨False.elim, by rintro ⟨_, _, ⟨⟩, _⟩⟩
    · rcases b with _ | ⟨c, a⟩ | _ <;> simp only [place, leaf, h, Q, dite_false, Equiv.apply_symm_apply, false_iff] <;>
        rintro ⟨c', a', -, ha, o, ho, hx⟩ <;>
        exact h (hm s (by simp [(P.struct_up hs (P.mem_refs_of_isHolder ((hG c').own _ ha o ho).1) hx).1]))
  have hknown : ∀ c a, H.SubPlus known (leaf c a) ↔ c = false := fun c a => by simp [hplus, known, leaf, Q]
  have walk : ∀ {c k} {a b : ℕ} (w : _root_.Form.Walk (G c).E k a b) (ha : a < m + 1) (hb : b < m + 1),
      H.Walk k (leaf c ⟨a, ha⟩) (leaf c ⟨b, hb⟩) := by
    intro c k
    induction k with
    | zero => intro a b w ha hb; cases w; exact .nil _
    | succ k ih =>
      intro a b w ha hb
      obtain ⟨d, w', h⟩ := w.unsnoc
      exact .snoc (ih w' ha (hl c _ ((hG c).edges _ h).1)) ((hedge _ _).2 (by simp [leaf, R, h]))
  have unwalk : ∀ {k i j}, H.Walk k i j → ∀ c a, i = leaf c a → ∃ b, j = leaf c b ∧ _root_.Form.Walk (G c).E k a b := by
    intro k i j w
    induction w with
    | nil => exact fun c a h => ⟨a, h, .nil _⟩
    | @snoc _ _ y z _ h ih =>
      intro c a ha
      obtain ⟨b, rfl, w'⟩ := ih c a ha
      obtain ⟨z, rfl⟩ := e.symm.surjective z
      have h' := (hedge _ _).1 h
      rcases z with _ | ⟨d, b'⟩ | _ <;> simp only [leaf, R, Equiv.apply_symm_apply] at h'
      obtain ⟨rfl, h'⟩ := h'
      exact ⟨b', rfl, w'.snoc h'⟩
  have enter : ∀ {c S T ℓ}, P.Ans (G c) S T ℓ → ∃ s ∈ S, ∃ t ∈ T, ∃ a,
      BlobRoute H (· = leaf c a) (place s) (place t) ℓ := by
    intro c S T ℓ h
    obtain ⟨a, b, k, ⟨⟨s, hsS, hsa⟩, ha⟩, ⟨⟨t, htT, htb⟩, hb⟩, h1, h2, w⟩ := (P.RouteP_leaves (hG c)).1 h
    exact ⟨s, hsS, t, htT, ⟨a, hl c a ha⟩, _, _, k, rfl, (hplace _ _).2 ⟨c, _, rfl, ha, hsa⟩,
      (hplace _ _).2 ⟨c, ⟨b, hl c b hb⟩, rfl, hb, htb⟩, h1, h2, walk w _ _⟩
  have back : ∀ {start S T s t ℓ}, s ∈ S → t ∈ T → BlobRoute H start (place s) (place t) ℓ →
      ∃ c a, start (leaf c a) ∧ P.Ans (G c) S T ℓ := by
    rintro start S T s t ℓ hsS htT ⟨x, y, k, hx, hsx, hty, h1, h2, w⟩
    obtain ⟨c, a, rfl, -, hsa⟩ := (hplace _ _).1 hsx
    obtain ⟨b, rfl, w'⟩ := unwalk w c a rfl
    obtain ⟨d, b', hb, -, htb⟩ := (hplace _ _).1 hty
    simp only [leaf, EmbeddingLike.apply_eq_iff_eq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨c, a, hx, a, b, k, ⟨s, hsS, hsa⟩, ⟨t, htT, htb⟩, h1, h2, w'⟩
  refine ⟨_, H, place, known, fun x h => ?_, fun S T ℓ => ⟨⟨fun h => ?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · have := (hplus x x).1 h
    revert this
    rcases e x with _ | _ | _ <;> simp [Q]
  · obtain ⟨s, h1, t, h2, a, x, y, k, rfl, h⟩ := enter h
    exact ⟨s, h1, t, h2, _, y, k, (hknown _ _).2 rfl, h⟩
  · rintro ⟨s, h1, t, h2, h⟩
    obtain ⟨c, a, hc, h⟩ := back h1 h2 h
    exact (hknown c a).1 hc ▸ h
  · rintro ⟨c, h⟩
    obtain ⟨s, h1, t, h2, a, x, y, k, -, h⟩ := enter h
    exact ⟨s, h1, t, h2, x, y, k, trivial, h⟩
  · rintro ⟨s, h1, t, h2, h⟩
    obtain ⟨c, a, -, h⟩ := back h1 h2 h
    exact ⟨c, h⟩

theorem exists_higraph_routes {P : Pres} (hs : P.struct = true) (hr : P.resolved = true) :
    ∃ (n : ℕ) (H : FinHigraph n) (place : ℕ → Fin n) (known : Fin n), H.Acyclic ∧ ∀ S T ℓ,
      ((∀ G, P.Completes G → P.Ans G S T ℓ) ↔
        ∃ s ∈ S, ∃ t ∈ T, BlobRoute H (H.SubPlus known) (place s) (place t) ℓ) ∧
      ((∃ G, P.Completes G ∧ P.Ans G S T ℓ) ↔
        ∃ s ∈ S, ∃ t ∈ T, BlobRoute H (fun _ => True) (place s) (place t) ℓ) := by
  have hb := P.bot_completes hr
  obtain ⟨h1, h2⟩ := P.nonempty_iff.1 ⟨_, hb⟩
  obtain ⟨n, H, place, known, ha, h⟩ := exists_higraph_ans hs (G := fun c => bif c then P.top else P.bot)
    (by rintro (_ | _); exacts [hb, P.top_completes h1 h2])
  refine ⟨n, H, place, known, ha, fun S T ℓ => ?_⟩
  obtain ⟨hall, hex⟩ := Language.Completions.sandwich hs hr S T ℓ
  refine ⟨hall.trans (h S T ℓ).1, hex.trans (Iff.trans ⟨fun h => ⟨true, h⟩, ?_⟩ (h S T ℓ).2)⟩
  rintro ⟨_ | _, h⟩
  exacts [P.ans_top hb h, h]

end Cascade.Form.Pres
