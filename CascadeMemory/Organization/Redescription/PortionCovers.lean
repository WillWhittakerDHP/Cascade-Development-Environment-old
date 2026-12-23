import CascadeMemory.Organization.Redescription.LeafSplit

/-!
# Claims carried by a projection of leaves

A projection of the leaves of one completion onto those of another carries every claim of the portion language, with
features and incidence, when it respects the named referents and the connections, and every connection into a leaf
lifts to one into each of its copies.  `LeafSplit.relabel_holds` is the case of the identity, `LeafSplit.clone_holds`
the case of the portions split off one leaf.  Route answers alone need only that walks lift
(`ans_iff_of_walk_lift`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Redescription
open _root_.Form _root_.Form.Pres
open _root_.Cascade.Form.LeafClaim.PortionFormulas (LF QF LVal)

theorem ans_iff_of_walk_lift (P : Pres) {H G : Comp} (p : Nat → Nat)
    (hom : ∀ e ∈ H.E, (p e.1, p e.2) ∈ G.E)
    (own : ∀ e ∈ H.E, H.owner e.1 = G.owner (p e.1) ∧ H.owner e.2 = G.owner (p e.2))
    (lift : ∀ k a c, 1 ≤ k → Walk G.E k a c → ∃ b d, p b = a ∧ p d = c ∧ Walk H.E k b d)
    (S T : List Nat) (n : Nat) : P.Ans H S T n ↔ P.Ans G S T n := by
  have ends {k b d} (h1 : 1 ≤ k) (w : Walk H.E k b d) :
      H.owner b = G.owner (p b) ∧ H.owner d = G.owner (p d) :=
    let ⟨⟨_, hb⟩, ⟨_, hd⟩⟩ := walk_ends w h1
    ⟨(own _ hb).1, (own _ hd).2⟩
  unfold Pres.Ans RouteP Pres.den
  constructor
  · rintro ⟨b, d, k, hb, hd, h1, h2, w⟩
    rw [(ends h1 w).1] at hb
    rw [(ends h1 w).2] at hd
    exact ⟨p b, p d, k, hb, hd, h1, h2, w.map p hom⟩
  · rintro ⟨a, c, k, ha, hc, h1, h2, w⟩
    obtain ⟨b, d, rfl, rfl, w'⟩ := lift k a c h1 w
    rw [← (ends h1 w').1] at ha
    rw [← (ends h1 w').2] at hc
    exact ⟨b, d, k, ha, hc, h1, h2, w'⟩

/-- `p` projects the leaves of `H` onto those of `G`, respecting the leaves of the referents in `V` and the
connections, and every connection into `p b` lifts to a connection into `b`. -/
structure PortionCover (P Pc : Pres) (V : List Nat) (H G : Comp) (p : Nat → Nat) : Prop where
  edges : ∀ e ∈ H.E, e.1 ∈ H.leaves ∧ e.2 ∈ H.leaves
  into : ∀ b ∈ H.leaves, p b ∈ G.leaves
  onto : ∀ a ∈ G.leaves, ∃ b ∈ H.leaves, p b = a
  den : ∀ x ∈ V, ∀ b ∈ H.leaves, P.den H x b ↔ Pc.den G x (p b)
  hom : ∀ e ∈ H.E, (p e.1, p e.2) ∈ G.E
  back : ∀ b ∈ H.leaves, ∀ a, (a, p b) ∈ G.E → ∃ b', p b' = a ∧ (b', b) ∈ H.E

namespace PortionCover
variable {P Pc : Pres} {V : List Nat} {H G : Comp} {p : Nat → Nat}

theorem walk (C : PortionCover P Pc V H G p) : ∀ {k a} {b : Nat}, b ∈ H.leaves → Walk G.E k a (p b) →
    ∃ b' ∈ H.leaves, p b' = a ∧ Walk H.E k b' b
  | 0, _, b, hb, w => by cases w; exact ⟨b, hb, rfl, .nil b⟩
  | k + 1, a, b, hb, w => by
    obtain ⟨m, w', he⟩ := w.unsnoc
    obtain ⟨m', rfl, he'⟩ := C.back b hb m he
    obtain ⟨b', hb', h, w''⟩ := C.walk (C.edges _ he').1 w'
    exact ⟨b', hb', h, w''.snoc he'⟩

theorem portion_holds (C : PortionCover P Pc V H G p) (w : LVal) {b : Nat} (hb : b ∈ H.leaves) :
    ∀ t : LF, (∀ x ∈ t.names, x ∈ V) → (t.holds P H (fun f b => w f (p b)) b ↔ t.holds Pc G w (p b))
  | .tt, _ | .ff, _ | .feat _, _ => Iff.rfl
  | .under x, hn => C.den x (hn x (by simp [LF.names])) b hb
  | .inFrom x, hn => by
    have hx := hn x (by simp [LF.names])
    constructor
    · rintro ⟨e, he, hd, rfl⟩
      exact ⟨_, C.hom e he, (C.den x hx _ (C.edges e he).1).1 hd, rfl⟩
    · rintro ⟨⟨a, _⟩, he, hd, rfl⟩
      obtain ⟨b', rfl, he'⟩ := C.back b hb a he
      exact ⟨_, he', (C.den x hx _ (C.edges _ he').1).2 hd, rfl⟩
  | .not s, hn => not_congr (C.portion_holds w hb s hn)
  | .and s t, hn => and_congr (C.portion_holds w hb s fun x h => hn x (by simp [LF.names, h]))
      (C.portion_holds w hb t fun x h => hn x (by simp [LF.names, h]))
  | .or s t, hn => or_congr (C.portion_holds w hb s fun x h => hn x (by simp [LF.names, h]))
      (C.portion_holds w hb t fun x h => hn x (by simp [LF.names, h]))

theorem holds (C : PortionCover P Pc V H G p) (hG : ∀ e ∈ G.E, e.1 ∈ G.leaves ∧ e.2 ∈ G.leaves) (w : LVal) :
    ∀ t : QF, (∀ x ∈ t.names, x ∈ V) → (t.holds P H (fun f b => w f (p b)) ↔ t.holds Pc G w)
  | .tt, _ | .ff, _ => Iff.rfl
  | .route S T n, hn => by
    have hS : ∀ x ∈ S, x ∈ V := fun x h => hn x (by simp [QF.names, h])
    have hT : ∀ x ∈ T, x ∈ V := fun x h => hn x (by simp [QF.names, h])
    simp only [QF.holds, Pres.Ans]
    rw [RouteP.restrict C.edges, RouteP.restrict hG]
    constructor
    · exact RouteP.map p C.hom (fun b ⟨⟨x, hx, hd⟩, hb⟩ => ⟨⟨x, hx, (C.den x (hS x hx) b hb).1 hd⟩, C.into b hb⟩)
        (fun b ⟨⟨x, hx, hd⟩, hb⟩ => ⟨⟨x, hx, (C.den x (hT x hx) b hb).1 hd⟩, C.into b hb⟩)
    · rintro ⟨a, c, k, ⟨⟨x, hx, hdx⟩, -⟩, ⟨⟨y, hy, hdy⟩, hc⟩, h1, h2, wk⟩
      obtain ⟨d, hd, rfl⟩ := C.onto c hc
      obtain ⟨b, hb, rfl, wk'⟩ := C.walk hd wk
      exact ⟨b, d, k, ⟨⟨x, hx, (C.den x (hS x hx) b hb).2 hdx⟩, hb⟩,
        ⟨⟨y, hy, (C.den y (hT y hy) d hd).2 hdy⟩, hd⟩, h1, h2, wk'⟩
  | .ex x, hn => by
    have hx := hn x (by simp [QF.names])
    constructor
    · rintro ⟨b, hb, hd⟩; exact ⟨_, C.into b hb, (C.den x hx b hb).1 hd⟩
    · rintro ⟨a, ha, hd⟩
      obtain ⟨b, hb, rfl⟩ := C.onto a ha
      exact ⟨b, hb, (C.den x hx b hb).2 hd⟩
  | .exs x t, hn => by
    have hx := hn x (by simp [QF.names])
    have ht : ∀ y ∈ t.names, y ∈ V := fun y h => hn y (by simp [QF.names, h])
    constructor
    · rintro ⟨b, hb, hd, h⟩; exact ⟨_, C.into b hb, (C.den x hx b hb).1 hd, (C.portion_holds w hb t ht).1 h⟩
    · rintro ⟨a, ha, hd, h⟩
      obtain ⟨b, hb, rfl⟩ := C.onto a ha
      exact ⟨b, hb, (C.den x hx b hb).2 hd, (C.portion_holds w hb t ht).2 h⟩
  | .alls x t, hn => by
    have hx := hn x (by simp [QF.names])
    have ht : ∀ y ∈ t.names, y ∈ V := fun y h => hn y (by simp [QF.names, h])
    constructor
    · intro h a ha hd
      obtain ⟨b, hb, rfl⟩ := C.onto a ha
      exact (C.portion_holds w hb t ht).1 (h b hb ((C.den x hx b hb).2 hd))
    · intro h b hb hd
      exact (C.portion_holds w hb t ht).2 (h _ (C.into b hb) ((C.den x hx b hb).1 hd))
  | .not s, hn => not_congr (C.holds hG w s hn)
  | .and s t, hn => and_congr (C.holds hG w s fun x h => hn x (by simp [QF.names, h]))
      (C.holds hG w t fun x h => hn x (by simp [QF.names, h]))
  | .or s t, hn => or_congr (C.holds hG w s fun x h => hn x (by simp [QF.names, h]))
      (C.holds hG w t fun x h => hn x (by simp [QF.names, h]))

end PortionCover
end Cascade.Organization.Redescription
