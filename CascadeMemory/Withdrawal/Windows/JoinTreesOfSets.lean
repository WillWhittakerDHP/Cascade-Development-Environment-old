import CascadeMemory.Withdrawal.Windows.JointField
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Join trees with sets of tuples

A finite tree `G` whose nodes carry schemas `S` with running intersection and sets `R` of tuples `K → V` that depend on
the schemas only.  `K` and `V` may be infinite.  The semijoin pass towards a node leaves there exactly the tuples that
agree on its schema with a member of the full join (`survives_iff`).

Let every window read only the schema of one node, and let the relation of a node be all tuples that its enforced windows
allow.  The pass then leaves at any node the tuples that agree on its schema with a member of `J(D)`
(`survives_iff_mem_J`).  Withdrawing windows only enlarges relations, up to all tuples at a node with no enforced window:
the tree, the schemas and running intersection are those with nothing withdrawn, so one tree whose schemas contain all
window scopes and the coordinates asked about serves every `D`.  For finite `V` and finite lists of tuples this is
`Cascade.JoinTree.exists_relations`, also with several windows at a node; `Relaxation.exact_at_withdrawn` has one window
at each node.

A node can instead be deleted by joining its other neighbours to one of them, `m` (`rehang`).  This keeps running
intersection iff `m` has every coordinate that two of the others share (`running_rehang_iff`).  At the centre of
`Relaxation.Scheme.star` no choice of `m` does.  Other notions of acyclicity are kept when hyperedges are deleted.  A tree
with running intersection in which some schema contains each hyperedge is also one for fewer hyperedges, so treewidth
does not grow; and the incidence graph of fewer hyperedges is a subgraph, so it has no cycle if the first had none
(`SimpleGraph.IsAcyclic.anti`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Windows.JoinTreesOfSets

open SimpleGraph

variable {N K V : Type} {G : SimpleGraph N} {S : N → Set K}

/-- Running intersection: for every coordinate, the nodes whose schemas contain it are connected in `G`. -/
def Running (G : SimpleGraph N) (S : N → Set K) : Prop := ∀ k, (G.induce {n | k ∈ S n}).Preconnected

/-- The tuples that survive at a node the semijoin pass towards `p`: those of its relation that agree, on the shared
coordinates, with a survivor at each neighbour farther from `p`. -/
inductive Survives (G : SimpleGraph N) (S : N → Set K) (R : N → Set (K → V)) (p : N) : N → (K → V) → Prop
  | mk {a : N} {t : K → V} (f : N → K → V) (ht : t ∈ R a)
      (hf : ∀ c, G.Adj a c → G.dist p a < G.dist p c → Survives G S R p c (f c))
      (h : ∀ c, G.Adj a c → G.dist p a < G.dist p c → ∀ k ∈ S a, k ∈ S c → f c k = t k) : Survives G S R p a t

theorem survives_iff [Finite N] (hG : G.IsTree) (hS : Running G S) {R : N → Set (K → V)}
    (hR : ∀ n x y, (∀ k ∈ S n, x k = y k) → x ∈ R n → y ∈ R n) {p : N} {t : K → V} :
    Survives G S R p p t ↔ ∃ u, (∀ n, u ∈ R n) ∧ ∀ k ∈ S p, u k = t k := by
  classical
  constructor
  · intro ht
    have next a t : ∃ f : N → K → V, Survives G S R p a t → ∀ c, G.Adj a c → G.dist p a < G.dist p c →
        Survives G S R p c (f c) ∧ ∀ k ∈ S a, k ∈ S c → f c k = t k := by
      by_cases h : Survives G S R p a t
      · obtain ⟨f, _, hf, h⟩ := h
        exact ⟨f, fun _ c h1 h2 => ⟨hf c h1 h2, h c h1 h2⟩⟩
      · exact ⟨fun _ => t, fun h' => absurd h' h⟩
    choose f hf using next
    choose q hq using fun c => hG.1.exists_walk_length_eq_dist p c
    let par c := (q c).penultimate
    have hpar {a c} (h : G.Adj a c) (hlt : G.dist p a < G.dist p c) : par c = a := by
      have hd := hG.dist_eq_dist_add_one_of_adj p h
      have hw : ((q a).concat h).IsPath := Walk.isPath_of_length_eq_dist _ (by rw [Walk.length_concat, hq]; omega)
      have := (hG.2.subsingleton_path p c).elim ⟨_, Walk.isPath_of_length_eq_dist _ (hq c)⟩ ⟨_, hw⟩
      simp only [par, Subtype.mk.inj this, Walk.penultimate_concat]
    -- one tuple for each node, chosen outwards from `p`
    let s' : ℕ → N → K → V := fun m => m.rec (fun _ => t) fun _ s c => f (par c) (s (par c)) c
    let s c := s' (G.dist p c) c
    have step {a c} (h : G.Adj a c) (hlt : G.dist p a < G.dist p c) : s c = f a (s a) c := by
      have hd : G.dist p c = G.dist p a + 1 := by have := hG.dist_eq_dist_add_one_of_adj p h; omega
      simp only [s, hd, s', hpar h hlt]
    have surv : ∀ m c, G.dist p c = m → Survives G S R p c (s c) := by
      intro m
      induction m with
      | zero =>
        intro c hc
        obtain rfl := hG.1.dist_eq_zero_iff.1 hc
        simpa [s, s'] using ht
      | succ m ih =>
        intro c hc
        have hn : ¬ (q c).Nil := fun h => by have := hq c; rw [Walk.nil_iff_length_eq.1 h] at this; omega
        have h : G.Adj (par c) c := (q c).adj_penultimate hn
        have hd : G.dist p (par c) < G.dist p c := by
          have := G.dist_le (q c).dropLast
          simp only [Walk.dropLast, Walk.take_length, hq] at this
          simp only [par, Walk.penultimate] at *
          omega
        exact step h hd ▸ (hf _ _ (ih _ (by have := hG.dist_eq_dist_add_one_of_adj p h; omega)) c h hd).1
    have edge {a c} (h : G.Adj a c) {k} (ha : k ∈ S a) (hc : k ∈ S c) : s a k = s c k := by
      rcases (hG.dist_ne_of_adj p h).lt_or_gt with hd | hd
      · exact step h hd ▸ ((hf _ _ (surv _ a rfl) c h hd).2 k ha hc).symm
      · exact step h.symm hd ▸ (hf _ _ (surv _ c rfl) a h.symm hd).2 k hc ha
    have glue k (a c : {n | k ∈ S n}) : s a k = s c k := by
      obtain ⟨w⟩ := hS k a c
      induction w with
      | nil => rfl
      | @cons a c _ h _ ih => exact (edge h a.2 c.2).trans ih
    let u k := if h : ∃ n, k ∈ S n then s h.choose k else t k
    have hu n k (hk : k ∈ S n) : u k = s n k := by
      have h : ∃ n, k ∈ S n := ⟨n, hk⟩
      simp only [u, dif_pos h]
      exact glue k ⟨_, h.choose_spec⟩ ⟨n, hk⟩
    refine ⟨u, fun n => hR n (s n) u (fun k hk => (hu n k hk).symm) ?_, fun k hk => (hu p k hk).trans (by simp [s, s'])⟩
    obtain ⟨_, h, _⟩ := surv _ n rfl
    exact h
  · rintro ⟨u, hu, hut⟩
    obtain ⟨b, hb⟩ := (Set.finite_range (G.dist p)).bddAbove
    have all : ∀ m a, b ≤ G.dist p a + m → Survives G S R p a u := by
      intro m
      induction m with
      | zero => exact fun a ha => ⟨fun _ => u, hu a, fun c _ h => absurd (hb ⟨c, rfl⟩) (by omega), fun _ _ _ _ _ _ => rfl⟩
      | succ m ih => exact fun a ha => ⟨fun _ => u, hu a, fun c _ h => ih c (by omega), fun _ _ _ _ _ _ => rfl⟩
    exact ⟨fun _ => u, hR p u t hut (hu p), fun c _ _ => all b c (by omega), fun c _ _ k hk _ => hut k hk⟩

/-- `b i` is the node that holds the window `i`. -/
theorem survives_iff_mem_J [Finite N] (hG : G.IsTree) (hS : Running G S) {ι W : Type} {π : ι → (K → V) → W} {b : ι → N}
    (hπ : ∀ i x y, (∀ k ∈ S (b i), x k = y k) → π i x = π i y) (E : ι → Set W) (D : Set ι) {p : N} {t : K → V} :
    Survives G S (fun n => {x | ∀ i ∉ D, b i = n → π i x ∈ E i}) p p t ↔
      ∃ u ∈ J Set.univ π E D, ∀ k ∈ S p, u k = t k := by
  rw [survives_iff hG hS fun n x y h hx i hi e => hπ i x y (e ▸ h) ▸ hx i hi e]
  simp only [J, Set.mem_ofPred_eq, Set.mem_univ, true_and]
  exact exists_congr fun u => and_congr_left' ⟨fun h i hi => h _ i hi rfl, fun h _ i hi _ => h i hi⟩

/-- The graph on the nodes other than `n` in which the other neighbours of `n` are joined to `m`. -/
def rehang (G : SimpleGraph N) (n m : N) : SimpleGraph {v // v ≠ n} :=
  .fromRel fun u v => G.Adj u v ∨ u = m ∧ G.Adj n v

theorem running_rehang_iff (hG : G.IsAcyclic) (hS : Running G S) {n m : N} (hm : G.Adj n m) :
    Running (rehang G n m) (fun v => S v) ↔
      ∀ a b, G.Adj n a → G.Adj n b → a ≠ m → b ≠ m → a ≠ b → S a ∩ S b ⊆ S m := by
  constructor
  · intro h a b ha hb ham hbm hab k ⟨hka, hkb⟩
    by_contra hk
    refine isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 hG ha.symm) ?_
    have key (x y : {v : {v // v ≠ n} | k ∈ S v}) (h : ((rehang G n m).induce _).Reachable x y) :
        (G.deleteEdges {s(a, n)}).Reachable x.1 y.1 := by
      obtain ⟨w⟩ := h
      induction w with
      | nil => rfl
      | @cons x y _ h _ ih =>
        refine Adj.reachable ?_ |>.trans ih
        have hx : x.1.1 ≠ m := fun e => hk (e ▸ x.2)
        have hy : y.1.1 ≠ m := fun e => hk (e ▸ y.2)
        have h : G.Adj x.1.1 y.1.1 := by
          have : ¬ x.1 = y.1 ∧ G.Adj x.1.1 y.1.1 := by simpa [rehang, hx, hy, G.adj_comm y.1.1] using h
          exact this.2
        simp [h, x.1.2, y.1.2]
    refine (key ⟨⟨a, ha.ne'⟩, hka⟩ ⟨⟨b, hb.ne'⟩, hkb⟩ (h k _ _)).trans (Adj.reachable ?_)
    simp [hb.symm, hab.symm, ha.ne]
  · rintro h k ⟨⟨u, hu⟩, hku⟩ ⟨⟨v, hv⟩, hkv⟩
    let H := (rehang G n m).induce {v : {v // v ≠ n} | k ∈ S v}
    have near {a b} (ha : G.Adj n a) (hb : G.Adj n b) (hka : k ∈ S a) (hkb : k ∈ S b) :
        H.Reachable ⟨⟨a, ha.ne'⟩, hka⟩ ⟨⟨b, hb.ne'⟩, hkb⟩ := by
      have fan {c} (hc : G.Adj n c) (hkc : k ∈ S c) (hkm : k ∈ S m) : H.Reachable ⟨⟨m, hm.ne'⟩, hkm⟩ ⟨⟨c, hc.ne'⟩, hkc⟩ := by
        by_cases e : m = c
        · subst e; rfl
        · exact Adj.reachable (by simp [H, rehang, e, hc])
      by_cases hab : a = b
      · subst hab; rfl
      have hkm : k ∈ S m := by
        by_cases ham : a = m
        · exact ham ▸ hka
        by_cases hbm : b = m
        · exact hbm ▸ hkb
        exact h a b ha hb ham hbm hab ⟨hka, hkb⟩
      exact (fan ha hka hkm).symm.trans (fan hb hkb hkm)
    -- walk in the old tree, going past `n`
    have key (x y : {v | k ∈ S v}) (w : (G.induce {v | k ∈ S v}).Walk x y) (hy : y.1 ≠ n) :
        (∀ hx : x.1 ≠ n, H.Reachable ⟨⟨x, hx⟩, x.2⟩ ⟨⟨y, hy⟩, y.2⟩) ∧
          (x.1 = n → ∀ a (ha : G.Adj n a) (hka : k ∈ S a), H.Reachable ⟨⟨a, ha.ne'⟩, hka⟩ ⟨⟨y, hy⟩, y.2⟩) := by
      induction w with
      | nil => exact ⟨fun _ => .rfl, fun h => absurd h hy⟩
      | @cons x z _ e _ ih =>
        have e : G.Adj x.1 z.1 := e
        obtain ⟨i1, i2⟩ := ih hy
        refine ⟨fun hx => ?_, fun hx a ha hka => ?_⟩
        · by_cases hz : z.1 = n
          · exact i2 hz _ (hz ▸ e.symm) x.2
          · exact .trans (Adj.reachable (by simp [H, rehang, e, e.ne])) (i1 hz)
        · have hz : z.1 ≠ n := fun h => e.ne (hx.trans h.symm)
          exact (near ha (hx ▸ e) hka z.2).trans (i1 hz)
    obtain ⟨w⟩ := hS k ⟨u, hku⟩ ⟨v, hkv⟩
    exact (key _ _ w hv).1 hu

end Cascade.Withdrawal.Windows.JoinTreesOfSets
