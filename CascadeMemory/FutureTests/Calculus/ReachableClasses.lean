import CascadeMemory.FutureTests.Calculus.RestrictedClasses

/-!
# Which answers the tests decide on the reachable families

Let the starting families be the subfamilies of the sets `L i`, and let the families that may arise be their images
along words of letters.  Hitting `B` is a function of the hit tests in `S` on the reachable families exactly when every
start that leads into `B` along a word is excluded, by the tests pulled back along the words, against the starts that
lead only outside `B` along each word (`reachable_hit_iff`).  The empty word is the declared class itself.  With
`B` pulled back along a word, one letter, or taken from the tests, this is future determination, self-update and the
mixed criterion on that class.  For starting families not closed under subfamilies the condition still suffices when
they lie in some `L i`, but need not be necessary.
-/

set_option autoImplicit false

namespace Cascade.FutureTests.Calculus

variable {X O : Type*} {ι : Sort*}

theorem reachable_hit_iff (R : O → X → X → Prop) (S : Set (Set X)) (L : ι → Set X) (B : Set X) :
    (∀ i j u w, ∀ D ⊆ L i, ∀ E ⊆ L j, Same S (run R D u) (run R E w) → (Hit (run R D u) B ↔ Hit (run R E w) B)) ↔
      ∀ i j u w, ∀ x ∈ L i, x ∈ pull R B u →
        Excluded ((fun T => {p : List O × X | p.2 ∈ pull R T p.1}) '' S) ({u} ×ˢ L i)
          ({w} ×ˢ (L j \ pull R B w)) (u, x) := by
  have h := subset_iff_excluded ((fun T => {p : List O × X | p.2 ∈ pull R T p.1}) '' S)
    (fun k : PProd ι (List O) => {k.2} ×ˢ L k.1) {p | p.2 ∉ pull R B p.1}
  have hD (i : ι) (u : List O) (D : Set (List O × X)) : D ⊆ {u} ×ˢ L i ↔ ∃ D' ⊆ L i, D = {u} ×ˢ D' := by
    constructor
    · refine fun h => ⟨Prod.snd '' D, by rintro _ ⟨p, hp, rfl⟩; exact (h hp).2, ?_⟩
      ext ⟨v, x⟩
      refine ⟨fun hp => ⟨(h hp).1, _, hp, rfl⟩, ?_⟩
      rintro ⟨rfl, ⟨v', x'⟩, hp, rfl⟩
      obtain rfl := (h hp).1
      exact hp
    · rintro ⟨D', h, rfl⟩
      exact Set.prod_mono subset_rfl h
  have hH (u : List O) (D T : Set X) : Hit ({u} ×ˢ D) {p : List O × X | p.2 ∈ pull R T p.1} ↔ Hit (run R D u) T := by
    rw [hit_run]
    simp [Hit]
  have hU (u : List O) (D : Set X) : {u} ×ˢ D ⊆ {p : List O × X | p.2 ∉ pull R B p.1} ↔ ¬ Hit (run R D u) B := by
    rw [hit_run]
    simp only [Hit, Set.subset_def, Set.mem_prod, Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.forall, not_exists, not_and]
    exact ⟨fun h x hx => h u x ⟨rfl, hx⟩, by rintro h _ x ⟨rfl, hx⟩; exact h x hx⟩
  have hB (j : ι) (w : List O) :
      ({w} ×ˢ L j) ∩ {p : List O × X | p.2 ∉ pull R B p.1} = {w} ×ˢ (L j \ pull R B w) := by
    ext ⟨v, x⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_diff, and_assoc]
    exact and_congr_right fun e => by rw [e]
  simp only [hD, forall_exists_index, and_imp, PProd.forall, hB] at h
  constructor
  · intro H i j u w x hx hxB
    refine h.1 ?_ i u j w (u, x) ⟨rfl, hx⟩ (by simpa using hxB)
    rintro i u j w _ D hD rfl _ E hE rfl hs
    rw [hU, hU, not_iff_not]
    exact H i j u w D hD E hE fun T hT => by simpa only [hH] using hs _ ⟨T, hT, rfl⟩
  · intro H i j u w D hD E hE hs
    have := h.2 ?_ i u j w _ D hD rfl _ E hE rfl (by rintro _ ⟨T, hT, rfl⟩; rw [hH, hH]; exact hs T hT)
    · rwa [hU, hU, not_iff_not] at this
    · rintro i u j w ⟨_, x⟩ ⟨rfl, hx⟩ hxB
      exact H i j _ w x hx (by simpa using hxB)

end Cascade.FutureTests.Calculus
