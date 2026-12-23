import CascadeMemory.Assembly.FieldLocality.Reroot

/-!
# Subtrees are independent given the nodes they hang from

Fix the values of an admissible assignment on a set of nodes that contains the root and every ancestor of its members.
Each subtree hanging from the set can then be taken from either of two admissible assignments with these values, for all
subtrees independently (`Tree.exists_fits_mix`).  This is variation conditional independence: the choices left are a
product.  With the root alone the subtrees may be divided in any way, contiguous or not; with the nodes on a path it is
the independence behind the exact computation along the path (`Tree.mem_pairs`).  `Forest.exists_fits_iff` says only
that the product is nonempty when its factors are.  That is weaker for families in general: on the diagonal of
`Bool × Bool` it holds and independence fails (`Assembly.CutImage.Diag.separation`).
-/

set_option autoImplicit false

namespace Cascade.TreeFamily

open Assembly.Reroot

variable {α : Type}

theorem Forest.exists_fits_mix : ∀ (F : Forest α) (a : α) (l l' : Labels α) (K S : ℕ → List ℕ → Prop)
    [∀ i r, Decidable (S i r)], F.Fits a l → F.Fits a l' → (∀ i r r', r <+: r' → K i r' → K i r) →
    (∀ i r, K i r → valAt (a, l) (i :: r) = valAt (a, l') (i :: r)) →
    ∃ m, F.Fits a m ∧ (∀ i r, K i r → valAt (a, m) (i :: r) = valAt (a, l) (i :: r)) ∧
      ∀ i r, ¬ K i r → (∀ r', r' <+: r → r' ≠ r → K i r') →
        asgAt (a, m) (i :: r) = if S i r then asgAt (a, l) (i :: r) else asgAt (a, l') (i :: r)
  | .nil, _, .nil, .nil, _, _, _, _, _, _, _ => ⟨.nil, trivial, fun _ _ _ => rfl, fun _ _ _ _ => (ite_self _).symm⟩
  | .cons c v k R, a, .cons b kb rb, .cons b' kb' rb', K, S, _, ⟨hb, hc, hk, hr⟩, ⟨hb', hc', hk', hr'⟩, hK, he => by
    obtain ⟨mr, h₁, h₂, h₃⟩ := Forest.exists_fits_mix R a rb rb' (fun i => K (i + 1)) (fun i => S (i + 1)) hr hr'
      (fun i => hK (i + 1)) (fun i => he (i + 1))
    by_cases h0 : K 0 []
    · obtain rfl : b = b' := Option.some.inj (he 0 [] h0)
      obtain ⟨mk, g₁, g₂, g₃⟩ := Forest.exists_fits_mix k b kb kb' (fun i r => K 0 (i :: r))
        (fun i r => S 0 (i :: r)) hk hk' (fun i r r' h => hK 0 _ _ (List.cons_prefix_cons.2 ⟨rfl, h⟩))
        (fun i r => he 0 (i :: r))
      refine ⟨.cons b mk mr, ⟨hb, hc, g₁, h₁⟩, ?_, ?_⟩
      · rintro (_ | i) r hr
        · obtain _ | ⟨j, r⟩ := r
          exacts [rfl, g₂ j r hr]
        · exact h₂ i r hr
      · rintro (_ | i) r hr hp
        · obtain _ | ⟨j, r⟩ := r
          · exact absurd h0 hr
          · exact g₃ j r hr fun r' h h' => hp _ (List.cons_prefix_cons.2 ⟨rfl, h⟩) (by simpa using h')
        · exact h₃ i r hr hp
    · refine ⟨.cons (if S 0 [] then b else b') (if S 0 [] then kb else kb') mr, ?_, ?_, ?_⟩
      · split_ifs
        exacts [⟨hb, hc, hk, h₁⟩, ⟨hb', hc', hk', h₁⟩]
      · rintro (_ | i) r hr
        · exact absurd (hK 0 [] r List.nil_prefix hr) h0
        · exact h₂ i r hr
      · rintro (_ | i) r hr hp
        · obtain rfl : r = [] := by_contra fun h => h0 (hp [] List.nil_prefix (Ne.symm h))
          by_cases h : S 0 [] <;> simp [asgAt, Labels.nth, h]
        · exact h₃ i r hr hp

/-- `K` is the set of nodes whose values are fixed, and `S` says for each subtree hanging from it which assignment to
follow. -/
theorem Tree.exists_fits_mix (T : Tree α) {s s' : α × Labels α} (hs : T.Fits s) (hs' : T.Fits s') (K S : List ℕ → Prop)
    [DecidablePred S] (h0 : K []) (hK : ∀ r r', r <+: r' → K r' → K r) (he : ∀ r, K r → valAt s r = valAt s' r) :
    ∃ m, T.Fits m ∧ (∀ r, K r → valAt m r = valAt s r) ∧
      ∀ r, ¬ K r → (∀ r', r' <+: r → r' ≠ r → K r') → asgAt m r = if S r then asgAt s r else asgAt s' r := by
  obtain ⟨a, l⟩ := s
  obtain ⟨a', l'⟩ := s'
  obtain rfl : a = a' := Option.some.inj (he [] h0)
  obtain ⟨m, h₁, h₂, h₃⟩ := Forest.exists_fits_mix T.kids a l l' (fun i r => K (i :: r))
    (fun i r => S (i :: r)) hs.2 hs'.2 (fun i r r' h => hK _ _ (List.cons_prefix_cons.2 ⟨rfl, h⟩))
    (fun i r => he (i :: r))
  refine ⟨(a, m), ⟨hs.1, h₁⟩, ?_, ?_⟩
  · rintro (_ | ⟨i, r⟩) h
    exacts [rfl, h₂ i r h]
  · rintro (_ | ⟨i, r⟩) h hp
    · exact absurd h0 h
    · exact h₃ i r h fun r' h h' => hp _ (List.cons_prefix_cons.2 ⟨rfl, h⟩) (by simpa using h')

end Cascade.TreeFamily
