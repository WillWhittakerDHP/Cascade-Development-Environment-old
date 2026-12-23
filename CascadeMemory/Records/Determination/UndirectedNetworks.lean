import CascadeMemory.Records.Determination.DirectedNetworks

/-!
# Inclusion–exclusion coefficients of an undirected network

Each edge of a finite network can be used in both directions, and the question is whether the working edges join `s` to
`t`.  Up to a sign fixed by `T`, the coefficient at a nonempty set `T` of edges is the number of ways to direct its edges
so that there is no directed cycle and every edge lies on a directed walk from `s` to `t` (`coeff_joins`).  So, unlike
that of a directed network, it need not be `0`, `1` or `-1`: on the five edges of a bridge it is `2` (`coeff_bridge`).

Only the question whether two given vertices are joined is treated.  For the question whether the working edges connect
all the vertices, the corresponding number is that of the acyclic ways to direct the edges of `T` with a given vertex as
the only source (Satyanarayana and Chang, 1983), which is not proved here; on the bridge it is 4.
-/

set_option autoImplicit false

namespace Cascade.Records.Determination

open Finset Relation

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- The two directed uses of each edge: `(e, false)` leads from `a e` to `b e`, and `(e, true)` back. -/
def arcSrc (a b : E → V) (p : E × Bool) : V := if p.2 then b p.1 else a p.1

@[inherit_doc arcSrc] def arcTgt (a b : E → V) (p : E × Bool) : V := if p.2 then a p.1 else b p.1

/-- "The working edges join `s` to `t`", each edge being usable in both directions. -/
noncomputable def joins (a b : E → V) (s t : V) (ω : E → Bool) : Bool :=
  connects (arcSrc a b) (arcTgt a b) s t fun p => ω p.1

theorem coeff_joins_eq_sum (a b : E → V) (s t : V) (T : Finset E) : coeff (joins a b s t) T =
    ∑ W : Finset (E × Bool) with W.image Prod.fst = T, coeff (connects (arcSrc a b) (arcTgt a b) s t) W := by
  refine coeff_unique _ (fun T => ∑ W : Finset (E × Bool) with W.image Prod.fst = T,
    coeff (connects (arcSrc a b) (arcTgt a b) s t) W) (fun ω => ?_) T
  have h := expansion (connects (arcSrc a b) (arcTgt a b) s t) fun p => ω p.1
  rw [show qv (joins a b s t) ω = _ from h, ← sum_fiberwise univ (fun W => W.image Prod.fst)]
  refine sum_congr rfl fun T _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun W hW => ?_
  obtain rfl := (mem_filter.1 hW).2
  congr 1
  simp [qv, allWork, or_imp]

open Classical in
/-- The sets `W` counted are those that use exactly the edges of `T`; being acyclic, each uses every edge of `T` in one
direction only.  In the sign, the edges of `T` and the vertices they touch other than `s` are counted. -/
theorem coeff_joins (a b : E → V) {s t : V} (hst : s ≠ t) {T : Finset E} (hT : T.Nonempty) :
    coeff (joins a b s t) T = (-1) ^ (#T + #((T.image a ∪ T.image b).erase s)) *
      #{W : Finset (E × Bool) | W.image Prod.fst = T ∧
        (∀ p ∈ W, ¬ Carries (arcSrc a b) (arcTgt a b) W (arcTgt a b p) (arcSrc a b p)) ∧
          ∀ p ∈ W, Carries (arcSrc a b) (arcTgt a b) W s (arcSrc a b p) ∧
            Carries (arcSrc a b) (arcTgt a b) W (arcTgt a b p) t} := by
  rw [coeff_joins_eq_sum, ← filter_filter, natCast_card_filter, mul_sum]
  refine sum_congr rfl fun W hW => ?_
  obtain rfl := (mem_filter.1 hW).2
  have key := coeff_connects_ne_zero_iff (arcSrc a b) (arcTgt a b) hst W
  rw [and_iff_right (image_nonempty.1 hT)] at key
  split_ifs with h
  swap
  · rw [not_not.1 (key.not.2 h), mul_zero]
  rw [coeff_connects_eq _ _ _ _ (key.2 h)]
  obtain ⟨hc, hw⟩ := h
  have hcard : #(W.image Prod.fst) = #W := card_image_of_injOn fun p hp q hq e => by
    by_contra hne
    refine hc p hp (.single ⟨q, hq, ?_⟩)
    rcases p with ⟨e, _ | _⟩ <;> rcases q with ⟨f, _ | _⟩ <;> simp_all [arcSrc, arcTgt]
  have himg : W.image (arcTgt a b) = ((W.image Prod.fst).image a ∪ (W.image Prod.fst).image b).erase s := by
    ext v
    simp only [mem_image, mem_erase, mem_union, exists_exists_and_eq_and]
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨fun h => hc p hp (h ▸ (hw p hp).1), ?_⟩
      rcases p with ⟨e, _ | _⟩
      · exact .inr ⟨_, hp, rfl⟩
      · exact .inl ⟨_, hp, rfl⟩
    · rintro ⟨hv, h⟩
      obtain ⟨p, hp, rfl | rfl⟩ : ∃ p ∈ W, arcTgt a b p = v ∨ arcSrc a b p = v := by
        rcases h with ⟨⟨e, _ | _⟩, hp, rfl⟩ | ⟨⟨e, _ | _⟩, hp, rfl⟩ <;> exact ⟨_, hp, by simp [arcSrc, arcTgt]⟩
      · exact ⟨p, hp, rfl⟩
      · rcases ReflTransGen.cases_tail (hw p hp).1 with h | ⟨_, _, q, hq, _, h⟩
        · exact absurd h hv
        · exact ⟨q, hq, h⟩
  rw [hcard, himg]; simp

section Bridge

/-- Which vertices the working edges of the bridge `0-1`, `0-2`, `1-2`, `1-3`, `2-3` join to `0`. -/
private def reach (ω : Fin 5 → Bool) : Fin 4 → Bool :=
  ![true, ω 0 || ω 1 && (ω 2 || ω 4 && ω 3), ω 1 || ω 0 && (ω 2 || ω 3 && ω 4),
    ω 0 && ω 3 || ω 1 && ω 4 || ω 0 && ω 2 && ω 4 || ω 1 && ω 2 && ω 3]

theorem coeff_bridge : coeff (joins ![0, 0, 1, 1, 2] ![1, 2, 2, 3, 3] (0 : Fin 4) 3) univ = 2 := by
  have : joins ![0, 0, 1, 1, 2] ![1, 2, 2, 3, 3] (0 : Fin 4) 3 = fun ω => reach ω 3 := by
    funext ω
    rw [Bool.eq_iff_iff]
    simp only [joins, connects, decide_eq_true_eq]
    constructor
    · have step : ∀ (ω : Fin 5 → Bool) (p : Fin 5 × Bool), ω p.1 = true →
          reach ω (arcSrc ![0, 0, 1, 1, 2] ![1, 2, 2, 3, 3] p) = true →
            reach ω (arcTgt ![0, 0, 1, 1, 2] ![1, 2, 2, 3, 3] p) = true := by decide +kernel
      intro h
      suffices ∀ y, Carries (arcSrc ![0, 0, 1, 1, 2] ![1, 2, 2, 3, 3]) (arcTgt ![0, 0, 1, 1, 2] ![1, 2, 2, 3, 3])
          (supp fun p => ω p.1) (0 : Fin 4) y → reach ω y = true from this 3 h
      intro y h
      induction h with
      | refl => rfl
      | tail _ hs ih =>
        obtain ⟨p, hp, rfl, rfl⟩ := hs
        exact step ω p (by simpa [supp] using hp) ih
    · have arc (e : Fin 5) (r : Bool) (h : ω e = true) : (e, r) ∈ supp fun p : Fin 5 × Bool => ω p.1 := by
        simpa [supp] using h
      intro h
      simp only [reach, Matrix.cons_val, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with ((⟨h, h'⟩ | ⟨h, h'⟩) | ⟨⟨h, h'⟩, h''⟩) | ⟨⟨h, h'⟩, h''⟩
      · exact .tail (.single ⟨_, arc 0 false h, rfl, rfl⟩) ⟨_, arc 3 false h', rfl, rfl⟩
      · exact .tail (.single ⟨_, arc 1 false h, rfl, rfl⟩) ⟨_, arc 4 false h', rfl, rfl⟩
      · exact .tail (.tail (.single ⟨_, arc 0 false h, rfl, rfl⟩) ⟨_, arc 2 false h', rfl, rfl⟩)
          ⟨_, arc 4 false h'', rfl, rfl⟩
      · exact .tail (.tail (.single ⟨_, arc 1 false h, rfl, rfl⟩) ⟨_, arc 2 true h', rfl, rfl⟩)
          ⟨_, arc 3 false h'', rfl, rfl⟩
  rw [this]
  decide +kernel

end Bridge

end Cascade.Records.Determination
