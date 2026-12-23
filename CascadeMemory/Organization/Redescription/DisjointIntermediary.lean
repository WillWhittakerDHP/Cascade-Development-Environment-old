import CascadeMemory.Organization.Redescription.Mediation

/-!
# Mediation by a referent apart from both ends is not kept by coarsening

A coarsening keeps mediation by any leaf and by any owned leaf (`Mediation.mediatedLe_coarsen`,
`Mediation.direct_coarsen`). If the intermediate leaf must lie in a declared referent that shares no leaf with either
end, it need not.
-/

set_option autoImplicit false

namespace Cascade.Organization.Redescription.Mediation

open _root_.Form _root_.Form.Pres _root_.Organization.Redescription.Gen

/-- Points `1` and `3` in the open whole `2`, which in `P` has the further open part `5`; connections 1→3, 1→9, 9→3 with
leaf `9` in `5`. Coarsening sends `5` to `2`, and `2` contains both ends. -/
theorem apart_not_preserved :
    let P : Pres := ⟨[1, 2, 3, 5], [(1, 2), (3, 2), (5, 2)], [2, 5], [], [], [], [], []⟩
    let Q : Pres := ⟨[1, 2, 3], [(1, 2), (3, 2)], [2], [], [], [], [], []⟩
    let G : Comp := ⟨[1, 3, 9], fun a => if a = 9 then some 5 else some a, [(1, 3), (1, 9), (9, 3)]⟩
    let Apart (P : Pres) (G : Comp) (b : ℕ) : Prop :=
      ∃ z ∈ P.refs, P.den G z b ∧ ∀ a ∈ G.leaves, P.den G z a → ¬ P.den G 1 a ∧ ¬ P.den G 3 a
    P.Completes G ∧ ∃ K : Coarsening P Q, MediatedLe P G 1 3 (Apart P G) 2 ∧
      ∀ l, ¬ MediatedLe Q (K.coarsen G) 1 3 (Apart Q (K.coarsen G)) l := by
  intro P Q G Apart
  refine ⟨(P.completesB_iff _).1 (by decide), .ofCheck (fun o => if o = 5 then 2 else o) (by decide), ?_, ?_⟩
  · refine ⟨1, 9, 9, 3, ?_, ?_, ?_, ?_, ?_, 1, 0, by omega, ⟨9, ⟨by decide, ?_⟩, rfl⟩, rfl, by decide⟩ <;>
      simp only [Apart, Set.mem_setOf_eq, ← denB_iff] <;> decide
  · have h : ∀ b ∈ G.leaves, ¬ Apart Q (Coarsening.coarsen (.ofCheck (P := P) (Pc := Q)
        (fun o => if o = 5 then 2 else o) (by decide)) G) b := by
      simp only [Apart, ← denB_iff]; decide
    rintro l ⟨a, b, d, c, ha, -, hb, hx, -, m, n, -, hm, -⟩
    refine h b ?_ hb
    obtain h | ⟨e, -, he⟩ := (Abstraction.Bridges.reflTransGen_iff_nreach.2 ⟨m, hm⟩).cases_tail
    · exact absurd (h ▸ ha) hx
    · exact (((P.completesB_iff G).1 (by decide)).edges _ he.1).2

end Cascade.Organization.Redescription.Mediation
