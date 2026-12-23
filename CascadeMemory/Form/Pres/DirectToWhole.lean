import CascadeMemory.Organization.Redescription.Mediation

/-!
# Direct to a whole and not to its part

In one completion and one register a referent can be directly connected to a whole and not to a part of it.  This
compares two pairs of referents.  Whether a fixed pair stays direct when the register changes is another question
(`Cascade.Organization.Redescription.Mediation.direct_coarsen`,
`Cascade.Organization.Redescription.Mediation.not_direct_iff`).
-/

set_option autoImplicit false

namespace Cascade.Form.Pres
open _root_.Form _root_.Form.Pres

/-- Points `1`, `2`, `3` with connections 1→2 and 2→3, and the whole `4` of `2` and `3`. -/
theorem direct_to_whole_not_part :
    let P : Pres := ⟨[1, 2, 3, 4], [(2, 4), (3, 4)], [], [], [], [], [], []⟩
    let G : Comp := ⟨[1, 2, 3], fun a => if a ∈ [1, 2, 3] then some a else none, [(1, 2), (2, 3)]⟩
    P.Completes G ∧ Direct P G 1 4 ∧ ¬ Direct P G 1 3 := by
  intro P G
  refine ⟨(P.completesB_iff _).1 (by decide), ⟨by simp only [← denB_iff]; decide, ?_⟩, fun h => ?_⟩
  · rintro ⟨_, b, _, -, -, ⟨_, _, o, ho, -⟩, h1, h4, -⟩
    have hb : b ∈ [1, 2, 3] := by by_contra h; simp only [G, if_neg h] at ho; cases ho
    rw [← denB_iff] at h1 h4
    exact absurd hb ((by decide : ∀ b ∈ [1, 2, 3], P.denB G 1 b = true ∨ P.denB G 4 b = true) b · |>.elim h1 h4)
  · exact absurd h.1 (by simp only [← denB_iff]; decide)

end Cascade.Form.Pres
