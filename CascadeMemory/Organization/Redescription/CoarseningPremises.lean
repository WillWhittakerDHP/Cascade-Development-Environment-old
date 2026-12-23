import CascadeMemory.Organization.Redescription.PointSplit

/-!
# Premises of coarsenings and sections that cannot be dropped

Without the clause that a holder sent to a coarse point is that point, the coarsening of a completion need not be a
completion (`point_clause_needed`). Without `ExtrasSettled`, a coarsening with a section need not be conservative up
to isolated leaves (`extrasSettled_needed`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Redescription.CoarseningPremises

open _root_.Form _root_.Form.Pres _root_.Organization.Redescription.Gen PointSplit.Model

/-- No referent map makes the point split a coarsening: the coarse known connections name the point `1`, the fine ones
the whole `3`. -/
theorem pointSplit_not_coarsening : IsEmpty (Coarsening fine coarse) :=
  ⟨fun K => absurd (K.kn (0, 1) (by decide)).1 (by decide)⟩

/-- The point split with its coarse point renamed `3`, and the two fine points sent to it. Every other premise of
`Coarsening` holds. -/
theorem point_clause_needed :
    let Pc : Pres := ⟨[0, 3], [], [], [], [], [(0, 3), (3, 0)], [], []⟩
    let f : ℕ → ℕ := fun o => if o = 0 then 0 else 3
    (∀ o ∈ fine.holders, Pc.isHolder (f o) = true) ∧
    (∀ o ∈ fine.holders, ∀ x ∈ Pc.refs, (x ∈ Pc.ups (f o) ↔ x ∈ fine.ups o)) ∧
    (∀ x ∈ Pc.refs, x ∉ Pc.unsettled → x ∈ fine.refs ∧ x ∉ fine.unsettled) ∧
    (∀ oa oc, fine.lic oa oc = true → Pc.lic (oa.map f) (oc.map f) = true) ∧
    (∀ e ∈ Pc.known, e ∈ fine.known ∧ e.1 ∈ Pc.refs ∧ e.2 ∈ Pc.refs) ∧
    fine.Completes (gFine 1) ∧
    ¬ Pc.Completes ⟨(gFine 1).leaves, fun a => ((gFine 1).owner a).map f, (gFine 1).E⟩ := by
  intro Pc f
  refine ⟨by decide, by decide, by decide, fun _ _ _ => by simp [lic, excl, Pc], by decide,
    (fine.completesB_iff _).1 (by decide), fun h => absurd ((Pc.completesB_iff _).2 h) (by decide)⟩

/-- An open referent `2` of unsettled existence gets a settled part `6`. The empty completion is not, up to isolated
leaves, the coarsening of a fine one, since the leaf of `6` lies in `2`. -/
theorem extrasSettled_needed :
    let Pc : Pres := ⟨[2], [], [2], [], [2], [], [], []⟩
    let P : Pres := ⟨[2, 6], [(6, 2)], [2, 6], [], [2], [], [], []⟩
    ∃ K : Coarsening P Pc, Nonempty (Section K) ∧ Pc.Completes ⟨[], fun _ => none, []⟩ ∧
      ∀ H, P.Completes H → ¬ IsoLeafEquiv Pc (K.coarsen H) ⟨[], fun _ => none, []⟩ := by
  intro Pc P
  let K : Coarsening P Pc := .ofCheck (fun _ => 2) (by decide)
  refine ⟨K, ⟨.ofCheck K (fun _ => 2) [6] (by decide)⟩, (Pc.completesB_iff _).1 (by decide), fun H hH h => ?_⟩
  obtain ⟨a, ha, o, ho, -⟩ := hH.pres 6 (by decide) (by decide)
  obtain ⟨_, h, -⟩ := (h.2.2 2).1 ⟨a, ha, 2, by simp [Coarsening.coarsen, ho, K, Coarsening.ofCheck], by decide⟩
  simp at h

end Cascade.Organization.Redescription.CoarseningPremises
