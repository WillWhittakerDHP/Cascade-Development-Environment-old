import CascadeMemory.Agreement.Rejoining.Factorization
import CascadeMemory.Form.Splits.Hull.LocalHull

/-!
# Joint constraints that no window shows

A relation on covering windows, over any values, quantities included, satisfies the join dependency iff it is a
conjunction of constraints each reading one window (`jd_iff_localConj`, from the hull form
`Factorization.jd_iff_hull_subset`); its failure is a joint constraint that blocks
recombination and that no window shows.  A conserved total over finitely many positions, with values in
a nontrivial commutative group, is such a constraint unless one window holds every position
(`jd_conserved_total_iff`).
-/

set_option autoImplicit false

namespace Cascade.Form.Glue.Windows.JointConstraints
open JoinDependency Splits.LocalHull Agreement.Rejoining.Factorization

variable {P ι : Type} {V : P → Type}

theorem jd_iff_localConj {S : Set (∀ p, V p)} {U : ι → Set P} (hcov : ∀ p, ∃ i, p ∈ U i) :
    JD S U ↔ LocalConj U S := by
  have hH : hullX S U = H U S := Set.ext fun g => (and_iff_right trivial).trans <| forall_congr' fun i =>
    exists_congr fun d => and_congr_right fun _ => by rw [eq_comm, proj_eq_iff]
  rw [jd_iff_hull_subset hcov, hH]
  exact ⟨fun h => h.antisymm (subset_hull U S) ▸ hull_localConj U S, fun h => hull_least U S S h subset_rfl⟩

theorem jd_conserved_total_iff [Fintype P] {G : Type} [AddCommGroup G] [Nontrivial G] {U : ι → Set P}
    (hcov : ∀ p, ∃ i, p ∈ U i) [Nonempty P] :
    JD {x : P → G | ∑ p, x p = 0} U ↔ ∃ i, U i = Set.univ := by
  classical
  rw [jd_iff_rectangle hcov]
  constructor
  · intro h
    by_contra hU
    push Not at hU
    obtain ⟨a, ha⟩ := exists_ne (0 : G)
    obtain ⟨p⟩ := ‹Nonempty P›
    suffices Pi.single p a ∈ {x : P → G | ∑ p, x p = 0} from ha (by simpa using this)
    refine h _ fun i => ?_
    obtain ⟨r, hr⟩ := (Set.ne_univ_iff_exists_notMem _).1 (hU i)
    -- a position outside the window absorbs the total
    refine ⟨Pi.single p a - Pi.single r a, by simp, funext fun s => ?_⟩
    have : s.1 ≠ r := fun e => hr (e ▸ s.2)
    simp [res, this]
  · rintro ⟨i, hi⟩ g hg
    obtain ⟨d, hd, e⟩ := hg i
    obtain rfl : d = g := funext fun p => congrFun e ⟨p, hi ▸ trivial⟩
    exact hd

end Cascade.Form.Glue.Windows.JointConstraints
