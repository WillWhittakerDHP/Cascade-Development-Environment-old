import Mathlib.Data.Finset.Image

/-!
# What path, isolation, delivery and continuing supply need from a family

A family of configurations of two parallel passages is a finite set of pairs of capacities.  A record that settles one
use of the family need not settle the next (`accounts_differ`): the capacities possible for each passage alone say
whether some path is possible and not whether isolation is; the possibility of a path and of isolation does not say how
much can be delivered; and the total delivered does not say what is still supplied when one passage is lost.  A warrant
needs also what the family rests on, since equal families can withdraw differently
(`Inquiry.Revision.Copy.copy_vs_independent`).  In the other direction nothing is lost: a record that settles a larger
class of questions settles each smaller one (`Observation.Retention.resolves_view_comap`).
-/

set_option autoImplicit false

namespace Cascade.Excursion.Hiding.RouteConsumers

/-- Both passages alone have the same possible capacities in the two families. -/
def SameAlone (F G : Finset (ℕ × ℕ)) : Prop := F.image Prod.fst = G.image Prod.fst ∧ F.image Prod.snd = G.image Prod.snd

/-- The possible totals. -/
def totals (F : Finset (ℕ × ℕ)) : Finset ℕ := F.image fun g => g.1 + g.2

theorem accounts_differ :
    (SameAlone {(1, 0), (0, 1)} {(1, 0), (0, 1), (0, 0)} ∧
        0 ∉ totals {(1, 0), (0, 1)} ∧ 0 ∈ totals {(1, 0), (0, 1), (0, 0)}) ∧
      (SameAlone {(1, 1), (0, 0)} {(1, 0), (0, 1), (0, 0)} ∧
        totals {(1, 1), (0, 0)} = {0, 2} ∧ totals {(1, 0), (0, 1), (0, 0)} = {0, 1}) ∧
      totals {(2, 0)} = totals {(1, 1)} ∧
        Finset.image Prod.snd {((2 : ℕ), (0 : ℕ))} ≠ Finset.image Prod.snd {((1 : ℕ), (1 : ℕ))} := by
  unfold SameAlone totals; decide

end Cascade.Excursion.Hiding.RouteConsumers
