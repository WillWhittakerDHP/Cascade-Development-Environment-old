import Mathlib.Data.Finset.Image

/-!
# What path, isolation, delivery and continuing supply need from a family

A family of configurations of two parallel passages is a finite set of pairs of capacities.  Four records settle four
uses: the capacities possible for each passage alone say whether some path is possible (`SameAlone.path_iff`); whether
`0` is a possible total says whether isolation is (`zero_mem_totals`); the possible totals are the amounts that can be
delivered (`totals`); and the possible capacities of the second passage, `F.image Prod.snd`, are what is still supplied
when the first is lost.  A record that settles one use need not settle the next (`accounts_differ`): the capacities of
each passage alone do not say whether isolation is possible; the possibility of a path and of isolation does not say how
much can be delivered; and the total delivered does not say what is still supplied when one passage is lost.  A warrant
needs also what the family rests on, since equal families can withdraw differently
(`Inquiry.Revision.Copy.copy_vs_independent`); the exact record for withdrawals is the family left after each of them
(`Inquiry.Revision.fut_withdraw_iff_profile`).  In the other direction nothing is lost: a record that settles a larger
class of questions settles each smaller one (`Observation.Retention.resolves_view_comap`).
-/

set_option autoImplicit false

namespace Cascade.Excursion.Hiding.RouteConsumers

/-- Both passages alone have the same possible capacities in the two families. -/
def SameAlone (F G : Finset (ℕ × ℕ)) : Prop := F.image Prod.fst = G.image Prod.fst ∧ F.image Prod.snd = G.image Prod.snd

/-- The possible totals. -/
def totals (F : Finset (ℕ × ℕ)) : Finset ℕ := F.image fun g => g.1 + g.2

theorem SameAlone.path_iff {F G : Finset (ℕ × ℕ)} (h : SameAlone F G) :
    (∃ g ∈ F, g ≠ (0, 0)) ↔ ∃ g ∈ G, g ≠ (0, 0) := by
  have key : ∀ F : Finset (ℕ × ℕ),
      (∃ g ∈ F, g ≠ (0, 0)) ↔ (∃ a ∈ F.image Prod.fst, a ≠ 0) ∨ ∃ b ∈ F.image Prod.snd, b ≠ 0 := fun F => by
    simp only [Finset.exists_mem_image, ← exists_or, ← and_or_left, ne_eq, Prod.ext_iff, not_and_or]
  rw [key, key, h.1, h.2]

theorem zero_mem_totals {F : Finset (ℕ × ℕ)} : 0 ∈ totals F ↔ (0, 0) ∈ F := by
  simp [totals]

theorem accounts_differ :
    (SameAlone {(1, 0), (0, 1)} {(1, 0), (0, 1), (0, 0)} ∧
        0 ∉ totals {(1, 0), (0, 1)} ∧ 0 ∈ totals {(1, 0), (0, 1), (0, 0)}) ∧
      (SameAlone {(1, 1), (0, 0)} {(1, 0), (0, 1), (0, 0)} ∧
        totals {(1, 1), (0, 0)} = {0, 2} ∧ totals {(1, 0), (0, 1), (0, 0)} = {0, 1}) ∧
      totals {(2, 0)} = totals {(1, 1)} ∧
        Finset.image Prod.snd {((2 : ℕ), (0 : ℕ))} ≠ Finset.image Prod.snd {((1 : ℕ), (1 : ℕ))} := by
  unfold SameAlone totals; decide

end Cascade.Excursion.Hiding.RouteConsumers
