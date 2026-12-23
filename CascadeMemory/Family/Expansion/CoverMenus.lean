import CascadeMemory.Choice.Transversal.Basic

/-!
# Completing menus and set cover

A set `J` of observations settles a question on a family when it separates every pair with different answers
(`Cascade.Choice.Transversal.sufficient_partIssue_iff`), so choosing `J` is covering those pairs; with an
injective question it is choosing tests that separate every two situations.  Conversely every set cover problem
is one of choosing completing observations, with one situation more than there are points to cover and the same
sets to choose from (`sufficient_iff_cover`).  A least completing menu is therefore a least cover, in both
directions and with the same size.

Two known facts about set cover carry over.  Deciding from explicit tables whether some completing menu has at most
`k` observations is NP-complete: that a menu completes is checked pair by pair, and set cover is NP-complete.  And
choosing at each step an observation that separates the most confused pairs still left gives a completing menu, when
there is one, of at most `1 + log n` times the least size, where `n` is the number of confused pairs.  Only the
reduction is proved here.
-/

set_option autoImplicit false

namespace Cascade.Family.Expansion.CoverMenus

open Cascade.Choice.Transversal

/-- The situations are the points `some u` and one more, `none`; the question tells `none` from the points,
and observation `j` tells whether the situation is a point of `S j`. -/
theorem sufficient_iff_cover {U ι : Type} (S : ι → Set U) (J : Set ι) :
    Sufficient (Inquiry.Resolution.partIssue (Option.isSome : Option U → Bool))
        (fun j m => ∃ u ∈ S j, m = some u) J Set.univ ↔
      ⋃ j ∈ J, S j = Set.univ := by
  simp [sufficient_partIssue_iff, Option.forall, Set.eq_univ_iff_forall]

end Cascade.Family.Expansion.CoverMenus
