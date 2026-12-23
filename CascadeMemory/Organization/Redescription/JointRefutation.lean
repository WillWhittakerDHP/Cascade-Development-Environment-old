import CascadeMemory.Form.Pres.BoundedProfiles
import CascadeMemory.Inquiry.Wanted
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Organization.Redescription.Joint

/-!
# Refuting joint conservativity by finite search

When the coarse presentation has sound containment, a coarsening that is not jointly conservative is refuted by a
finite check at some stage (`not_jointConservative_iff`), since whether a fine completion has a given profile is a
finite search.  Without sound containment those checks can miss a failure
(`JointLimits.OpenWhole.profile_without_struct`), and what fails is that some coarse completion agrees with no coarsened
fine one.  No computable bound on its size is known, with or without sound containment (`refutation_bounded`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Redescription

open _root_.Form _root_.Form.Pres _root_.Organization.Redescription.Gen _root_.Organization.Redescription.Joint
open Cascade.Form.Pres (finComp profileBound exists_small_profile exists_finComp realizes_iff)

/-- Some coarse completion on the leaves for stage `n`, with finite distances at most `n` between old referents, has a
profile that no fine completion on the leaves for stage `n` has. -/
def Refuted (P Pc : Pres) (n : ℕ) : Prop :=
  ∃ o e, let G := finComp (profileBound Pc Pc.refs.length n) o e
    Pc.completesB G = true ∧ (∀ x ∈ Pc.refs, ∀ y ∈ Pc.refs, ∀ d ∈ Pc.distB G x y, d ≤ n) ∧
      ¬ ∃ o' e', let H := finComp (profileBound P Pc.refs.length n) o' e'
        P.completesB H = true ∧ ∀ x ∈ Pc.refs, ∀ y ∈ Pc.refs, P.distB H x y = Pc.distB G x y

instance (P Pc : Pres) : DecidablePred (Refuted P Pc) := fun _ => by unfold Refuted; dsimp only; infer_instance

theorem not_jointConservative_iff {P Pc : Pres} (K : Coarsening P Pc) (hs : Pc.struct = true) :
    ¬ JointConservative K ↔ ∃ n, Refuted P Pc n := by
  rw [jointConservative_iff_profile K hs]
  push Not
  constructor
  · rintro ⟨G, hG, h⟩
    let n := ((Pc.refs ×ˢ Pc.refs).map fun p => (Pc.dist G p.1 p.2).getD 0).sum
    have hn : ∀ x ∈ Pc.refs, ∀ y ∈ Pc.refs, ∀ d, Pc.dist G x y = some d → d ≤ n := fun x hx y hy d hd =>
      _root_.Organization.Redescription.le_sum_of_mem'
        (List.mem_map.2 ⟨(x, y), List.pair_mem_product.2 ⟨hx, hy⟩, by simp [hd]⟩)
    obtain ⟨G₁, hG₁, hl, h₁⟩ := exists_small_profile hG Pc.refs n hn
    obtain ⟨o, e, hc, h₂⟩ := exists_finComp hG₁ (N := profileBound Pc Pc.refs.length n) (Nat.add_le_add_left hl _)
    have hd : ∀ x ∈ Pc.refs, ∀ y ∈ Pc.refs, Pc.distB (finComp _ o e) x y = Pc.dist G x y := fun x hx y hy => by
      rw [distB_eq hc, h₂, h₁ x hx y hy]
    refine ⟨n, o, e, (Pc.completesB_iff _).2 hc, fun x hx y hy d h => hn x hx y hy d (hd x hx y hy ▸ h), fun hH => ?_⟩
    obtain ⟨H, hH, h'⟩ := (realizes_iff Pc.refs _ n fun x hx y hy d h => hn x hx y hy d (hd x hx y hy ▸ h)).2 hH
    obtain ⟨x, hx, y, hy, hne⟩ := h H hH
    exact hne ((h' x hx y hy).trans (hd x hx y hy))
  · rintro ⟨n, o, e, hc, hn, h⟩
    have hG := (Pc.completesB_iff _).1 hc
    refine ⟨_, hG, fun H hH => ?_⟩
    by_contra! hne
    exact h ((realizes_iff Pc.refs _ n hn).1 ⟨H, hH, fun x hx y hy => by rw [distB_eq hG, hne x hx y hy]⟩)

/-- Whether joint conservativity is decidable: a coarsening that is not jointly conservative has a coarse completion,
with a number of leaves computable from the sizes of the presentations, that agrees on all route questions with no
coarsened fine completion.  Given such a bound, a finite search decides.  After renaming there are finitely many coarse
completions to try.  For each, only distances between the finitely many wholes of coarse holders matter, and a fine
completion matching them can be cut down to a shortest walk for each pair and the leaves its presentation requires.
Conversely a decision procedure gives a bound, by searching for such a completion for each of the finitely many
coarsenings between presentations of a size for which it answers no.  With sound coarse containment the bound can be put
on the stage in `not_jointConservative_iff` instead.  A certificate that can be checked and exists exactly for the
jointly conservative coarsenings would give a decision procedure, by searching for a certificate and a refutation
together. -/
def refutation_bounded : Wanted :=
  ⟨∃ b : ℕ → ℕ, Computable b ∧ ∀ (P Pc : Pres) (K : Coarsening P Pc), ¬ JointConservative K →
    ∃ G, Pc.Completes G ∧ G.leaves.length ≤ b (sizeOf P + sizeOf Pc) ∧
      ∀ H, P.Completes H → ¬ Cascade.Agreement.Agree (routeObs Pc) (K.coarsen H) G⟩

end Cascade.Organization.Redescription
