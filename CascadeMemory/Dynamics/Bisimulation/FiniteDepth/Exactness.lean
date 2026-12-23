import CascadeMemory.Dynamics.Bisimulation.FiniteDepth.Obstruction

/-!
# An ω-coarse language whose agreement is not bisimilarity

Some ω-coarse language has agreement equal to bisimilarity iff no pair is kept together by every finite stage without
being bisimilar (`exists_omegaCoarse_P_iff_no_pair`).  The equivalence fails for an arbitrary ω-coarse language in place
of some language (`universal_exactness_fails`).  Witness: the complete graph on `ℕ` with the discrete initial partition
`⊥`.  There is no such pair (`no_pair_bot`), yet the constant one-question language is finite-depth, hence ω-coarse, and
its agreement is not bisimilarity (`constLang_not_P`).
-/

namespace Cascade.Dynamics.Bisimulation.FiniteDepth.Exactness

open Bisimulation
open Cascade.Agreement
open FiniteDepth

def constLang : Unit → ℕ → Unit := fun _ _ => ()

theorem no_pair_bot :
    ∀ m m', omegaApprox completeGraph ⊥ m m' → Bisimilar completeGraph ⊥ m m' := by
  intro m m' h
  have h0 : (⊥ : Setoid ℕ) m m' := (omegaApprox_iff _ _ _ _).1 h 0
  have e : m = m' := h0
  subst e
  refine ⟨fun x y => x = y, ⟨?_, ?_⟩, rfl⟩
  · rintro x y rfl a
    exact ⟨fun x' hx => ⟨x', hx, rfl⟩, fun y' hy => ⟨y', hy, rfl⟩⟩
  · rintro x y rfl
    exact (⊥ : Setoid ℕ).refl' x

theorem constLang_finiteDepth : FiniteDepth completeGraph ⊥ constLang :=
  fun _ => ⟨0, fun _ _ _ => rfl⟩

theorem constLang_not_P : ¬ AgreeIsBisimilarity completeGraph ⊥ constLang := by
  intro hP
  obtain ⟨R, ⟨_, hp⟩, h⟩ := (hP 0 1).1 (fun _ => rfl)
  have h01 : (0 : ℕ) = 1 := hp 0 1 h
  exact absurd h01 (by decide)

theorem universal_exactness_fails :
    ¬ ∀ (M L : Type) (T : LTS M L) (p : Setoid M) (ι α : Type) (obs : ι → M → α),
        OmegaCoarse T p obs →
          (AgreeIsBisimilarity T p obs ↔ ∀ m m', omegaApprox T p m m' → Bisimilar T p m m') :=
  fun h => constLang_not_P ((h ℕ Unit completeGraph ⊥ Unit Unit constLang
    (finiteDepth_omegaCoarse _ _ _ constLang_finiteDepth)).2 no_pair_bot)

end Cascade.Dynamics.Bisimulation.FiniteDepth.Exactness
