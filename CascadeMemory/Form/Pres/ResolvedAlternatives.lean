import Cascade.Language.Sandwich
import Form.Witness

/-!
# Finitely many least completions

A presentation with sound containment need not have one completion that maps into all the others. The least
completions of its resolved alternatives together do that: they are completions, and every completion receives a
homomorphism from one of them.  So a presentation that is not resolved can still have a single completion that decides
which routes are certain: it does when it has one resolved alternative, as when the only thing unresolved is a
known connection to a closed whole with one holder.
-/

set_option autoImplicit false

namespace Cascade.Form.Pres
open _root_.Form _root_.Form.Pres Language Language.Completions

theorem alternatives_bot_coinitial {P : Pres} (hs : P.struct = true) :
    (∀ A ∈ P.resolveAlts, P.Completes A.bot) ∧
      ∀ G, P.Completes G → ∃ A ∈ P.resolveAlts, Nonempty (Hom (compInterp P A.bot) (compInterp P G)) := by
  refine ⟨fun A hA => (P.resolveAlts_exact hs _).2 ⟨A, hA, A.bot_completes (P.resolveAlts_resolved hA)⟩,
    fun G hG => ?_⟩
  obtain ⟨A, hA, hAG⟩ := (P.resolveAlts_exact hs G).1 hG
  have e : ∀ H, compInterp A H = compInterp P H := fun H => by
    have : A.den = P.den := by funext K x a; exact propext ((P.resolveAlts_tree hA).den K x a)
    unfold compInterp; congr 1; funext r es; cases r <;> simp [compHolds, this]
  exact ⟨A, hA, e A.bot ▸ e G ▸ ⟨botHom ((P.resolveAlts_struct hA).trans hs) hAG⟩⟩

end Cascade.Form.Pres
