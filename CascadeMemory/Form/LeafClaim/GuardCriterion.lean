import CascadeMemory.Form.LeafClaim.FlagExactness
import CascadeMemory.Inquiry.Wanted

/-!
# When the flag translation is exact

`Guarded` is sufficient for the flag translation to be exact and not necessary (`Guards.guard_not_necessary`).  The
open statement proposes a condition on the presentation and the same-site atoms that would be both.
-/

set_option autoImplicit false

namespace Cascade.Form.LeafClaim.FlagTranslation
open _root_.Form _root_.Form.Pres CodedFragment

/-- **An exact guard.**  Every compiled witness has a situation with the same answers to all formulas within `Φ`
exactly when each same-site atom `t` with a feature can be realized at each open holder `h` below its target.  That is:
whenever a completion has a direct connection from the source of `t` to `h`, some completion with the same routes and
the same existing referents has one, between holders `o` and `o'`, from below the source of `t` to `h` or a whole of `h`
below the target, at which every atom of `Φ` that a leaf with just the features of `t` would make true is one the flag
of `t` at `h` implies. -/
def exact_iff_realizable : Wanted :=
  ⟨∀ (P : Pres) (Φ : SF), P.struct = true →
    ((∀ G v, P.Completes G → (flagLaws P Φ).holds P G v →
        ∃ H w, P.Completes H ∧ ∀ χ, Φ.Within χ → ((cF0 P Φ χ).holds P G v ↔ χ.holds P H w)) ↔
      ∀ t ∈ Φ.sames, t.1 ≠ [] → ∀ h ∈ opensBelow P t.2.2, ∀ G, P.Completes G → P.Ans G [t.2.1] [h] 1 →
        ∃ H, P.Completes H ∧ (∀ S T ℓ, P.Ans G S T ℓ ↔ P.Ans H S T ℓ) ∧ (∀ x, P.Exists G x ↔ P.Exists H x) ∧
          ∃ f ∈ H.E, ∃ o o', H.owner f.1 = some o ∧ H.owner f.2 = some o' ∧
            t.2.1 ∈ P.ups o ∧ t.2.2 ∈ P.ups o' ∧ o' ∈ P.ups h ∧
            ∀ j ∈ Φ.sames, j.1 ≠ [] → j.1 ⊆ t.1 → j.2.1 ∈ P.ups o → j.2.2 ∈ P.ups o' → j.2.1 ∈ P.ups t.2.1)⟩

end Cascade.Form.LeafClaim.FlagTranslation
