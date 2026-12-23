import CascadeMemory.Organization.Laws.Separable

/-!
# Laws on a single bearer

With a single bearer every law is pointwise (`pointwise_of_unique`).
-/

set_option autoImplicit false

namespace Cascade.Organization.SeparableLaws
open Organization.Laws

theorem pointwise_of_unique {β P C : Type} [Unique β] (L : Organization.Laws.Law β P C) : Pointwise L :=
  (pointwise_iff_recombination L).2 fun c h => by
    obtain ⟨c', b', hc', e⟩ := h default
    have : c' = c := congrArg ofSigs (funext fun b => by
      rw [Unique.eq_default b, ← e, Unique.eq_default b'] : sigC c' = sigC c)
    exact this ▸ hc'

end Cascade.Organization.SeparableLaws
