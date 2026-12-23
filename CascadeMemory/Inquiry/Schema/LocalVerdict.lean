import CascadeMemory.FinHigraph.Descendants.Cyclic
import Inquiry.Locality

/-!
# The local procedure without full validation

A verdict of the local procedure is the semantic answer whenever containment is acyclic
(`localVerdict_sound`); `Inquiry.local_eq_semanticAnswer` asks for the whole check `checkWF`, of which only this part is
used.  The guard search needs nothing, by `Cascade.FinHigraph.Descendants.runPolar_sound`.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Schema
open Cascade _root_.Inquiry

theorem localVerdict_sound {I : Input} {q : Question} {P : GV → Bool} {b : Option ℕ} {v : Verdict}
    (hc : I.org.H.acyclicCheck = true) (h : localVerdict I q P b = some (.verdict v)) : v = semanticAnswer I q := by
  unfold localVerdict at h
  split_ifs at h with hs
  split at h
  · rename_i v0 e
    have hg := FinHigraph.Descendants.runPolar_sound e
    split_ifs at h with h0
    · cases h
      exact ((semanticAnswer_noAdmissible_iff I q).2 ((guard_noAdmissible_iff I).1 (hg.symm.trans h0))).symm
    · have hne : ∃ W, Admissible I W := by_contra fun hn => h0 (hg.trans ((guard_noAdmissible_iff I).2 hn))
      split at h <;> cases h
      rename_i F S _ _ er
      have key a := Bool.eq_iff_iff.2 ((local_poss_iff I q P hc hs hne er a).trans (possSem_has I q a).symm)
      have k1 := key .yes; have k2 := key .no; have k3 := key .inapplicable
      rw [semanticAnswer]
      congr 1
      cases h' : Reference.possOf F S; cases h'' : possSem I q
      simp_all [Poss.has]
  · rename_i hn
    exact absurd (Option.some.inj h) (hn v)

end Cascade.Inquiry.Schema
