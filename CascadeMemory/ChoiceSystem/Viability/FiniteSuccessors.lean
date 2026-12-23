import Mathlib
import CascadeMemory.ChoiceSystem.Viability.FormedPresents

open Cascade.ChoiceSystem.Viability.FormedPresents
  (Sys viabChoice mem_P_viabChoice_iff mem_iter_viabChoice_succ_iff)
open Cascade.ChoiceSystem.Predecessor (P iter L V V_sub_L iter_antitone)

/-!
# Finitely many admitted successor states per state suffice for the viability limit

For the choice system `viabChoice T` of a relational system
(`ChoiceSystem/Viability/FormedPresents.lean`), the viability kernel `V (viabChoice T)` equals the
intersection `L (viabChoice T)` of the `n`-step formed sets when each state of that intersection has only
finitely many admitted successor states, over all inputs (`viab_eq_iInter_of_finiteSucc`).  States and
inputs may be infinite; on a finite state type the hypothesis always holds.  For a hypothesis
`hfin : ∀ s ∈ T.adm, (succSet T s).Finite` on all admitted states, use
`viab_eq_iInter_of_finiteSucc T fun s hs => hfin s (Set.mem_iInter.1 hs 0)`.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cascade.ChoiceSystem.Viability

variable {S X : Type}

variable (T : Sys S X)

/-- Admitted successor states of `s`, over all inputs. -/
def succSet (s : S) : Set S := {t | t ∈ T.adm ∧ ∃ x, T.step s x t}

theorem viab_eq_iInter_of_finiteSucc (hfin : ∀ s ∈ L (viabChoice T), (succSet T s).Finite) :
    V (viabChoice T) = L (viabChoice T) := by
  apply Set.Subset.antisymm
  · exact V_sub_L _
  · apply OrderHom.le_gfp
    intro s hs
    have hsn : ∀ n, s ∈ iter (viabChoice T) n := Set.mem_iInter.1 hs
    have hadm : s ∈ T.adm := hsn 0
    haveI : Finite (succSet T s) := (hfin s hs).to_subtype
    let c : ℕ → Set (succSet T s) := fun n => {t | t.1 ∈ iter (viabChoice T) n}
    have hc : Antitone c := fun m n hmn t ht => iter_antitone _ hmn ht
    have hne : ∀ n, (c n).Nonempty := by
      intro n
      obtain ⟨-, x, t, hst, ht⟩ := (mem_iter_viabChoice_succ_iff T).1 (hsn (n + 1))
      have htadm : t ∈ T.adm := iter_antitone _ (Nat.zero_le n) ht
      exact ⟨⟨t, htadm, x, hst⟩, ht⟩
    obtain ⟨n₀, hn₀⟩ := WellFoundedLT.antitone_chain_condition hc
    obtain ⟨t, ht⟩ := hne n₀
    have hall : ∀ m, t.1 ∈ iter (viabChoice T) m := by
      intro m
      rcases le_total m n₀ with h | h
      · exact iter_antitone _ h ht
      · have : c n₀ = c m := hn₀ m h
        have ht' : t ∈ c m := this ▸ ht
        exact ht'
    obtain ⟨x, hx⟩ := t.2.2
    exact (mem_P_viabChoice_iff T).2 ⟨hadm, x, t.1, hx, t.2.1, Set.mem_iInter.2 hall⟩

end Cascade.ChoiceSystem.Viability
