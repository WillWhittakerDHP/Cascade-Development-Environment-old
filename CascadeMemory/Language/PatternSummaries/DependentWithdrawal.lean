import CascadeMemory.Withdrawal.Ledgers.EntryLedgers

/-!
# Withdrawal when constituents rest on one another

Each constituent of a finite description has a label (its pattern) and rests on at most one other.  Up to isomorphism
such a forest is the multiset of its rooted dependency types.  Withdrawing a constituent also removes whatever rests on
it.  Under all such withdrawals the least reusable summary is that whole multiset (`fut_withdraw_iff`), for any
present question that tells the empty description from the others; the multiset of labels does not suffice
(`labels_not_enough`).
-/

set_option autoImplicit false

namespace Cascade.Language.PatternSummaries.DependentWithdrawal

open Cascade.Withdrawal.Ledgers.EntryLedger

variable {A : Type}

/-- Isomorphism types of finite rooted trees with nodes labelled in `A` and at most `n` levels: the label of the root
and the multiset of the types that rest on it directly.  A forest is a multiset of these. -/
def Rooted (A : Type) : ℕ → Type
  | 0 => Empty
  | n + 1 => A × Multiset (Rooted A n)

instance [DecidableEq A] : ∀ n, DecidableEq (Rooted A n)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | n + 1 => by
    have : DecidableEq (Rooted A n) := instDecidableEqRooted n
    exact inferInstanceAs (DecidableEq (A × Multiset (Rooted A n)))

/-- A constituent named by type: the type of its tree and, unless it is the root, its address among those resting on
the root. -/
def Address (A : Type) : ℕ → Type
  | 0 => Empty
  | n + 1 => Rooted A (n + 1) × Option (Address A n)

/-- Withdraw one constituent with the given address, and all that rests on it, directly or not; no effect if there is
none. -/
def withdraw [DecidableEq A] : ∀ {n : ℕ}, Multiset (Rooted A n) → Address A n → Multiset (Rooted A n)
  | 0, M, _ => M
  | _ + 1, M, (τ, none) => M.erase τ
  | _ + 1, M, (τ, some a) => if τ ∈ M then (τ.1, withdraw τ.2 a) ::ₘ M.erase τ else M

/-- The labels of all constituents, with multiplicity. -/
def labels : ∀ {n : ℕ}, Multiset (Rooted A n) → Multiset A
  | 0, _ => 0
  | _ + 1, M => M.bind fun τ => τ.1 ::ₘ labels τ.2

theorem fut_withdraw_iff [DecidableEq A] {O : Type} {n : ℕ} (obs : Multiset (Rooted A n) → O)
    (hobs : ∀ M, obs M = obs 0 → M = 0) (M N : Multiset (Rooted A n)) :
    Fut withdraw obs Set.univ M N ↔ M = N := by
  refine ⟨fun h => ?_, fun h _ _ => h ▸ rfl⟩
  match n with
  | 0 => exact Multiset.ext' fun τ => τ.elim
  | n + 1 =>
    have roots (w : List (Rooted A (n + 1))) (K : Multiset (Rooted A (n + 1))) :
        runOps withdraw K (w.map (·, none)) = K - w := by
      induction w generalizing K with
      | nil => exact (tsub_zero K).symm
      | cons τ w ih => rw [← Multiset.cons_coe, Multiset.sub_cons]; exact ih _
    have le (K L : Multiset (Rooted A (n + 1))) (h : Fut withdraw obs Set.univ K L) : L ≤ K := by
      have := h (K.toList.map (·, none)) fun _ _ => trivial
      rw [roots, roots, Multiset.coe_toList, tsub_self] at this
      exact tsub_eq_zero_iff_le.1 (hobs _ this.symm)
    exact le_antisymm (le N M fun w hw => (h w hw).symm) (le M N h)

/-- A source with one copy resting on it, and two independent constituents, all of pattern `T`: equal labels, but
withdrawing the source leaves nothing in the first and one constituent in the second. -/
theorem labels_not_enough [DecidableEq A] (T : A) :
    let leaf : Rooted A 1 := (T, 0)
    let source : Rooted A 2 := (T, {leaf})
    let single : Rooted A 2 := (T, 0)
    labels {source} = {T, T} ∧ labels {single, single} = {T, T} ∧
      labels (withdraw {source} (source, none)) = 0 ∧
      labels (withdraw {single, single} (single, none)) = {T} := by
  exact ⟨rfl, rfl, congrArg labels (Multiset.erase_cons_head _ _), congrArg labels (Multiset.erase_cons_head _ _)⟩

end Cascade.Language.PatternSummaries.DependentWithdrawal
