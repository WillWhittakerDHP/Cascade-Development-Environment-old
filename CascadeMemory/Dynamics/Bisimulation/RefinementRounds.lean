import CascadeMemory.Dynamics.Bisimulation.CoarsestStableRefinement
import CascadeMemory.Withdrawal.Ledgers.EntryLedgers

/-!
# How many rounds of splitting are enough

On a finite state space the coarsest stable refinement is reached after as many rounds as there are states
(`approx_card_eq_csr`), and with finitely many labels, decidable steps and a decidable initial partition each round can
be computed.  On an infinite state space no finite number of rounds need be enough, even when no state has
more than one successor (`countdown_no_round_enough`), although the rounds then converge in the limit
(`omegaApprox_eq_csr`).

Future equivalence of total deterministic operations, for the words over an allowed alphabet, is such a coarsest stable
refinement (`fut_iff_csr`).  So on a finite state space splitting the partition by present reports computes it.
-/

set_option autoImplicit false

namespace Cascade.Dynamics.Bisimulation

variable {S L O : Type*}

theorem approx_card_eq_csr [Finite S] (T : LTS S L) (p : Setoid S) :
    approx T p (Nat.card S) = coarsestStableRefinement T p := by
  rcases isEmpty_or_nonempty S with h | h
  · exact Setoid.ext fun x => h.elim x
  have key (n : ℕ) : approx T p n = coarsestStableRefinement T p ∨ n < Nat.card (Quotient (approx T p n)) := by
    induction n with
    | zero =>
      have : Nonempty (Quotient (approx T p 0)) := h.map (Quotient.mk _)
      exact .inr Nat.card_pos
    | succ n ih =>
      rcases ih with h | h
      · exact .inl (le_antisymm (h ▸ approx_succ_le T p n) (csr_le_approx T p _))
      by_cases e : approx T p (n + 1) = approx T p n
      · exact .inl (e.trans (approx_fixed_eq_csr T p n e))
      let f : Quotient (approx T p (n + 1)) → Quotient (approx T p n) :=
        Quotient.map' id fun _ _ => (approx_succ_le T p n ·)
      have hf : f.Surjective := fun x => x.inductionOn' fun a => ⟨Quotient.mk'' a, rfl⟩
      refine .inr (Nat.lt_of_le_of_lt h ((Nat.card_le_card_of_surjective f hf).lt_of_ne fun hc => e ?_))
      have hi := (Nat.bijective_iff_surjective_and_card f).2 ⟨hf, hc.symm⟩
      exact le_antisymm (approx_succ_le T p n) fun x y h => Quotient.exact (hi.1 (Quotient.sound h))
  exact (key _).resolve_right (not_lt.2 (Nat.card_le_card_of_surjective _ Quotient.mk_surjective))

instance decidableApprox [Fintype S] [Fintype L] (T : LTS S L) [∀ a x y, Decidable (T.step a x y)]
    (p : Setoid S) [DecidableRel p] : ∀ n, DecidableRel (approx T p n)
  | 0 => ‹DecidableRel p›
  | n + 1 => fun x y => by
    have := decidableApprox T p n
    exact inferInstanceAs (Decidable (approx T p n x y ∧ ∀ a,
      (∀ x', T.step a x x' → ∃ y', T.step a y y' ∧ approx T p n x' y') ∧
      ∀ y', T.step a y y' → ∃ x', T.step a x x' ∧ approx T p n x' y'))

theorem countdown_no_round_enough (n : ℕ) :
    let T : LTS ℕ Unit := ⟨fun _ x y => x = y + 1⟩
    approx T ⊤ n ≠ coarsestStableRefinement T ⊤ := by
  intro T h
  have together (k : ℕ) : ∀ x y, k ≤ x → k ≤ y → approx T ⊤ k x y := by
    induction k with
    | zero => exact fun _ _ _ _ => trivial
    | succ k ih =>
      refine fun x y hx hy => ⟨ih x y (by omega) (by omega), fun _ => ⟨?_, ?_⟩⟩
      · rintro x' rfl
        exact ⟨y - 1, show y = y - 1 + 1 by omega, ih _ _ (by omega) (by omega)⟩
      · rintro y' rfl
        exact ⟨x - 1, show x = x - 1 + 1 by omega, ih _ _ (by omega) (by omega)⟩
  have apart (x : ℕ) : ¬ coarsestStableRefinement T ⊤ x (x + 1) := by
    induction x with
    | zero => exact fun h => by obtain ⟨x', hx, -⟩ := (csr_isBisim T ⊤ _ _ h ()).2 0 rfl; cases hx
    | succ x ih =>
      exact fun h => by
        obtain ⟨x', hx, h'⟩ := (csr_isBisim T ⊤ _ _ h ()).2 (x + 1) rfl
        cases hx; exact ih h'
  exact apart n (h ▸ together n n (n + 1) le_rfl (by omega))

open Withdrawal.Ledgers.EntryLedger (Fut runOps) in
theorem fut_iff_csr (act : S → O → S) (obs : S → L) (Ω : Set O) (x y : S) :
    Fut act obs Ω x y ↔
      coarsestStableRefinement (Deterministic.toLTS ⟨obs, fun (o : Ω) s => act s o⟩) (Setoid.ker obs) x y := by
  let D : Deterministic S Ω L := ⟨obs, fun o s => act s o⟩
  have run (w : List Ω) (s : S) : D.run w s = runOps act s (w.map (↑)) := by
    induction w generalizing s with
    | nil => rfl
    | cons o w ih => exact ih _
  refine Iff.trans ?_ (D.csr_iff_beh x y).symm
  constructor
  · intro h
    funext w
    simpa only [Deterministic.beh, run] using h (w.map (↑)) (by simp +contextual)
  · intro h w hw
    lift w to List Ω using hw
    simpa only [Deterministic.beh, run] using congrFun h w

end Cascade.Dynamics.Bisimulation
