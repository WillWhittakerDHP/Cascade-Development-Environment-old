import CascadeMemory.Dynamics.FutureEquivalence.Recurrence
import CascadeMemory.Withdrawal.Ledgers.EntryLedgers

/-!
# Finitely many observations decide future equivalence

On a finite set of `N` states, two states whose answers agree after every word of at most `N - 1` allowed operations are
future equivalent (`fut_of_short_words`).  Without operations to choose, that is the present observation and `N - 1`
further ones (`futEq_of_first_observations`), so whether a trajectory has returned in future equivalence can be tested.
-/

set_option autoImplicit false

namespace Cascade.Dynamics.FutureEquivalence

open Withdrawal.Ledgers.EntryLedger (Fut runOps runOps_cons le_fut)

theorem fut_of_short_words {S Op O : Type*} [Finite S] {act : S → Op → S} {obs : S → O} {Ω : Set Op} {x y : S}
    (h : ∀ w : List Op, w.length < Nat.card S → (∀ o ∈ w, o ∈ Ω) → obs (runOps act x w) = obs (runOps act y w)) :
    Fut act obs Ω x y := by
  let E (n : ℕ) : Setoid S := Setoid.ker fun s (w : {w : List Op // w.length ≤ n ∧ ∀ o ∈ w, o ∈ Ω}) =>
    obs (runOps act s w)
  have hE {n s t} : E n s t ↔ ∀ w : List Op, w.length ≤ n → (∀ o ∈ w, o ∈ Ω) →
      obs (runOps act s w) = obs (runOps act t w) :=
    ⟨fun h w hw hΩ => congrFun h ⟨w, hw, hΩ⟩, fun h => funext fun w => h w w.2.1 w.2.2⟩
  have : Nonempty S := ⟨x⟩
  have key (n : ℕ) : (∀ s t, E n s t → Fut act obs Ω s t) ∨ n < Nat.card (Quotient (E n)) := by
    induction n with
    | zero => have : Nonempty (Quotient (E 0)) := ⟨Quotient.mk _ x⟩; exact .inr Nat.card_pos
    | succ n ih =>
      have hle : E (n + 1) ≤ E n := fun s t h => hE.2 fun w hw => hE.1 h w (hw.trans n.le_succ)
      rcases ih with h | h
      · exact .inl fun s t hs => h s t (hle hs)
      by_cases e : E n ≤ E (n + 1)
      · exact .inl fun s t hs => le_fut (E n) (fun s t h => hE.1 h [] (Nat.zero_le _) (by simp))
          (fun s t o ho h => hE.2 fun w hw hΩ => hE.1 (e h) (o :: w) (Nat.succ_le_succ hw) (by simpa [ho] using hΩ))
          (hle hs)
      let f : Quotient (E (n + 1)) → Quotient (E n) := Quotient.map' id fun _ _ => (hle ·)
      have hf : f.Surjective := fun q => q.inductionOn' fun a => ⟨Quotient.mk'' a, rfl⟩
      refine .inr (Nat.lt_of_le_of_lt h ((Nat.card_le_card_of_surjective f hf).lt_of_ne fun hc => e fun s t h => ?_))
      exact Quotient.exact (((Nat.bijective_iff_surjective_and_card f).2 ⟨hf, hc.symm⟩).1 (Quotient.sound h))
  have hN : 0 < Nat.card S := Nat.card_pos
  rcases key (Nat.card S - 1) with h' | h'
  · exact h' x y (hE.2 fun w hw => h w (by omega))
  · have hc := Nat.card_le_card_of_surjective _ (Quotient.mk_surjective (s := E (Nat.card S - 1)))
    have hi := (Nat.bijective_iff_surjective_and_card _).2 ⟨Quotient.mk_surjective, le_antisymm (by omega) hc⟩
    exact hi.1 (Quotient.sound (hE.2 fun w hw => h w (by omega))) ▸ fun _ _ => rfl

theorem futEq_of_first_observations {X O : Type} [Finite X] {f : X → X} {h : X → O} {x y : X}
    (H : ∀ k < Nat.card X, h (f^[k] x) = h (f^[k] y)) : FutEq f h x y := by
  have run (w : List Unit) (s : X) : runOps (fun s _ => f s) s w = f^[w.length] s := by
    induction w generalizing s with
    | nil => rfl
    | cons o w ih => exact ih (f s)
  intro k
  simpa [run] using fut_of_short_words (act := fun s (_ : Unit) => f s) (Ω := Set.univ)
    (fun w hw _ => by simpa only [run] using H _ hw) (List.replicate k ()) (by simp)

end Cascade.Dynamics.FutureEquivalence
