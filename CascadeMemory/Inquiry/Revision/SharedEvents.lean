import CascadeMemory.Inquiry.Revision.Redesignation

/-!
# Renaming a shared event

If a renaming of labels carries the transitions of one system along a run to those of another, and its initial present
to the same, the presents along the run are unchanged (`present_map`).  In the example of `Redesignation`, renaming
the shared letter in the second part's run leaves its presents as they were (`present_private`), and there is a joint
return after the renaming and none before (`private_joint_returns`, `shared_no_joint_return`).

Without the clause that a joint word uses only letters of the two alphabets, a letter of neither gives a joint return
in that example; and the run with the shared letter is the projection of no word once that letter is outside the
second alphabet (`shared_word_limits`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.Redesignation

theorem present_map {σ L L' : Type*} {S : DLTS σ L} {S' : DLTS σ L'} {u : List L} (ρ : L → L') (h₀ : S'.init = S.init)
    (h : ∀ l ∈ u, ∀ s, S'.δ s (ρ l) = S.δ s l) (k : ℕ) : present S' (u.map ρ) k = present S u k := by
  have key : ∀ (w : List L), (∀ l ∈ w, ∀ s, S'.δ s (ρ l) = S.δ s l) → ∀ s, S'.exec s (w.map ρ) = S.exec s w := by
    intro w
    induction w with
    | nil => intros; rfl
    | cons l w ih =>
      intro hw s
      simp only [List.map_cons, DLTS.exec, hw l (by simp), ih fun l hl => hw l (by simp [hl])]
  rw [present, present, ← List.map_take, h₀, key _ fun l hl => h l (List.mem_of_mem_take hl)]

theorem present_private (k : ℕ) : present (Tc .s') (vT .s') k = present (Tc .s) (vT .s) k :=
  present_map (S := Tc .s) (S' := Tc .s') (u := vT .s) (fun l => if l = .s then .s' else l) rfl (by
    intro l hl s
    simp only [vT, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> simp [Tc]) k

theorem shared_word_limits :
    (∃ w, proj AS w = uS ∧ proj BShared w = vT .s ∧ JointReturns AS BShared Sc (Tc .s) w) ∧
      ∀ B : Lab → Bool, B .s = false → ¬ ∃ w, proj B w = vT .s :=
  ⟨⟨[.y, .s, .x, .y', .s, .s'], rfl, rfl, 5, 6, by decide, by decide, rfl, rfl⟩, fun B hB ⟨w, hw⟩ => by
    have : Lab.s ∈ proj B w := hw ▸ by decide
    simp [proj, hB] at this⟩

end Cascade.Inquiry.Revision.Redesignation
