import CascadeMemory.Inquiry.Revision.Redesignation

/-!
# Finding that an event was not shared

Two parts act together, and an event taken to be common to both is found to belong to one part alone.  What occurred in
each part is unchanged; only the identification of events is revised, as when a report is re-designated.  A joint word
restricts to each part's run, so a letter in a part's run lies in that part's alphabet: the letter cannot be taken out
of the alphabet while the run is kept (`shared_word_limits`).  The revision is a renaming of the letter in one run, and a
renaming that the system follows leaves the part's present at every position as it was (`present_map`).

In the example the renaming alone creates the warrant for a return of the whole: `shared_no_joint_return` against
`private_joint_returns`, with the first part and its run the same and the second part's presents unchanged
(`present_private`).

Equivalently, both words are kept and one letter less has to be matched between them: after the renaming two prefixes fit
together exactly when they agree on the other shared letters
(`Cascade.Histories.JointReturns.UnavoidableCuts.consistentCut_split_iff`).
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

/-- First, without the clause that a joint word uses only letters of the two alphabets, a letter of neither gives a
return at once, both parts standing still.  Second, the run with the shared letter has no joint word once
that letter is outside the second alphabet. -/
theorem shared_word_limits :
    (∃ w, proj AS w = uS ∧ proj BShared w = vT .s ∧ JointReturns AS BShared Sc (Tc .s) w) ∧
      ∀ B : Lab → Bool, B .s = false → ¬ ∃ w, proj B w = vT .s :=
  ⟨⟨[.y, .s, .x, .y', .s, .s'], rfl, rfl, 5, 6, by decide, by decide, rfl, rfl⟩, fun B hB ⟨w, hw⟩ => by
    have : Lab.s ∈ proj B w := hw ▸ by decide
    simp [proj, hB] at this⟩

end Cascade.Inquiry.Revision.Redesignation
