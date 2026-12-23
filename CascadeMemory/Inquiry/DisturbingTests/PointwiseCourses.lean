import CascadeMemory.Inquiry.DisturbingTests.ForkExclusion

/-!
# A strategy for each state

With finitely many tests that alter no reading, a strategy for each state gives one fixed list for all states
(`fixed_of_pointwise_of_read_effect`), as reading every test does when tests disturb nothing.  Once a test alters what
later tests read this fails: with three states and tests that reset the state, each state has its strategy and no
single strategy settles (`Reset`).  When a single strategy can be replaced by a fixed list is `indispensable_iff`.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans

variable {X E Y : Type}

namespace Model
variable (M : Model X E Y)

/-- Each state has a strategy that tells it apart from every state it is paired with in `D`. -/
def Pointwise (D : Pairs X) : Prop := ∀ x, ∃ t : Tree E Y, ∀ x', D x x' → M.run t x ≠ M.run t x'

theorem fixed_of_pointwise_of_read_effect [Finite E]
    (h : ∀ e e' x, M.read e' (M.effect e x) = M.read e' x) {D : Pairs X} (hD : M.Pointwise D) : M.fixed D := by
  have hf : ∀ p e x, M.read e (M.final p x) = M.read e x := by
    intro p
    induction p with
    | nil => exact fun _ _ => rfl
    | cons a p ih => exact fun e x => (ih e _).trans (h a e x)
  cases nonempty_fintype E
  refine ⟨Finset.univ.toList, fun x x' hd heq => ?_⟩
  obtain ⟨t, ht⟩ := hD x
  refine ht x' hd (M.run_eq_of_read_final t fun p e => ?_)
  obtain ⟨q, r, hq⟩ := List.append_of_mem (Finset.mem_toList.2 (Finset.mem_univ e))
  simpa only [hf] using (M.run_preset_eq_iff _ x x').1 heq q e ⟨r, by simp [hq]⟩

end Model

namespace Reset

/-- Three states; test `i` asks whether the state is `i` and then resets it to `0`. -/
def model : Model (Fin 3) (Fin 3) Bool where
  read i x := decide (x = i)
  effect _ _ := 0

theorem pointwise : model.Pointwise (disagreements (fun _ => True) id) := by
  intro x
  refine ⟨.ask x fun _ => .stop, fun x' ⟨_, _, hne⟩ h => hne ?_⟩
  simp only [Model.run, model, decide_true, List.cons.injEq, and_true] at h
  exact (of_decide_eq_true h.symm).symm

theorem not_adaptive : ¬ model.adaptive (disagreements (fun _ => True) id) := by
  rintro ⟨_ | ⟨e, k⟩, ht⟩
  · exact ht 0 1 ⟨trivial, trivial, by decide⟩ rfl
  · fin_cases e
    · exact ht 1 2 ⟨trivial, trivial, by decide⟩ (by simp [Model.run, model])
    · exact ht 0 2 ⟨trivial, trivial, by decide⟩ (by simp [Model.run, model])
    · exact ht 0 1 ⟨trivial, trivial, by decide⟩ (by simp [Model.run, model])

end Reset

end Cascade.Inquiry.DisturbingTests.AdaptivePlans
