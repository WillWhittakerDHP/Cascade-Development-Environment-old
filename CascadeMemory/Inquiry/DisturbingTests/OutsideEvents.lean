import CascadeMemory.Inquiry.DisturbingTests.SmallestForks

/-!
# Outside events between tests

Changes that nobody asked for, dated by the number of tests performed, enter a model of tests by making the clock and
the course of events part of the state (`Model.withEvents`). Every theorem about models that does not assume finitely
many states then applies to plans timed against the events, `Model.refines_of_greatest` among them. If the events are
tests performed by others in a known order, whatever is told apart in their presence is told apart by one strategy that
may use their tests as well as one's own (`Model.exists_run_eq_of_others`). So unrequested steps supply at most what
access to those tests would. An event that sends two states to one is a loss: no later test in that course tells them
apart, so what the event would destroy must be read before its date.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model

variable {X E Y I C : Type}

/-- The tests of `M` in a course of events `c`, which after the `n`-th test (from `0`) changes the state by `U c n`.
To let events pass, a test that reads and changes nothing must be among the tests. The course may be unknown, since a
family of states can contain several, but it must be fixed in advance: events that are random, or that react to the
tests, are left out. -/
def withEvents (M : Model X E Y) (U : C → ℕ → X → X) : Model (X × C × ℕ) E Y where
  read e s := M.read e s.1
  effect e s := (U s.2.1 s.2.2 (M.effect e s.1), s.2.1, s.2.2 + 1)

theorem run_seq (M : Model X E Y) (w : List E) (k : List Y → Tree E Y) (x : X) :
    M.run (Tree.seq w k) x = M.run (preset w) x ++ M.run (k (M.run (preset w) x)) (M.final w x) := by
  induction w generalizing k x with
  | nil => rfl
  | cons e w ih => exact congrArg _ (ih _ _)

theorem exists_run_eq_of_others (M : Model X E Y) (own : I → E) (others : C → ℕ → List E) (c : C) (n : ℕ)
    (t : Tree I Y) : ∃ t' : Tree E Y, ∀ x x', M.run t' x = M.run t' x' →
      (withEvents ⟨M.read ∘ own, M.effect ∘ own⟩ fun c n => M.final (others c n)).run t (x, c, n) =
        (withEvents ⟨M.read ∘ own, M.effect ∘ own⟩ fun c n => M.final (others c n)).run t (x', c, n) := by
  induction t generalizing n with
  | stop => exact ⟨.stop, fun _ _ _ => rfl⟩
  | ask e k ih =>
    choose t' ht' using fun y => ih y (n + 1)
    refine ⟨.ask (own e) fun y => Tree.seq (others c n) fun _ => t' y, fun x x' h => ?_⟩
    obtain ⟨h₁, h₂⟩ := List.cons.inj h
    rw [run_seq, run_seq, ← h₁] at h₂
    have h₃ := (List.append_inj h₂ (by simp only [length_run_preset])).2
    refine List.cons_eq_cons.2 ⟨h₁, (ht' _ _ _ h₃).trans ?_⟩
    simp only [withEvents, Function.comp_apply, h₁]

end Cascade.Inquiry.DisturbingTests.AdaptivePlans.Model
