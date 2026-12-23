import CascadeMemory.Form.Graph.Certificates.TranslatedObservation
import Cascade.Relational

/-!
# When a quotient network keeps bounded reachability

Identifying vertices along `f` keeps walks and their lengths, so it can only add bounded verdicts. It adds none
between classes exactly when every walk followed by an edge from the class it ends in can be replaced, class to
class, by a walk no longer than the two together. This is `Cascade.Relational.push_tc_exact_iff` with lengths.
-/

set_option autoImplicit false

namespace Cascade.Form.Graph.Certificates.TranslatedObservation

open Cascade.Relational (push)

theorem nreach_succ_iff {V : Type*} {E : V → V → Prop} {n : ℕ} {x z : V} :
    NReach E (n + 1) x z ↔ ∃ y, NReach E n x y ∧ E y z := by
  induction n generalizing x with
  | zero => simp [NReach]
  | succ n ih =>
    exact ⟨fun ⟨a, e, h⟩ => let ⟨y, h, e'⟩ := ih.1 h; ⟨y, ⟨a, e, h⟩, e'⟩,
      fun ⟨y, ⟨a, e, h⟩, e'⟩ => ⟨a, e, ih.2 ⟨y, h, e'⟩⟩⟩

variable {V W : Type} (f : V → W) (E : V → V → Prop)

theorem NReach.push {n : ℕ} {x y : V} (h : NReach E n x y) : NReach (push f E) n (f x) (f y) := by
  induction n generalizing x with
  | zero => exact congrArg f h
  | succ n ih => obtain ⟨z, e, h⟩ := h; exact ⟨f z, ⟨x, z, rfl, rfl, e⟩, ih h⟩

/-- Exactness is between classes: some members realize the route. For every pair of members even `n = 0`
forces `f` to be injective. -/
theorem push_reachLe_exact_iff :
    (∀ x y n, ReachLe (Relational.push f E) (f x) (f y) n →
        ∃ x' y', f x' = f x ∧ f y' = f y ∧ ReachLe E x' y' n) ↔
      ∀ m x y y' z, NReach E m x y → f y = f y' → E y' z →
        ∃ x' z', f x' = f x ∧ f z' = f z ∧ ReachLe E x' z' (m + 1) := by
  constructor
  · exact fun h m x y y' z hr hy e => h x z (m + 1)
      ⟨m + 1, le_rfl, nreach_succ_iff.2 ⟨f y, hr.push f E, y', z, hy.symm, rfl, e⟩⟩
  · rintro h x y n ⟨k, hk, hr⟩
    suffices ∀ k c, NReach (Relational.push f E) k (f x) c → ∃ x' y', f x' = f x ∧ f y' = c ∧ ReachLe E x' y' k by
      obtain ⟨x', y', hx, hy, m, hm, hr⟩ := this k _ hr
      exact ⟨x', y', hx, hy, m, hm.trans hk, hr⟩
    intro k
    induction k with
    | zero => rintro _ rfl; exact ⟨x, x, rfl, rfl, 0, le_rfl, rfl⟩
    | succ k ih =>
      intro c hc
      obtain ⟨d, hd, y', z, hy', rfl, e⟩ := nreach_succ_iff.1 hc
      obtain ⟨x', y, hx, hy, m, hm, hr⟩ := ih d hd
      obtain ⟨x'', z', hx', hz, l, hl, hr⟩ := h m x' y y' z hr (hy.trans hy'.symm) e
      exact ⟨x'', z', hx'.trans hx, hz, l, by omega, hr⟩

end Cascade.Form.Graph.Certificates.TranslatedObservation
