import CascadeMemory.Settling.Obstructions.Characterization
import CascadeMemory.Settling.Remedies.ReportSufficiency

/-!
# Checking a supplied hypothesis about an instrument

A remedy may rest on a hypothesis about a hidden coordinate, such as one polarity shared by both channels of an instrument.
Such a hypothesis `H` is a set of lifted cases, and "is the case in `H`?" is a question like any other: with finite access it
can be settled iff every nonempty inseparable set of live lifted cases lies in `H` or outside it
(`settleable_iff_no_obstruction`).  Tests of the original cases settle it only if the original case already decides it
(`mem_iff_of_settleable_through`).

For the two-channel instrument the readings settle parity given one polarity, but every reading occurs with one polarity, so
none refutes it, and the instrument alone never settles whether it holds.  With a separate test of parity it does, in two
readings; but once the instrument is read, one polarity holds iff the parity is that of the reading, so checking the
hypothesis takes the answer to the original question (`shared_polarity`).
-/

set_option autoImplicit false

namespace Cascade.Settling.Remedies

variable {X X' ι O : Type}

theorem mem_iff_of_settleable_through (π : X' → X) {t : ι → X → O} {A : Set ι} {n : ℕ} {Γ H : Set X'}
    (h : Settleable (fun x (p : Prop) => p ↔ x ∈ H) (fun i x => t i (π x)) A n Γ) {a b : X'} (ha : a ∈ Γ) (hb : b ∈ Γ)
    (hab : π a = π b) : a ∈ H ↔ b ∈ H := by
  obtain ⟨σ, -, hs⟩ := h
  by_contra hne
  exact not_settles_of_inseparable (fun x (p : Prop) => p ↔ x ∈ H) (fun i x => t i (π x)) (fun i => congrArg (t i) hab)
    (fun p hp => hne (hp.1.symm.trans hp.2)) σ Γ ha hb hs

namespace Examples.SharedVersusSeparateTests

/- On an original case the instrument is a relation, with two possible readings. -/
theorem range_inst1 (x y : Bool) : Set.range (fun h => inst1 () (x, y, h)) = {(x, y), (!x, !y)} := by
  ext o
  simp [inst1]

/- Test `false` is the instrument, and test `true` reads the parity. -/
theorem shared_polarity :
    let H : Set Case2 := {c | c.2.2.1 = c.2.2.2}
    let t : Bool → Case2 → Bool × Bool := fun i c => if i then (xor c.1 c.2.1, false) else inst2 () c
    let Q : Case2 → Prop → Prop := fun c p => p ↔ c ∈ H
    Settleable R2 t {false} 1 H ∧ inst2 () '' H = Set.univ ∧ (∀ n, ¬ Settleable Q t {false} n Set.univ) ∧
      Settleable Q t Set.univ 2 Set.univ ∧ ∀ c, c ∈ H ↔ xor c.1 c.2.1 = xor (inst2 () c).1 (inst2 () c).2 := by
  intro H t Q
  have key : ∀ c : Case2, c ∈ H ↔ xor c.1 c.2.1 = xor (inst2 () c).1 (inst2 () c).2 := by
    simp only [H, Set.mem_setOf_eq]; decide
  refine ⟨⟨.ask false fun o => .stop (xor o.1 o.2), ⟨rfl, fun _ => trivial⟩, ?_⟩, ?_, fun n => ?_,
    ⟨.ask false fun o => .ask true fun p => .stop (p.1 = xor o.1 o.2), ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩, ?_⟩,
    key⟩
  · rintro o c ⟨hc, rfl⟩
    exact ((key c).1 hc).symm
  · refine Set.eq_univ_of_forall fun o => ⟨(o.1, o.2, false, false), rfl, by simp [inst2]⟩
  · refine not_settleable_of_obstruction Q t {false} (Δ := {(false, false, false, false), (false, true, false, true)})
      (Set.subset_univ _) (Set.insert_nonempty ..) ?_ ?_ n
    · rintro _ rfl x (rfl | rfl) x' (rfl | rfl) <;> rfl
    · rintro ⟨p, hp⟩
      have h1 := hp _ (.inl rfl)
      have h2 := hp _ (.inr rfl)
      simp [Q, H] at h1 h2
      exact h2 h1
  · rintro o p c ⟨⟨-, rfl⟩, rfl⟩
    exact (key c).symm

end Examples.SharedVersusSeparateTests

end Cascade.Settling.Remedies
