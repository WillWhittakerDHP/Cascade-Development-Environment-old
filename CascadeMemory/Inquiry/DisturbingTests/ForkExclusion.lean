import CascadeMemory.Inquiry.DisturbingTests.DecisionCounts
import Mathlib.Data.List.ReduceOption

/-!
# When fixed lists replace strategies at every position

Finitely many tests that alter no reading exclude forks at every position. If only the effects are known, and
the readings may be anything, the effects exclude forks exactly when one list of tests links, for each test and
each two states, whatever the test could meet after any other course (`fixed_of_adaptive_iff_linked`; the
states there carry an inert mode, which one more test may read).

A fork that can be reached need not make a strategy necessary at the start, even if the test that selects at the
fork would, performed first, spend every way of settling the question (`Display`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans

open Relation

variable {X E Y : Type}

namespace Model
variable (M : Model X E Y)

theorem run_preset_eq_iff (w : List E) (x x' : X) :
    M.run (preset w) x = M.run (preset w) x' ↔
      ∀ p e, p ++ [e] <+: w → M.read e (M.final p x) = M.read e (M.final p x') := by
  induction w generalizing x x' with
  | nil => simp [preset, run]
  | cons a w ih =>
    rw [run_preset_cons, run_preset_cons, List.cons.injEq, ih]
    constructor
    · rintro ⟨h0, h⟩ p e hp
      cases p with
      | nil => simp_all [final]
      | cons b p =>
        obtain ⟨rfl, hp⟩ := List.cons_prefix_cons.1 hp
        exact h p e hp
    · intro h
      exact ⟨h [] a (by simp), fun p e hp => h (a :: p) e (List.cons_prefix_cons.2 ⟨rfl, hp⟩)⟩

theorem run_eq_of_read_final (t : Tree E Y) {x x' : X}
    (h : ∀ p e, M.read e (M.final p x) = M.read e (M.final p x')) : M.run t x = M.run t x' := by
  induction t generalizing x x' with
  | stop => rfl
  | ask e k ih =>
    have h0 : M.read e x = M.read e x' := h [] e
    simp only [run, h0, ih _ fun p e' => h (e :: p) e']

theorem fixed_of_adaptive_of_read_effect [Finite E]
    (h : ∀ e e' x, M.read e' (M.effect e x) = M.read e' x) {D : Pairs X} (hD : M.adaptive D) : M.fixed D := by
  obtain ⟨t, ht⟩ := hD
  have hf : ∀ p e x, M.read e (M.final p x) = M.read e x := by
    intro p
    induction p with
    | nil => exact fun _ _ => rfl
    | cons a p ih => exact fun e x => (ih e _).trans (h a e x)
  cases nonempty_fintype E
  refine ⟨Finset.univ.toList, fun x x' hd heq => ht x x' hd (M.run_eq_of_read_final t fun p e => ?_)⟩
  obtain ⟨q, r, hq⟩ := List.append_of_mem (Finset.mem_toList.2 (Finset.mem_univ e))
  simpa only [hf] using (M.run_preset_eq_iff _ x x').1 heq q e ⟨r, by simp [hq]⟩

end Model

/-- Tests with the effects `eff` and any readings, on states that carry a mode no test changes, together with one
harmless test `none` that reads the mode alone. -/
def withModes {I : Type} (eff : E → X → X) (mode : I → Y) (read : E → I × X → Y) : Model (I × X) (Option E) Y where
  read | none, z => mode z.1 | some e, z => read e z
  effect | none, z => z | some e, z => (z.1, eff e z.2)

/-- The state after the tests `p`. -/
abbrev after (eff : E → X → X) (p : List E) (x : X) : X := p.foldl (fun z e => eff e z) x

/-- The states that test `e` meets when the list `w` is performed on `x` (left) and on `x'` (right), each time
joined to one another. Readings of `e` that do not tell `x` from `x'` during `w` are constant on what this links. -/
def Linked (eff : E → X → X) (w : List E) (e : E) (x x' : X) : X ⊕ X → X ⊕ X → Prop :=
  EqvGen fun a b => ∃ p, p ++ [e] <+: w ∧ a = .inl (after eff p x) ∧ b = .inr (after eff p x')

theorem final_withModes {I : Type} (eff : E → X → X) (mode : I → Y) (read : E → I × X → Y) (p : List (Option E))
    (z : I × X) : (withModes eff mode read).final p z = (z.1, after eff p.reduceOption z.2) := by
  induction p generalizing z with
  | nil => rfl
  | cons a p ih => cases a <;> simp [Model.final, ih, withModes, List.reduceOption_cons_of_some, List.reduceOption_cons_of_none]

theorem fixed_of_adaptive_iff_linked (eff : E → X → X) :
    (∀ (I Y : Type) (mode : I → Y) (read : E → I × X → Y) (D : Pairs (I × X)),
        (withModes eff mode read).adaptive D → (withModes eff mode read).fixed D) ↔
      ∃ w : List E, ∀ e p x x', Linked eff w e x x' (.inl (after eff p x)) (.inr (after eff p x')) := by
  constructor
  · intro H
    by_contra hn
    push Not at hn
    choose e p x x' h using hn
    let G (w : List E) := Linked eff w (e w) (x w) (x' w) (.inl (after eff (p w) (x w)))
    obtain ⟨v, hv⟩ := H (List E × Bool) (List E ⊕ Prop) (fun i => .inl i.1)
      (fun a z => .inr (a = e z.1.1 ∧ G z.1.1 (if z.1.2 then .inr z.2 else .inl z.2)))
      (fun a b => ∃ w, a = ((w, false), x w) ∧ b = ((w, true), x' w))
      ⟨.ask none (Sum.elim (fun w => preset ((p w ++ [e w]).map some)) fun _ => .stop), by
        rintro _ _ ⟨w, rfl, rfl⟩ heq
        have := ((Model.run_preset_eq_iff _ _ _ _).1 (List.cons.inj heq).2) ((p w).map some) (some (e w)) (by simp)
        simp only [final_withModes, withModes, List.reduceOption_map_some] at this
        have hg := (Sum.inr.inj this).mp ⟨rfl, EqvGen.refl _⟩
        exact h w hg.2⟩
    refine hv _ _ ⟨v.reduceOption, rfl, rfl⟩ ((Model.run_preset_eq_iff _ _ _ _).2 fun q a hq => ?_)
    rw [final_withModes, final_withModes]
    cases a with
    | none => rfl
    | some a =>
      refine congrArg Sum.inr (propext (and_congr_right fun ha => ?_))
      obtain ⟨s, rfl⟩ := hq
      have hl : Linked eff (q ++ [some a] ++ s).reduceOption a (x _) (x' _) _ _ :=
        .rel _ _ ⟨q.reduceOption, ⟨s.reduceOption, by simp [List.reduceOption_append]⟩, rfl, rfl⟩
      rw [ha] at hl
      exact ⟨fun g => g.trans _ _ _ hl, fun g => g.trans _ _ _ (hl.symm _ _)⟩
  · rintro ⟨w, hw⟩ I Y mode read D ⟨t, ht⟩
    refine ⟨none :: w.map some, fun a b hd heq => ht a b hd (Model.run_eq_of_read_final _ t fun p e => ?_)⟩
    rw [Model.run_preset_eq_iff] at heq
    rw [final_withModes, final_withModes]
    cases e with
    | none => exact heq [] none (by simp)
    | some e =>
      have key : ∀ u v, Linked eff w e a.2 b.2 u v →
          Sum.elim (fun z => read e (a.1, z)) (fun z => read e (b.1, z)) u =
            Sum.elim (fun z => read e (a.1, z)) (fun z => read e (b.1, z)) v := by
        intro u v huv
        induction huv with
        | rel _ _ h =>
          obtain ⟨q, ⟨s, rfl⟩, rfl, rfl⟩ := h
          have := heq (none :: q.map some) (some e) ⟨s.map some, by simp⟩
          rw [final_withModes, final_withModes] at this
          rwa [List.reduceOption_cons_of_none, List.reduceOption_map_some] at this
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ h1 h2 => exact h1.trans h2
      exact key _ _ (hw e p.reduceOption a.2 b.2)

/-! ## A display that goes blank

A state is (display lit, mode, bit). The display shows the bit while lit, and every other test blanks it. `null`
does nothing else. `mode` reads the mode, and clears the bit if the display was still lit. `bit j` reads the bit
unless the mode is `j`, and clears it. The question is the bit. -/

namespace Display

inductive Test | display | null | mode | bit (j : Bool)

def model : Model (Bool × Bool × Bool) Test Bool where
  read
    | .display, (l, _, b) => l && b
    | .null, _ => false
    | .mode, (_, m, _) => m
    | .bit j, (_, m, b) => (m != j) && b
  effect
    | .display, x => x
    | .null, (_, m, b) => (false, m, b)
    | .mode, (l, m, b) => (false, m, !l && b)
    | .bit _, (_, m, _) => (false, m, false)

def start : Pairs (Bool × Bool × Bool) := disagreements (·.1 = true) (·.2.2)

theorem fixed_start : model.fixed start :=
  ⟨[.display], by simp [separates, start, disagreements, model, Model.run, preset]⟩

/-- Performing `mode` first neither restricts the family of lit states nor refines what can be told apart in it. -/
theorem mode_leaves_family_and_loses : (∀ x, x.1 = true → (model.effect .mode x).1 ≠ true) ∧
    ∀ y, ¬ model.adaptive (model.branch start .mode y) := by
  refine ⟨by simp [model], fun y => (model.no_adaptive_iff _).2 ⟨_, model.diagonal_trap, (false, y, false), ?_⟩⟩
  exact ⟨(true, y, true), (true, y, false), ⟨rfl, rfl, by simp⟩, rfl, rfl, rfl, rfl⟩

/-- A position is hard if both modes are open with either bit, or a distinction is already lost. -/
def Hard (D : Pairs (Bool × Bool × Bool)) : Prop := (∀ m, D (false, m, true) (false, m, false)) ∨ ∃ x, D x x

theorem Hard.branch {D : Pairs (Bool × Bool × Bool)} (h : Hard D) :
    ∀ e, e ≠ .mode → ∃ y, Hard (model.branch D e y) := by
  rintro e he
  rcases h with h | ⟨x, hx⟩
  · refine ⟨false, ?_⟩
    cases e with
    | mode => exact (he rfl).elim
    | bit j => exact .inr ⟨(false, j, false), _, _, h j, by simp [model], by simp [model], rfl, rfl⟩
    | _ => exact .inl fun m => ⟨_, _, h m, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, .inr ⟨_, x, x, hx, rfl, rfl, rfl, rfl⟩⟩

theorem Hard.not_fixed {D : Pairs (Bool × Bool × Bool)} (h : Hard D) : ¬ model.fixed D := by
  refine (model.no_fixed_iff D).2 ⟨Hard, fun D h => ⟨?_, fun e => ?_⟩, h⟩
  · exact h.elim (fun h => ⟨_, _, h true⟩) fun ⟨x, hx⟩ => ⟨x, x, hx⟩
  · have sub : ∀ y, Hard (model.branch D e y) → Hard (model.pooled D e) := fun y =>
      Or.imp (fun h m => ⟨y, h m⟩) fun ⟨x, hx⟩ => ⟨x, y, hx⟩
    cases e with
    | mode =>
      exact h.elim (fun h => .inl fun m => ⟨m, _, _, h m, rfl, rfl, rfl, rfl⟩)
        fun ⟨x, hx⟩ => .inr ⟨_, _, x, x, hx, rfl, rfl, rfl, rfl⟩
    | _ => exact (h.branch _ (by simp)).elim sub

theorem fixed_start_of_fork : model.fixed start ∧ ∃ C, model.Reached start C ∧ model.fork C ∧
    ∀ e, (∀ y, model.fixed (model.branch C e y)) → ∀ y, ¬ model.adaptive (model.branch start e y) := by
  have hard : Hard (model.branch start .null false) :=
    .inl fun m => ⟨(true, m, true), (true, m, false), ⟨rfl, rfl, by simp⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨fixed_start, _, .step .start .null false, ⟨hard.not_fixed, .mode, fun y => ⟨[.bit (!y)], ?_⟩⟩, fun e he => ?_⟩
  · rintro _ _ ⟨_, _, ⟨⟨l, m, b⟩, ⟨l', m', b'⟩, ⟨-, -, hb⟩, -, -, rfl, rfl⟩, rfl, h, rfl, rfl⟩
    obtain rfl : m' = m := h
    simpa [model, Model.run, preset] using hb
  · cases e with
    | mode => exact mode_leaves_family_and_loses.2
    | _ => exact (hard.branch _ (by simp)).elim fun y hy => (hy.not_fixed (he y)).elim

end Display
end Cascade.Inquiry.DisturbingTests.AdaptivePlans
