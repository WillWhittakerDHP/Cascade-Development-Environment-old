import CascadeMemory.Inquiry.DisturbingTests.DestructiveSettling
import CascadeMemory.Inquiry.DisturbingTests.DecisionCounts

/-!
# Comparing first tests by what they leave possible

`e` dominates `f` on a family if whatever a strategy beginning with `f` tells apart, some strategy beginning with `e`
tells apart. In terms of positions, `e` leaves winnable every position that `f` leaves winnable (`dominates_iff`), and
which positions are winnable is a condition on readings and effects (`Model.no_adaptive_iff`), so no strategies need be
listed. But no criterion that looks at boundedly many states of the family at a time decides the order
(`not_dominates_of_small`). On the triple of destructive tests the harmless test is strictly above the other two, which
are incomparable; on the states where `c` is already spent they are comparable.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.DisturbingTests.AdaptivePlans

variable {X E Y : Type}

namespace Model
variable (M : Model X E Y) {F : X → Prop} {e f : E}

/-- Performing `e` first loses nothing that `f` first would give: every strategy beginning with `f` has one beginning
with `e` that tells apart all it does on the family `F`. The order compares opportunities on one fixed family, with
deterministic tests of known law and exact readings; after a correction of the family or of the law it must be found
again (`Triple.dominates_of_spent`). -/
def Dominates (F : X → Prop) (e f : E) : Prop :=
  ∀ k : Y → Tree E Y, ∃ k' : Y → Tree E Y, ∀ x x', F x → F x' →
    M.run (.ask e k') x = M.run (.ask e k') x' → M.run (.ask f k) x = M.run (.ask f k) x'

theorem dominates_iff : M.Dominates F e f ↔ ∀ D : Pairs X, (∀ x x', D x x' → F x ∧ F x') →
    (∀ y, M.adaptive (M.branch D f y)) → ∀ y, M.adaptive (M.branch D e y) := by
  constructor
  · intro h D hD hf
    choose k hk using hf
    obtain ⟨k', hk'⟩ := h k
    refine fun y => ⟨k' y, (M.ask_iff D e k').1 (fun x x' hd he => ?_) y⟩
    exact (M.ask_iff D f k).2 hk x x' hd (hk' x x' (hD _ _ hd).1 (hD _ _ hd).2 he)
  · intro h k
    choose k' hk' using h (fun x x' => (F x ∧ F x') ∧ M.run (.ask f k) x ≠ M.run (.ask f k) x') (fun _ _ h => h.1)
      fun y => ⟨k y, (M.ask_iff _ f k).1 (fun _ _ h => h.2) y⟩
    refine ⟨k', fun x x' hx hx' he => ?_⟩
    by_contra hn
    exact (M.ask_iff _ e k').2 hk' x x' ⟨⟨hx, hx'⟩, hn⟩ he

theorem dominates_of_effect_id (h : ∀ x, F x → M.effect e x = x) (f : E) : M.Dominates F e f :=
  fun k => ⟨fun _ => .ask f k, fun x x' hx hx' he => by
    have := (List.cons.inj he).2
    rwa [h x hx, h x' hx'] at this⟩

/-- A repair that destroys a condition without reading it is such a test for any two values of the condition: neither its
own record nor any later test tells them apart, so what the condition would be now without the repair stays open too. A
destructive reading leaves at least its record (`DisturbingSteps.Damage.record_settles_counterfactual`). -/
theorem run_ask_eq_of_twins {x x' : X} (hr : M.read e x = M.read e x') (he : M.effect e x = M.effect e x')
    (k : Y → Tree E Y) : M.run (.ask e k) x = M.run (.ask e k) x' := by
  simp only [run, hr, he]

end Model

namespace Triple
open DestructiveSettling

/-- The three tests of `DestructiveSettling`, as a model. -/
def model : Model DestructiveSettling.X Test Bool := ⟨Test.read, Test.eff⟩

/-- Read `a`; then read `b` if it is `true`, and `c` if not. -/
def guided : Bool → Tree Test Bool := fun a => preset [if a then .B else .C]

/-- What `guided` tells apart after `A` is told apart by no strategy that begins otherwise. So `A` is strictly above
`B` and `C`, which are incomparable. -/
theorem order : (∀ f, model.Dominates (fun _ => True) .A f) ∧
    (∀ e ≠ .A, ∀ k, ∃ x x', model.run (.ask e k) x = model.run (.ask e k) x' ∧
      model.run (.ask .A guided) x ≠ model.run (.ask .A guided) x') ∧
    ¬ model.Dominates (fun _ => True) .B .C ∧ ¬ model.Dominates (fun _ => True) .C .B := by
  refine ⟨model.dominates_of_effect_id fun _ _ => rfl, fun e he k => ?_, fun h => ?_, fun h => ?_⟩
  · cases e with
    | A => exact (he rfl).elim
    | B => exact ⟨(false, false, false), (false, false, true), model.run_ask_eq_of_twins rfl rfl k, by decide⟩
    | C => exact ⟨(true, false, false), (true, true, false), model.run_ask_eq_of_twins rfl rfl k, by decide⟩
  · obtain ⟨k, hk⟩ := h fun _ => .stop
    exact absurd (hk (false, false, false) (false, false, true) trivial trivial (model.run_ask_eq_of_twins rfl rfl k))
      (by decide)
  · obtain ⟨k, hk⟩ := h fun _ => .stop
    exact absurd (hk (false, false, false) (false, true, false) trivial trivial (model.run_ask_eq_of_twins rfl rfl k))
      (by decide)

/-- On the states with `c` false, `B` is strictly above `C`; on all states it is not above it (`order`). -/
theorem dominates_of_spent : model.Dominates (fun x => x.2.2 = false) .B .C ∧
    ¬ model.Dominates (fun x => x.2.2 = false) .C .B := by
  refine ⟨model.dominates_of_effect_id (by rintro ⟨a, b, c⟩ rfl; rfl) _, fun h => ?_⟩
  obtain ⟨k, hk⟩ := h fun _ => .stop
  exact absurd (hk (false, false, false) (false, true, false) rfl rfl (model.run_ask_eq_of_twins rfl rfl k)) (by decide)

end Triple

namespace SmallFamilies

/-- `none` reads the number while the flag is down, `some none` only raises the flag, and `some (some h)` reads `h` of
the number and spoils it. -/
def model (n : ℕ) : Model (Bool × Fin (n + 2)) (Option (Option (Fin (n + 2) → Fin (n + 1)))) ℕ where
  read
    | none, x => if x.1 then 0 else x.2
    | some none, _ => 0
    | some (some h), x => h x.2
  effect
    | none, x => x
    | some none, x => (true, x.2)
    | some (some _), _ => (true, 0)

/-- Raising the flag first is as good as reading first on every family of at most `n + 1` states with the flag down,
and not on all `n + 2`. -/
theorem not_dominates_of_small (n : ℕ) : (∀ F : Finset (Fin (n + 2)), F.card ≤ n + 1 →
      (model n).Dominates (fun x => x.1 = false ∧ x.2 ∈ F) (some none) none) ∧
    ¬ (model n).Dominates (fun x => x.1 = false) (some none) none := by
  constructor
  · intro F hF k
    obtain ⟨g⟩ : Nonempty (F ↪ Fin (n + 1)) := Function.Embedding.nonempty_of_card_le (by simpa using hF)
    refine ⟨fun _ => preset [some (some fun x => if hx : x ∈ F then g ⟨x, hx⟩ else 0)], ?_⟩
    rintro ⟨_, x⟩ ⟨_, x'⟩ ⟨rfl, hx⟩ ⟨rfl, hx'⟩ he
    have hx : x ∈ F := hx
    have hx' : x' ∈ F := hx'
    obtain rfl : x = x' := by simpa [Model.run, preset, model, hx, hx', Fin.val_inj] using he
    rfl
  · intro h
    obtain ⟨k, hk⟩ := h fun _ => .stop
    have key : ∀ t, ∃ x x', x ≠ x' ∧ (model n).run t (true, x) = (model n).run t (true, x') := by
      intro t
      induction t with
      | stop => exact ⟨0, 1, by simp, rfl⟩
      | ask e t ih =>
        rcases e with _ | _ | h
        · exact (ih 0).imp fun x => .imp fun x' h => ⟨h.1, congrArg (0 :: ·) h.2⟩
        · exact (ih 0).imp fun x => .imp fun x' h => ⟨h.1, congrArg (0 :: ·) h.2⟩
        · obtain ⟨x, x', hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt h (by simp)
          exact ⟨x, x', hne, (model n).run_ask_eq_of_twins (e := some (some h)) (x := (true, x)) (x' := (true, x'))
            (congrArg Fin.val he) rfl t⟩
    obtain ⟨x, x', hne, he⟩ := key (k 0)
    have := hk (false, x) (false, x') rfl rfl (congrArg (0 :: ·) he)
    exact hne (by simpa [Model.run, model, Fin.ext_iff] using this)

end SmallFamilies
end Cascade.Inquiry.DisturbingTests.AdaptivePlans
