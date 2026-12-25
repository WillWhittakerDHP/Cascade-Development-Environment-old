import CascadeMemory.Inquiry.DisturbingTests.PresentQuestions
import CascadeMemory.Organization.Occupancy.VisitedRecords
import Mathlib.Logic.Encodable.Basic

/-!
# Settling a question about an organization by tests made at one moving thing

The state is an organization and the bearer at which the thing is.  Each test reads one structural relation there.

* If the tests only move the thing, by rules that depend on what they read, and it stays among finitely many bearers,
  then for finitely many tests and any set of organizations, however large, some strategy settles a question about the
  organization exactly when some fixed list does (`moving_settles_iff`).  The organization being unchanged, an answer
  once settled stays settled.
* If the tests may alter the organization, this fails with three tests, one bearer and well-formed organizations
  (`Pending.altering_adaptive_not_fixed`): what an alteration does can depend on parts of the organization that no
  test reads, and these can hold arbitrarily many differences back.
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.ProbedOrganizations

open Reference Inquiry.DisturbingTests.AdaptivePlans
open _root_.Inquiry.Resolution (partIssue)

variable {E A : Type}

/-- Test `e` reads the relation `key e` at the thing's bearer and then moves the thing to `move e r b`, where `r` is
what was read. -/
def moving (key : E → Key) (move : E → Prop → ℕ → ℕ) : Model (Org × ℕ) E Prop where
  read e x := x.1.atoms.holds (key e) x.2
  effect e x := (x.1, move e (x.1.atoms.holds (key e) x.2) x.2)

theorem preserved_moving (key : E → Key) (move : E → Prop → ℕ → ℕ) (q : Org → A) :
    Preserved (moving key move).effect (partIssue (q ∘ Prod.fst)) := by
  rintro e S ⟨a, ha⟩
  refine ⟨a, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ha x hx

theorem moving_settles_iff [Finite E] (key : E → Key) (move : E → Prop → ℕ → ℕ) (𝒪 : Set Org) {B : Set ℕ}
    (hB : B.Finite) (hcl : ∀ e r, ∀ b ∈ B, move e r b ∈ B) (q : Org → A) :
    (∃ t, (moving key move).SettlesPresent (𝒪 ×ˢ B) (partIssue (q ∘ Prod.fst)) t) ↔
      ∃ w : List E, (moving key move).SettlesPresent (𝒪 ×ˢ B) (partIssue (q ∘ Prod.fst)) (preset w) := by
  have := hB.to_subtype
  let π (x : Org × ℕ) : ℕ × (E → B → Prop) := (x.2, fun e c => x.1.atoms.holds (key e) c)
  have hπ : (π '' (𝒪 ×ˢ B)).Finite := by
    refine (hB.prod (Set.finite_univ (α := E → B → Prop))).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx.2, trivial⟩
  have hrun (w : List E) : ∀ x ∈ 𝒪 ×ˢ B, ∀ y ∈ 𝒪 ×ˢ B, π x = π y →
      (moving key move).run (preset w) x = (moving key move).run (preset w) y := by
    induction w with
    | nil => exact fun _ _ _ _ _ => rfl
    | cons e w ih =>
      rintro ⟨O, b⟩ hx ⟨O', b'⟩ hy h
      obtain ⟨rfl, ht⟩ : b = b' ∧ _ := Prod.mk.inj h
      have hr : O.atoms.holds (key e) b = O'.atoms.holds (key e) b := congrFun (congrFun ht e) ⟨b, hx.2⟩
      simp only [preset, Model.run, moving, hr, List.cons.injEq, true_and]
      exact ih (O, move e (O'.atoms.holds (key e) b) b) ⟨hx.1, hcl _ _ _ hx.2⟩
        (O', move e (O'.atoms.holds (key e) b) b) ⟨hy.1, hcl _ _ _ hy.2⟩ (Prod.ext rfl ht)
  have key' := Model.settlesPresent_tfae_of_finite_records (M := moving key move) (F := 𝒪 ×ˢ B)
    (I := partIssue (q ∘ Prod.fst)) (Model.finite_records hπ fun x hx y hy h w => hrun w x hx y hy h)
    (fun e x hx => ⟨hx.1, hcl _ _ _ hx.2⟩) (Inquiry.RestrictionFutures.partIssue_down _) (preserved_moving key move q)
  exact key' _ (.tail _ (.head _)) _ (.tail _ (.tail _ (.head _)))

namespace Pending

/-- A list of modes, the first in force, and a bit.  `none` reads the mode in force; `some i` reads the bit in mode `i`
and in the other mode shows nothing and removes the mode in force. -/
def model : Model (List Bool × Bool) (Option Bool) Prop where
  read
    | none, x => x.1.headD false = true
    | some i, x => x.1.headD false = i ∧ x.2 = true
  effect
    | none, x => x
    | some i, x => if x.1.headD false = i then x else (x.1.tail, x.2)

open Classical in
theorem adaptive_not_fixed :
    (∃ t, model.SettlesPresent Set.univ (partIssue Prod.snd) t) ∧
      ¬ ∃ w, model.SettlesPresent Set.univ (partIssue Prod.snd) (preset w) := by
  have hf (w : List (Option Bool)) (x : List Bool × Bool) : (model.final w x).2 = x.2 := by
    induction w generalizing x with
    | nil => rfl
    | cons e w ih =>
      rw [Model.final_cons, ih]
      cases e with
      | none => rfl
      | some i => simp only [model]; split_ifs <;> rfl
  simp only [Model.settlesPresent_partIssue_iff, hf, Set.mem_univ, true_implies]
  constructor
  · refine ⟨.ask none fun m => .ask (some (decide m)) fun _ => .done (), ?_⟩
    rintro ⟨l, b⟩ ⟨l', b'⟩ h
    simp only [Model.run, model, List.cons.injEq, eq_iff_iff, and_true] at h
    obtain ⟨h1, h2⟩ := h
    cases hl : l.headD false <;> cases hl' : l'.headD false <;> simp_all
    all_goals cases b <;> cases b' <;> simp_all
  · rintro ⟨w, hw⟩
    have key : ∃ l, model.run (preset w) (l, true) = model.run (preset w) (l, false) := by
      clear hw
      induction w with
      | nil => exact ⟨[], rfl⟩
      | cons e w ih =>
        obtain ⟨l, hl⟩ := ih
        cases e with
        | none => exact ⟨l, congrArg (List.cons _) hl⟩
        | some i =>
          refine ⟨(!i) :: l, ?_⟩
          have hi : (!i) ≠ i := by cases i <;> decide
          simpa [Model.run, preset, model, hi] using hl
    obtain ⟨l, hl⟩ := key
    exact Bool.noConfusion (hw _ _ hl)

/-- What shows in the wholes `0`, `1`, `2`: the mode in force, and the bit in the whole of that mode. -/
def shows (x : List Bool × Bool) : ℕ → Bool
  | 0 => x.1.headD false
  | 1 => x.1.headD false == false && x.2
  | _ => x.1.headD false == true && x.2

/-- An organization holding the bearer `0` in blob `3`, with the wholes `0`, `1`, `2` containing it when `shows` says
so.  The bearer of blob `4`, which nothing else contains, differs for every `x`. -/
def org (x : List Bool × Bool) : Org :=
  ⟨5, ⟨fun X => if X.1 < 3 ∧ shows x X.1 = true then [3] else [], fun _ _ => 0, []⟩,
    fun X => if X.1 = 3 then [0] else if X.1 = 4 then [Encodable.encode x + 1] else []⟩

theorem org_injective : Function.Injective org := by
  intro x y h
  have h' := congrArg (fun O : Org => if h : 4 < O.n then O.μ ⟨4, h⟩ else []) h
  simpa [org] using h'

theorem org_wellFormed (x : List Bool × Bool) : (org x).wellFormed = true := by
  refine (Reorganization.Refinement.wellFormed_iff _).2 ⟨?_, fun _ _ _ _ _ h => (h rfl).elim, ?_⟩
  · refine FinHigraph.acyclic_of_rank _ (r := fun X => if X.1 < 3 then 1 else 0) ?_
    intro X Y h
    change Y ∈ (if X.1 < 3 ∧ shows x X.1 = true then [(3 : Fin 5)] else []) at h
    split_ifs at h with hX
    · obtain rfl := List.mem_singleton.1 h
      simp [hX.1]
    · cases h
  · intro X Y b _ _ h h'
    change b ∈ (if X.1 = 3 then [0] else if X.1 = 4 then [Encodable.encode x + 1] else []) at h
    change b ∈ (if Y.1 = 3 then [0] else if Y.1 = 4 then [Encodable.encode x + 1] else []) at h'
    apply Fin.ext
    split_ifs at h h' <;> simp_all

theorem holds_org_iff (x : List Bool × Bool) {X : ℕ} (hX : X < 3) :
    (org x).atoms.holds (.constituent X) 0 ↔ shows x X = true := by
  constructor
  · rintro ⟨h, a, ha, -, hb⟩
    obtain rfl | ⟨c, hc, -⟩ := Relation.ReflTransGen.cases_head ha
    · change 0 ∈ (if X = 3 then [0] else if X = 4 then [Encodable.encode x + 1] else []) at hb
      rw [if_neg (by omega), if_neg (by omega)] at hb
      cases hb
    · change c ∈ (if X < 3 ∧ shows x X = true then [(3 : Fin 5)] else []) at hc
      split_ifs at hc with hs
      · exact hs.2
      · cases hc
  · intro hs
    refine ⟨show X < 5 by omega, (3 : Fin 5), .single ?_, rfl, show 0 ∈ [0] by decide⟩
    change (3 : Fin 5) ∈ (if X < 3 ∧ shows x X = true then [(3 : Fin 5)] else [])
    rw [if_pos ⟨hX, hs⟩]
    exact List.mem_singleton.2 rfl

/-- The relation each test reads. -/
def key : Option Bool → Key
  | none => .constituent 0
  | some false => .constituent 1
  | some true => .constituent 2

/-- The tests of `Pending.model` made on `org`, at the thing's bearer; the organization is altered and the thing stays
where it is. -/
noncomputable def altering : Model (Org × ℕ) (Option Bool) Prop where
  read e x := x.1.atoms.holds (key e) x.2
  effect e x := (org (model.effect e (Function.invFun org x.1)), x.2)

theorem altering_adaptive_not_fixed :
    (∀ x ∈ Set.range fun s => (org s, 0),
      x.1.wellFormed = true ∧ ∀ e, altering.effect e x ∈ Set.range fun s => (org s, 0)) ∧
      ∃ q : Org → Bool, Preserved altering.effect (partIssue (fun x => q x.1)) ∧
        (∃ t, altering.SettlesPresent (Set.range fun s => (org s, 0)) (partIssue fun x => q x.1) t) ∧
          ¬ ∃ w, altering.SettlesPresent (Set.range fun s => (org s, 0)) (partIssue fun x => q x.1) (preset w) := by
  have hinv := Function.leftInverse_invFun org_injective
  have hr (e : Option Bool) (s : List Bool × Bool) : altering.read e (org s, 0) = model.read e s := by
    apply propext
    rcases e with _ | _ | _
    · exact holds_org_iff s (by decide)
    · exact (holds_org_iff s (by decide)).trans (by simp [shows, model])
    · exact (holds_org_iff s (by decide)).trans (by simp [shows, model])
  have he (e : Option Bool) (s : List Bool × Bool) : altering.effect e (org s, 0) = (org (model.effect e s), 0) := by
    simp only [altering, hinv s]
  have hs (e : Option Bool) (s : List Bool × Bool) : (model.effect e s).2 = s.2 := by
    cases e with
    | none => rfl
    | some i => simp only [model]; split_ifs <;> rfl
  have hq : (fun x : Org × ℕ => (Function.invFun org x.1).2) ∘ (fun s => (org s, 0)) = Prod.snd :=
    funext fun s => congrArg Prod.snd (hinv s)
  refine ⟨?_, fun O => (Function.invFun org O).2, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact ⟨org_wellFormed s, fun e => ⟨_, (he e s).symm⟩⟩
  · rintro e S ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    change (Function.invFun org (org _)).2 = a
    rw [hinv, hs]
    exact ha x hx
  · simp only [← Set.image_univ, Model.settlesPresent_map_iff (M := model) hr he, hq]
    exact adaptive_not_fixed

end Pending

end Cascade.Organization.Occupancy.ProbedOrganizations
