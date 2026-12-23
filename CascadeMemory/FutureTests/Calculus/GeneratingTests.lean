import CascadeMemory.FutureTests.Calculus.CoupledRecords
import CascadeMemory.FutureTests.Calculus.MinimalTests

/-!
# Least families of tests, and minimal families that generate a record

If strict inclusion is well-founded on the tests `S`, as it is when there are finitely many, the indispensable tests of
`S` are the least family with its record (`isLeast_indispensable`).  The indispensable cells of a grid of nonempty tests
of two parts are the products of the indispensable tests of the parts (`indispensable_rect`).

A family may instead be saved by tests from which the others are got by pulling back along the letters.  Such a family
of generators is minimal exactly when none of its members is a union of tests pulled back from the others
(`minimal_generators_iff`).  Even over two cases there need not be a least one (`no_least_generators`).
-/

set_option autoImplicit false

namespace Cascade.FutureTests.Calculus

variable {X O : Type*}

theorem isLeast_indispensable {S : Set (Set X)} (h : S.WellFoundedOn (· ⊂ ·)) :
    IsLeast {S' | SameRecord S' S} (indispensable S) := by
  refine ⟨(sameRecord_iff _ _).2 ⟨fun T hT => ?_, fun T hT => covered_self _ _ hT.1⟩, fun _ => indispensable_subset⟩
  refine h.induction hT fun T hT ih x hx => ?_
  by_cases hU : ∃ U ∈ S, x ∈ U ∧ U ⊂ T
  · obtain ⟨U, hU, hxU, hUT⟩ := hU
    obtain ⟨V, hV, hxV, hVU⟩ := ih U hU hUT x hxU
    exact ⟨V, hV, hxV, hVU.trans hUT.subset⟩
  · exact ⟨T, ⟨hT, x, hx, fun U hU' hxU hs => by_contra fun hne => hU ⟨U, hU', hxU, hs.ssubset_of_ne hne⟩⟩, hx,
      subset_rfl⟩

theorem indispensable_rect {X₁ X₂ : Type*} (S₁ : Set (Set X₁)) (S₂ : Set (Set X₂)) :
    indispensable (Rect S₁ S₂) = Rect (indispensable S₁) (indispensable S₂) := by
  ext C
  constructor
  · rintro ⟨⟨A, hA, B, hB, rfl⟩, ⟨a, b⟩, ⟨ha, hb⟩, h⟩
    refine ⟨A, ⟨hA, a, ha, fun T hT haT hs => ?_⟩, B, ⟨hB, b, hb, fun T hT hbT hs => ?_⟩, rfl⟩
    · have := h _ ⟨T, hT, B, hB, rfl⟩ ⟨haT, hb⟩ (Set.prod_mono hs subset_rfl)
      exact hs.antisymm fun x hx => (this ▸ (⟨hx, hb⟩ : (x, b) ∈ A ×ˢ B) : (x, b) ∈ T ×ˢ B).1
    · have := h _ ⟨A, hA, T, hT, rfl⟩ ⟨ha, hbT⟩ (Set.prod_mono subset_rfl hs)
      exact hs.antisymm fun x hx => (this ▸ (⟨ha, hx⟩ : (a, x) ∈ A ×ˢ B) : (a, x) ∈ A ×ˢ T).2
  · rintro ⟨A, ⟨hA, a, ha, h₁⟩, B, ⟨hB, b, hb, h₂⟩, rfl⟩
    refine ⟨⟨A, hA, B, hB, rfl⟩, (a, b), ⟨ha, hb⟩, ?_⟩
    rintro _ ⟨T, hT, U, hU, rfl⟩ ⟨haT, hbU⟩ hs
    rw [h₁ T hT haT fun x hx => (hs (⟨hx, hbU⟩ : (x, b) ∈ T ×ˢ U)).1,
      h₂ U hU hbU fun x hx => (hs (⟨haT, hx⟩ : (a, x) ∈ T ×ˢ U)).2]

theorem minimal_generators_iff (R : O → X → X → Prop) (S Q : Set (Set X)) :
    Minimal (fun Q => SameRecord (Tests R Q Set.univ) S) Q ↔
      SameRecord (Tests R Q Set.univ) S ∧ ∀ T ∈ Q, ¬ Covered (Tests R (Q \ {T}) Set.univ) T := by
  refine and_congr_right fun h => ⟨fun hmin T hT hc => ?_, fun hQ Q' h' hs T hT => by_contra fun hn => ?_⟩
  · have key : SameRecord (Tests R (Q \ {T}) Set.univ) (Tests R Q Set.univ) := by
      refine (sameRecord_iff _ _).2 ⟨?_, ?_⟩
      · rintro _ ⟨w, -, U, hU, rfl⟩
        refine covered_pull R _ ?_ U ?_ w
        · rintro o _ ⟨w, -, V, hV, rfl⟩
          exact covered_self _ _ ⟨o :: w, trivial, V, hV, rfl⟩
        · by_cases e : U = T
          · exact e ▸ hc
          · exact covered_self _ _ ⟨[], trivial, U, ⟨hU, e⟩, rfl⟩
      · rintro _ ⟨w, -, U, hU, rfl⟩
        exact covered_self _ _ ⟨w, trivial, U, hU.1, rfl⟩
    exact (hmin (fun D E => (key D E).trans (h D E)) Set.diff_subset hT).2 rfl
  · refine hQ T hT fun x hx => ?_
    obtain ⟨_, ⟨w, -, U, hU, rfl⟩, hxU, hUT⟩ := (sameRecord_iff _ _).1
      (fun D E => (h' D E).trans (h D E).symm) |>.1 T ⟨[], trivial, T, hT, rfl⟩ x hx
    exact ⟨_, ⟨w, trivial, U, ⟨hs hU, fun e => hn (e ▸ hU)⟩, rfl⟩, hxU, hUT⟩

theorem no_least_generators :
    let R : Unit → Bool → Bool → Prop := fun _ a b => b = !a
    (∀ b, Tests R {{b}} Set.univ = {{true}, {false}}) ∧
      ¬ ∃ Q, IsLeast {Q | SameRecord (Tests R Q Set.univ) {{true}, {false}}} Q := by
  intro R
  have hp (b : Bool) : pre R () {b} = {!b} := by ext a; cases a <;> cases b <;> simp [pre, R]
  have h (b : Bool) : Tests R {{b}} Set.univ = {{true}, {false}} := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨w, -, _, rfl, rfl⟩
      induction w with
      | nil => cases b <;> simp [pull]
      | cons o w ih =>
        change pre R () _ ∈ _
        rcases ih with e | e
        · exact .inr (e ▸ hp true)
        · exact .inl ((congrArg _ e).trans (hp false))
    · have h' (c : Bool) : ({c} : Set Bool) ∈ Tests R {{b}} Set.univ := by
        by_cases e : c = b
        · exact ⟨[], trivial, _, rfl, by rw [e, pull]⟩
        · exact ⟨[()], trivial, _, rfl, by rw [pull, pull, hp, Bool.eq_not.2 e]⟩
      rintro _ (rfl | rfl) <;> exact h' _
  refine ⟨h, fun ⟨Q, hQ, hl⟩ => ?_⟩
  have hb (b : Bool) : Q ⊆ {{b}} := hl fun D E => by rw [h b]
  obtain ⟨_, ⟨w, -, T, hT, -⟩, -⟩ := ((sameRecord_iff _ _).1 hQ).1 {true} (.inl rfl) true rfl
  have : ({true} : Set Bool) = {false} := (hb true hT).symm.trans (hb false hT)
  simp at this

end Cascade.FutureTests.Calculus
