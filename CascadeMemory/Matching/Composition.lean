import CascadeMemory.Matching.Assignment

/-!
# Matching · composition through a middle region

Assignments compose through a middle region (`assignment_compVia`).  A composite can be a matching when neither factor
is one (`composite_matching_neither_factor`), and an assignment when neither factor is one
(`composite_assignment_neither_factor`).
-/

namespace Cascade.Matching
open _root_.Organization.Lift

variable {A B C : Type} {R : A → B → Prop} {S : B → C → Prop} {U : Set A} {V : Set B} {W : Set C}

theorem assignment_compVia (h₁ : Assignment R U V) (h₂ : Assignment S V W) :
    Assignment (compVia R S V) U W := by
  obtain ⟨f, hf, hR⟩ := h₁
  obtain ⟨g, hg, hS⟩ := h₂
  exact ⟨g ∘ f, hg.comp hf, fun a => ⟨(f a).1, (f a).2, hR a, hS (f a)⟩⟩

theorem composite_matching_neither_factor :
    Matching (compVia (fun (_ : Unit) (_ : Bool) => True) (fun (_ : Bool) (_ : Unit) => True)
        Set.univ) (Set.univ : Set Unit) (Set.univ : Set Unit) ∧
      ¬ Matching (fun (_ : Unit) (_ : Bool) => True) (Set.univ : Set Unit) (Set.univ : Set Bool) ∧
      ¬ Matching (fun (_ : Bool) (_ : Unit) => True) (Set.univ : Set Bool) (Set.univ : Set Unit) := by
  refine ⟨MatchingComposition.composite_matching_no_factor.1,
    MatchingComposition.composite_matching_no_factor.2, ?_⟩
  rintro ⟨f, hf, -⟩
  have h : f ⟨true, trivial⟩ = f ⟨false, trivial⟩ := Subtype.ext (Subsingleton.elim _ _)
  have h2 := congrArg Subtype.val (hf.1 h)
  exact absurd h2 (by decide)

theorem composite_assignment_neither_factor :
    let R : Fin 2 → Fin 2 → Prop := fun _ b => b = 0
    let S : Fin 2 → Fin 2 → Prop := fun b _ => b = 0
    Assignment (compVia R S Set.univ) Set.univ Set.univ ∧
      ¬ Assignment R Set.univ Set.univ ∧ ¬ Assignment S Set.univ Set.univ := by
  intro R S
  refine ⟨⟨id, Function.injective_id, fun _ => ⟨0, trivial, rfl, rfl⟩⟩, ?_, ?_⟩
  · rintro ⟨f, hf, hR⟩
    have h0 : (f ⟨0, trivial⟩).1 = 0 := hR ⟨0, trivial⟩
    have h1 : (f ⟨1, trivial⟩).1 = 0 := hR ⟨1, trivial⟩
    have h := congrArg Subtype.val (hf (Subtype.ext (h0.trans h1.symm)))
    exact absurd h (by decide)
  · rintro ⟨f, -, hS⟩
    have h : (1 : Fin 2) = 0 := hS ⟨1, trivial⟩
    exact absurd h (by decide)

end Cascade.Matching
