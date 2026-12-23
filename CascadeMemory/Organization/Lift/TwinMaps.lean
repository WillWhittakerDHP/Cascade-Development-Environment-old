import CascadeMemory.Language.Preservation.EqualityFree
import CascadeMemory.Organization.Lift.PositiveExistentialLifts
import CascadeMemory.Organization.Lift.TwinInvariance

/-!
# Maps that add twins

Coverage and the some-pair lift survive a surjection of participants that preserves the member relation and lifts each
related target, so they survive a twin whose relation to itself is left out; the every-pair lift does not (`lax_twin`).
Coverage of the second whole is the same theorem at the converse relations (`Organization.Lift.covR_iff_cov_conv`), with
each related source lifted in place of each related target.

Pulling relations back along a map leaves the every-pair lift of every relation unchanged exactly when the map is
surjective, and the same holds for coverage: either lift alone forces surjectivity.

A structure pulled back along a surjection of participants has homomorphisms both ways with the original that fix the
wholes, and satisfies the same equality-free formulas.  So a property of wholes that homomorphic equivalence respects
survives twins; the every-pair lift shows that the converse fails (`all_pullback_iff`, `Examples.WeakWholes.big_not_all`),
and the matching lift does not survive twins, so no equality-free formula defines it.
-/

set_option autoImplicit false

namespace Cascade.Organization.Lift.TwinInvariance

open _root_.Organization.Lift Visibility Function Cascade.Language MatchingUndefinable
open _root_.Organization.Language (wholes mapAssign_wholes)

variable {P P' W : Type}

theorem cov_ex_iff_of_lifts {g : P' → P} (hg : Surjective g) {R : P → P → Prop} {R' : P' → P' → Prop}
    (hR : ∀ x y, R' x y → R (g x) (g y)) (hback : ∀ x b, R (g x) b → ∃ y, g y = b ∧ R' x y) (U V : Set P) :
    (Cov R' (g ⁻¹' U) (g ⁻¹' V) ↔ Cov R U V) ∧ (Ex R' (g ⁻¹' U) (g ⁻¹' V) ↔ Ex R U V) := by
  refine ⟨⟨fun h a ha => ?_, fun h x hx => ?_⟩, fun ⟨x, hx, y, hy, h⟩ => ⟨g x, hx, g y, hy, hR x y h⟩, ?_⟩
  · obtain ⟨x, rfl⟩ := hg a
    obtain ⟨y, hy, h⟩ := h x ha
    exact ⟨g y, hy, hR x y h⟩
  · obtain ⟨b, hb, h⟩ := h _ hx
    obtain ⟨y, rfl, h'⟩ := hback x b h
    exact ⟨y, hb, h'⟩
  · rintro ⟨a, ha, b, hb, h⟩
    obtain ⟨x, rfl⟩ := hg a
    obtain ⟨y, rfl, h'⟩ := hback x b h
    exact ⟨x, ha, y, hb, h'⟩

theorem surjective_iff_all_cov_pullback {g : P' → P} :
    (Surjective g ↔ ∀ (R : P → P → Prop) (U V : Set P),
      (All (fun x y => R (g x) (g y)) (g ⁻¹' U) (g ⁻¹' V) ↔ All R U V)) ∧
    (Surjective g ↔ ∀ (R : P → P → Prop) (U V : Set P),
      (Cov (fun x y => R (g x) (g y)) (g ⁻¹' U) (g ⁻¹' V) ↔ Cov R U V)) := by
  refine ⟨⟨all_pullback_iff g, fun h c => ?_⟩, ⟨cov_pullback_iff g, fun h c => ?_⟩⟩ <;> by_contra hc
  · exact (h (fun _ _ => False) {c} {c}).1 (fun x hx => (hc ⟨x, hx⟩).elim) c rfl c rfl
  · obtain ⟨b, -, hb⟩ := (h (fun _ _ => False) {c} {c}).1 (fun x hx => (hc ⟨x, hx⟩).elim) c rfl
    exact hb

/-- The structure with the participants `P'`, each a copy of its value under `g`: strict twins, when `g` is
surjective. -/
def twins (g : P' → P) (S : IncRel P W) : IncRel P' W := ⟨fun p => S.inc (g p), fun p q => S.R (g p) (g q)⟩

theorem twins_homs {g : P' → P} (hg : Surjective g) (S : IncRel P W) :
    (∃ f : Visibility.Hom (twins g S) S, f.fw = id) ∧ ∃ f : Visibility.Hom S (twins g S), f.fw = id := by
  obtain ⟨s, hs⟩ := hg.hasRightInverse
  exact ⟨⟨⟨g, id, fun _ _ h => h, fun _ _ h => h⟩, rfl⟩,
    ⟨⟨s, id, fun p w h => by simpa [twins, hs p] using h, fun p q h => by simpa [twins, hs p, hs q] using h⟩, rfl⟩⟩

theorem sat_twins_iff {g : P' → P} (hg : Surjective g) (S : IncRel P W) {φ : Formula sig} (hφ : φ.EqFree) (w w' : W) :
    sat (interp (twins g S)) (wholes w w') φ ↔ sat (interp S) (wholes w w') φ := by
  let h : Strict (interp (twins g S)) (interp S) :=
    { toFun := Sum.map g id
      mapsTo := by rintro (_ | _) _ ⟨x, rfl⟩ <;> exact ⟨_, rfl⟩
      surjOn := by
        rintro (_ | _) _ ⟨x, rfl⟩
        · obtain ⟨y, rfl⟩ := hg x; exact ⟨_, ⟨y, rfl⟩, rfl⟩
        · exact ⟨_, ⟨x, rfl⟩, rfl⟩
      const_eq := fun _ => rfl
      holds_iff := by
        rintro (_ | _) (_ | ⟨_ | _, _ | ⟨_ | _, _ | _⟩⟩) <;> exact Iff.rfl }
  rw [← h.sat_iff φ hφ, mapAssign_wholes]; rfl

/-- One participant in each whole, the first related to the second; then the first gets a twin. -/
theorem matchLift_not_twin_invariant : ∃ (P P' : Type) (g : P' → P) (S : IncRel P Bool), Finite P' ∧ Surjective g ∧
    S.allLift false true ∧ S.covLift false true ∧ S.matchLift false true ∧ ¬ (twins g S).matchLift false true := by
  let t : Bool → ℕ := fun b => if b then 1 else 2
  refine ⟨_, Σ b, Fin (t b), fun p => ⟨p.1, 0⟩, block fun _ => 1, inferInstance, ?_, fun a ha b hb => ⟨ha, hb⟩,
    fun a ha => ⟨⟨true, 0⟩, rfl, ha, rfl⟩, (matchLift_block _).2 rfl, fun h => ?_⟩
  · rintro ⟨b, i⟩
    exact ⟨⟨b, ⟨0, by cases b <;> decide⟩⟩, by simp [Subsingleton.elim i 0]⟩
  · exact absurd ((matchLift_block t).1 h) (by decide)

end Cascade.Organization.Lift.TwinInvariance
