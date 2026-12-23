import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Function
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic
import Cascade.Answer.Field
import CascadeMemory.Form.Glue.Windows.JoinDependency
import CascadeMemory.Agreement.Rejoining.Reconstruction

open Cascade.Form.Glue.Windows.JoinDependency (res)


/-!
# When views of a subject determine every attribution

A **view** is a map `v i : W → L i` from the conditions of a subject to a local vocabulary.  An attribution is a set
`G` of conditions, and the views turn it into the family `E v G` of its images, the answer fields `Field G (v i)`.
Restriction to a subset of constituents is a view (`Form.Glue.Attachment`); a Boolean question about the whole
condition is one that need not be a restriction.

* `separates_iff_isolating`: within an admissible class `S`, the views determine every attribution `G ⊆ S` iff each
  condition in `S` is isolated by some view, that is, shares its value with no other condition in `S`.
* `Examples.Flat.isolates_iff_whole`: when every constituent can vary, restrictions determine every attribution iff one
  of them is to all constituents; `Examples.Flat.factors_not_isolating`: a view that factors through a restriction
  omitting a constituent isolates no condition.
* `intended_separate`: the questions "is the subject in condition `k`?", one for each `k`, determine every attribution.
  With three conditions none of them is injective (`Examples.ThreeParts.no_view_injective`).
* `Examples.Coupled.separates`: under a law that makes two constituents agree, the restriction to one of them
  determines every admitted attribution.
-/

set_option autoImplicit false

namespace Cascade.Organization.Views

open Cascade.Answer
open Agreement.Rejoining.Reconstruction (E)

variable {W ι : Type} {L : ι → Type}

/-- The views determine every admissible attribution. An attribution is a set of possible conditions. -/
def Separates (S : Set W) (v : ∀ i, W → L i) : Prop :=
  ∀ G G' : Set W, G ⊆ S → G' ⊆ S → E v G = E v G' → G = G'

/-- Some view singles out `w` among the admissible conditions. -/
def Isolates (S : Set W) (v : ∀ i, W → L i) (w : W) : Prop :=
  ∃ i, ∀ w' ∈ S, v i w' = v i w → w' = w

theorem separates_iff_isolating (S : Set W) (v : ∀ i, W → L i) :
    Separates S v ↔ ∀ w ∈ S, Isolates S v w := by
  constructor
  · intro hs w hw
    by_contra hni
    simp only [Isolates, not_exists, not_forall] at hni
    have hp : E v S = E v (S \ {w}) := by
      funext i
      apply Set.Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        by_cases hxw : x = w
        · subst hxw
          obtain ⟨w', hw', he, hne⟩ := hni i
          exact ⟨w', ⟨hw', hne⟩, he⟩
        · exact ⟨x, ⟨hx, hxw⟩, rfl⟩
      · exact Set.image_mono Set.sdiff_subset
    have := hs S (S \ {w}) le_rfl Set.sdiff_subset hp
    have hmem : w ∈ S \ {w} := this ▸ hw
    exact hmem.2 rfl
  · intro hi G G' hG hG' hp
    have key : ∀ G G' : Set W, G ⊆ S → G' ⊆ S → E v G = E v G' → G ⊆ G' := by
      intro G G' hG hG' hp x hx
      obtain ⟨i, hiso⟩ := hi x (hG hx)
      have : v i x ∈ Field G' (v i) := by
        have e : Field G (v i) = Field G' (v i) := congrFun hp i
        rw [← e]
        exact ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyx⟩ := this
      rwa [hiso y (hG' hy) hyx] at hy
    exact Set.Subset.antisymm (key G G' hG hG' hp) (key G' G hG' hG hp.symm)

theorem intended_separate [DecidableEq W] (S : Set W) :
    Separates S (fun (k : W) (w : W) => decide (w = k)) := by
  rw [separates_iff_isolating]
  intro w _
  exact ⟨w, fun w' _ h => by simpa using h⟩

/-! ## Flat organizations: separation needs the whole bearer -/

namespace Examples.Flat

variable {P : Type} {V : P → Type}


theorem res_isolates_iff [∀ p, Nontrivial (V p)] (U : Set P) (g : ∀ p, V p) :
    (∀ g' : ∀ p, V p, res U g' = res U g → g' = g) ↔ ∀ p, p ∈ U := by
  classical
  constructor
  · intro h p
    by_contra hp
    obtain ⟨x, hx⟩ := exists_ne (g p)
    have := h (Function.update g p x) (by
      funext q; simp only [res]; rw [Function.update_of_ne]; rintro rfl; exact hp q.2)
    have := congrFun this p
    simp at this
    exact hx this
  · intro hU g' he
    funext p
    exact congrFun he ⟨p, hU p⟩

theorem isolates_iff_whole [∀ p, Nontrivial (V p)] [Nonempty (∀ p, V p)] (C : Set (Set P)) :
    Separates Set.univ (fun (U : C) (g : ∀ p, V p) => res (V := V) U.1 g) ↔ ∃ U ∈ C, ∀ p, p ∈ U := by
  rw [separates_iff_isolating]
  constructor
  · intro h
    obtain ⟨g⟩ := ‹Nonempty (∀ p, V p)›
    obtain ⟨U, hU⟩ := h g trivial
    exact ⟨U.1, U.2, (res_isolates_iff U.1 g).mp fun g' he => hU g' trivial he⟩
  · rintro ⟨U, hUC, hU⟩ g _
    exact ⟨⟨U, hUC⟩, fun g' _ he => (res_isolates_iff U g).mpr hU g' he⟩

theorem factors_not_isolating [∀ p, Nontrivial (V p)] {Lv : Type} (U : Set P) (p : P) (hp : p ∉ U)
    (f : (∀ q : U, V q) → Lv) (g : ∀ q, V q) :
    ¬ ∀ g' : ∀ q, V q, f (res U g') = f (res U g) → g' = g := by
  intro h
  have := (res_isolates_iff U g).mp (fun g' he => h g' (by rw [he])) p
  exact hp this

end Examples.Flat

/-! ## Three conditions, three Boolean readings, no injective view -/

namespace Examples.ThreeParts

/-- "Is the subject in condition `k`?" -/
def intended (k w : Fin 3) : Bool := decide (w = k)

theorem no_view_injective : ∀ k, ¬ Function.Injective (intended k) := by
  intro k hk
  fin_cases k <;> [exact absurd (hk (a₁ := 1) (a₂ := 2) (by decide)) (by decide);
    exact absurd (hk (a₁ := 0) (a₂ := 2) (by decide)) (by decide);
    exact absurd (hk (a₁ := 0) (a₂ := 1) (by decide)) (by decide)]

theorem separates : Separates Set.univ intended := intended_separate Set.univ

end Examples.ThreeParts

/-! ## A law that makes a proper part sufficient -/

namespace Examples.Coupled

/-- Two Boolean constituents coupled by a law: they always agree. -/
def S : Set (Fin 2 → Bool) := {g | g 0 = g 1}

/-- The single organization `{0}`. -/
def v (_ : Unit) (g : Fin 2 → Bool) : Bool := g 0

theorem separates : Separates S v := by
  rw [separates_iff_isolating]
  intro g hg
  refine ⟨(), fun g' hg' he => ?_⟩
  funext i
  fin_cases i
  · exact he
  · simp only [S, Set.mem_ofPred_eq] at hg hg'
    show g' 1 = g 1
    rw [← hg, ← hg']; exact he

end Examples.Coupled

end Cascade.Organization.Views
