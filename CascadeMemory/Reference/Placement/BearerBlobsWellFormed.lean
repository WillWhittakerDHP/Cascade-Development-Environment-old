import CascadeMemory.Reference.Placement.BearerBlobs
import Cascade.FinHigraph.Separations

/-!
# The organization with a blob for each bearer is well formed

Atomic disjointness forbids an atomic blob for each description, since two descriptions may name one bearer.  It does
not forbid an atomic blob for each bearer: if `O` is well formed and its orthogonal components have disjoint
reflexive descendants, then so is `finerOrg O m` (`finerOrg_wellFormed`), and any two descriptions, co-referring or
not, may name its bearers, since the construction does not read reference.  Well-formedness of `O` alone is not
enough: it lets an atomic blob lie in one component and below another, and the added blob is then strictly below both
(`finerOrg_not_wellFormed`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Placement
open Cascade.FinHigraph

/-- `finer O m` with each added blob holding its one bearer. -/
def finerOrg (O : Org) (m : ℕ) : Org := ⟨O.n + m, finer O m, Fin.addCases O.μ fun b => [b.val]⟩

variable {O : Org} {m : ℕ}

theorem finer_subStar_castAdd {x y : Fin O.n} (h : (finer O m).SubStar (x.castAdd m) (y.castAdd m)) :
    O.H.SubStar x y := by
  generalize hv : y.castAdd m = v at h
  induction h generalizing y with
  | refl => obtain rfl := Fin.castAdd_injective _ _ hv; exact .refl
  | @tail u v _ huv ih =>
    subst hv
    induction u using Fin.addCases with
    | left u => exact (ih rfl).tail (finer_subRel_castAdd.1 huv)
    | right => simp [SubRel, finer] at huv

theorem finerOrg_wellFormed (h : O.wellFormed = true) (hs : O.H.disjointStar = true) :
    (finerOrg O m).wellFormed = true := by
  have hO := Org.acyclic_of_wellFormed O h
  have hc : (finer O m).acyclicCheck = true := check_of_acyclic _ (finer_acyclic hO)
  simp only [disjointStar, decide_eq_true_eq, ← subStar_iff_mem_desc _ hO] at hs
  simp only [Org.wellFormed, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, forall_const, Bool.or_eq_true,
    beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.contains_eq_mem, decide_eq_false_iff_not]
  refine ⟨⟨hc, ?_⟩, fun x y => ?_⟩
  · simp only [disjointSource, decide_eq_true_eq]
    intro x y hy z hz hne a hay haz
    have hay := (subStar_iff_mem_desc _ hc y a).2 (.tail _ hay)
    have haz := (subStar_iff_mem_desc _ hc z a).2 (.tail _ haz)
    induction x using Fin.addCases with
    | right => simp [finerOrg, finer] at hy; cases hy
    | left x => induction y using Fin.addCases with
      | right b => induction z using Fin.addCases with
        | right => simp [finerOrg, finer] at hne
        | left z =>
          have h1 := (finer_subRel_natAdd (O := O)).1 hy
          have h2 := (finer_subRel_castAdd (O := O)).1 hz
          simp [SubRel, h1.1] at h2
      | left y => induction z using Fin.addCases with
        | right b =>
          have h1 := (finer_subRel_natAdd (O := O)).1 hz
          have h2 := (finer_subRel_castAdd (O := O)).1 hy
          simp [SubRel, h1.1] at h2
        | left z =>
          have hy := (finer_subRel_castAdd (O := O)).1 hy
          have hz := (finer_subRel_castAdd (O := O)).1 hz
          have hne : O.H.comp x y ≠ O.H.comp x z := by simpa [finerOrg, finer] using hne
          induction a using Fin.addCases with
          | left a => exact hs x y hy z hz hne a (finer_subStar_castAdd hay) (finer_subStar_castAdd haz)
          | right b =>
            obtain ⟨a, ha, h1, h2⟩ := finer_subStar_iff.1 hay
            obtain ⟨a', ha', h1', h2'⟩ := finer_subStar_iff.1 haz
            by_cases e : a = a'
            · exact hs x y hy z hz hne a ha (e ▸ ha')
            · exact Org.atomic_disjoint O h e h1 h1' h2 h2'
  · by_cases hxy : x = y
    · simp [hxy]
    by_cases hx : (finer O m).sub x = []
    on_goal 2 => exact .inl (.inl (.inr hx))
    by_cases hy : (finer O m).sub y = []
    on_goal 2 => exact .inl (.inr hy)
    refine .inr fun b hbx hby => ?_
    have old {x : Fin O.n} (hx : (finer O m).sub (x.castAdd m) = []) : O.H.sub x = [] ∧ ∀ c : Fin m, c.val ∉ O.μ x := by
      by_cases h : O.H.sub x = []
      · exact ⟨h, fun c hc => by have := finer_subRel_natAdd.2 ⟨h, hc⟩; simp [SubRel, hx] at this⟩
      · simp [finer, h] at hx
    induction x using Fin.addCases with
    | left x => induction y using Fin.addCases with
      | left y =>
        simp only [finerOrg, Fin.addCases_left] at hbx hby
        exact Org.atomic_disjoint O h (fun e => hxy (congrArg _ e)) (old hx).1 (old hy).1 hbx hby
      | right c =>
        simp only [finerOrg, Fin.addCases_left, Fin.addCases_right, List.mem_singleton] at hbx hby
        exact (old hx).2 c (hby ▸ hbx)
    | right c => induction y using Fin.addCases with
      | left y =>
        simp only [finerOrg, Fin.addCases_left, Fin.addCases_right, List.mem_singleton] at hbx hby
        exact (old hy).2 c (hbx ▸ hby)
      | right d =>
        simp only [finerOrg, Fin.addCases_right, List.mem_singleton] at hbx hby
        exact hxy (by rw [Fin.ext (hbx.symm.trans hby)])

theorem finerOrg_not_wellFormed :
    let O : Org := ⟨3, Separations.Hgap, fun x => if x = 1 then [0] else []⟩
    O.wellFormed = true ∧ (finerOrg O 1).wellFormed = false := by
  decide

end Cascade.Reference.Placement
