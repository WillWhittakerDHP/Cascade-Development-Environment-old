import Cascade.Reorganization
import Cascade.Org
import Organization.Incidence

/-!
# Bearers, blobs and placement

`placedAt` is the set of the blobs of which a bearer is a constituent (`ConstituentOf`).  Constituency is inherited
membership `Organization.Incidence.IStar`, along immediate subblobs, of the incidence of bearers at atomic blobs
(`constituentOf_iff_istar`).  The truth of `constituent X t` depends on the interpretation only through what `t` refers
to (`constituent_world_free`).  A candidate may be placed nowhere (`unplaced_candidate`), and reorganizing keeps the
candidates (`candidateBearer_reorganizeBy`) while the placement may change (`same_bearer_two_placements`).  In a
well-formed organization a bearer lies at no more than one atomic blob (`atomic_placement_unique`).
-/

namespace Cascade.Reference.Placement
open Cascade Cascade.FinHigraph

/-- The placement of a bearer: the blobs of which `b` is a constituent.  It depends on the organization and not on an
interpretation, and is keyed by the bearer token. -/
def placedAt (I : Input) (b : Nat) : Set (Fin I.org.n) :=
  {x | ConstituentOf I.org.H I.org.μ x b}

theorem constituentOf_iff_istar {n : Nat} {D : Type} (H : FinHigraph n) (μ : Fin n → List D) (x : Fin n) (b : D) :
    ConstituentOf H μ x b ↔
      Organization.Incidence.IStar (fun b a => H.sub a = [] ∧ b ∈ μ a) H.SubRel b x :=
  ⟨fun ⟨a, h, h₁, h₂⟩ => ⟨a, ⟨h₁, h₂⟩, h⟩, fun ⟨a, ⟨h₁, h₂⟩, h⟩ => ⟨a, h, h₁, h₂⟩⟩

theorem constituent_world_free (I : Input) (W W' : World) (L : List Law) (env : List Nat)
    (X : Nat) (t : Tm) (h : W.ref (t.eval env) = W'.ref (t.eval env)) :
    fsem I W L env (.constituent X t) ↔ fsem I W' L env (.constituent X t) := by
  simp only [fsem, h]

theorem candidateBearer_withOrg (I : Input) (O : Org) :
    (I.withOrg O).candidateBearer = I.candidateBearer := rfl

theorem candidateBearer_reorganizeBy (I : Input) (O : Org) (g : Nat → Nat) :
    (I.reorganizeBy O g).candidateBearer = I.candidateBearer := rfl

/-- One description whose only candidate is bearer 0, over a one-blob organization. -/
def Ione (μ : Fin 1 → List Nat) : Input where
  nDesc := 1
  cands := [[some 0]]
  org := ⟨1, ⟨fun _ => [], fun _ _ => 0, []⟩, μ⟩
  reports := []
  policy := []
  constraints := []
  laws := []

theorem unplaced_candidate :
    (Ione fun _ => []).candidateBearer 0 ∧ placedAt (Ione fun _ => []) 0 = ∅ := by
  refine ⟨⟨0, by decide⟩, ?_⟩
  ext x
  simp only [placedAt, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨a, _, _, hb⟩
  simp [Ione] at hb

theorem same_bearer_two_placements :
    (Ione fun _ => []).candidateBearer = (Ione fun _ => [0]).candidateBearer ∧
    placedAt (Ione fun _ => []) 0 = ∅ ∧ (⟨0, by decide⟩ : Fin 1) ∈ placedAt (Ione fun _ => [0]) 0 := by
  refine ⟨rfl, unplaced_candidate.2, ?_⟩
  exact ⟨⟨0, by decide⟩, Relation.ReflTransGen.refl, rfl, by simp [Ione]⟩

theorem atomic_placement_unique (O : Org) (hw : O.wellFormed = true) {x y : Fin O.n}
    (hx : O.H.sub x = []) (hy : O.H.sub y = []) {b : Nat} (hbx : b ∈ O.μ x) (hby : b ∈ O.μ y) :
    x = y := by
  by_contra hxy
  exact Org.atomic_disjoint O hw hxy hx hy hbx hby

end Cascade.Reference.Placement
