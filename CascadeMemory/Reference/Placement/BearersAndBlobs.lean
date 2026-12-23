import Cascade.Reorganization
import Cascade.Org

/-!
# Lexicographer trial: what Cascade 1.0.0 commits to about bearers, blobs and placement

Probes for the Owner's ruling `2026-12-04-bearers-are-not-blobs-blob-placement-is-attributed-to`.
Nothing here is a new notion except `placedAt`, which is μ⁻¹ read through σ* (the release's own
`ConstituentOf`), packaged as a set of blobs per bearer.
-/

namespace Cascade.Reference.Placement
open Cascade Cascade.FinHigraph

/-- The placement attribute of a bearer under the release: the blobs (wholes) of which `b` is a
constituent.  Defined from `I.org` alone; no `World` appears.  Constituency is an incidence between bearers and wholes:
the inherited membership `Organization.Incidence.IStar`, along immediate subblobs, of the placement of bearers at atomic
blobs.  So fibres, shared members, extensionality and the polarity apply to it.

A bearer is not a blob, and has no blobs as parts.  "Attributed to the bearer" is meant in the ordinary sense, that the
bearer has a placement: this is supplied structure, not a sourced `Report`, so it has no policy and cannot be withdrawn as
a report; it varies only with the supplier.  Placement reported by a source, or changing with time while the bearer
stays the same (as in `datedOrg`), is a further definition.

"An organized bearer" can mean (a) a bearer placed in an organization outside it, which is this set, or (b) a bearer for
which an organization is supplied while the bearer stays outside it, the organization placing its occurrences or
conditions (`AtomicPlacement.OrgOcc`).  Under (b) several occurrences of one bearer can lie at different atomic blobs
(`AtomicPlacement.one_situation_two_atoms`); that does not place the bearer at them.  Under either reading each placed
element of a well-formed organization, the bearer in (a) and an occurrence in (b), lies at no more than one atomic blob
(`atomic_placement_unique`, `AtomicPlacement.occ_unique_placement`).  So uniqueness of atomic placement does not separate
the two readings, and no property that does is given here.  Neither makes the bearer a whole or gives it constituents, and a question about
an organized bearer has to say which it means.

Placement is keyed by bearer token and is the same in every interpretation.  If a token names one bearer throughout the
family it places that bearer; if tokens are only labels in each interpretation, it places whatever carries the label in
each, so a fixed placement is already a varying placement of things. -/
def placedAt (I : Input) (b : Nat) : Set (Fin I.org.n) :=
  {x | ConstituentOf I.org.H I.org.μ x b}

/-- (1) Placement does not vary across interpretations: the truth of `constituent X t` in `W`
depends on `W` only through what `t` refers to. -/
theorem constituent_world_free (I : Input) (W W' : World) (L : List Law) (env : List Nat)
    (X : Nat) (t : Tm) (h : W.ref (t.eval env) = W'.ref (t.eval env)) :
    fsem I W L env (.constituent X t) ↔ fsem I W' L env (.constituent X t) := by
  simp only [fsem, h]

/-- (2) Candidacy does not read the organization at all. -/
theorem candidateBearer_withOrg (I : Input) (O : Org) :
    (I.withOrg O).candidateBearer = I.candidateBearer := rfl

/-- (2') Reorganization keeps every candidate bearer. -/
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

/-- (3) A candidate bearer need not be placed anywhere: candidacy and placement are independent. -/
theorem unplaced_candidate :
    (Ione fun _ => []).candidateBearer 0 ∧ placedAt (Ione fun _ => []) 0 = ∅ := by
  refine ⟨⟨0, by decide⟩, ?_⟩
  ext x
  simp only [placedAt, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨a, _, _, hb⟩
  simp [Ione] at hb

/-- (4) Same bearer, same candidates, different placement: placement changes between inputs
(reorganization) without changing the bearer's candidacy. -/
theorem same_bearer_two_placements :
    (Ione fun _ => []).candidateBearer = (Ione fun _ => [0]).candidateBearer ∧
    placedAt (Ione fun _ => []) 0 = ∅ ∧ (⟨0, by decide⟩ : Fin 1) ∈ placedAt (Ione fun _ => [0]) 0 := by
  refine ⟨rfl, unplaced_candidate.2, ?_⟩
  exact ⟨⟨0, by decide⟩, Relation.ReflTransGen.refl, rfl, by simp [Ione]⟩

/-- (5) In a well-formed organization a bearer sits at no more than one atomic blob: the atomic
part of its placement attribute is a partial function bearer → atomic blob. -/
theorem atomic_placement_unique (O : Org) (hw : O.wellFormed = true) {x y : Fin O.n}
    (hx : O.H.sub x = []) (hy : O.H.sub y = []) {b : Nat} (hbx : b ∈ O.μ x) (hby : b ∈ O.μ y) :
    x = y := by
  by_contra hxy
  exact Org.atomic_disjoint O hw hxy hx hy hbx hby

end Cascade.Reference.Placement
