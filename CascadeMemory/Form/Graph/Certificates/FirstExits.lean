import CascadeMemory.Form.Graph.Certificates.TranslatedObservation
import Form.Pres

/-!
# First exits from a region

A route that leaves a region passes a first exit, and the first exits depend on the region as well as on what
reaches what: a free step standing for an internal connection that goes outside hides the exit made there. In a
completion of a presentation the region is the set of leaves of a referent. When containment is
soundly declared, the referent is closed and its declared outgoing connections all go to `D`, every exit in every
completion is a leaf of `D`.

The hypotheses of `exitOwners_closed` and `exit_determined` survive added known connections and exclusions. Their
conclusions hold in every completion, so they are vacuous when none remains; one exists exactly when `presOK` and
`knownOK` hold (`Form.Pres.nonempty_iff`). `exitOwners_closed` does not show that there is an exit: the set may be
empty. The known connection in `exit_determined` supplies one, on routes from some leaf of `x`.
-/

set_option autoImplicit false

namespace Cascade.Form.Graph.Certificates.TranslatedObservation

open Relation
open Form.Graph.DirectedReach (add)

/-- The vertices outside `U` entered by a route from `s` that was inside `U` until then. `s` is taken in `U`. -/
def firstExits {V : Type*} (R : V → V → Prop) (U : Set V) (s : V) : Set V :=
  {b | b ∉ U ∧ ∃ a, ReflTransGen (fun x y => R x y ∧ x ∈ U ∧ y ∈ U) s a ∧ a ∈ U ∧ R a b}

theorem exists_firstExit {V : Type*} {R : V → V → Prop} {U : Set V} {s b : V} (hs : s ∈ U) (hb : b ∉ U)
    (h : ReflTransGen R s b) : ∃ c ∈ firstExits R U s, ReflTransGen R c b := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact absurd hs hb
  | @head s c e h ih =>
    by_cases hc : c ∈ U
    · obtain ⟨d, ⟨hd, a, ha, e'⟩, hdb⟩ := ih hc
      exact ⟨d, ⟨hd, a, ha.head ⟨e, hs, hc⟩, e'⟩, hdb⟩
    · exact ⟨c, ⟨hc, s, .refl, hs, e⟩, h⟩

/-- The path `0 → 1 → 2 → 3` with region `{0, 2}`: the internal connection from `0` to `2` goes outside. The free step
`0 → 2` changes no unbounded verdict (`contract_reflTransGen_iff`), yet makes `3` a first exit from `0`. -/
theorem firstExits_not_kept_by_contraction :
    let E : Fin 4 → Fin 4 → Prop := fun x y => y.val = x.val + 1
    ReflTransGen E 0 2 ∧ firstExits E {0, 2} 0 = {1} ∧ 3 ∈ firstExits (add E 0 2) {0, 2} 0 := by
  intro E
  refine ⟨(ReflTransGen.single (by simp [E] : E 0 1)).tail (by simp [E]), ?_,
    by decide, 2, .single ⟨.inr ⟨rfl, rfl⟩, by simp⟩, by simp, .inl (by simp [E])⟩
  ext b
  constructor
  · rintro ⟨-, a, ha, -, e⟩
    have : a = 0 := by
      clear e
      induction ha with
      | refl => rfl
      | @tail _ c _ h ih => subst ih; revert c; decide
    subst this
    exact Fin.ext e
  · rintro rfl
    exact ⟨by decide, 0, .refl, by simp, by simp [E]⟩

variable (P : Form.Pres)

/-- What a completion `G` shows of the first exits from the leaves of `x`, on routes from some leaf of `z`: the owner
of each exit leaf, `none` for an unowned one. `exitOwners P x z` can serve as the route observation `X` of `TP`, with any
merging `f` of owners, so the theorems on translated profiles hold for it. -/
def exitOwners (x z : ℕ) (G : Form.Comp) : Set (Option ℕ) :=
  {o | ∃ s b, P.den G z s ∧ P.den G x s ∧
    b ∈ firstExits (fun a b => (a, b) ∈ G.E) {a | P.den G x a} s ∧ G.owner b = o}

variable {P}

theorem exits_closed (hs : P.struct = true) {x D : ℕ} (hx : x ∈ P.closedB)
    (hD : ∀ d ∈ P.possible, x ∈ P.ups d.1 → x ∉ P.ups d.2 → D ∈ P.ups d.2) {G : Form.Comp}
    (hG : P.Completes G) {a b : ℕ} (e : (a, b) ∈ G.E) (ha : P.den G x a) (hb : ¬ P.den G x b) :
    P.den G D b := by
  obtain ⟨o, ho, hxo⟩ := ha
  have up : ∀ {o' c y}, G.owner c = some o' → c ∈ G.leaves → y ∈ P.ups o' → ∀ w ∈ P.ups y, w ∈ P.ups o' :=
    fun h hc hy => (P.struct_up hs (P.mem_refs_of_isHolder (hG.own _ hc _ h).1) hy).2.1
  have hl := hG.lic _ e
  cases hb' : G.owner b with
  | none =>
    obtain h | ⟨d, _, _, hd, _⟩ := (P.lic_iff.1 hl).2 x hx
    · simp [ho, hb', Form.Pres.upsO, hxo] at h
    · simp [hb', Form.Pres.upsO] at hd
  | some o' =>
    have hxo' : x ∉ P.ups o' := fun h => hb ⟨o', hb', h⟩
    obtain h | ⟨d, hd, hd1, hd2, hsep⟩ := (P.lic_iff.1 hl).2 x hx
    · simp [ho, hb', Form.Pres.upsO, hxo, hxo'] at h
    · simp only [ho, hb', Form.Pres.upsO] at hd1 hd2
      have h2 : x ∉ P.ups d.2 := fun h => hxo' (up hb' (hG.edges _ e).2 hd2 x h)
      exact ⟨o', hb', up hb' (hG.edges _ e).2 hd2 D (hD d hd (by tauto) h2)⟩

theorem exitOwners_closed (hs : P.struct = true) {x D : ℕ} (hx : x ∈ P.closedB)
    (hD : ∀ d ∈ P.possible, x ∈ P.ups d.1 → x ∉ P.ups d.2 → D ∈ P.ups d.2) {G : Form.Comp}
    (hG : P.Completes G) (z : ℕ) : ∀ o ∈ exitOwners P x z G, D ∈ P.upsO o := by
  rintro _ ⟨s, b, _, _, ⟨hb, a, _, ha, e⟩, rfl⟩
  obtain ⟨o, ho, hDo⟩ := exits_closed hs hx hD hG e ha hb
  rwa [ho]

/-- `hk` is the known connection leaving `x`: it starts inside `x` and ends at a referent none of whose holders is
inside `x`. For the latter it is enough that the referent is neither inside `x` nor a whole containing `x`. -/
theorem exit_determined (hs : P.struct = true) {x D : ℕ} (hx : x ∈ P.closedB)
    (hD : ∀ d ∈ P.possible, x ∈ P.ups d.1 → x ∉ P.ups d.2 → D ∈ P.ups d.2) {e : Form.Edge}
    (he : e ∈ P.known) (hk : x ∈ P.ups e.1 ∧ ∀ o ∈ P.holders, e.2 ∈ P.ups o → x ∉ P.ups o) {G : Form.Comp}
    (hG : P.Completes G) : (exitOwners P x x G).Nonempty ∧ P.Ans G [x] [D] 1 := by
  obtain ⟨⟨a, b⟩, hf, ⟨o, ho, h1⟩, o', ho', h2⟩ := hG.kn e he
  have ha : P.den G x a := ⟨o, ho,
    (P.struct_up hs (P.mem_refs_of_isHolder (hG.own _ (hG.edges _ hf).1 _ ho).1) h1).2.1 x hk.1⟩
  have hb : ¬ P.den G x b := fun ⟨o'', h, h'⟩ => by
    cases ho'.symm.trans h
    exact hk.2 o' (P.mem_holders.2 (hG.own _ (hG.edges _ hf).2 _ ho').1) h2 h'
  exact ⟨⟨_, a, b, ha, ha, ⟨hb, a, .refl, ha, hf⟩, rfl⟩, a, b, 1, ⟨x, by simp, ha⟩,
    ⟨D, by simp, exits_closed hs hx hD hG hf ha hb⟩, le_rfl, le_rfl, .cons hf (.nil b)⟩

end Cascade.Form.Graph.Certificates.TranslatedObservation
