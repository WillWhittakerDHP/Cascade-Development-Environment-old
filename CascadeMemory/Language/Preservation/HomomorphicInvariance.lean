import Cascade.Language.Preservation
import Mathlib.Basic.Finite.Defs
import CascadeMemory.Inquiry.Wanted

/-!
# Formulas invariant under homomorphic equivalence

Boolean combinations of positive existential formulas have equal values at two tuples carried to each other by
homomorphisms (`sat_iff_of_homs`), so a property that homomorphic equivalence does not respect is outside that class.
Whether every sentence that homomorphic equivalence respects is such a combination is stated, over all interpretations
and over the finite ones.
-/

set_option autoImplicit false

namespace Cascade.Language

variable {σ : Signature} {E E' : Type} {I : Interp σ E} {J : Interp σ E'}

/-- Boolean combinations of positive existential formulas. -/
def Formula.BoolPosEx : Formula σ → Prop
  | .tt | .ff | .rel _ _ | .eq _ _ => True
  | .not φ => BoolPosEx φ
  | .and φ ψ | .or φ ψ => BoolPosEx φ ∧ BoolPosEx ψ
  | .ex _ _ φ => PosEx φ
  | .all _ _ _ => False

theorem sat_iff_of_homs (f : Hom I J) (g : Hom J I) {ρ : Assign E} {ρ' : Assign E'} (hf : mapAssign f.toFun ρ = ρ')
    (hg : mapAssign g.toFun ρ' = ρ) : ∀ φ : Formula σ, φ.BoolPosEx → (sat I ρ φ ↔ sat J ρ' φ) := by
  have key (φ : Formula σ) (h : φ.PosEx) : sat I ρ φ ↔ sat J ρ' φ :=
    ⟨fun hs => hf ▸ f.sat_of_posEx φ ρ h hs, fun hs => hg ▸ g.sat_of_posEx φ ρ' h hs⟩
  intro φ
  induction φ with
  | not φ ih => exact fun h => not_congr (ih h)
  | and φ ψ ih ih' => exact fun h => and_congr (ih h.1) (ih' h.2)
  | or φ ψ ih ih' => exact fun h => or_congr (ih h.1) (ih' h.2)
  | all => exact False.elim
  | tt | ff | rel | eq | ex => exact fun h => key _ h

/-- Every sentence with equal values at homomorphically equivalent interpretations whose carriers satisfy `P` is
equivalent, over those interpretations, to a Boolean combination of positive existential sentences. -/
def InvariantDefinable (P : Type → Prop) : Prop :=
  ∀ (σ : Signature) (φ : Formula σ),
    (∀ (E E' : Type) (I : Interp σ E) (J : Interp σ E'), P E → P E' → HomEquiv I J →
      (sat I Assign.empty φ ↔ sat J Assign.empty φ)) →
    ∃ ψ : Formula σ, ψ.BoolPosEx ∧ ∀ (E : Type) (I : Interp σ E), P E → (sat I Assign.empty φ ↔ sat I Assign.empty ψ)

/-- **Invariance and definability over all interpretations**, finite or infinite.  Expected to hold by compactness
(`Definability.exists_ultraproduct_of_finite`) and a pair of interleaved elementary chains, which the corpus does not
have for this language. -/
def homEquiv_invariance : Cascade.Wanted := ⟨InvariantDefinable fun _ => True⟩

/-- **Invariance and definability over finite interpretations.**  Invariance is assumed only between finite
interpretations and the combination need agree only there, so neither this nor `homEquiv_invariance` evidently gives the
other; compactness is not available.  A positive answer is expected from Rossman's proof of homomorphism preservation in
the finite (2008), recalled as giving for each `k` an `r` such that finite structures agreeing on positive existential
sentences of quantifier rank `r` have finite homomorphically equivalent companions agreeing on first-order sentences of
rank `k`; up to equivalence there are finitely many positive existential sentences of rank `r` over a finite signature.
This is still to be checked against the source.  Partial names are no further obstacle: identifying elements that share a
name of `φ` and taking the visible part is first-order definable and respects homomorphisms, so it carries `φ` to an
invariant sentence on all finite classical structures, and in a visible interpretation the unguarded quantifiers of the
combination found there can be guarded by the finitely many sorts and names of `φ`. -/
def finite_homEquiv_invariance : Cascade.Wanted := ⟨InvariantDefinable fun E => Finite E⟩

end Cascade.Language
