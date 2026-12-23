import CascadeMemory.Language.Preservation.FiniteConverses

/-!
# Strict surjections and equality-free formulas

A strict map carries each domain onto the corresponding domain, carries the denotations exactly, and preserves and
reflects every relation; it may identify elements.  Every formula without equality has the same value on the two sides
(`Strict.sat_iff`).  Conversely, two finite interpretations of finitely many sorts in which no name denotes, and which
agree on every equality-free sentence, are both strict images of one finite interpretation
(`agree_eqFree_iff`).  If every element also lies in a domain, it is equivalent that both map strictly onto one finite
interpretation, or onto isomorphic ones: identify the interchangeable elements (`agree_eqFree_iff_image`).  So the
strict surjection is to equality-free first-order logic what the isomorphism is to full first-order logic.
-/

set_option autoImplicit false

namespace Cascade.Language

open Function

variable {σ : Signature} {E E' : Type} {I : Interp σ E} {J : Interp σ E'}

/-- A strict map, onto each domain. -/
structure Strict (I : Interp σ E) (J : Interp σ E') where
  toFun : E → E'
  mapsTo : ∀ s e, e ∈ I.dom s → toFun e ∈ J.dom s
  surjOn : ∀ s, ∀ e' ∈ J.dom s, ∃ e ∈ I.dom s, toFun e = e'
  const_eq : ∀ c, J.const c = (I.const c).map toFun
  holds_iff : ∀ r es, J.holds r (es.map toFun) ↔ I.holds r es

/-- Formulas without equality. -/
def Formula.EqFree : Formula σ → Prop
  | .eq _ _ => False
  | .tt | .ff | .rel _ _ => True
  | .not φ | .ex _ _ φ | .all _ _ φ => EqFree φ
  | .and φ ψ | .or φ ψ => EqFree φ ∧ EqFree ψ

namespace Strict

theorem evalList_eq (h : Strict I J) (ρ : Assign E) : ∀ ts : List Term,
    Term.evalList J (mapAssign h.toFun ρ) ts = (Term.evalList I ρ ts).map (List.map h.toFun)
  | [] => rfl
  | t :: ts => by
    have ht : t.eval J (mapAssign h.toFun ρ) = (t.eval I ρ).map h.toFun := by
      cases t with | var _ => rfl | const c => exact h.const_eq c
    simp only [Term.evalList, ht, h.evalList_eq ρ ts]
    cases t.eval I ρ <;> cases Term.evalList I ρ ts <;> rfl

theorem sat_iff (h : Strict I J) : ∀ (φ : Formula σ), φ.EqFree → ∀ ρ : Assign E,
    (sat J (mapAssign h.toFun ρ) φ ↔ sat I ρ φ)
  | .tt, _, _ | .ff, _, _ => Iff.rfl
  | .eq _ _, hφ, _ => hφ.elim
  | .not φ, hφ, ρ => not_congr (h.sat_iff φ hφ ρ)
  | .and φ ψ, hφ, ρ => and_congr (h.sat_iff φ hφ.1 ρ) (h.sat_iff ψ hφ.2 ρ)
  | .or φ ψ, hφ, ρ => or_congr (h.sat_iff φ hφ.1 ρ) (h.sat_iff ψ hφ.2 ρ)
  | .rel r ts, _, ρ => by
    simp only [sat, h.evalList_eq ρ ts]
    cases Term.evalList I ρ ts <;> simp [h.holds_iff]
  | .ex x s φ, hφ, ρ => by
    have ih e := h.sat_iff φ hφ (update ρ x (some e))
    simp only [mapAssign_update] at ih
    constructor
    · rintro ⟨e', he', hs⟩
      obtain ⟨e, he, rfl⟩ := h.surjOn s e' he'
      exact ⟨e, he, (ih e).1 hs⟩
    · exact fun ⟨e, he, hs⟩ => ⟨_, h.mapsTo s e he, (ih e).2 hs⟩
  | .all x s φ, hφ, ρ => by
    have ih e := h.sat_iff φ hφ (update ρ x (some e))
    simp only [mapAssign_update] at ih
    refine ⟨fun hs e he => (ih e).1 (hs _ (h.mapsTo s e he)), fun hs e' he' => ?_⟩
    obtain ⟨e, he, rfl⟩ := h.surjOn s e' he'
    exact (ih e).2 (hs e he)

end Strict

theorem agree_eqFree_iff [Finite E] [Finite E'] [Finite σ.sort] (hI : ∀ c, I.const c = none)
    (hJ : ∀ c, J.const c = none) :
    (∀ φ : Formula σ, φ.EqFree → (sat I Assign.empty φ ↔ sat J Assign.empty φ)) ↔
      ∃ (L : Type) (_ : Finite L) (K : Interp σ L), Nonempty (Strict K I) ∧ Nonempty (Strict K J) := by
  constructor
  · intro h
    let C := {φ : Formula σ | φ.EqFree}
    have hC : ExClosed C := ⟨trivial, fun _ h _ h' => ⟨h, h'⟩, fun _ _ _ h => h⟩
    have hsymm {F F'} {A : Interp σ F} {B : Interp σ F'} {ρ ρ'} (h : Carries C A ρ B ρ') : Carries C B ρ' A ρ :=
      h.symm fun _ h => h
    have all {F : Type} [Finite F] (A : Interp σ F) : ∃ L : List (σ.sort × F), ∀ p, p ∈ L ↔ p.2 ∈ A.dom p.1 :=
      ⟨(Set.toFinite {p : σ.sort × F | p.2 ∈ A.dom p.1}).toFinset.toList, by simp⟩
    obtain ⟨L, hL⟩ := all I
    obtain ⟨L', hL'⟩ := all J
    obtain ⟨ρ₁, ρ₁', N, h1, hN, hN', -, -, hp⟩ := Carries.extend hC L (fun p => (hL p).1) (N := 0)
      (fun φ hφ => (h φ hφ).1) (fun _ _ => rfl) (fun _ _ => rfl)
    obtain ⟨ρ₂', ρ₂, M, h2, -, -, h4, -, hq⟩ := Carries.extend hC L' (fun p => (hL' p).1) (hsymm h1) hN' hN
    have hlt {F : Type} {τ : Assign F} {x e} (hτ : Unbound τ N) (hx : τ x = some e) : x < N := by
      by_contra hn; rw [hτ x (by omega)] at hx; cases hx
    let K : Interp σ {p : E × E' // ∃ x, ρ₂ x = some p.1 ∧ ρ₂' x = some p.2} :=
      ⟨fun s => {p | p.1.1 ∈ I.dom s ∧ p.1.2 ∈ J.dom s}, fun _ => none, fun r ps => I.holds r (ps.map fun p => p.1.1)⟩
    choose v hv hv' using fun p : {p : E × E' // ∃ x, ρ₂ x = some p.1 ∧ ρ₂' x = some p.2} => p.2
    have hl {F : Type} {A : Interp σ F} {τ : Assign F} {g : _ → F} (hg : ∀ p, τ (v p) = some (g p)) (ps : List _) :
        Term.evalList A τ (ps.map fun p => .var (v p)) = some (ps.map g) := by
      rw [evalList_eq_some_iff, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun p _ => hg p
    refine ⟨_, inferInstance, K, ⟨⟨fun p => p.1.1, fun _ _ h => h.1, fun s e he => ?_, hI, fun _ _ => Iff.rfl⟩⟩,
      ⟨⟨fun p => p.1.2, fun _ _ h => h.2, fun s e he => ?_, hJ, fun r ps => ?_⟩⟩⟩
    · obtain ⟨x, hx, e', he', hx'⟩ := hp (s, e) ((hL _).2 he)
      have := h4 x (hlt hN hx)
      exact ⟨⟨(e, e'), x, this.2.trans hx, this.1.trans hx'⟩, ⟨he, he'⟩, rfl⟩
    · obtain ⟨x, hx, e', he', hx'⟩ := hq (s, e) ((hL' _).2 he)
      exact ⟨⟨(e', e), x, hx', hx⟩, ⟨he', he⟩, rfl⟩
    · have a := h2 (.rel r (ps.map fun p => .var (v p))) trivial
      have b := hsymm h2 (.rel r (ps.map fun p => .var (v p))) trivial
      simp only [sat, hl hv, hl hv', Option.some.injEq, exists_eq_left'] at a b
      exact ⟨a, b⟩
  · rintro ⟨L, -, K, ⟨f⟩, ⟨g⟩⟩ φ hφ
    simpa using (f.sat_iff φ hφ Assign.empty).trans (g.sat_iff φ hφ Assign.empty).symm

/-- Two elements are interchangeable if either may replace the other in every place of every relation. -/
def interchangeable (I : Interp σ E) : Setoid E where
  r a b := ∀ r xs ys, I.holds r (xs ++ a :: ys) ↔ I.holds r (xs ++ b :: ys)
  iseqv := ⟨fun _ _ _ _ => Iff.rfl, fun h r x y => (h r x y).symm, fun h h' r x y => (h r x y).trans (h' r x y)⟩

theorem holds_iff_of_interchangeable {r} {as bs : List E} (h : List.Forall₂ (interchangeable I).r as bs) :
    ∀ xs, I.holds r (xs ++ as) ↔ I.holds r (xs ++ bs) := by
  induction h with
  | nil => exact fun _ => Iff.rfl
  | @cons a b l l' h _ ih => intro xs; rw [h r xs l]; simpa using ih (xs ++ [b])

/-- The quotient by interchangeability, in which no name denotes. -/
def Interp.reduced (I : Interp σ E) : Interp σ (Quotient (interchangeable I)) :=
  ⟨fun s => Quotient.mk _ '' I.dom s, fun _ => none, fun r qs => I.holds r (qs.map Quotient.out)⟩

theorem Strict.exists_onto_reduced (f : Strict I J) (hJ : ∀ c, J.const c = none) (hd : ∀ e, ∃ s, e ∈ J.dom s) :
    Nonempty (Strict J I.reduced) := by
  have hs : ∀ e, ∃ k, f.toFun k = e := fun e => let ⟨s, h⟩ := hd e; let ⟨k, _, h⟩ := f.surjOn s e h; ⟨k, h⟩
  choose g hg using hs
  have hk {k k'} (h : f.toFun k = f.toFun k') : (interchangeable I).r k k' := fun r xs ys => by
    rw [← f.holds_iff, ← f.holds_iff]; simp [h]
  refine ⟨⟨fun e => Quotient.mk _ (g e), fun s e he => ?_, ?_, fun c => by simp [hJ, Interp.reduced], fun r es => ?_⟩⟩
  · obtain ⟨k, h, rfl⟩ := f.surjOn s e he
    exact ⟨k, h, Quotient.sound (hk (hg _).symm)⟩
  · rintro s _ ⟨k, h, rfl⟩
    exact ⟨_, f.mapsTo s k h, Quotient.sound (hk (hg _))⟩
  · have : List.Forall₂ (interchangeable I).r
        ((es.map fun e => Quotient.mk (interchangeable I) (g e)).map Quotient.out) (es.map g) := by
      rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun e _ => Quotient.mk_out (s := interchangeable I) (g e)
    refine (holds_iff_of_interchangeable this []).trans ?_
    rw [List.nil_append, ← f.holds_iff, List.map_map, show f.toFun ∘ g = id from funext hg, List.map_id]

theorem agree_eqFree_iff_image [Finite E] [Finite E'] [Finite σ.sort] (hI : ∀ c, I.const c = none)
    (hJ : ∀ c, J.const c = none) (dI : ∀ e, ∃ s, e ∈ I.dom s) (dJ : ∀ e, ∃ s, e ∈ J.dom s) :
    (∀ φ : Formula σ, φ.EqFree → (sat I Assign.empty φ ↔ sat J Assign.empty φ)) ↔
      ∃ (Q : Type) (_ : Finite Q) (M : Interp σ Q), Nonempty (Strict I M) ∧ Nonempty (Strict J M) := by
  constructor
  · intro h
    obtain ⟨L, _, K, ⟨f⟩, ⟨g⟩⟩ := (agree_eqFree_iff hI hJ).1 h
    exact ⟨_, inferInstance, K.reduced, f.exists_onto_reduced hI dI, g.exists_onto_reduced hJ dJ⟩
  · rintro ⟨Q, -, M, ⟨f⟩, ⟨g⟩⟩ φ hφ
    simpa using (f.sat_iff φ hφ Assign.empty).symm.trans (g.sat_iff φ hφ Assign.empty)

end Cascade.Language
