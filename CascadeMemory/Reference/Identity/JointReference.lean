import Cascade.Assembly
import Cascade.Reference.Consequences

/-!
# Joint families of referents and certain co-reference

Two descriptions can certainly concern one bearer while the bearer is open (`CorefOpen.coref_certain_bearer_open`).
A nonempty family closed under recombination cannot do this: if its coordinates always agree it is a single common
value. For a reference input the family is that of the pairs of referents in the admitted interpretations. For two
different descriptions in an input without constraints and reports it is closed under recombination. Accepting the
identity of two descriptions as a constraint keeps the pairs with one bearer, correcting identity to distinctness keeps
the others, and withdrawing either restores the family.
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity.JointReference

open Cascade.Assembly (Rect)

theorem rect_agree {X : Type} {Γ : Set (X × X)} (h : Rect Γ) (hne : Γ.Nonempty) (hd : ∀ p ∈ Γ, p.1 = p.2) :
    ∃ c, Γ = {(c, c)} := by
  obtain ⟨⟨c, c'⟩, hc⟩ := hne
  obtain rfl : c = c' := hd _ hc
  refine ⟨c, Set.eq_singleton_iff_unique_mem.2 ⟨hc, fun p hp =>
    Prod.ext (hd _ (h p hp _ hc)) (hd _ (h _ hc p hp)).symm⟩⟩

/-- The pairs of referents that `d` and `e` take together in the admitted interpretations; `none` is no referent. -/
def refPairs (A : Atoms) (I : InputA) (d e : ℕ) : Set (Option ℕ × Option ℕ) :=
  (fun W => (W.ref d, W.ref e)) '' {W | AdmissibleA A I W}

variable {A : Atoms} {I : InputA} {d e : ℕ}

theorem coref_certain_iff (h : Rect (refPairs A I d e)) (hne : ∃ W, AdmissibleA A I W) :
    (∀ W, AdmissibleA A I W → corefA W d e) ↔ ∃ b, refPairs A I d e = {(some b, some b)} := by
  constructor
  · intro H
    obtain ⟨W, hW⟩ := hne
    obtain ⟨c, hc⟩ := rect_agree h ⟨_, W, hW, rfl⟩ (by
      rintro _ ⟨V, hV, rfl⟩
      obtain ⟨b, h1, h2⟩ := H V hV
      exact h1.trans h2.symm)
    obtain ⟨b, hb, _⟩ := H W hW
    have : (W.ref d, W.ref e) ∈ refPairs A I d e := ⟨W, hW, rfl⟩
    rw [hc, Set.mem_singleton_iff, Prod.mk.injEq, hb] at this
    exact ⟨b, this.1 ▸ hc⟩
  · rintro ⟨b, hb⟩ W hW
    have : (W.ref d, W.ref e) ∈ refPairs A I d e := ⟨W, hW, rfl⟩
    rw [hb, Set.mem_singleton_iff, Prod.mk.injEq] at this
    exact ⟨b, this⟩

theorem refPairs_rect (hde : d ≠ e) (hc : I.constraints = []) (hr : I.reports = []) : Rect (refPairs A I d e) := by
  rintro _ ⟨W, hW, rfl⟩ _ ⟨V, hV, rfl⟩
  refine ⟨⟨Function.update W.ref e (V.ref e), fun _ => true, W.val⟩,
    ⟨fun k => ?_, fun _ _ _ _ => rfl, by simp [hc], by simp [hr]⟩, by simp [hde]⟩
  by_cases hk : k = e
  · subst hk; simpa using hV.dom k
  · simpa [hk] using hW.dom k

/-- Accepting that `d` and `e` have one bearer, and accepting that they have not. -/
theorem refPairs_identity (A : Atoms) (I : InputA) (d e : ℕ) :
    refPairs A { I with constraints := .coref (.d d) (.d e) :: I.constraints } d e =
      {p ∈ refPairs A I d e | ∃ b, p = (some b, some b)} ∧
    refPairs A { I with constraints := .not (.coref (.d d) (.d e)) :: I.constraints } d e =
      {p ∈ refPairs A I d e | ¬ ∃ b, p = (some b, some b)} := by
  have key : ∀ (φ : Fml) W, AdmissibleA A { I with constraints := φ :: I.constraints } W ↔
      AdmissibleA A I W ∧ fsemA A I.nDesc W I.laws [] φ := fun φ W =>
    ⟨fun h => ⟨⟨h.dom, h.exist, fun c hc => h.cons c (List.mem_cons_of_mem _ hc), h.rep⟩, h.cons φ List.mem_cons_self⟩,
      fun ⟨h, hφ⟩ => ⟨h.dom, h.exist, List.forall_mem_cons.2 ⟨hφ, h.cons⟩, h.rep⟩⟩
  have hco : ∀ W, fsemA A I.nDesc W I.laws [] (.coref (.d d) (.d e)) ↔
      ∃ b, (W.ref d, W.ref e) = (some b, some b) := fun W => by
    rw [fsemA_coref_iff]; simp [corefA, Tm.eval]
  constructor <;> ext p <;> simp only [refPairs, Set.mem_image, Set.mem_ofPred_eq, key] <;> constructor
  · rintro ⟨W, ⟨h, hφ⟩, rfl⟩; exact ⟨⟨W, h, rfl⟩, (hco W).1 hφ⟩
  · rintro ⟨⟨W, h, rfl⟩, hφ⟩; exact ⟨W, ⟨h, (hco W).2 hφ⟩, rfl⟩
  · rintro ⟨W, ⟨h, hφ⟩, rfl⟩; rw [fsemA] at hφ; exact ⟨⟨W, h, rfl⟩, fun hb => hφ ((hco W).2 hb)⟩
  · rintro ⟨⟨W, h, rfl⟩, hφ⟩; refine ⟨W, ⟨h, ?_⟩, rfl⟩; rw [fsemA]; exact fun hb => hφ ((hco W).1 hb)

end Cascade.Reference.Identity.JointReference
