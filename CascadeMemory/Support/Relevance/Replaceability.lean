import Cascade.Support
import Cascade.Substitution
import CascadeMemory.Withdrawal.Exclusion

/-!
# RR-13: relations among the adopted results of Book I Chapter 9 (Cascade 1.0.1)

Research corollaries, not adopted mathematics.

* The support statements this file first proved (deletion keeps an exclusion iff some support avoids the
  deleted premises, loses it iff the deleted set meets every support; a subcatalogue determines the same
  answer iff a support lies inside it; a subcatalogue cannot determine another answer) are maintained in the
  withdrawal subject: `Cascade.Withdrawal.Recovers.rr13_delete_keeps_iff`, `rr13_delete_loses_iff`,
  `rr13_determined_sub_iff_support` and `Cascade.Withdrawal.determined_sub_eq`.  They are not restated here.
* `replaceable_top_iff`, `essential_iff_indispensable_top`: with only the true fact as grammar,
  replaceability is determination by the enlarged family; single-premise essentiality for a determination
  is indispensability relative to the trivial grammar.
* `replaceable_of_coarser`, `replaceable_id`: replaceability (full grammar) is monotone in the fineness of
  the view; under the identity view every determined deletion is replaceable.
* `withdraw_duplicate`: withdrawal on a premise record removes one occurrence; a premise accepted twice is
  not withdrawn by one withdrawal, although the family ignores multiplicity.

Left open: whether persistent facts, repeated reports from one source, consumable capacities and one-use opportunities
need different rules of reuse, and whether an affine or other resource-sensitive logic accounts for these rules and for
the use, copying, support and withdrawal of premises.  An answer has to compare the operations and assumptions of the
two theories.  In particular logical weakening has not been identified with evidential withdrawal: removing an unused
assumption (`Cascade.Withdrawal.Survival.withdraw_irrelevant_excludes`) differs from removing support that a conclusion
uses (`Cascade.Support.Essential`).
-/

namespace Cascade.Support.Relevance
open Cascade.Support Cascade.Answer
open Withdrawal (determined_sub_eq)

section Substitution
open Cascade.Substitution
variable {M A P V : Type} {q : M → A}

/-- **The trivial grammar replaces exactly when the enlarged family already determines.** -/
theorem replaceable_top_iff {Γ Rest : Set M} {v : M → V} (hΓ : Γ ⊆ Rest) (hne : Γ.Nonempty) :
    Replaceable ({fun _ => True} : Set (V → Prop)) Γ Rest v q ↔ ∃ a, Field.Determined Rest q a := by
  have e : withFact Rest v (fun _ => True) = Rest := by ext s; simp [withFact]
  rw [replaceable_iff hΓ hne]
  constructor
  · rintro ⟨φ, ⟨hφ, -⟩, a, ha⟩
    rw [Set.mem_singleton_iff] at hφ
    subst hφ
    exact ⟨a, e ▸ ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨fun _ => True, ⟨rfl, fun _ _ => trivial⟩, a, e.symm ▸ ha⟩

/-- **Single-premise essentiality for a determination is indispensability relative to the trivial
grammar**: with `Γ` the catalogue's family and `Rest` the family without `p`. -/
theorem essential_iff_indispensable_top {base : Set M} {prem : P → M → Prop} (v : M → V)
    {C : Set P} {p : P} {a : A} (hp : p ∈ C) (hd : Field.Determined (fam base prem C) q a) :
    Essential base prem q {b | b ≠ a} C p ↔
      Indispensable ({fun _ => True} : Set (V → Prop)) (fam base prem C)
        (fam base prem (C \ {p})) v q := by
  have hsub : fam base prem C ⊆ fam base prem (C \ {p}) := fam_anti Set.diff_subset
  rw [indispensable_iff hsub hd.1, replaceable_top_iff hsub hd.1]
  have hx : Excludes base prem q {b | b ≠ a} C := (determined_iff_excludes.1 hd).2
  constructor
  · rintro ⟨-, -, hn⟩ ⟨b, hb⟩
    have hba : b = a := determined_sub_eq Set.diff_subset hd hb
    subst hba
    exact hn (determined_iff_excludes.1 hb).2
  · intro h
    exact ⟨hp, hx, fun hx' => h ⟨a, determined_iff_excludes.2 ⟨hd.1.mono hsub, hx'⟩⟩⟩

/-- **A finer view replaces whatever a coarser one does** (full grammars). -/
theorem replaceable_of_coarser {W : Type} {Γ Rest : Set M} {w : M → W} (f : W → V)
    (h : Replaceable (Set.univ : Set (V → Prop)) Γ Rest (f ∘ w) q) :
    Replaceable (Set.univ : Set (W → Prop)) Γ Rest w q := by
  obtain ⟨hΓ, hne, φ, ⟨-, hφ⟩, a, ha⟩ := h
  exact ⟨hΓ, hne, φ ∘ f, ⟨trivial, hφ⟩, a, ha⟩

/-- **Under the identity view every determined deletion is replaceable.** -/
theorem replaceable_id {Γ Rest : Set M} {a : A} (hΓ : Γ ⊆ Rest) (hd : Field.Determined Γ q a) :
    Replaceable (Set.univ : Set (M → Prop)) Γ Rest id q :=
  (replaceable_univ_iff hΓ hd).2 fun s _ ⟨t, ht, e⟩ => by
    have hts : t = s := e
    subst hts
    exact hd.2 t ht

end Substitution

section Withdrawal
variable {M : Type}

/-- **One withdrawal does not withdraw a premise accepted twice**: the premise record keeps
multiplicity, the family does not.  So a repeated acceptance counts as independent support.  If withdrawing a report
should take its copies with it, content does not suffice and the record must say which occurrence rests on which
(`Inquiry.Revision.Copy.copy_vs_independent`, `Inquiry.Revision.Copy.dependence_is_retained`); whether a premise record
should treat copies as this one does is left open. -/
theorem withdraw_duplicate [DecidableEq (M → Prop)] (base : Set M) (p : M → Prop)
    (ps : List (M → Prop)) :
    Cascade.Supply.famOf base ((p :: p :: ps).erase p) = Cascade.Supply.famOf base (p :: p :: ps) := by
  rw [List.erase_cons_head]
  ext m
  simp [Cascade.Supply.famOf]

end Withdrawal

end Cascade.Support.Relevance
