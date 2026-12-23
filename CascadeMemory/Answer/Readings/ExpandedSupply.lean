import Cascade.Supply
import Cascade.Answer.Readings

/-!
# Supplying a meaning as a restriction of an expanded family

Pair each case with every meaning in play (`Ex`) and ask for the answer under the paired meaning (`Q`).  Meanings are
functions `M → B` here; `Cascade.Reference.Presentations.Counterexamples.supply_as_restriction` is the same statement
for interpreted questions `μ`, with `μ.eval` in place of `μ`.

* `supply_as_restriction'`: the field under a supplied meaning is the field of a restriction of the expansion.
* `expanded_field_union`: the field of the whole expansion is the union of the supplied fields, so it can be
  underdetermined although every supplied meaning determines the answer (`Cascade.Supply.missing_not_union`).
* `old_fibre_not_restriction`: in the expansion, the supplied field is still not a field of any
  restriction of the old meaning's fibre, whenever it is not contained in the old field
  (`Cascade.Supply.meaning_change_not_restriction` has such a pair, and `book_witness_embedded` carries it over).
* A reading space is the same data as an expansion with a premise and a question (`exp_ofExpansion`,
  `ofExpansion_exp`).  Its relative readings are the sections of the expansion over the stratum
  (`relative_iff_section`), a relative reading's field is that of the expansion cut to its graph (`field_eq_section`),
  and the possible answers are the field of the whole expansion (`possible_eq_expanded`).
* One meaning selected for all members is a family-fixed reading, the case of a constant graph.  That these selections
  all give one field does not make the space invariant (`global_restrictions_agree_not_invariant`).
-/

set_option autoImplicit false

namespace Cascade.Answer.Readings.ExpandedSupply
open Cascade.Answer Cascade.Family

section Supply
variable {M B : Type}

/-- Each case paired with each meaning in play. -/
def Ex (Γ : Set M) (Ms : Set (M → B)) : Set (M × (M → B)) := expand Γ fun _ => Ms
/-- The single question: the answer under the paired meaning. -/
def Q (p : M × (M → B)) : B := p.2 p.1

theorem supply_as_restriction' (Γ : Set M) (Ms : Set (M → B)) {μ : M → B} (hμ : μ ∈ Ms) :
    Field (restrict (Ex Γ Ms) fun p => p.2 = μ) Q = Field Γ μ := by
  ext s
  constructor
  · rintro ⟨⟨x, ν⟩, ⟨⟨hx, -⟩, h⟩, rfl⟩
    simp only at h
    subst h
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x, μ), ⟨⟨hx, hμ⟩, rfl⟩, rfl⟩

/-- **The whole expanded field is the union of the supplied fields.**  It need not be the field of any one of them,
since a meaning selects which question is asked and is not part of the situation.  Whether a report is true is a
function of the situation, so there the union over both cases is the field of the family itself, and the right verdict
(`Cascade.Supply.record_field_cases`). -/
theorem expanded_field_union (Γ : Set M) (Ms : Set (M → B)) :
    Field (Ex Γ Ms) Q = {b | ∃ μ ∈ Ms, b ∈ Field Γ μ} := by
  ext b
  constructor
  · rintro ⟨⟨x, μ⟩, ⟨hx, hμ⟩, rfl⟩
    exact ⟨μ, hμ, x, hx, rfl⟩
  · rintro ⟨μ, hμ, x, hx, rfl⟩
    exact ⟨(x, μ), ⟨hx, hμ⟩, rfl⟩

/-- **In the expansion, meaning change is still not a restriction of the old meaning's fibre.**
If `Field Γ q₂ ⊄ Field Γ q₁`, no restriction of the `q₁`-fibre of the
expansion has the supplied field. -/
theorem old_fibre_not_restriction (Γ : Set M) (Ms : Set (M → B)) {q₁ q₂ : M → B}
    (h₁ : q₁ ∈ Ms) (h₂ : q₂ ∈ Ms) (hn : ¬ Field Γ q₂ ⊆ Field Γ q₁)
    (e : M × (M → B) → Prop) :
    Field (restrict (restrict (Ex Γ Ms) fun p => p.2 = q₁) e) Q ≠
      Field (restrict (Ex Γ Ms) fun p => p.2 = q₂) Q := by
  intro h
  apply hn
  rw [← supply_as_restriction' Γ Ms h₂, ← h, ← supply_as_restriction' Γ Ms h₁]
  exact restrict_field_sub _ _ _

/-- The witness of `Cascade.Supply.meaning_change_not_restriction`, carried into the
expansion: both supplied fields are fields of restrictions of one family, and no restriction of the fibre of `q₁` has
the field of `q₂`. -/
theorem book_witness_embedded :
    let q₁ : Unit → Bool := fun _ => true
    let q₂ : Unit → Bool := fun _ => false
    let E := Ex (Set.univ : Set Unit) {q₁, q₂}
    Field (restrict E fun p => p.2 = q₂) Q = {false} ∧
      Field (restrict E fun p => p.2 = q₁) Q = {true} ∧
      Field E Q = {true, false} ∧
      ∀ e, Field (restrict (restrict E fun p => p.2 = q₁) e) Q ≠
        Field (restrict E fun p => p.2 = q₂) Q := by
  intro q₁ q₂ E
  have h1 : q₁ ∈ ({q₁, q₂} : Set (Unit → Bool)) := Or.inl rfl
  have h2 : q₂ ∈ ({q₁, q₂} : Set (Unit → Bool)) := Or.inr rfl
  have f1 : Field (Set.univ : Set Unit) q₁ = {true} := by
    ext b; simp [Field, q₁]
  have f2 : Field (Set.univ : Set Unit) q₂ = {false} := by
    ext b; simp [Field, q₂]
  refine ⟨by rw [supply_as_restriction' _ _ h2, f2], by rw [supply_as_restriction' _ _ h1, f1], ?_, ?_⟩
  · rw [expanded_field_union]
    ext b
    constructor
    · rintro ⟨μ, hμ, hb⟩
      rcases hμ with rfl | rfl
      · rw [f1] at hb; rw [hb]; exact Or.inl rfl
      · rw [f2] at hb; rw [hb]; exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨q₁, h1, by rw [f1]; rfl⟩
      · exact ⟨q₂, h2, by rw [f2]; rfl⟩
  · intro e
    refine old_fibre_not_restriction _ _ h1 h2 ?_ e
    rw [f1, f2]
    intro h
    have := h rfl
    simp at this

end Supply

/-! ## A reading space as an expansion -/

section Readings
open Cascade.Answer.Readings
variable {X Sig A : Type}

/-- A reading space as a family: expand the stratum by the contract, then accept the
constraints. -/
def exp (S : Space X Sig A) : Set (X × Sig) :=
  restrict (expand {x | S.base x} fun x => {σ | S.within x σ}) fun p => S.cons p.1 p.2

/-- The answer on the expansion. -/
def ansE (S : Space X Sig A) (p : X × Sig) : A := S.ans p.1 p.2

/-- Conversely, a base family, a member-dependent interpretation set, a premise on
the expansion and a question on it are a reading space. -/
def ofExpansion (Γ : Set X) (I : X → Set Sig) (c : X × Sig → Prop) (q : X × Sig → A) :
    Space X Sig A where
  base := fun x => x ∈ Γ
  within := fun x σ => σ ∈ I x
  cons := fun x σ => c (x, σ)
  ans := fun x σ => q (x, σ)

theorem exp_ofExpansion (Γ : Set X) (I : X → Set Sig) (c : X × Sig → Prop) (q : X × Sig → A) :
    exp (ofExpansion Γ I c q) = restrict (expand Γ I) c ∧
      ansE (ofExpansion Γ I c q) = q := ⟨rfl, rfl⟩

theorem ofExpansion_exp (S : Space X Sig A) :
    ofExpansion {x | S.base x} (fun x => {σ | S.within x σ}) (fun p => S.cons p.1 p.2) (ansE S) = S :=
  rfl

/-- **Relative readings are exactly the sections of the expansion over the stratum.** -/
theorem relative_iff_section (S : Space X Sig A) (M : X → Sig) :
    S.Relative M ↔ ∀ x, S.base x → (x, M x) ∈ expand {x | S.base x} fun x => {σ | S.within x σ} :=
  ⟨fun h x hb => ⟨hb, h x hb⟩, fun h x hb => (h x hb).2⟩

/-- **A relative reading's field is the field of the expansion cut to its graph.**  Relativity is
needed: a non-relative reading's field may use members where it leaves the contract
(`selfFaithful_unsound`), and the expansion never contains those. -/
theorem field_eq_section (S : Space X Sig A) {M : X → Sig} (hM : S.Relative M) :
    S.field M = Field (restrict (exp S) fun p => p.2 = M p.1) (ansE S) := by
  ext a
  rw [Space.field_mem_iff]
  constructor
  · rintro ⟨x, hb, hc, rfl⟩
    exact ⟨(x, M x), ⟨⟨⟨hb, hM x hb⟩, hc⟩, rfl⟩, rfl⟩
  · rintro ⟨⟨x, σ⟩, ⟨⟨⟨hb, -⟩, hc⟩, h⟩, rfl⟩
    simp only at h hb hc
    subst h
    exact ⟨x, hb, hc, rfl⟩

theorem possible_eq_expanded (S : Space X Sig A) :
    {a | S.Possible a} = Field (exp S) (ansE S) := by
  ext a
  constructor
  · rintro ⟨x, hb, σ, hw, hc, rfl⟩
    exact ⟨(x, σ), ⟨⟨hb, hw⟩, hc⟩, rfl⟩
  · rintro ⟨⟨x, σ⟩, ⟨⟨hb, hw⟩, hc⟩, rfl⟩
    exact ⟨x, hb, σ, hw, hc, rfl⟩

/-- **Selecting one meaning for all members does not test invariance.**  On `exDiffer` every such selection gives one
field, while the relative readings (sections) do not. -/
theorem global_restrictions_agree_not_invariant :
    (∀ σ σ' : Bool, Field (restrict (exp exDiffer) fun p => p.2 = σ) (ansE exDiffer) =
      Field (restrict (exp exDiffer) fun p => p.2 = σ') (ansE exDiffer)) ∧
    ¬ exDiffer.Invariant := by
  refine ⟨fun σ σ' => ?_, fixedInvariant_not_invariant.2⟩
  rw [← field_eq_section exDiffer (M := fun _ => σ) fun _ _ => trivial,
    ← field_eq_section exDiffer (M := fun _ => σ') fun _ _ => trivial]
  exact fixedInvariant_not_invariant.1 σ σ' (fun _ _ => trivial) (fun _ _ => trivial)

end Readings
end Cascade.Answer.Readings.ExpandedSupply
