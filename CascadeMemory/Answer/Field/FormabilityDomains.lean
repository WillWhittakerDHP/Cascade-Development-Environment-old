import CascadeMemory.Answer.Field.Realization2

/-!
# Fields where the question can be formed

Suppose a question can be formed only when the standing suppliers lie in some class `D`.  A field defined on `D` is
that of a restriction of one family exactly when it is antitone on `D`; `D` need not be closed under anything.
If withdrawing a supplier also withdraws what depends on it, the field becomes a function of the suppliers that keep
their grounds, on the class where those lie in `D`, and it is again a restriction there.  To read a withdrawal out
of `D` as leaving the question unformed, and not as a new answer, is a choice of the model.
-/

set_option autoImplicit false

namespace Cascade.Answer.Field.Realization

variable {A P : Type}

theorem exists_fam_on_iff (D : Set (Set P)) (F : Set P → Set A) :
    (∃ (M : Type) (base : Set M) (prem : P → M → Prop) (q : M → A),
        ∀ S ∈ D, Answer.Field (Support.fam base prem S) q = F S) ↔ AntitoneOn F D := by
  constructor
  · rintro ⟨M, base, prem, q, h⟩ S hS T hT hST
    rw [← h S hS, ← h T hT]
    exact Support.field_anti hST
  · refine fun h => ⟨A × Set P, {x | x.2 ∈ D ∧ x.1 ∈ F x.2}, fun s x => s ∈ x.2, Prod.fst, fun S hS => ?_⟩
    ext a
    constructor
    · rintro ⟨⟨b, T⟩, ⟨⟨hT, hb⟩, hST⟩, rfl⟩
      exact h hS hT hST hb
    · exact fun ha => ⟨(a, S), ⟨⟨hS, ha⟩, fun _ hs => hs⟩, rfl⟩

/-- The members of `S` all of whose grounds, direct or not, are in `S`; `dep p r` says that `p` rests on `r`. -/
def standing (dep : P → P → Prop) (S : Set P) : Set P := {p | ∀ r, Relation.ReflTransGen dep p r → r ∈ S}

theorem standing_mono (dep : P → P → Prop) : Monotone (standing dep) := fun _ _ h _ hp r hr => h (hp r hr)

theorem exists_fam_standing (dep : P → P → Prop) {D : Set (Set P)} {F : Set P → Set A} (hF : AntitoneOn F D) :
    ∃ (M : Type) (base : Set M) (prem : P → M → Prop) (q : M → A),
      ∀ S, standing dep S ∈ D → Answer.Field (Support.fam base prem S) q = F (standing dep S) :=
  (exists_fam_on_iff (standing dep ⁻¹' D) (F ∘ standing dep)).2
    fun _ hS _ hT h => hF hS hT (standing_mono dep h)

/-- Let the question be formed when some member of `U` stands.  After `a` is withdrawn it is still formed exactly when
some standing member of `U` does not rest on `a`: another supplier that rests on `a` does not help. -/
theorem formed_after_withdrawal_iff (dep : P → P → Prop) (U S : Set P) (a : P) :
    (∃ s ∈ U, s ∈ standing dep (S \ {a})) ↔ ∃ s ∈ U, s ∈ standing dep S ∧ ¬ Relation.ReflTransGen dep s a := by
  refine exists_congr fun s => and_congr_right fun _ =>
    ⟨fun h => ⟨fun r hr => (h r hr).1, fun ha => (h a ha).2 rfl⟩, ?_⟩
  exact fun h r hr => ⟨h.1 r hr, by rintro rfl; exact h.2 hr⟩

end Cascade.Answer.Field.Realization
