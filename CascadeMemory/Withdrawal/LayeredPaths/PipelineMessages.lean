import CascadeMemory.Withdrawal.LayeredPaths.OneWayMessages

/-!
# Least messages at all cuts of a chain

A chain of tables over `k` boundary values stands between two valves.  Pass on the set of boundary values reachable
from an open left valve, and let each table turn the set it receives into the next.  This decides at every cut whether
both valves can be open (`bothOpen_through_append`).  It uses `2 ^ k` messages, and at no cut do fewer suffice, even
when every entry of every table is promised to extend to a whole (`card_message_at_cut_ge`).  So the least messages at
all cuts are sent together, with the promise and without.

Under the promise the bound uses that all boundaries have the same number of values.  After a boundary with one value,
one bit suffices at every later cut, because the set reached there is empty or consists of all boundary values that
occur, and the recipient reads those off its own tables.
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.LayeredPaths.Messages.OneWayCut

variable {T : Type*}

/-- The composite of a list of tables. -/
def through (cs : List (T → T → Prop)) : T → T → Prop := cs.foldr Relation.Comp Eq

/-- The boundary values reachable from the set `A` through a table. -/
def reach (A : Set T) (C : T → T → Prop) : Set T := {t' | ∃ t ∈ A, C t t'}

theorem bothOpen_through_append (L : Bool → T → Prop) (cs ds : List (T → T → Prop)) (R : T → Bool → Prop) :
    BothOpen L (through (cs ++ ds)) R ↔ ∃ t ∈ cs.foldl reach {t | L true t}, ∃ t', through ds t t' ∧ R t' true := by
  suffices ∀ A : Set T, (∃ t ∈ A, ∃ t', through (cs ++ ds) t t' ∧ R t' true) ↔
      ∃ t ∈ cs.foldl reach A, ∃ t', through ds t t' ∧ R t' true by
    simpa [BothOpen] using this {t | L true t}
  induction cs with
  | nil => exact fun _ => Iff.rfl
  | cons C cs ih =>
    intro A
    rw [List.foldl_cons, ← ih]
    constructor
    · rintro ⟨t, ht, t', ⟨s, h, h'⟩, hR⟩
      exact ⟨s, ⟨t, ht, h⟩, t', h', hR⟩
    · rintro ⟨s, ⟨t, ht, h⟩, t', h', hR⟩
      exact ⟨t, ht, t', ⟨s, h, h'⟩, hR⟩

/-- Every entry of every table of the chain, the two outer ones included, lies in a whole. -/
def ChainExtends (L : Bool → T → Prop) (cs : List (T → T → Prop)) (R : T → Bool → Prop) : Prop :=
  (∀ u s, L u s → ∃ s' v, through cs s s' ∧ R s' v) ∧ (∀ s' v, R s' v → ∃ u s, L u s ∧ through cs s s') ∧
    ∀ as C bs, cs = as ++ C :: bs → ∀ t t', C t t' → (∃ u s, L u s ∧ through as s t) ∧ ∃ s v, through bs t' s ∧ R s v

theorem through_eq_of_forall {cs : List (T → T → Prop)} (h : ∀ C ∈ cs, C = Eq) : through cs = Eq := by
  induction cs with
  | nil => rfl
  | cons C cs ih =>
    rw [List.forall_mem_cons] at h
    exact (congrArg₂ Relation.Comp h.1 (ih h.2)).trans Relation.eq_comp

theorem card_message_at_cut_ge {k : ℕ} {α : Type*} [Fintype α] (p q : ℕ)
    (msg : (Bool → Fin k → Prop) → List (Fin k → Fin k → Prop) → α)
    (answer : α → List (Fin k → Fin k → Prop) → (Fin k → Bool → Prop) → Prop)
    (h : ∀ L cs ds R, cs.length = p → ds.length = q → ChainExtends L (cs ++ ds) R →
      (answer (msg L cs) ds R ↔ BothOpen L (through (cs ++ ds)) R)) : 2 ^ k ≤ Fintype.card α := by
  have key (A : Finset (Fin k)) (t : Fin k) :
      answer (msg (left A) (.replicate p Eq)) (.replicate q Eq) (partner t) ↔ t ∈ A := by
    have hC : ∀ C ∈ List.replicate p Eq ++ List.replicate q Eq, C = (Eq : Fin k → Fin k → Prop) := by
      simp +contextual
    rw [h _ _ _ _ (by simp) (by simp), through_eq_of_forall hC, bothOpen_left_partner]
    obtain ⟨h₁, -, h₂⟩ := allExtend_left_partner A t
    refine ⟨by rwa [through_eq_of_forall hC], by rwa [through_eq_of_forall hC], ?_⟩
    rintro as C bs e s _ hs
    rw [e] at hC
    obtain rfl := hC C (by simp)
    rw [through_eq_of_forall fun D hD => hC D (by simp [hD]), through_eq_of_forall fun D hD => hC D (by simp [hD])]
    obtain rfl := hs
    exact ⟨⟨false, s, .inl rfl, rfl⟩, s, false, rfl, .inl rfl⟩
  have inj : Function.Injective fun A : Finset (Fin k) => msg (left A) (.replicate p Eq) := fun A A' e => by
    ext t
    rw [← key, ← key A']
    exact iff_of_eq (congrArg (fun a => answer a (.replicate q Eq) (partner t)) e)
  simpa using Fintype.card_le_of_injective _ inj

end Cascade.Withdrawal.LayeredPaths.Messages.OneWayCut
