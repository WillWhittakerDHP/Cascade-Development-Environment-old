import CascadeMemory.Family.Expansion.Limits
import CascadeMemory.Family.Expansion.ToleranceCompletion

/-!
# Grades of progress up to a tolerance

What a reading leaves open is read at each situation of the family: the answers of the situations whose readings the
tolerance does not tell from its own.  For reflexive tolerances, symmetric or not, the grades of progress keep their
order: `o` settles the answer at some situation, then it narrows it there, then it separates a confused pair; and a
completion does all three wherever `s` confuses a situation with another.  With equality for the tolerances the first two are the grades `G1'` and `G2`.

Neighbourhoods taken around readings that no situation of the family has do not serve: there `o` can settle what is
open around such a reading although no pair is confused (`centre_must_occur`).
-/

set_option autoImplicit false

namespace Cascade.Family.Expansion.Refinement

open Cascade.Answer Cascade.Observation Limits

variable {M B C A : Type}

/-- The answers left at `x`: those of the situations of `Γ` whose reading `τ` does not tell from that of `x`. -/
def leftAt (Γ : Set M) (τ : B → B → Prop) (s : M → B) (q : M → A) (x : M) : Set A :=
  Field {y ∈ Γ | τ (s x) (s y)} q

/-- Adding `o` **settles** `q` at `x`: `s` leaves several answers there and `(s, o)` at most one. -/
def SettlesAt (Γ : Set M) (τ : B → B → Prop) (σ : C → C → Prop) (s : M → B) (o : M → C) (q : M → A) (x : M) :
    Prop :=
  (leftAt Γ (fun a b => τ a.1 b.1 ∧ σ a.2 b.2) (fun m => (s m, o m)) q x).Subsingleton ∧
    ¬ (leftAt Γ τ s q x).Subsingleton

/-- Adding `o` **narrows** `q` at `x`: `(s, o)` leaves strictly fewer answers there than `s`. -/
def NarrowsAt (Γ : Set M) (τ : B → B → Prop) (σ : C → C → Prop) (s : M → B) (o : M → C) (q : M → A) (x : M) :
    Prop :=
  leftAt Γ (fun a b => τ a.1 b.1 ∧ σ a.2 b.2) (fun m => (s m, o m)) q x ⊂ leftAt Γ τ s q x

variable {Γ : Set M} {τ : B → B → Prop} {σ : C → C → Prop} {s : M → B} {o : M → C} {q : M → A} {x : M}

theorem SettlesAt.narrowsAt (h : SettlesAt Γ τ σ s o q x) : NarrowsAt Γ τ σ s o q x :=
  Set.ssubset_iff_subset_ne.2 ⟨Set.image_mono fun _ hy => ⟨hy.1, hy.2.1⟩, fun e => h.2 (e ▸ h.1)⟩

theorem NarrowsAt.separates (hτ : ∀ b, τ b b) (hσ : ∀ c, σ c c) (hx : x ∈ Γ) (h : NarrowsAt Γ τ σ s o q x) :
    ∃ y, ConfusedUpTo Γ τ s q x y ∧ ¬ σ (o x) (o y) := by
  obtain ⟨_, ⟨y, ⟨hy, hs⟩, rfl⟩, hn⟩ := Set.exists_of_ssubset h
  exact ⟨y, ⟨hx, hy, hs, fun e => hn ⟨x, ⟨hx, hτ _, hσ _⟩, e⟩⟩, fun ho => hn ⟨y, ⟨hy, hs, ho⟩, rfl⟩⟩

theorem settlesAt_of_completes (hτ : ∀ b, τ b b)
    (h : ResolvesUpTo Γ (fun a b => τ a.1 b.1 ∧ σ a.2 b.2) (fun m => (s m, o m)) q) (hx : x ∈ Γ) :
    SettlesAt Γ τ σ s o q x ↔ ∃ y, ConfusedUpTo Γ τ s q x y := by
  constructor
  · rintro ⟨-, hn⟩
    by_contra hc
    refine hn ?_
    have key : ∀ y ∈ Γ, τ (s x) (s y) → q x = q y := fun y hy hs => by_contra fun e => hc ⟨y, hx, hy, hs, e⟩
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    exact (key y hy.1 hy.2).symm.trans (key z hz.1 hz.2)
  · rintro ⟨y, -, hy, hs, hq⟩
    refine ⟨?_, fun hn => hq (hn ⟨x, ⟨hx, hτ _⟩, rfl⟩ ⟨y, ⟨hy, hs⟩, rfl⟩)⟩
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    exact (h x hx y hy.1 hy.2).symm.trans (h x hx z hz.1 hz.2)

theorem exact_grades :
    (G1' Γ s o q ↔ ∃ x ∈ Γ, SettlesAt Γ Eq Eq s o q x) ∧ (G2 Γ s o q ↔ ∃ x ∈ Γ, NarrowsAt Γ Eq Eq s o q x) := by
  have hc (x) : leftAt Γ Eq s q x = Field (Cell Γ s (s x)) q := by
    simp only [leftAt, Cell, Cascade.Family.restrict, eq_comm]
  have hb (x) : leftAt Γ (fun a b => a.1 = b.1 ∧ a.2 = b.2) (fun m => (s m, o m)) q x =
      Field (Blk Γ s o (s x) (o x)) q := by
    simp only [leftAt, Blk, Cascade.Family.restrict, eq_comm]
    congr 1; ext; simp [and_assoc]
  have hne {x} (hx : x ∈ Γ) : (Field (Blk Γ s o (s x) (o x)) q).Nonempty := ⟨q x, x, ⟨⟨hx, rfl⟩, rfl⟩, rfl⟩
  simp only [SettlesAt, NarrowsAt, hc, hb, G1', G2]
  constructor <;> constructor
  · rintro ⟨_, _, ⟨_, x, ⟨⟨hx, rfl⟩, rfl⟩, -⟩, h⟩; exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩; exact ⟨_, _, hne hx, h⟩
  · rintro ⟨_, _, ⟨_, x, ⟨⟨hx, rfl⟩, rfl⟩, -⟩, h⟩; exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩; exact ⟨_, _, hne hx, h⟩

/-- Two situations with readings `0` and `2`, told apart when they differ by more than one, and `o` exact.  Around
the reading `1` there are two answers, and one for each value of `o`, but no pair is confused. -/
theorem centre_must_occur :
    let near : Fin 3 → Fin 3 → Prop := fun a b => a.val ≤ b.val + 1 ∧ b.val ≤ a.val + 1
    let s : Bool → Fin 3 := fun m => if m then 2 else 0
    ¬ (Field {m | near 1 (s m)} id).Subsingleton ∧ (∀ c, (Field {m | near 1 (s m) ∧ m = c} id).Subsingleton) ∧
      ∀ x y, ¬ ConfusedUpTo Set.univ near s id x y := by
  refine ⟨fun h => absurd (h ⟨false, by decide, rfl⟩ ⟨true, by decide, rfl⟩) (by decide), ?_, ?_⟩
  · rintro c _ ⟨x, ⟨-, rfl⟩, rfl⟩ _ ⟨y, ⟨-, rfl⟩, rfl⟩; rfl
  · rintro x y ⟨-, -, h⟩; revert x y; decide

end Cascade.Family.Expansion.Refinement
