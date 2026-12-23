import Cascade.Answer.Field
import Cascade.Family
import Cascade.Verdict
import Cascade.Relational
import Mathlib.Tactic.FinCases
import CascadeMemory.Correspondence.Transfer.PresentationTransport
import Organization.Lift

/-!
# Fields along a relation of families, and coarse routes lifted from entry to exit

**Families.**  Two families of accounts related so that each member of either has a partner in the other, with
related members answering alike, have the same field, for an arbitrary answer type (`field_eq_of_related`).  It is
`Cascade.Family.field_view` applied to the two legs of the span of related admissible pairs.  With the answer type
`Cascade.Ans` it covers questions that apply only to some accounts (`polar`, `polar_agree`).  A question on one
family can be read on the other along the relation if and only if members sharing a partner answer alike
(`readable_iff_cofiber_constant`).

**Routes.**  If in every fibre each point entered from another fibre reaches each point from which a step leaves to
another fibre (`EntryExit`), every coarse route through distinct fibres has a fine route between some members of its
end fibres (`lift_of_entryExit`).  The premise is weaker than connectedness of the fibres, the hypothesis of
`Cascade.Abstraction.zoom_exact`: it holds for a directed chain in which one point of a fibre does not reach another
(`Chain.entryExit_not_fibreReach`).
-/

namespace Cascade.Correspondence.Transfer.FamilyTransfer
open Cascade.Answer PresentationTransport
open Organization.Lift (Cov CovR)
open Cascade.Relational.Separations (f)

/-! ## Correspondence between families -/
section Transfer
variable {M N A : Type}

/-- The span of related admissible pairs. -/
def span (Rel : M → N → Prop) (Γ : Set M) (Δ : Set N) : Set (M × N) :=
  {p | p.1 ∈ Γ ∧ p.2 ∈ Δ ∧ Rel p.1 p.2}

theorem fst_span {Rel : M → N → Prop} {Γ : Set M} {Δ : Set N} (hc : Cov Rel Γ Δ) :
    Prod.fst '' span Rel Γ Δ = Γ := by
  ext m; constructor
  · rintro ⟨p, hp, rfl⟩; exact hp.1
  · intro hm; obtain ⟨n, hn, hr⟩ := hc m hm; exact ⟨(m, n), ⟨hm, hn, hr⟩, rfl⟩

theorem snd_span {Rel : M → N → Prop} {Γ : Set M} {Δ : Set N} (hb : CovR Rel Γ Δ) :
    Prod.snd '' span Rel Γ Δ = Δ := by
  ext n; constructor
  · rintro ⟨p, hp, rfl⟩; exact hp.2.1
  · intro hn; obtain ⟨m, hm, hr⟩ := hb n hn; exact ⟨(m, n), ⟨hm, hn, hr⟩, rfl⟩

theorem field_eq_of_related {Rel : M → N → Prop} {Γ : Set M} {Δ : Set N} {q : M → A} {q' : N → A}
    (hc : Cov Rel Γ Δ) (hb : CovR Rel Γ Δ) (ha : Respects Rel Γ Δ q q') :
    Field Γ q = Field Δ q' := by
  have h1 : Field (span Rel Γ Δ) (fun p => q p.1) = Field (Prod.fst '' span Rel Γ Δ) q :=
    Cascade.Family.field_view (α := Prod.fst) (q' := q) (fun _ _ => rfl)
  have h2 : Field (span Rel Γ Δ) (fun p => q p.1) = Field (Prod.snd '' span Rel Γ Δ) q' :=
    Cascade.Family.field_view (α := Prod.snd) (q' := q') (fun p hp => ha p.1 hp.1 p.2 hp.2.1 hp.2.2)
  rw [fst_span hc] at h1
  rw [snd_span hb] at h2
  exact h1.symm.trans h2

/-- Forward coverage alone transfers possibility forward. -/
theorem field_sub_of_covers {Rel : M → N → Prop} {Γ : Set M} {Δ : Set N} {q : M → A} {q' : N → A}
    (hc : Cov Rel Γ Δ) (ha : Respects Rel Γ Δ q q') : Field Γ q ⊆ Field Δ q' := by
  rintro a ⟨m, hm, rfl⟩
  obtain ⟨n, hn, hr⟩ := hc m hm
  exact ⟨n, hn, (ha m hm n hn hr).symm⟩

/-- `Field.Determined` includes that the family is not empty. -/
theorem determined_iff_of_related {Rel : M → N → Prop} {Γ : Set M} {Δ : Set N} {q : M → A} {q' : N → A}
    (hc : Cov Rel Γ Δ) (hb : CovR Rel Γ Δ) (ha : Respects Rel Γ Δ q q') (a : A) :
    Field.Determined Γ q a ↔ Field.Determined Δ q' a := by
  constructor
  · rintro ⟨⟨m, hm⟩, h⟩
    obtain ⟨n, hn, _⟩ := hc m hm
    refine ⟨⟨n, hn⟩, fun n' hn' => ?_⟩
    obtain ⟨m', hm', hr'⟩ := hb n' hn'
    rw [← ha m' hm' n' hn' hr']; exact h m' hm'
  · rintro ⟨⟨n, hn⟩, h⟩
    obtain ⟨m, hm, _⟩ := hb n hn
    refine ⟨⟨m, hm⟩, fun m' hm' => ?_⟩
    obtain ⟨n', hn', hr'⟩ := hc m' hm'
    rw [ha m' hm' n' hn' hr']; exact h n' hn'

theorem readable_iff_cofiber_constant [Nonempty A] {Rel : M → N → Prop} {Γ : Set M} {Δ : Set N}
    {q : M → A} :
    (∃ q' : N → A, Respects Rel Γ Δ q q') ↔
      ∀ m ∈ Γ, ∀ m' ∈ Γ, ∀ n ∈ Δ, Rel m n → Rel m' n → q m = q m' := by
  classical
  constructor
  · rintro ⟨q', h⟩ m hm m' hm' n hn hr hr'
    exact (h m hm n hn hr).trans (h m' hm' n hn hr').symm
  · intro h
    refine ⟨fun n => if hx : ∃ m, m ∈ Γ ∧ Rel m n then q hx.choose else Classical.arbitrary A, ?_⟩
    intro m hm n hn hr
    have hx : ∃ m, m ∈ Γ ∧ Rel m n := ⟨m, hm, hr⟩
    simp only [dif_pos hx]
    exact h m hm _ hx.choose_spec.1 n hn hr hx.choose_spec.2

/-- A partial question, given by its applicability and its body, read as a three-valued answer. -/
def polar (app body : M → Prop) [DecidablePred app] [DecidablePred body] (m : M) : Cascade.Ans :=
  if app m then (if body m then .yes else .no) else .inapplicable

/-- Agreement of the applicabilities, and of the bodies where they apply, is agreement of the three-valued answers;
under coverage both ways `field_eq_of_related` then gives equal fields of `polar app body` and `polar app' body'`. -/
theorem polar_agree {Rel : M → N → Prop} {Γ : Set M} {Δ : Set N}
    {app body : M → Prop} {app' body' : N → Prop}
    [DecidablePred app] [DecidablePred body] [DecidablePred app'] [DecidablePred body']
    (happ : ∀ m ∈ Γ, ∀ n ∈ Δ, Rel m n → (app m ↔ app' n))
    (hbody : ∀ m ∈ Γ, ∀ n ∈ Δ, Rel m n → app m → (body m ↔ body' n)) :
    Respects Rel Γ Δ (polar app body) (polar app' body') := by
  intro m hm n hn hr
  unfold polar
  by_cases h : app m
  · have h' : app' n := (happ m hm n hn hr).1 h
    have hb := hbody m hm n hn hr h
    by_cases hbm : body m
    · simp [h, h', hbm, hb.1 hbm]
    · have : ¬ body' n := fun x => hbm (hb.2 x)
      simp [h, h', hbm, this]
  · have h' : ¬ app' n := fun x => h ((happ m hm n hn hr).2 x)
    simp [h, h']

end Transfer

/-! ## Entry-to-exit lifting -/
section Lift
open Cascade.Relational
variable {α β : Type}

/-- **Entry-to-exit reachability**: in every fibre, each point entered from another fibre reaches each
point from which a step leaves to another fibre. -/
def EntryExit (f : α → β) (R : α → α → Prop) : Prop :=
  ∀ m m', f m = f m' → (∃ a, R a m ∧ f a ≠ f m) → (∃ c, R m' c ∧ f c ≠ f m') →
    Relation.ReflTransGen R m m'

/-- The pushed relation off the diagonal (steps between different fibres). -/
def pushOff (f : α → β) (R : α → α → Prop) (x y : β) : Prop := x ≠ y ∧ push f R x y

/-- The lifted route joins some members of the end fibres, not every pair of members. -/
theorem lift_of_entryExit {f : α → β} {R : α → α → Prop} (h : EntryExit f R) {x y : β}
    (hxy : Relation.TransGen (pushOff f R) x y) : push f (Relation.TransGen R) x y := by
  have key : ∃ a c, f a = x ∧ f c = y ∧ Relation.TransGen R a c ∧ ∃ p, R p c ∧ f p ≠ f c := by
    induction hxy with
    | single hs =>
      obtain ⟨hne, a, c, rfl, rfl, hr⟩ := hs
      exact ⟨a, c, rfl, rfl, .single hr, a, hr, hne⟩
    | tail _ hs ih =>
      obtain ⟨a, c, ha, hc, hac, hentry⟩ := ih
      obtain ⟨hne, m', c', hm', hc', hr⟩ := hs
      have hfib : f c = f m' := hc.trans hm'.symm
      have hexit : ∃ d, R m' d ∧ f d ≠ f m' := ⟨c', hr, by rw [hc', hm']; exact fun e => hne e.symm⟩
      have hreach := h c m' hfib hentry hexit
      refine ⟨a, c', ha, hc', Relation.TransGen.tail' (hac.to_reflTransGen.trans hreach) hr,
        m', hr, ?_⟩
      rw [hm', hc']; exact hne
  obtain ⟨a, c, ha, hc, hac, _⟩ := key
  exact ⟨a, c, ha, hc, hac⟩

/-- Within every fibre each point reaches each: the hypothesis of `Cascade.Abstraction.zoom_exact`. -/
def FibreReach (f : α → β) (R : α → α → Prop) : Prop := ∀ u v, f u = f v → Relation.ReflTransGen R u v

theorem entryExit_of_fibreReach {f : α → β} {R : α → α → Prop} (h : FibreReach f R) : EntryExit f R :=
  fun m m' hf _ _ => h m m' hf

namespace Chain
/-- The directed chain `0 → 1 → 2 → 3`. -/
def R : Fin 4 → Fin 4 → Prop := fun a b => a.val + 1 = b.val

theorem reach_mono {a b : Fin 4} (h : Relation.ReflTransGen R a b) : a.val ≤ b.val := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => have : _ + 1 = _ := hs; omega

theorem entryExit_not_fibreReach : EntryExit f R ∧ ¬ FibreReach f R := by
  constructor
  · intro m m' hf ⟨a, ha, hna⟩ ⟨c, hc, hnc⟩
    have ha' : a.val + 1 = m.val := ha
    have hc' : m'.val + 1 = c.val := hc
    fin_cases m <;> fin_cases m' <;> simp [f] at hf
    · exact .refl
    · exact .refl
    · exact .single (by show (1 : Fin 4).val + 1 = (2 : Fin 4).val; rfl)
    · -- entry `2`, exit `1`: but `2` is entered only from `1`, in the same fibre
      exfalso
      fin_cases a <;> simp [f] at ha' hna
    · exact .refl
    · exact .refl
  · intro h
    have := reach_mono (h 2 1 (by simp [f]))
    exact absurd this (by decide)
end Chain

end Lift
end Cascade.Correspondence.Transfer.FamilyTransfer
