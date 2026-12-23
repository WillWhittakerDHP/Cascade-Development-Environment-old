import Cascade.Language.Basic
import CascadeMemory.Organization.Lift.Visibility
import Mathlib.Data.Fintype.Sigma

/-!
# The matching lift is not first-order definable

Where the member relation relates every member of the first whole to every member of the second, the matching lift says
that the two wholes have equally many members.  No first-order formula with equality over membership and the member
relation says this on all finite structures, so no inclusion between terms of the relational calculus does.
-/

set_option autoImplicit false

namespace Cascade.Organization.Lift.MatchingUndefinable

open Cascade.Language Visibility Function

inductive Srt | part | whole

inductive Sym | inc | rel

/-- Sorts for participants and wholes, membership, and the member relation. -/
def sig : Signature := ⟨Srt, Sym, fun | .inc => [.part, .whole] | .rel => [.part, .part]⟩

def interp {P W : Type} (S : IncRel P W) : Interp sig (P ⊕ W) where
  dom | .part => Set.range .inl | .whole => Set.range .inr
  const _ := none
  holds
    | .inc, [.inl p, .inr w] => S.inc p w
    | .rel, [.inl p, .inl q] => S.R p q
    | _, _ => False

/-- The two wholes as the values of variables 0 and 1. -/
def ends {P : Type} : Assign (P ⊕ Bool) := fun x => if x = 0 then some (.inr false) else
  if x = 1 then some (.inr true) else none

/-- Two disjoint wholes `false` and `true` with `t false` and `t true` members, every member of the first related to every
member of the second. -/
def block (t : Bool → ℕ) : IncRel (Σ s, Fin (t s)) Bool := ⟨fun p w => p.1 = w, fun p q => p.1 = false ∧ q.1 = true⟩

theorem matchLift_block (t : Bool → ℕ) : (block t).matchLift false true ↔ t false = t true := by
  let e (w : Bool) : (block t).contents w ≃ Fin (t w) := Equiv.sigmaSubtype w
  constructor
  · rintro ⟨f, hf, -⟩
    exact Fin.equiv_iff_eq.1 ⟨(e false).symm.trans ((Equiv.ofBijective f hf).trans (e true))⟩
  · intro h
    exact ⟨(e false).trans ((finCongr h).trans (e true).symm), Equiv.bijective _, fun a =>
      ⟨a.2, ((finCongr h).trans (e true).symm (e false a)).2⟩⟩

section Game

variable {t t' : Bool → ℕ}

/-- The whole an element is, or belongs to. -/
def kind : (Σ s, Fin (t s)) ⊕ Bool → Bool ⊕ Bool := Sum.map Sigma.fst id

/-- The same variables have values, of the same kinds and with the same equalities. -/
def Sim (ρ : Assign ((Σ s, Fin (t s)) ⊕ Bool)) (ρ' : Assign ((Σ s, Fin (t' s)) ⊕ Bool)) : Prop :=
  (∀ x, (ρ x).map kind = (ρ' x).map kind) ∧ ∀ x y, ρ x = ρ y ↔ ρ' x = ρ' y

variable {ρ : Assign ((Σ s, Fin (t s)) ⊕ Bool)} {ρ' : Assign ((Σ s, Fin (t' s)) ⊕ Bool)}

theorem Sim.symm (h : Sim ρ ρ') : Sim ρ' ρ := ⟨fun x => (h.1 x).symm, fun x y => (h.2 x y).symm⟩

theorem Sim.none_iff (h : Sim ρ ρ') (x : ℕ) : ρ x = none ↔ ρ' x = none := by
  rw [← Option.map_eq_none_iff (f := kind), h.1, Option.map_eq_none_iff]

theorem Sim.extend (h : Sim ρ ρ') {s : Finset ℕ} (hs : ∀ x, x ∉ s → ρ x = none) (ht : ∀ b, s.card < t' b) (x : ℕ)
    (e : (Σ s, Fin (t s)) ⊕ Bool) : ∃ e', kind e' = kind e ∧ Sim (update ρ x (some e)) (update ρ' x (some e')) := by
  obtain ⟨e', hk, he⟩ : ∃ e', kind e' = kind e ∧ ∀ y, ρ y = some e ↔ ρ' y = some e' := by
    by_cases hy : ∃ y, ρ y = some e
    · obtain ⟨y, hy⟩ := hy
      have := h.1 y
      rw [hy, Option.map_some, eq_comm, Option.map_eq_some_iff] at this
      obtain ⟨e', he', hk⟩ := this
      exact ⟨e', hk, fun z => by rw [← hy, ← he', h.2]⟩
    · suffices ∃ e', kind e' = kind e ∧ ∀ y, ρ' y ≠ some e' from
        this.imp fun e' h' => ⟨h'.1, fun y => iff_of_false (fun h => hy ⟨y, h⟩) (h'.2 y)⟩
      rcases e with ⟨b, i⟩ | w
      · obtain ⟨i', hi'⟩ : ∃ i' : Fin (t' b), i' ∉ {i' | ∃ y ∈ s, ρ' y = some (.inl ⟨b, i'⟩)} := by
          classical
          by_contra hc
          push Not at hc
          choose f hf hf' using hc
          have := Finset.card_le_card_of_injOn (s := Finset.univ) (t := s) f (fun i _ => hf i) fun i _ j _ hij => by
            have := (hf' i).symm.trans (hij ▸ hf' j)
            simpa using this
          exact absurd (ht b) (by simpa using this)
        refine ⟨.inl ⟨b, i'⟩, rfl, fun y hy' => hi' ⟨y, ?_, hy'⟩⟩
        by_contra hn
        rw [(h.none_iff y).1 (hs y hn)] at hy'
        cases hy'
      · refine ⟨.inr w, rfl, fun y hy' => hy ⟨y, ?_⟩⟩
        have := h.1 y
        rw [hy', Option.map_some, Option.map_eq_some_iff] at this
        obtain ⟨_ | w', h1, h2⟩ := this
        · cases h2
        · cases h2; exact h1
  refine ⟨e', hk, fun y => ?_, fun y z => ?_⟩
  · by_cases hy : y = x
    · simp [hy, hk]
    · simp [hy, h.1 y]
  · by_cases hy : y = x <;> by_cases hz : z = x <;> simp [hy, hz, h.2 y z, he, eq_comm (a := some _)]

/-- Whether an atom holds depends only on the kinds of its arguments. -/
theorem sat_rel (r : Sym) (ts : List Term) : sat (interp (block t)) ρ (.rel r ts) ↔
    ∃ ks, (Term.evalList (interp (block t)) ρ ts).map (·.map kind) = some ks ∧
      (interp ⟨fun s w => s = w, fun s s' => s = false ∧ s' = true⟩ : Interp sig (Bool ⊕ Bool)).holds r ks := by
  simp only [Option.map_eq_some_iff, exists_exists_and_eq_and]
  refine exists_congr fun es => and_congr_right fun _ => ?_
  rcases r <;> rcases es with _ | ⟨_ | _, _ | ⟨_ | _, _ | _⟩⟩ <;> exact Iff.rfl

theorem Sim.evalList (h : Sim ρ ρ') (ts : List Term) : (Term.evalList (interp (block t)) ρ ts).map (·.map kind) =
    (Term.evalList (interp (block t')) ρ' ts).map (·.map kind) := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    have ha : (a.eval (interp (block t)) ρ).map kind = (a.eval (interp (block t')) ρ').map kind := by
      cases a with
      | var x => exact h.1 x
      | const => rfl
    simp only [Term.evalList]
    revert ha ih
    cases a.eval (interp (block t)) ρ <;> cases a.eval (interp (block t')) ρ' <;>
      cases Term.evalList (interp (block t)) ρ ts <;> cases Term.evalList (interp (block t')) ρ' ts <;> simp_all

theorem dom_iff {s : Srt} {e : (Σ s, Fin (t s)) ⊕ Bool} {e' : (Σ s, Fin (t' s)) ⊕ Bool} (h : kind e' = kind e) :
    e ∈ (interp (block t)).dom s ↔ e' ∈ (interp (block t')).dom s := by
  rcases s <;> rcases e with _ | _ <;> rcases e' with _ | _ <;> simp_all [interp, kind]

/-- With at most `m` variables in use, `φ` does not tell apart blocks whose wholes have at least `N` members. -/
def Blind (φ : Formula sig) (m N : ℕ) : Prop := ∀ t t' : Bool → ℕ, (∀ b, N ≤ t b) → (∀ b, N ≤ t' b) →
  ∀ (ρ : Assign ((Σ s, Fin (t s)) ⊕ Bool)) (ρ' : Assign ((Σ s, Fin (t' s)) ⊕ Bool)), Sim ρ ρ' →
    ∀ s : Finset ℕ, s.card ≤ m → (∀ x, x ∉ s → ρ x = none) →
      (sat (interp (block t)) ρ φ ↔ sat (interp (block t')) ρ' φ)

theorem Blind.extend {φ : Formula sig} {m N : ℕ} (hN : Blind φ (m + 1) N) (ht : ∀ b, max N (m + 1) ≤ t b)
    (ht' : ∀ b, max N (m + 1) ≤ t' b) (h : Sim ρ ρ') {s : Finset ℕ} (hm : s.card ≤ m) (hs : ∀ x, x ∉ s → ρ x = none)
    (x : ℕ) (k : Srt) : ∀ e ∈ (interp (block t)).dom k, ∃ e' ∈ (interp (block t')).dom k,
      (sat (interp (block t)) (update ρ x (some e)) φ ↔ sat (interp (block t')) (update ρ' x (some e')) φ) := by
  intro e he
  simp only [max_le_iff, forall_and] at ht ht'
  obtain ⟨e', hk, h'⟩ := h.extend hs (fun b => by have := ht'.2 b; omega) x e
  refine ⟨e', (dom_iff hk).1 he, hN t t' ht.1 ht'.1 _ _ h' (insert x s) ((Finset.card_insert_le _ _).trans (by omega)) ?_⟩
  intro y hy
  rw [Finset.mem_insert, not_or] at hy
  rw [update_of_ne hy.1, hs y hy.2]

theorem exists_blind (φ : Formula sig) (m : ℕ) : ∃ N, Blind φ m N := by
  have back {t t' : Bool → ℕ} {ρ : Assign ((Σ s, Fin (t s)) ⊕ Bool)} {ρ' : Assign ((Σ s, Fin (t' s)) ⊕ Bool)}
      (h : Sim ρ ρ') {s : Finset ℕ} (hs : ∀ x, x ∉ s → ρ x = none) : ∀ x, x ∉ s → ρ' x = none :=
    fun x hx => (h.none_iff x).1 (hs x hx)
  induction φ generalizing m with
  | tt | ff => exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | not φ ih =>
    obtain ⟨N, hN⟩ := ih m
    exact ⟨N, fun t t' ht ht' ρ ρ' h s hm hs => not_congr (hN t t' ht ht' ρ ρ' h s hm hs)⟩
  | and φ ψ ih ih' | or φ ψ ih ih' =>
    obtain ⟨N, hN⟩ := ih m
    obtain ⟨N', hN'⟩ := ih' m
    refine ⟨max N N', fun t t' ht ht' ρ ρ' h s hm hs => ?_⟩
    simp only [max_le_iff, forall_and] at ht ht'
    simp only [sat, hN t t' ht.1 ht'.1 ρ ρ' h s hm hs, hN' t t' ht.2 ht'.2 ρ ρ' h s hm hs]
  | rel r ts => exact ⟨0, fun t t' _ _ ρ ρ' h _ _ _ => 
    (sat_rel r ts).trans (h.evalList ts ▸ (sat_rel r ts).symm)⟩
  | eq a b =>
    refine ⟨0, fun t t' _ _ ρ ρ' h _ _ _ => ?_⟩
    cases a with
    | const => simp [sat, Term.eval, interp]
    | var x => cases b with
      | const => simp [sat, Term.eval, interp]
      | var y =>
        have h1 := h.none_iff x
        have h2 := h.2 x y
        simp only [sat, Term.eval]
        revert h1 h2
        cases ρ x <;> cases ρ' x <;> simp [eq_comm]
  | ex x k φ ih =>
    obtain ⟨N, hN⟩ := ih (m + 1)
    refine ⟨max N (m + 1), fun t t' ht ht' ρ ρ' h s hm hs => ⟨fun ⟨e, he, hφ⟩ => ?_, fun ⟨e, he, hφ⟩ => ?_⟩⟩
    · obtain ⟨e', he', hi⟩ := hN.extend ht ht' h hm hs x k e he
      exact ⟨e', he', hi.1 hφ⟩
    · obtain ⟨e', he', hi⟩ := hN.extend ht' ht h.symm hm (back h hs) x k e he
      exact ⟨e', he', hi.1 hφ⟩
  | all x k φ ih =>
    obtain ⟨N, hN⟩ := ih (m + 1)
    refine ⟨max N (m + 1), fun t t' ht ht' ρ ρ' h s hm hs => ⟨fun hφ e he => ?_, fun hφ e he => ?_⟩⟩
    · obtain ⟨e', he', hi⟩ := hN.extend ht' ht h.symm hm (back h hs) x k e he
      exact hi.2 (hφ e' he')
    · obtain ⟨e', he', hi⟩ := hN.extend ht ht' h hm hs x k e he
      exact hi.2 (hφ e' he')

end Game

theorem matchLift_not_definable (φ : Formula sig) : ¬ ∀ (P : Type) [Finite P] (S : IncRel P Bool),
    (∀ p q, S.R p q ↔ S.inc p false ∧ S.inc q true) → (sat (interp S) ends φ ↔ S.matchLift false true) := by
  intro h
  obtain ⟨N, hN⟩ := exists_blind φ 2
  let t' : Bool → ℕ := fun b => if b then N + 1 else N
  have key := hN (fun _ => N) t' (fun _ => le_rfl) (fun b => by cases b <;> simp [t']) ends ends
    ⟨fun x => by unfold ends; split_ifs <;> rfl, fun x y => by unfold ends; split_ifs <;> simp⟩ {0, 1} (by decide)
    (fun x hx => by simp_all [ends])
  rw [h _ _ fun _ _ => Iff.rfl, h _ _ fun _ _ => Iff.rfl, matchLift_block, matchLift_block] at key
  simp [t'] at key

/-- Terms of the relational calculus on the participants: the member relation, the two wholes as subsets of the
identity, identity, the total relation, composition, converse and intersection. -/
inductive RelTerm | rel | whole (w : Bool) | one | top | comp (a b : RelTerm) | conv (a : RelTerm) | inf (a b : RelTerm)

namespace RelTerm

def eval {P : Type} (S : IncRel P Bool) : RelTerm → P → P → Prop
  | rel => S.R
  | whole w => fun p q => p = q ∧ S.inc p w
  | one => Eq
  | top => fun _ _ => True
  | comp a b => _root_.Organization.Lift.comp (a.eval S) (b.eval S)
  | conv a => _root_.Organization.Lift.conv (a.eval S)
  | inf a b => fun p q => a.eval S p q ∧ b.eval S p q

def toFormula : RelTerm → ℕ → ℕ → Formula sig
  | rel, x, y => .rel .rel [.var x, .var y]
  | whole w, x, y => .and (.eq (.var x) (.var y)) (.rel .inc [.var x, .var (if w then 1 else 0)])
  | one, x, y => .eq (.var x) (.var y)
  | top, _, _ => .tt
  | comp a b, x, y => .ex (x + y) .part (.and (a.toFormula x (x + y)) (b.toFormula (x + y) y))
  | conv a, x, y => a.toFormula y x
  | inf a b, x, y => .and (a.toFormula x y) (b.toFormula x y)

theorem sat_toFormula {P : Type} (S : IncRel P Bool) (a : RelTerm) : ∀ (ρ : Assign (P ⊕ Bool)) (x y : ℕ) (p q : P),
    2 ≤ x → 2 ≤ y → ρ 0 = some (.inr false) → ρ 1 = some (.inr true) → ρ x = some (.inl p) → ρ y = some (.inl q) →
      (sat (interp S) ρ (a.toFormula x y) ↔ a.eval S p q) := by
  induction a with
  | rel => intro ρ x y p q _ _ _ _ hx hy; simp [toFormula, eval, sat, Term.evalList, Term.eval, hx, hy, interp]
  | whole w =>
    intro ρ x y p q _ _ h0 h1 hx hy
    cases w <;> simp [toFormula, eval, sat, Term.evalList, Term.eval, hx, hy, h0, h1, interp, eq_comm]
  | one => intro ρ x y p q _ _ _ _ hx hy; simp [toFormula, eval, sat, Term.eval, hx, hy, eq_comm]
  | top => intros; exact Iff.rfl
  | comp a b iha ihb =>
    intro ρ x y p q h2 h2' h0 h1 hx hy
    have key (r : P) := and_congr
      (iha (update ρ (x + y) (some (.inl r))) x (x + y) p r h2 (by omega) (by rw [update_of_ne (by omega), h0])
        (by rw [update_of_ne (by omega), h1]) (by rw [update_of_ne (by omega), hx]) (update_self ..))
      (ihb (update ρ (x + y) (some (.inl r))) (x + y) y r q (by omega) h2' (by rw [update_of_ne (by omega), h0])
        (by rw [update_of_ne (by omega), h1]) (update_self ..) (by rw [update_of_ne (by omega), hy]))
    exact ⟨fun ⟨_, ⟨r, rfl⟩, h⟩ => ⟨r, (key r).1 h⟩, fun ⟨r, h⟩ => ⟨_, ⟨r, rfl⟩, (key r).2 h⟩⟩
  | conv a ih => intro ρ x y p q h2 h2' h0 h1 hx hy; exact ih ρ y x q p h2' h2 h0 h1 hy hx
  | inf a b iha ihb =>
    intro ρ x y p q h2 h2' h0 h1 hx hy
    exact and_congr (iha ρ x y p q h2 h2' h0 h1 hx hy) (ihb ρ x y p q h2 h2' h0 h1 hx hy)

end RelTerm

theorem matchLift_not_inclusion (a b : RelTerm) : ¬ ∀ (P : Type) [Finite P] (S : IncRel P Bool),
    (∀ p q, S.R p q ↔ S.inc p false ∧ S.inc q true) →
      ((∀ p q, a.eval S p q → b.eval S p q) ↔ S.matchLift false true) := by
  intro h
  refine matchLift_not_definable (.all 2 .part (.all 3 .part (.or (.not (a.toFormula 2 3)) (b.toFormula 2 3)))) ?_
  intro P _ S hS
  rw [← h P S hS]
  have key (c : RelTerm) (p q : P) := c.sat_toFormula S (update (update ends 2 (some (.inl p))) 3 (some (.inl q))) 2 3
    p q le_rfl (by decide) rfl rfl rfl rfl
  exact ⟨fun h p q ha => (h _ ⟨p, rfl⟩ _ ⟨q, rfl⟩).elim (fun hn => absurd ((key a p q).2 ha) hn) (key b p q).1,
    by rintro h _ ⟨p, rfl⟩ _ ⟨q, rfl⟩; exact or_iff_not_imp_left.2 fun ha => (key b p q).2 (h p q ((key a p q).1 (not_not.1 ha)))⟩

end Cascade.Organization.Lift.MatchingUndefinable
