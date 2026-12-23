import Cascade.Language.Canonical
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Lattice

/-!
# Which maps are recovered from agreement on a class of formulas

Let `C` be a class of formulas closed under conjunction and existential quantification that contains the relation
atoms and the equalities.  Between finite interpretations, the first with every element reachable, a finite tuple all of
whose `C`-formulas hold of a second tuple is carried to it by a homomorphism, injective if `C` also contains the negated
equalities (`Carries.exists_hom`).  So on such an interpretation homomorphisms both ways are what positive existential
formulas see (with `Hom.sat_of_posEx`), and as soon as inequality is added it is the automorphisms again
(`exists_iso_of_posExNe`, with `Iso.sat_iff`).
-/

set_option autoImplicit false

namespace Cascade.Language

open Function

variable {σ : Signature} {E E' : Type} {I : Interp σ E} {J : Interp σ E'} {C : Set (Formula σ)}
  {ρ : Assign E} {ρ' : Assign E'}

/-- Closure under finite conjunction and existential quantification. -/
structure ExClosed (C : Set (Formula σ)) : Prop where
  tt : .tt ∈ C
  and : ∀ φ ∈ C, ∀ ψ ∈ C, .and φ ψ ∈ C
  ex : ∀ x s, ∀ φ ∈ C, .ex x s φ ∈ C

/-- Every formula of `C` true in `I` under `ρ` is true in `J` under `ρ'`. -/
def Carries (C : Set (Formula σ)) (I : Interp σ E) (ρ : Assign E) (J : Interp σ E') (ρ' : Assign E') : Prop :=
  ∀ φ ∈ C, sat I ρ φ → sat J ρ' φ

theorem Carries.symm (hC : ∀ φ ∈ C, .not φ ∈ C) (h : Carries C I ρ J ρ') : Carries C J ρ' I ρ :=
  fun φ hφ hs => by_contra fun hn => h _ (hC φ hφ) hn hs

/-- One formula separates `ρ` from finitely many assignments, if each is separated by some formula. -/
theorem exists_separating (htt : .tt ∈ C) (hand : ∀ φ ∈ C, ∀ ψ ∈ C, .and φ ψ ∈ C) {A : Set (Assign E')}
    (hA : A.Finite) (h : ∀ ρ' ∈ A, ¬ Carries C I ρ J ρ') : ∃ φ ∈ C, sat I ρ φ ∧ ∀ ρ' ∈ A, ¬ sat J ρ' φ := by
  induction A, hA using Set.Finite.induction_on with
  | empty => exact ⟨.tt, htt, trivial, by simp⟩
  | insert _ _ ih =>
    obtain ⟨φ, hφ, hs, hn⟩ := ih fun ρ' h' => h ρ' (.inr h')
    have := h _ (.inl rfl)
    simp only [Carries, not_forall] at this
    obtain ⟨ψ, hψ, hs', hn'⟩ := this
    refine ⟨.and φ ψ, hand φ hφ ψ hψ, ⟨hs, hs'⟩, ?_⟩
    rintro ρ' (rfl | h') ⟨h1, h2⟩
    exacts [hn' h2, hn ρ' h' h1]

/-- Variables from `N` on have no value. -/
def Unbound (ρ : Assign E) (N : ℕ) : Prop := ∀ x ≥ N, ρ x = none

/-- **Forth**: finitely many further elements receive variables and partners. -/
theorem Carries.extend [Finite E'] (hC : ExClosed C) (L : List (σ.sort × E)) (hL : ∀ p ∈ L, p.2 ∈ I.dom p.1) :
    ∀ {ρ ρ'} {N : ℕ}, Carries C I ρ J ρ' → Unbound ρ N → Unbound ρ' N → ∃ ρ₁ ρ₁' M, Carries C I ρ₁ J ρ₁' ∧
      Unbound ρ₁ M ∧ Unbound ρ₁' M ∧ (∀ x < N, ρ₁ x = ρ x ∧ ρ₁' x = ρ' x) ∧ N ≤ M ∧
      ∀ p ∈ L, ∃ x, ρ₁ x = some p.2 ∧ ∃ e' ∈ J.dom p.1, ρ₁' x = some e' := by
  induction L with
  | nil => exact fun h hN hN' => ⟨_, _, _, h, hN, hN', fun _ _ => ⟨rfl, rfl⟩, le_rfl, by simp⟩
  | cons p L ih =>
    intro ρ ρ' N h hN hN'
    obtain ⟨e', he', h'⟩ : ∃ e' ∈ J.dom p.1, Carries C I (update ρ N (some p.2)) J (update ρ' N (some e')) := by
      by_contra hn
      push Not at hn
      obtain ⟨φ, hφ, hs, hns⟩ := exists_separating (I := I) (J := J) hC.tt hC.and
        ((J.dom p.1).toFinite.image fun e' => update ρ' N (some e')) (by simpa using hn)
      obtain ⟨e', he', hs'⟩ := h _ (hC.ex N p.1 φ hφ) ⟨p.2, hL p (List.mem_cons_self ..), hs⟩
      exact hns _ ⟨e', he', rfl⟩ hs'
    have hb {F : Type} {τ : Assign F} {v : Option F} (hτ : Unbound τ N) : Unbound (update τ N v) (N + 1) :=
      fun x hx => by rw [update_of_ne (by omega)]; exact hτ x (by omega)
    obtain ⟨ρ₁, ρ₁', M, h1, h2, h3, h4, h5, h6⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) h' (hb hN) (hb hN')
    refine ⟨ρ₁, ρ₁', M, h1, h2, h3, fun x hx => ?_, by omega, ?_⟩
    · obtain ⟨a, b⟩ := h4 x (by omega)
      rw [a, b, update_of_ne (by omega), update_of_ne (by omega)]; exact ⟨rfl, rfl⟩
    · rintro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · obtain ⟨a, b⟩ := h4 N (by omega)
        exact ⟨N, by rw [a, update_self], e', he', by rw [b, update_self]⟩
      · exact h6 q hq

theorem Carries.exists_hom [Finite E] [Finite E'] (hC : ExClosed C) (hrel : ∀ r ts, .rel r ts ∈ C)
    (heq : ∀ t u, .eq t u ∈ C) (hI : ∀ e, I.Reachable e) (h : Carries C I ρ J ρ') {N : ℕ} (hN : Unbound ρ N)
    (hN' : Unbound ρ' N) : ∃ f : Hom I J, (∀ x e, ρ x = some e → ρ' x = some (f.toFun e)) ∧
      ((∀ t u, .not (.eq t u) ∈ C) → Injective f.toFun) := by
  classical
  have := Fintype.ofFinite E
  let pick (e : E) : List (σ.sort × E) := if h : ∃ s, e ∈ I.dom s then [(h.choose, e)] else []
  obtain ⟨ρ₁, ρ₁', M, h1, -, -, h4, -, h6⟩ := h.extend hC (Finset.univ.toList.flatMap pick) (by
    rintro p hp
    obtain ⟨e, -, hp⟩ := List.mem_flatMap.1 hp
    simp only [pick] at hp
    split at hp
    · next h => rw [List.mem_singleton.1 hp]; exact h.choose_spec
    · cases hp) hN hN'
  have hvar : ∀ e s, e ∈ I.dom s → ∃ x, ρ₁ x = some e := fun e s he => by
    have hs : ∃ s, e ∈ I.dom s := ⟨s, he⟩
    obtain ⟨x, hx, -⟩ := h6 (hs.choose, e) (List.mem_flatMap.2 ⟨e, by simp, by simp [pick, hs]⟩)
    exact ⟨x, hx⟩
  have hterm : ∀ e, ∃ t : Term, t.eval I ρ₁ = some e := fun e => (hI e).elim
    (fun ⟨s, hs⟩ => (hvar e s hs).imp' .var fun _ h => h) fun ⟨c, hc⟩ => ⟨.const c, hc⟩
  choose t ht using hterm
  have hval : ∀ e, ∃ e', (t e).eval J ρ₁' = some e' := fun e =>
    (h1 _ (heq (t e) (t e)) ⟨e, ht e, ht e⟩).imp fun _ h => h.1
  choose f hf using hval
  have key : ∀ (u : Term) e, u.eval I ρ₁ = some e → u.eval J ρ₁' = some (f e) := fun u e hu => by
    obtain ⟨e', h, h'⟩ := h1 _ (heq u (t e)) ⟨e, hu, ht e⟩
    rwa [← h', hf e] at h
  refine ⟨⟨f, fun s e he => ?_, fun c => key (.const c), fun r es hr => ?_⟩, fun x e hx => ?_, fun hne e₁ e₂ he => ?_⟩
  · obtain ⟨x, hx⟩ := hvar e s he
    obtain ⟨v, hv, hd⟩ := sat_memSort.1 (h1 (Formula.memSort x s) (hC.ex _ _ _ (heq _ _)) (sat_memSort.2 ⟨e, hx, he⟩))
    rw [show ρ₁' x = _ from key (.var x) e hx, Option.some.injEq] at hv
    exact hv ▸ hd
  · have hl {F : Type} {K : Interp σ F} {τ : Assign F} {g : E → F} (hg : ∀ e, (t e).eval K τ = some (g e)) :
        Term.evalList K τ (es.map t) = some (es.map g) := by
      rw [evalList_eq_some_iff, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun e _ => hg e
    obtain ⟨vs, hvs, hJ⟩ := h1 _ (hrel r (es.map t)) ⟨es, by simpa using hl ht, hr⟩
    rw [hl hf, Option.some.injEq] at hvs
    exact hvs ▸ hJ
  · have hxN : x < N := by by_contra hx'; rw [hN x (by omega)] at hx; cases hx
    rw [← (h4 x hxN).2]; exact key (.var x) e (by rw [← hx]; exact (h4 x hxN).1)
  · by_contra hn
    refine h1 _ (hne (t e₁) (t e₂)) ?_ ⟨f e₁, hf e₁, (hf e₂).trans (congrArg some he.symm)⟩
    rintro ⟨e, h, h'⟩
    rw [ht] at h h'; cases h; cases h'; exact hn rfl

/-- An injective endomorphism of a finite interpretation is an automorphism. -/
theorem Hom.exists_iso_of_injective [Finite E] (f : Hom I I) (hf : Injective f.toFun) :
    ∃ h : Iso I I, ∀ e, h.equiv e = f.toFun e := by
  let g : Equiv.Perm E := .ofBijective _ (Finite.injective_iff_bijective.1 hf)
  have pow (n : ℕ) : ∃ k : Hom I I, k.toFun = (g ^ n : Equiv.Perm E) := by
    induction n with
    | zero => exact ⟨.id I, rfl⟩
    | succ n ih => obtain ⟨k, hk⟩ := ih; exact ⟨k.comp f, by rw [pow_succ, Equiv.Perm.coe_mul, ← hk]; rfl⟩
  obtain ⟨k, hk⟩ := pow (orderOf g - 1)
  have hkf : k.toFun ∘ g = _root_.id := by
    rw [hk, ← Equiv.Perm.coe_mul, pow_sub_one_mul (orderOf_pos g).ne', pow_orderOf_eq_one]; rfl
  refine ⟨⟨g, fun s e => ⟨fun h => ?_, f.dom s e⟩, fun c => ?_, fun r es => ⟨fun h => ?_, f.holds r es⟩⟩, fun _ => rfl⟩
  · have := k.dom s _ h; rwa [show k.toFun (g e) = e from congrFun hkf e] at this
  · cases hc : I.const c with
    | none => rfl
    | some e => exact hc.symm.trans (f.const c e hc)
  · simpa [hkf] using k.holds r _ h

/-- Positive existential formulas with inequality, the counting questions: atoms, equalities and negated equalities under
`and`, `or` and `ex`. -/
def Formula.PosExNe : Formula σ → Prop
  | .tt | .ff | .rel _ _ | .eq _ _ | .not (.eq _ _) => True
  | .and φ ψ | .or φ ψ => PosExNe φ ∧ PosExNe ψ
  | .ex _ _ φ => PosExNe φ
  | .not _ | .all _ _ _ => False

theorem exists_iso_of_posExNe [Finite E] (hI : ∀ e, I.Reachable e) {ρ ρ' : Assign E} {N : ℕ} (hN : Unbound ρ N)
    (hN' : Unbound ρ' N) (h : ∀ φ : Formula σ, φ.PosExNe → sat I ρ φ → sat I ρ' φ) :
    ∃ g : Iso I I, ∀ x e, ρ x = some e → ρ' x = some (g.equiv e) := by
  obtain ⟨f, hf, hi⟩ := Carries.exists_hom (C := {φ : Formula σ | φ.PosExNe})
    ⟨trivial, fun _ h _ h' => ⟨h, h'⟩, fun _ _ _ h => h⟩ (fun _ _ => trivial) (fun _ _ => trivial) hI h hN hN'
  obtain ⟨g, hg⟩ := f.exists_iso_of_injective (hi fun _ _ => trivial)
  exact ⟨g, fun x e hx => by rw [hg, hf x e hx]⟩

end Cascade.Language
