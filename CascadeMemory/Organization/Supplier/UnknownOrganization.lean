import CascadeMemory.Organization.Supplier.Realization
import Cascade.Examples.Supplied
import Inquiry.Schema

/-!
# Questions about an organization nobody has described

The family is every well-formed organization with at least `N` blobs, not a list of alternatives.  Its
verdicts are those over the suppliers with the five laws of `Organizational`
(`semanticAnswerOver_organizations`); with the reflexive disjointness clause the only further law is that the
components of a whole share no bearer (`semanticAnswerOver_organizations_star`).  Every polar question with
its constraints is covered, so a finding is a constraint, and the answer-outcome field of `Inquiry.Schema`
over the unknown organization is read on the same suppliers (`exists_field_iff`).

The organization makes no difference when the question, its constraints and its laws read each whole through
one key: the verdict is then the one over arbitrary suppliers
(`semanticAnswerOver_organizations_of_injOn`).  Two different keys take all four pairs of truth values at a
bearer, over the well-formed organizations, exactly when they name different wholes or are two components of
one (`pair_free_iff`).

In `Examples.finding_settles_other_bearer` whether bearer `1` is in component `0` of a whole is open; that
bearer `0` is a member of the whole settles it over the well-formed organizations and leaves it open over
arbitrary suppliers.
-/

namespace Cascade.Organization.Supplier.UnknownOrganization
open Cascade Cascade.Reference Realization

/-- The suppliers of the well-formed organizations with at least `N` blobs. -/
def organizations (N : ℕ) : Set Atoms := {A | ∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧ A = O.atoms}

theorem possibleAnsOver_organizations (N : ℕ) (I : InputA) (q : Question) (a : Ans) :
    PossibleAnsOver (organizations N) I q a ↔ PossibleAnsOver {A | Organizational A} I q a := by
  constructor
  · rintro ⟨_, ⟨O, hO, -, rfl⟩, h⟩; exact ⟨_, organizational_atoms hO, h⟩
  · rintro ⟨A, hA, h⟩
    obtain ⟨O, hO, hN, -, hag⟩ := exists_org_agree hA (relevantKeys I q) I.candBearers N
    exact ⟨_, ⟨O, hO, hN, rfl⟩, (possibleAnsA_congr hag a).2 h⟩

theorem semanticAnswerOver_organizations (N : ℕ) (I : InputA) (q : Question) :
    semanticAnswerOver (organizations N) I q = semanticAnswerOver {A | Organizational A} I q :=
  semanticAnswerOver_congr (possibleAnsOver_organizations N I q)

theorem semanticAnswerOver_organizations_star (N : ℕ) (I : InputA) (q : Question) :
    semanticAnswerOver
        {A | ∃ O : Org, O.wellFormed = true ∧ O.H.disjointStar = true ∧ N ≤ O.n ∧ A = O.atoms} I q =
      semanticAnswerOver {A | Organizational A ∧ ComponentsDisjoint A} I q := by
  refine semanticAnswerOver_congr fun a => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨O, hO, hs, -, rfl⟩, h⟩
    exact ⟨_, ⟨organizational_atoms hO, componentsDisjoint_atoms hO hs⟩, h⟩
  · rintro ⟨A, ⟨hA, hd⟩, h⟩
    obtain ⟨O, hO, hN, hs, hag⟩ := exists_org_agree hA (relevantKeys I q) I.candBearers N
    exact ⟨_, ⟨O, hO, hs hd, hN, rfl⟩, (possibleAnsA_congr hag a).2 h⟩

theorem exists_field_iff (N : ℕ) (I : Input) (q : Question) (m : Inquiry.Obs) (a : Ans) (o : ℕ) :
    (∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧ Inquiry.Field (Alternatives.withOrg I O) q m a o) ↔
      o < m.outs.length ∧ PossibleAnsOver {A | Organizational A}
        { I.toA with constraints := I.constraints ++ [m.out o] } q a := by
  have key : ∀ (O : Org), o < m.outs.length → (Inquiry.Field (Alternatives.withOrg I O) q m a o ↔
      PossibleAnsA O.atoms { I.toA with constraints := I.constraints ++ [m.out o] } q a) := fun O ho => by
    rw [Inquiry.field_iff_cond _ _ _ _ ho]
    exact exists_congr fun W => and_congr (Organization.Atoms.admissible_iff _ W)
      (by rw [Organization.Atoms.answerOf_eq]; rfl)
  rw [← possibleAnsOver_organizations N]
  constructor
  · rintro ⟨O, hO, hN, h⟩
    have ho : o < m.outs.length := by obtain ⟨_, _, _, h, _⟩ := h; exact h
    exact ⟨ho, _, ⟨O, hO, hN, rfl⟩, (key O ho).1 h⟩
  · rintro ⟨ho, _, ⟨O, hO, hN, rfl⟩, h⟩; exact ⟨O, hO, hN, (key O ho).2 h⟩

/-! ## Where the organization makes no difference -/

theorem exists_organizational {K : List Key} (hK : ∀ k ∈ K, ∀ k' ∈ K, k.whole = k'.whole → k = k')
    (A : Atoms) : ∃ A', Organizational A' ∧ ComponentsDisjoint A' ∧
      ∀ k ∈ K, ∀ b, (A'.holds k b ↔ A.holds k b) := by
  let m : ℕ → ℕ → Prop := fun X b => .member X ∈ K ∧ A.member X b
  let i : ℕ → ℕ → ℕ → Prop := fun X c b => .inComponent X c ∈ K ∧ A.inComponent X c b
  let s : ℕ → ℕ → Prop := fun X b => (.constituent X ∈ K ∧ A.constituent X b) ∨ m X b ∨ (∃ c, i X c b) ∨
    (.reaches X 0 ∈ K ∧ A.reaches b X 0)
  let r : ℕ → ℕ → ℕ → Prop := fun b X ℓ => s X b ∨ ∃ j ≤ ℓ, .reaches X j ∈ K ∧ A.reaches b X j
  have ne : ∀ {k k' : Key}, k ∈ K → k' ∈ K → k.whole = k'.whole → k ≠ k' → False :=
    fun h h' hw hn => hn (hK _ h _ h' hw)
  have disj : ComponentsDisjoint ⟨s, m, i, r⟩ := by
    rintro X b c₁ c₂ ⟨h₁, -⟩ ⟨h₂, -⟩
    simpa using hK _ h₁ _ h₂ rfl
  refine ⟨⟨s, m, i, r⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, disj, ?_⟩
  · intro X b
    refine ⟨?_, .inl⟩
    rintro (h | ⟨j, hj, h⟩)
    · exact h
    · obtain rfl : j = 0 := by omega
      exact .inr (.inr (.inr h))
  · rintro X b ℓ (h | ⟨j, hj, h⟩)
    · exact .inl h
    · exact .inr ⟨j, by omega, h⟩
  · exact fun X b h => .inr (.inl h)
  · rintro X ⟨c, b₀, hc, -⟩ b
    refine ⟨fun h => ne hc h.1 rfl (by simp), ?_, fun h => .inr (.inr (.inl h))⟩
    rintro (h | h | h | h)
    · exact (ne hc h.1 rfl (by simp)).elim
    · exact (ne hc h.1 rfl (by simp)).elim
    · exact h
    · exact (ne hc h.1 rfl (by simp)).elim
  · exact fun X b c₁ c₂ c₃ h₁ h₂ _ => .inl (disj X b c₁ c₂ h₁ h₂)
  · intro k hk b
    cases k with
    | constituent X =>
      refine ⟨?_, fun h => .inl ⟨hk, h⟩⟩
      rintro (h | h | ⟨c, h⟩ | h)
      · exact h.2
      · exact (ne hk h.1 rfl (by simp)).elim
      · exact (ne hk h.1 rfl (by simp)).elim
      · exact (ne hk h.1 rfl (by simp)).elim
    | member X => exact ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩
    | inComponent X c => exact ⟨fun h => h.2, fun h => ⟨hk, h⟩⟩
    | reaches X ℓ =>
      refine ⟨?_, fun h => .inr ⟨ℓ, le_rfl, hk, h⟩⟩
      rintro ((h | h | ⟨c, h⟩ | h) | ⟨j, hj, h⟩)
      · exact (ne hk h.1 rfl (by simp)).elim
      · exact (ne hk h.1 rfl (by simp)).elim
      · exact (ne hk h.1 rfl (by simp)).elim
      · have e : ℓ = 0 := by simpa using hK _ hk _ h.1 rfl
        rw [e]; exact h.2
      · have e : ℓ = j := by simpa using hK _ hk _ h.1 rfl
        rw [e]; exact h.2

theorem semanticAnswerOver_organizations_of_injOn {I : InputA} {q : Question}
    (h : ∀ k ∈ relevantKeys I q, ∀ k' ∈ relevantKeys I q, k.whole = k'.whole → k = k') (N : ℕ) :
    semanticAnswerOver (organizations N) I q = semanticAnswerOver Set.univ I q := by
  rw [semanticAnswerOver_organizations]
  refine semanticAnswerOver_congr fun a => ⟨fun ⟨A, _, hA⟩ => ⟨A, trivial, hA⟩, ?_⟩
  rintro ⟨A, -, hA⟩
  obtain ⟨A', h', -, hag⟩ := exists_organizational h A
  exact ⟨A', h', (possibleAnsA_congr (fun k hk b _ => hag k hk b) a).2 hA⟩

theorem pair_free_iff {k k' : Key} (hne : k ≠ k') (b N : ℕ) :
    (∀ p p' : Prop, ∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧ (O.atoms.holds k b ↔ p) ∧
        (O.atoms.holds k' b ↔ p')) ↔
      (k.whole = k'.whole → ∃ X c c', k = .inComponent X c ∧ k' = .inComponent X c') := by
  have real : ∀ {A : Atoms}, Organizational A → ∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧
      (O.atoms.holds k b ↔ A.holds k b) ∧ (O.atoms.holds k' b ↔ A.holds k' b) := fun hA => by
    obtain ⟨O, hO, hN, -, hag⟩ := exists_org_agree hA [k, k'] [b] N
    exact ⟨O, hO, hN, hag k (by simp) b (by simp), hag k' (by simp) b (by simp)⟩
  constructor
  · intro h hw
    have mono : ∀ {A : Atoms}, Organizational A → ∀ {X ℓ}, A.constituent X b → A.reaches b X ℓ :=
      fun {_} hA {X ℓ} hc => reaches_mono hA (Nat.zero_le ℓ) ((hA.reaches_zero X b).2 hc)
    have comp : ∀ {A : Atoms}, Organizational A → ∀ {X c}, A.inComponent X c b →
        ¬ A.member X b ∧ A.constituent X b := fun {_} hA {X c} hc =>
      ⟨(hA.components X ⟨c, b, hc⟩ b).1, (hA.components X ⟨c, b, hc⟩ b).2.2 ⟨c, hc⟩⟩
    obtain ⟨O₁, w₁, -, a₁, a₁'⟩ := h True False
    obtain ⟨O₂, w₂, -, a₂, a₂'⟩ := h False True
    obtain ⟨O₃, w₃, -, a₃, a₃'⟩ := h True True
    have o₁ := organizational_atoms w₁
    have o₂ := organizational_atoms w₂
    have o₃ := organizational_atoms w₃
    simp only [iff_true, iff_false] at a₁ a₁' a₂ a₂' a₃ a₃'
    cases k <;> cases k' <;> simp only [Key.whole] at hw <;> subst hw <;>
      simp only [Atoms.holds] at a₁ a₁' a₂ a₂' a₃ a₃'
    · exact absurd rfl hne
    · exact absurd (o₂.constituent_of_member _ _ a₂') a₂
    · exact absurd (comp o₂ a₂').2 a₂
    · exact absurd (mono o₁ a₁) a₁'
    · exact absurd (o₁.constituent_of_member _ _ a₁) a₁'
    · exact absurd rfl hne
    · exact absurd a₃ (comp o₃ a₃').1
    · exact absurd (mono o₁ (o₁.constituent_of_member _ _ a₁)) a₁'
    · exact absurd (comp o₁ a₁).2 a₁'
    · exact absurd a₃' (comp o₃ a₃).1
    · exact ⟨_, _, _, rfl, rfl⟩
    · exact absurd (mono o₁ (comp o₁ a₁).2) a₁'
    · exact absurd (mono o₂ a₂') a₂
    · exact absurd (mono o₂ (o₂.constituent_of_member _ _ a₂')) a₂
    · exact absurd (mono o₂ (comp o₂ a₂').2) a₂
    · rename_i X ℓ ℓ'
      rcases Nat.le_total ℓ ℓ' with hl | hl
      · exact absurd (reaches_mono o₁ hl a₁) a₁'
      · exact absurd (reaches_mono o₂ hl a₂') a₂
  · intro h p p'
    by_cases hw : k.whole = k'.whole
    · obtain ⟨X, c, c', rfl, rfl⟩ := h hw
      have hc : c ≠ c' := fun e => hne (by rw [e])
      let i : ℕ → ℕ → ℕ → Prop := fun _ d _ => (d = c ∧ p) ∨ (d = c' ∧ p')
      have hi : Organizational ⟨fun X b => ∃ d, i X d b, fun _ _ => False, i, fun b X _ => ∃ d, i X d b⟩ := by
        refine ⟨fun _ _ => Iff.rfl, fun _ _ _ h => h, fun _ _ h => h.elim,
          fun _ _ _ => ⟨fun h => h, Iff.rfl⟩, ?_⟩
        rintro X b c₁ c₂ c₃ (⟨rfl, -⟩ | ⟨rfl, -⟩) (⟨rfl, -⟩ | ⟨rfl, -⟩) (⟨rfl, -⟩ | ⟨rfl, -⟩) <;> simp
      obtain ⟨O, hO, hN, h1, h2⟩ := real hi
      refine ⟨O, hO, hN, h1.trans ?_, h2.trans ?_⟩
      · simp [Atoms.holds, i, hc]
      · simp [Atoms.holds, i, hc.symm]
    · have hK : ∀ x ∈ [k, k'], ∀ y ∈ [k, k'], x.whole = y.whole → x = y := by
        intro x hx y hy hxy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · rfl
        · exact absurd hxy hw
        · exact absurd hxy.symm hw
        · rfl
      obtain ⟨A, hA, -, hag⟩ := exists_organizational hK (Atoms.ofHolds fun x _ => (x = k ∧ p) ∨ (x = k' ∧ p'))
      obtain ⟨O, hO, hN, h1, h2⟩ := real hA
      refine ⟨O, hO, hN, h1.trans ((hag k (by simp) b).trans ?_), h2.trans ((hag k' (by simp) b).trans ?_)⟩
      · rw [Atoms.holds_ofHolds]; simp [hne]
      · rw [Atoms.holds_ofHolds]; simp [hne.symm]

/-! ## A finding about one bearer that settles a question about another -/

namespace Examples
open _root_.Cascade.Examples.Supplied (verdictOver_of)

/-- Two descriptions with fixed referents `0` and `1`, and the given constraints. -/
def two (cs : List Fml) : InputA := ⟨2, [[some 0], [some 1]], [], [], cs, []⟩

/-- Is the second bearer in component `0` of whole `0`? -/
def qOther : Question := ⟨.tt, .inComponent 0 0 (.d 1)⟩

/-- The finding that the first bearer is a member of whole `0`. -/
def finding : Fml := .member 0 (.d 0)

theorem possible_iff (A : Atoms) (cs : List Fml) (hcs : cs = [] ∨ cs = [finding]) (a : Ans) :
    PossibleAnsA A (two cs) qOther a ↔ (cs = [finding] → A.member 0 0) ∧
      ((a = .yes ∧ A.inComponent 0 0 1) ∨ (a = .no ∧ ¬ A.inComponent 0 0 1)) := by
  have ans : ∀ W : World, W.ref 1 = some 1 → (answerOfA A (two cs) qOther W = a ↔
      ((a = .yes ∧ A.inComponent 0 0 1) ∨ (a = .no ∧ ¬ A.inComponent 0 0 1))) := by
    intro W h1
    by_cases h : A.inComponent 0 0 1 <;> cases a <;> simp [answerOfA, qOther, fsemA, Tm.eval, h1, h]
  constructor
  · rintro ⟨W, hW, h⟩
    have h0 : W.ref 0 = some 0 := by simpa [two, InputA.candOf] using hW.dom 0
    have h1 : W.ref 1 = some 1 := by simpa [two, InputA.candOf] using hW.dom 1
    refine ⟨?_, (ans W h1).1 h⟩
    rintro rfl
    have := hW.cons finding (by simp [two])
    simpa [finding, fsemA, Tm.eval, h0] using this
  · rintro ⟨hm, h⟩
    let W : World := ⟨fun d => if d = 0 then some 0 else if d = 1 then some 1 else none, fun _ => true,
      fun _ _ => true⟩
    refine ⟨W, ⟨fun d => ?_, fun _ _ _ _ => rfl, fun c hc => ?_, fun r hr => by simp [two] at hr⟩,
      (ans W rfl).2 h⟩
    · rcases d with _ | _ | d <;> simp [W, two, InputA.candOf]
    · rcases hcs with rfl | rfl
      · simp [two] at hc
      · obtain rfl : c = finding := by simpa [two] using hc
        simpa [finding, fsemA, Tm.eval, W] using hm rfl

theorem finding_settles_other_bearer (N : ℕ) :
    semanticAnswerOver (organizations N) (two []) qOther = .underdetermined ⟨true, true, false⟩ ∧
      semanticAnswerOver (organizations N) (two [finding]) qOther = .determined .no ∧
      semanticAnswerOver Set.univ (two [finding]) qOther = .underdetermined ⟨true, true, false⟩ := by
  have hall : Organizational ⟨fun _ _ => True, fun _ _ => True, fun _ _ _ => False, fun _ _ _ => True⟩ :=
    ⟨fun _ _ => Iff.rfl, fun _ _ _ h => h, fun _ _ h => h, fun _ ⟨_, _, h⟩ => h.elim,
      fun _ _ _ _ _ h => h.elim⟩
  have hin : Organizational ⟨fun _ _ => True, fun _ _ => False, fun _ c _ => c = 0, fun _ _ _ => True⟩ :=
    ⟨fun _ _ => Iff.rfl, fun _ _ _ h => h, fun _ _ h => h.elim,
      fun _ _ _ => ⟨fun h => h, fun _ => ⟨0, rfl⟩, fun _ => trivial⟩,
      fun _ _ _ _ _ h₁ h₂ _ => .inl (h₁.trans h₂.symm)⟩
  simp only [semanticAnswerOver_organizations]
  refine ⟨verdictOver_of ⟨true, true, false⟩ fun a => ?_, verdictOver_of ⟨false, true, false⟩ fun a => ?_,
    verdictOver_of ⟨true, true, false⟩ fun a => ?_⟩ <;>
    simp only [possibleAnsOver_iff, possible_iff _ _ (.inl rfl), possible_iff _ _ (.inr rfl)]
  · cases a
    · exact ⟨fun _ => ⟨_, hin, by simp⟩, fun _ => rfl⟩
    · exact ⟨fun _ => ⟨_, hall, by simp⟩, fun _ => rfl⟩
    · simp [Poss.has]
  · cases a
    · refine ⟨fun h => by simp [Poss.has] at h, ?_⟩
      rintro ⟨A, hA, hm, h | h⟩
      · exact absurd (hm trivial) (hA.components 0 ⟨0, 1, h.2⟩ 0).1
      · simp at h
    · exact ⟨fun _ => ⟨_, hall, by simp⟩, fun _ => rfl⟩
    · simp [Poss.has]
  · cases a
    · exact ⟨fun _ => ⟨⟨fun _ _ => True, fun _ _ => True, fun _ _ _ => True, fun _ _ _ => True⟩,
        trivial, by simp⟩, fun _ => rfl⟩
    · exact ⟨fun _ => ⟨⟨fun _ _ => True, fun _ _ => True, fun _ _ _ => False, fun _ _ _ => True⟩,
        trivial, by simp⟩, fun _ => rfl⟩
    · simp [Poss.has]

end Examples

end Cascade.Organization.Supplier.UnknownOrganization
