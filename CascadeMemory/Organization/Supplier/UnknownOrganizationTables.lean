import CascadeMemory.Organization.Supplier.UnknownOrganization
import Cascade.Reference.VaryingEvaluator
import Mathlib.Data.List.Sublists

/-!
# The verdict over every well-formed organization, computed

For one question the well-formed organizations with at least `N` blobs are a declared listed family of atom
tables (`tables`, `semanticAnswerOver_tables`), so the adopted evaluator over a declared family answers the
question over all of them, on an input and a question in scope for `N` declared wholes (`runFamily_tables`).  The list is found by trying every set of entries at the keys
of `allKeys` and the candidate bearers: it is a decision procedure, exponential in their number.
-/

namespace Cascade.Organization.Supplier.UnknownOrganization
open Cascade Cascade.Reference Realization

/-- The length or component label in a key. -/
def param : Key → ℕ
  | .inComponent _ c => c
  | .reaches _ ℓ => ℓ
  | _ => 0

/-- No key the question reads has a greater length or label. -/
def bound (I : InputA) (q : Question) : ℕ := ((relevantKeys I q).map param).sum

/-- Every key of the wholes the question names, up to its length bound, and up to one label more. -/
def allKeys (I : InputA) (q : Question) : List Key :=
  ((relevantKeys I q).map Key.whole).dedup.flatMap fun X =>
    [.constituent X, .member X] ++ (List.range (bound I q + 1)).map (.reaches X) ++
      (List.range (bound I q + 2)).map (.inComponent X)

def entries (I : InputA) (q : Question) : List (Key × ℕ) := allKeys I q ×ˢ I.candBearers.dedup

/-- The components a table lists for `X`, with their bearers. -/
def comps (T : List (Key × ℕ)) (X : ℕ) : List (ℕ × ℕ) := T.filterMap fun e =>
  match e with
  | (.inComponent Y c, b) => if Y = X then some (c, b) else none
  | _ => none

/-- The five laws, checked on a table whose lengths stop at `L`. -/
def lawful (L : ℕ) (T : List (Key × ℕ)) : Bool := T.all fun e =>
  match e with
  | (.constituent X, b) => decide ((.reaches X 0, b) ∈ T) &&
      (decide (comps T X = []) || (comps T X).any fun p => p.2 == b)
  | (.member X, b) => decide ((.constituent X, b) ∈ T) && decide (comps T X = [])
  | (.reaches X ℓ, b) => (decide (ℓ ≠ 0) || decide ((.constituent X, b) ∈ T)) &&
      (decide (L ≤ ℓ) || decide ((.reaches X (ℓ + 1), b) ∈ T))
  | (.inComponent X c, b) => decide ((.constituent X, b) ∈ T) &&
      (comps T X).all fun p => (comps T X).all fun p' =>
        !(p.2 == b) || !(p'.2 == b) || c == p.1 || c == p'.1 || p.1 == p'.1

/-- **The tables of an unknown organization**, for one question. -/
def tables (N : ℕ) (I : InputA) (q : Question) : List AtomTable :=
  ((entries I q).sublists.filter (lawful (bound I q))).map fun T => ⟨N, T⟩

/-- A table read with every length beyond `L` as `L`. -/
def clamp (L : ℕ) (T : List (Key × ℕ)) : Atoms where
  constituent X b := (.constituent X, b) ∈ T
  member X b := (.member X, b) ∈ T
  inComponent X c b := (.inComponent X c, b) ∈ T
  reaches b X ℓ := (.reaches X (min ℓ L), b) ∈ T

theorem mem_comps {T : List (Key × ℕ)} {X c b : ℕ} : (c, b) ∈ comps T X ↔ (.inComponent X c, b) ∈ T := by
  simp only [comps, List.mem_filterMap]
  constructor
  · rintro ⟨⟨k, b'⟩, he, h⟩
    cases k <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; exact he
  · intro h; exact ⟨_, h, by simp⟩

theorem comps_eq_nil {T : List (Key × ℕ)} {X : ℕ} :
    comps T X = [] ↔ ¬ ∃ c b, (Key.inComponent X c, b) ∈ T := by
  rw [List.eq_nil_iff_forall_not_mem]
  constructor
  · rintro h ⟨c, b, hcb⟩; exact h _ (mem_comps.2 hcb)
  · rintro h ⟨c, b⟩ hcb; exact h ⟨c, b, mem_comps.1 hcb⟩

theorem organizational_clamp {L : ℕ} {T : List (Key × ℕ)} (h : lawful L T = true) :
    Organizational (clamp L T) := by
  have h : ∀ e ∈ T, _ := List.all_eq_true.1 h
  refine ⟨fun X b => ?_, fun X b ℓ hr => ?_, fun X b hm => ?_, ?_, ?_⟩
  · simp only [clamp, Nat.zero_min]
    constructor
    · intro hr; have := h _ hr; simp at this; exact this.1
    · intro hc; have := h _ hc; simp at this; exact this.1
  · simp only [clamp] at hr ⊢
    rcases Nat.lt_or_ge ℓ L with hl | hl
    · rw [Nat.min_eq_left hl.le] at hr
      rw [Nat.min_eq_left (show ℓ + 1 ≤ L from hl)]
      have := h _ hr
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
      exact this.2.resolve_left (by omega)
    · rw [Nat.min_eq_right hl] at hr
      rwa [Nat.min_eq_right (by omega)]
  · have := h _ hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  · rintro X ⟨c, b₀, hc⟩ b
    have hne : comps T X ≠ [] := fun e => comps_eq_nil.1 e ⟨c, b₀, hc⟩
    refine ⟨fun hm => ?_, fun hs => ?_, ?_⟩
    · have := h _ hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact hne this.2
    · have := h _ hs
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at this
      obtain ⟨⟨c', b'⟩, hp, rfl⟩ := this.2.resolve_left hne
      exact ⟨c', mem_comps.1 hp⟩
    · rintro ⟨c', hc'⟩
      have := h _ hc'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
  · intro X b c₁ c₂ c₃ h₁ h₂ h₃
    have := h _ h₁
    simp only [Bool.and_eq_true, List.all_eq_true] at this
    have := this.2 _ (mem_comps.2 h₂) _ (mem_comps.2 h₃)
    simpa [or_assoc] using this

theorem lawful_of {L : ℕ} {T : List (Key × ℕ)} (h : Organizational (clamp L T))
    (hL : ∀ X ℓ b, (Key.reaches X ℓ, b) ∈ T → ℓ ≤ L) : lawful L T = true := by
  refine List.all_eq_true.2 ?_
  rintro ⟨k, b⟩ he
  cases k with
  | constituent X =>
    have h0 := (h.reaches_zero X b).2 he
    simp only [clamp, Nat.zero_min] at h0
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq]
    refine ⟨h0, ?_⟩
    by_cases hc : ∃ c b, (Key.inComponent X c, b) ∈ T
    · obtain ⟨c, hcb⟩ := (h.components X hc b).2.1 he
      exact .inr ⟨_, mem_comps.2 hcb, rfl⟩
    · exact .inl (comps_eq_nil.2 hc)
  | member X =>
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h.constituent_of_member X b he, comps_eq_nil.2 fun hc => (h.components X hc b).1 he⟩
  | inComponent X c =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨(h.components X ⟨c, b, he⟩ b).2.2 ⟨c, he⟩, ?_⟩
    rintro ⟨c₂, b₂⟩ h₂ ⟨c₃, b₃⟩ h₃
    by_cases e₂ : b₂ = b
    · by_cases e₃ : b₃ = b
      · subst e₂; subst e₃
        have := h.overlap X _ _ _ _ he (mem_comps.1 h₂) (mem_comps.1 h₃)
        simpa [or_assoc] using this
      · simp [e₃]
    · simp [e₂]
  | reaches X ℓ =>
    have hℓ := hL X ℓ b he
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · by_cases h0 : ℓ = 0
      · subst h0
        exact .inr ((h.reaches_zero X b).1 (by simpa [clamp] using he))
      · exact .inl h0
    · rcases Nat.lt_or_ge ℓ L with hl | hl
      · have := h.reaches_succ X b ℓ (by simpa [clamp, Nat.min_eq_left hℓ] using he)
        simp only [clamp, Nat.min_eq_left (show ℓ + 1 ≤ L from hl)] at this
        exact .inr this
      · exact .inl hl

theorem mem_allKeys {I : InputA} {q : Question} {k : Key} : k ∈ allKeys I q ↔
    (∃ k' ∈ relevantKeys I q, k'.whole = k.whole) ∧
      (match k with
        | .reaches _ ℓ => ℓ ≤ bound I q
        | .inComponent _ c => c ≤ bound I q + 1
        | _ => True) := by
  simp only [allKeys, List.mem_flatMap, List.mem_dedup, List.mem_map]
  constructor
  · rintro ⟨_, ⟨k', hk', rfl⟩, h⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at h
    rcases h with ((rfl | rfl) | ⟨ℓ, hℓ, rfl⟩) | ⟨c, hc, rfl⟩
    · exact ⟨⟨k', hk', rfl⟩, trivial⟩
    · exact ⟨⟨k', hk', rfl⟩, trivial⟩
    · exact ⟨⟨k', hk', rfl⟩, by simp only; omega⟩
    · exact ⟨⟨k', hk', rfl⟩, by simp only; omega⟩
  · rintro ⟨⟨k', hk', hw⟩, h⟩
    refine ⟨_, ⟨k', hk', hw⟩, ?_⟩
    cases k <;> simp only [Key.whole] at h ⊢
    · simp
    · simp
    · simp; omega
    · simp; omega

theorem param_le {I : InputA} {q : Question} {k : Key} (hk : k ∈ relevantKeys I q) : param k ≤ bound I q :=
  List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := param) hk)

theorem clamp_holds {I : InputA} {q : Question} {k : Key} (hk : k ∈ relevantKeys I q) (w : ℕ)
    (T : List (Key × ℕ)) (b : ℕ) :
    (clamp (bound I q) T).holds k b ↔ (⟨w, T⟩ : AtomTable).toAtoms.holds k b := by
  have := param_le hk
  simp only [AtomTable.toAtoms, Atoms.holds_ofHolds]
  cases k with
  | reaches X ℓ => simp only [param] at this; simp only [Atoms.holds, clamp, Nat.min_eq_left this]
  | _ => rfl

theorem possibleAnsOver_tables (N : ℕ) (I : InputA) (q : Question) (a : Ans) :
    PossibleAnsOver (SupplierFamily.listed N (tables N I q)).denote I q a ↔
      PossibleAnsOver (organizations N) I q a := by
  classical
  rw [possibleAnsOver_organizations]
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, h⟩
    simp only [tables, List.mem_map, List.mem_filter] at hT
    obtain ⟨S, ⟨-, hS⟩, rfl⟩ := hT
    exact ⟨_, organizational_clamp hS, (possibleAnsA_congr (fun k hk b _ => clamp_holds hk N S b) a).2 h⟩
  · rintro ⟨A, hA, h⟩
    set L := bound I q
    -- the supplier, with every label the question does not read as one label
    let i : ℕ → ℕ → ℕ → Prop := fun X c b =>
      (c ≤ L ∧ A.inComponent X c b) ∨ (c = L + 1 ∧ ∃ c' > L, A.inComponent X c' b)
    let B : Atoms := ⟨A.constituent, A.member, i, A.reaches⟩
    have hi : ∀ {X c b}, A.inComponent X c b → i X (min c (L + 1)) b := by
      intro X c b hc
      rcases Nat.lt_or_ge L c with hl | hl
      · rw [Nat.min_eq_right hl]; exact .inr ⟨rfl, c, hl, hc⟩
      · rw [Nat.min_eq_left (by omega)]; exact .inl ⟨hl, hc⟩
    have hi' : ∀ {X c b}, i X c b → ∃ c', min c' (L + 1) = c ∧ A.inComponent X c' b := by
      rintro X c b (⟨hl, hc⟩ | ⟨rfl, c', hl, hc⟩)
      · exact ⟨c, by omega, hc⟩
      · exact ⟨c', by omega, hc⟩
    let S := (entries I q).filter fun e => decide (B.holds e.1 e.2)
    have hS : ∀ {k b}, (k, b) ∈ S ↔ (k ∈ allKeys I q ∧ b ∈ I.candBearers) ∧ B.holds k b := by
      intro k b; simp [S, entries]
    have wh : ∀ {k k' : Key} {b b' : ℕ}, (k, b) ∈ S → k'.whole = k.whole →
        ∃ k₀ ∈ relevantKeys I q, k₀.whole = k'.whole := fun h hw => by
      obtain ⟨k₀, h₀, e⟩ := (mem_allKeys.1 (hS.1 h).1.1).1
      exact ⟨k₀, h₀, e.trans hw.symm⟩
    have org : Organizational (clamp L S) := by
      refine ⟨fun X b => ?_, fun X b ℓ h => ?_, fun X b h => ?_, ?_, ?_⟩
      · simp only [clamp, Nat.zero_min]
        constructor
        · intro h
          exact hS.2 ⟨⟨mem_allKeys.2 ⟨wh (b' := b) h rfl, trivial⟩, (hS.1 h).1.2⟩,
            (hA.reaches_zero X b).1 (hS.1 h).2⟩
        · intro h
          exact hS.2 ⟨⟨mem_allKeys.2 ⟨wh (b' := b) h rfl, Nat.zero_le _⟩, (hS.1 h).1.2⟩,
            (hA.reaches_zero X b).2 (hS.1 h).2⟩
      · refine hS.2 ⟨⟨mem_allKeys.2 ⟨wh (b' := b) h rfl, Nat.min_le_right _ _⟩, (hS.1 h).1.2⟩, ?_⟩
        exact reaches_mono hA (by omega) (hS.1 h).2
      · exact hS.2 ⟨⟨mem_allKeys.2 ⟨wh (b' := b) h rfl, trivial⟩, (hS.1 h).1.2⟩,
          hA.constituent_of_member X b (hS.1 h).2⟩
      · rintro X ⟨c, b₀, hc⟩ b
        obtain ⟨c', -, hc'⟩ := hi' (hS.1 hc).2
        have hX := hA.components X ⟨c', b₀, hc'⟩ b
        refine ⟨fun h => hX.1 (hS.1 h).2, fun h => ?_, ?_⟩
        · obtain ⟨d, hd⟩ := hX.2.1 (hS.1 h).2
          exact ⟨_, hS.2 ⟨⟨mem_allKeys.2 ⟨wh (b' := b) h rfl, Nat.min_le_right d (L + 1)⟩, (hS.1 h).1.2⟩, hi hd⟩⟩
        · rintro ⟨d, hd⟩
          obtain ⟨d', -, hd'⟩ := hi' (hS.1 hd).2
          exact hS.2 ⟨⟨mem_allKeys.2 ⟨wh (b' := b) hd rfl, trivial⟩, (hS.1 hd).1.2⟩, hX.2.2 ⟨d', hd'⟩⟩
      · intro X b c₁ c₂ c₃ h₁ h₂ h₃
        obtain ⟨d₁, rfl, e₁⟩ := hi' (hS.1 h₁).2
        obtain ⟨d₂, rfl, e₂⟩ := hi' (hS.1 h₂).2
        obtain ⟨d₃, rfl, e₃⟩ := hi' (hS.1 h₃).2
        rcases hA.overlap X b _ _ _ e₁ e₂ e₃ with rfl | rfl | rfl <;> simp
    refine ⟨_, ⟨⟨N, S⟩, List.mem_map.2 ⟨S, List.mem_filter.2 ⟨List.mem_sublists.2 List.filter_sublist,
      lawful_of org fun X ℓ b h => (mem_allKeys.1 (hS.1 h).1.1).2⟩, rfl⟩, rfl⟩, ?_⟩
    refine (possibleAnsA_congr (fun k hk b hb => ?_) a).1 h
    have hp := param_le hk
    have hk' : k ∈ allKeys I q := mem_allKeys.2 ⟨⟨k, hk, rfl⟩, by
      cases k <;> simp only [param] at hp ⊢ <;> omega⟩
    simp only [AtomTable.toAtoms, Atoms.holds_ofHolds, hS, hk', hb, true_and]
    cases k with
    | inComponent X c =>
      simp only [param] at hp
      simp only [Atoms.holds, B, i]
      constructor
      · exact fun h => .inl ⟨hp, h⟩
      · rintro (h | ⟨h, -⟩)
        · exact h.2
        · omega
    | _ => rfl

theorem semanticAnswerOver_tables (N : ℕ) (I : InputA) (q : Question) :
    semanticAnswerOver (SupplierFamily.listed N (tables N I q)).denote I q =
      semanticAnswerOver (organizations N) I q :=
  semanticAnswerOver_congr (possibleAnsOver_tables N I q)

/-! ## The evaluator -/

theorem whole_lt_of_fmlOK {I : InputA} {w nL : ℕ} : ∀ {dep : ℕ} {φ : Fml},
    Supplied.fmlOK I w nL dep φ = true → ∀ k ∈ φ.keys, k.whole < w := by
  intro dep φ
  induction φ generalizing dep with
  | not p ih => intro h; exact ih h
  | and p q ihp ihq | or p q ihp ihq | allQ p q ihp ihq | someQ p q ihp ihq =>
    intro h k hk
    simp only [Supplied.fmlOK, Bool.and_eq_true] at h
    simp only [Fml.keys, List.mem_append] at hk
    exact hk.elim (ihp h.1 k) (ihq h.2 k)
  | constituent | member | inComponent | reaches =>
    intro h k hk
    simp only [Supplied.fmlOK, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Fml.keys, List.mem_singleton] at hk
    subst hk; exact h.1
  | _ => intro _ k hk; simp [Fml.keys] at hk

theorem whole_lt {I : InputA} {q : Question} {w : ℕ} (hwf : Supplied.checkWF I w = true)
    (hq : Supplied.checkQ I w q = true) : ∀ k ∈ relevantKeys I q, k.whole < w := by
  simp only [Supplied.checkWF, Supplied.checkQ, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hwf hq
  intro k hk
  simp only [relevantKeys, lawKeys, List.mem_append, List.mem_flatMap] at hk
  rcases hk with ((hk | hk) | ⟨c, hc, hk⟩) | ⟨lw, hl, hk⟩
  · exact whole_lt_of_fmlOK hq.1 k hk
  · exact whole_lt_of_fmlOK hq.2 k hk
  · exact whole_lt_of_fmlOK (hwf.1.2 c hc) k hk
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have := hwf.2 i hi
    rw [List.getElem?_eq_getElem hi] at this
    exact whole_lt_of_fmlOK this k hk

theorem admitted_tables {N : ℕ} {I : InputA} {q : Question} (h : ∀ k ∈ relevantKeys I q, k.whole < N) :
    (SupplierFamily.listed N (tables N I q)).Admitted := by
  intro T hT
  simp only [tables, List.mem_map, List.mem_filter, List.mem_sublists] at hT
  obtain ⟨S, ⟨hS, -⟩, rfl⟩ := hT
  refine ⟨rfl, ?_⟩
  rintro ⟨k₀, b⟩ he
  have := hS.subset he
  simp only [entries, List.mem_product] at this
  obtain ⟨k, hk, e'⟩ := (mem_allKeys.1 this.1).1
  exact e' ▸ h k hk

theorem runFamily_tables {N : ℕ} {I : InputA} {q : Question} (hwf : Supplied.checkWF I N = true)
    (hq : Supplied.checkQ I N q = true) :
    Supplied.runFamily I (.listed N (tables N I q)) (.polar q) none 0 =
      some (.verdict (semanticAnswerOver (organizations N) I q)) := by
  rw [← semanticAnswerOver_tables]
  exact Supplied.runFamily_eq_semanticAnswerOver I _ q 0 (admitted_tables (whole_lt hwf hq)) hwf hq
    (fun V h => by cases h)

end Cascade.Organization.Supplier.UnknownOrganization
