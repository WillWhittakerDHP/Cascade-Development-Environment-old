import CascadeMemory.Agreement.ProfileTests.FiniteMatching
import CascadeMemory.Form.LeafClaim.FlagExactness

/-!
# Crossed classifications: the flags hold where leaves are missing

Take two finite classifications by distinct feature codes, each exclusive on the leaves of an open holder `x`, and
prescribe which cross pairs occur on a leaf of `x` (`crossed`).  On a completion `G` with a leaf of `x` the compiled test
holds at some valuation, whatever the prescription (`crossed_test_holds`), while the formula itself has a leaf valuation
on `G` exactly when `x` has at least as many leaves as there are prescribed pairs (`crossed_holds_iff`).  So the number
of leaves missing on a fixed completion is unbounded.  The formula has no same-site atom, so the guard of
`sat_test_iff` holds of it.
-/

set_option autoImplicit false

namespace Cascade.Form.LeafClaim.FlagTranslation
open _root_.Form _root_.Form.Pres CodedFragment PortionFormulas Agreement.ProfileTests

namespace SF

/-- The conjunction of a list of formulas. -/
def all (φs : List SF) : SF := φs.foldr .and .tt

theorem holds_all {P : Pres} {G : Comp} {w : LVal} (φs : List SF) :
    (all φs).holds P G w ↔ ∀ φ ∈ φs, φ.holds P G w := by
  induction φs with
  | nil => simp [all, holds]
  | cons φ φs ih => rw [List.forall_mem_cons, ← ih]; rfl

theorem sames_all {φs : List SF} (h : ∀ φ ∈ φs, φ.sames = []) : (all φs).sames = [] := by
  induction φs with
  | nil => rfl
  | cons φ φs ih =>
    exact List.append_eq_nil_iff.2 ⟨h φ (by simp), ih fun ψ hψ => h ψ (by simp [hψ])⟩

end SF

variable {m n : ℕ}

/-- No leaf of `x` carries two of the codes `a`, and none two of the codes `b`; `a i` and `b j` meet on a leaf of `x`
exactly when `R i j`. -/
def crossed (a : Fin m → ℕ) (b : Fin n → ℕ) (R : Fin m → Fin n → Bool) (x : ℕ) : SF :=
  .and (.all ((List.finRange m ×ˢ List.finRange n).map fun p =>
      if R p.1 p.2 then .co (a p.1) (b p.2) x else .not (.co (a p.1) (b p.2) x)))
    (.and (.all (((List.finRange m ×ˢ List.finRange m).filter fun p => p.1 ≠ p.2).map fun p =>
        .not (.co (a p.1) (a p.2) x)))
      (.all (((List.finRange n ×ˢ List.finRange n).filter fun p => p.1 ≠ p.2).map fun p =>
        .not (.co (b p.1) (b p.2) x))))

variable {P : Pres} {G H : Comp} {a : Fin m → ℕ} {b : Fin n → ℕ} {R : Fin m → Fin n → Bool} {x : ℕ}

theorem sames_crossed : (crossed a b R x).sames = [] := by
  refine List.append_eq_nil_iff.2 ⟨SF.sames_all ?_, List.append_eq_nil_iff.2 ⟨SF.sames_all ?_, SF.sames_all ?_⟩⟩ <;>
    simp only [List.mem_map] <;> rintro _ ⟨p, -, rfl⟩
  · split_ifs <;> rfl
  all_goals rfl

/-- The leaves of `x` in `G`. -/
abbrev LeavesOf (P : Pres) (G : Comp) (x : ℕ) := {l // l ∈ G.leaves ∧ P.den G x l}

theorem crossed_holds_iff (hab : Function.Injective (Sum.elim a b)) :
    (∃ w, (crossed a b R x).holds P G w) ↔ Nonempty (Pairs (fun i j => R i j = true) ↪ LeavesOf P G x) := by
  rw [← realizesPairs_iff]
  have read (w : LVal) : (crossed a b R x).holds P G w ↔ (∀ i j, R i j = true ↔ CoSup P G w (a i) (b j) x) ∧
      (∀ i j, i ≠ j → ¬ CoSup P G w (a i) (a j) x) ∧ ∀ i j, i ≠ j → ¬ CoSup P G w (b i) (b j) x := by
    simp only [crossed, SF.holds, SF.holds_all, List.forall_mem_map, List.mem_filter, List.mem_product, List.mem_finRange,
      Prod.forall, true_and, true_implies, decide_eq_true_eq]
    refine and_congr_left fun _ => forall₂_congr fun i j => ?_
    cases R i j <;> simp [SF.holds]
  simp only [read]
  constructor
  · rintro ⟨w, h, ha, hb⟩
    refine ⟨fun l i => w (a i) l = true, fun l j => w (b j) l = true, fun l i i' h₁ h₂ => ?_, fun l j j' h₁ h₂ => ?_,
      fun i j => (h i j).trans ?_⟩
    · by_contra hne; exact ha i i' hne ⟨l, l.2.1, l.2.2, h₁, h₂⟩
    · by_contra hne; exact hb j j' hne ⟨l, l.2.1, l.2.2, h₁, h₂⟩
    · exact ⟨fun ⟨l, hl, hd, h⟩ => ⟨⟨l, hl, hd⟩, h⟩, fun ⟨l, h⟩ => ⟨l, l.2.1, l.2.2, h⟩⟩
  · classical
    rintro ⟨left, right, ha, hb, h⟩
    let w : LVal := fun c l => decide (∃ hl : l ∈ G.leaves ∧ P.den G x l,
      (∃ i, a i = c ∧ left ⟨l, hl⟩ i) ∨ ∃ j, b j = c ∧ right ⟨l, hl⟩ j)
    have wa (i) (l : LeavesOf P G x) : w (a i) l = true ↔ left l i := by
      simp only [w, decide_eq_true_eq]
      refine ⟨?_, fun h => ⟨l.2, .inl ⟨i, rfl, h⟩⟩⟩
      rintro ⟨_, ⟨i', e, h⟩ | ⟨j, e, h⟩⟩
      · cases hab (a₁ := .inl i') (a₂ := .inl i) e; exact h
      · cases hab (a₁ := .inr j) (a₂ := .inl i) e
    have wb (j) (l : LeavesOf P G x) : w (b j) l = true ↔ right l j := by
      simp only [w, decide_eq_true_eq]
      refine ⟨?_, fun h => ⟨l.2, .inr ⟨j, rfl, h⟩⟩⟩
      rintro ⟨_, ⟨i, e, h⟩ | ⟨j', e, h⟩⟩
      · cases hab (a₁ := .inl i) (a₂ := .inr j) e
      · cases hab (a₁ := .inr j') (a₂ := .inr j) e; exact h
    refine ⟨w, fun i j => (h i j).trans ⟨?_, ?_⟩, ?_, ?_⟩
    · rintro ⟨l, h₁, h₂⟩; exact ⟨l, l.2.1, l.2.2, (wa i l).2 h₁, (wb j l).2 h₂⟩
    · rintro ⟨l, hl, hd, h₁, h₂⟩; exact ⟨⟨l, hl, hd⟩, (wa i _).1 h₁, (wb j ⟨l, hl, hd⟩).1 h₂⟩
    · rintro i j hne ⟨l, hl, hd, h₁, h₂⟩; exact hne (ha ⟨l, hl, hd⟩ i j ((wa i _).1 h₁) ((wa j _).1 h₂))
    · rintro i j hne ⟨l, hl, hd, h₁, h₂⟩; exact hne (hb ⟨l, hl, hd⟩ i j ((wb i _).1 h₁) ((wb j _).1 h₂))

/-- A compiled formula has the same value on completions with the same routes and the same existing referents. -/
theorem holds_of_same_facts {v : Val} (hr : ∀ S T ℓ, P.Ans G S T ℓ ↔ P.Ans H S T ℓ)
    (he : ∀ x, P.Exists G x ↔ P.Exists H x) (φ : Lf) : φ.holds P G v ↔ φ.holds P H v := by
  induction φ with
  | atom c => cases c <;> first | exact hr _ _ _ | exact he _ | rfl
  | not p ih => exact not_congr ih
  | and p q ih ih' => exact and_congr ih ih'
  | or p q ih ih' => exact or_congr ih ih'
  | _ => rfl

theorem crossed_test_holds (hs : P.struct = true) (hG : P.Completes G) (hx : x ∈ P.openI) (hl : P.Exists G x)
    (hab : Function.Injective (Sum.elim a b)) :
    ∃ v, (test P (crossed a b R x) (crossed a b R x)).holds P G v := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ l ∈ G.leaves, l < M :=
    ⟨_, fun l hl => Nat.lt_succ_of_le (List.le_max?_getD_of_mem (k := 0) hl)⟩
  let new (p : Fin m × Fin n) : New := (x, [p.1.val, p.2.val], none)
  let N := (List.finRange m ×ˢ List.finRange n).map new
  obtain ⟨c, hc, hd⟩ := hl
  have hxr : x ∈ P.refs := by
    obtain ⟨o, ho, hxo⟩ := hd
    have ho := (hG.own c hc o ho).1
    simp only [struct, isHolder, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs ho
    exact (hs o ho.1 x hxo).1.1
  obtain ⟨hH, -, hr, he⟩ := addLeaves_spec hs hG hM (N := N) fun k hk => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hk
    exact ⟨by simp [new, isHolder, hxr, hx], not_point hx, c, hc, hd, fun s h => by cases h⟩
  have e : Pairs (fun i j => R i j = true) ↪ LeavesOf P (addLeaves G M N) x :=
    ⟨fun p => ⟨M + Encodable.encode (new p.1), mem_addLeaves.2 (.inr ⟨_, List.mem_map.2 ⟨p.1,
        List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩, rfl⟩, rfl⟩),
      x, addLeaves_owner_new _, P.self_mem_ups x⟩, fun p q h => by
      have := Encodable.encode_injective (Nat.add_left_cancel (congrArg Subtype.val h))
      simp only [new, Prod.mk.injEq, List.cons.injEq, and_true, true_and] at this
      exact Subtype.ext (Prod.ext (Fin.ext this.1) (Fin.ext this.2))⟩
  obtain ⟨w, hw⟩ := (crossed_holds_iff hab).2 ⟨e⟩
  obtain ⟨v, hv, h⟩ := encode hs hH w (crossed a b R x)
  exact ⟨v, (holds_of_same_facts hr he _).2 ⟨(h _ ⟨fun _ => id, fun _ => id, fun _ => id⟩).2 hw, hv⟩⟩

end Cascade.Form.LeafClaim.FlagTranslation
