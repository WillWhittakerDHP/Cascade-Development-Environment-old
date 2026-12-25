import CascadeMemory.Organization.Supplier.Realization

/-!
# Splicing organizations whole by whole

Every law of `Organizational` is about one whole.  So organizations can be chosen whole by whole: for any
well-formed organization `F X` at each whole `X` there is one well-formed organization that says of every whole
`X < N` what `F X` says of it, at every key and every bearer (`exists_org_byWhole`).

* **A change and its place.**  Readings that some well-formed organization fits are fitted by one that agrees
  with a given organization at every key and bearer of every one of its wholes that the readings do not name
  (`exists_org_change`).  What is kept is what the organization says of those wholes, not its blobs: a kept
  whole that contained a changed one need not contain it afterwards.
* **Readings at several bearers.**  Readings, repetitions allowed, are fitted by one well-formed organization
  exactly when those at each whole and bearer are fitted by some, and no whole has a member by one reading and a
  bearer in a component by another (`exists_fits_iff`).  The first condition is needed when a bearer is read
  twice (`Examples.read_twice`).
* The seven clauses of the laws are independent (`laws_independent`).
* Fewer blobs give more laws: in an organization of one blob every constituent is a member
  (`member_of_constituent_of_one`).
-/

namespace Cascade.Organization.Supplier.Splicing
open Cascade Cascade.Reference Cascade.FinHigraph Realization

/-- The supplier that says of each whole `X` what `F X` says of it. -/
def byWhole (F : ℕ → Atoms) : Atoms where
  constituent X b := (F X).constituent X b
  member X b := (F X).member X b
  inComponent X c b := (F X).inComponent X c b
  reaches b X ℓ := (F X).reaches b X ℓ

theorem byWhole_holds (F : ℕ → Atoms) (k : Key) (b : ℕ) :
    (byWhole F).holds k b ↔ (F k.whole).holds k b := by cases k <;> rfl

theorem organizational_byWhole {F : ℕ → Atoms} (h : ∀ X, Organizational (F X)) : Organizational (byWhole F) :=
  ⟨fun X => (h X).reaches_zero X, fun X => (h X).reaches_succ X, fun X => (h X).constituent_of_member X,
    fun X => (h X).components X, fun X => (h X).overlap X⟩

theorem exists_bounds {O : Org} (h : O.wellFormed = true) : ∃ R L, (∀ k b, O.atoms.holds k b → b < R) ∧
    ∀ X b ℓ, O.atoms.reaches b X ℓ → O.atoms.reaches b X L := by
  classical
  have hR : ∀ k b, O.atoms.holds k b → b < ((List.finRange O.n).flatMap O.μ).sum + 1 := fun k b hk => by
    obtain ⟨y, hy⟩ := exists_mem_of_holds h hk
    have := List.single_le_sum (by simp) _ (List.mem_flatMap.2 ⟨y, List.mem_finRange y, hy⟩)
    omega
  let f : ℕ × ℕ → ℕ := fun p => if e : ∃ ℓ, O.atoms.reaches p.2 p.1 ℓ then Nat.find e else 0
  refine ⟨_, (Finset.range O.n ×ˢ Finset.range (((List.finRange O.n).flatMap O.μ).sum + 1)).sup f, hR, ?_⟩
  intro X b ℓ hr
  have e : ∃ ℓ, O.atoms.reaches (X, b).2 (X, b).1 ℓ := ⟨ℓ, hr⟩
  have hX : X < O.n := hr.1
  have hb := hR (.reaches X ℓ) b hr
  refine reaches_mono (organizational_atoms h) ?_ (Nat.find_spec e)
  have := Finset.le_sup (f := f) (Finset.mk_mem_product (Finset.mem_range.2 hX) (Finset.mem_range.2 hb))
  simpa only [f, dite_eq_left e] using this

theorem exists_org_byWhole {F : ℕ → Org} (hF : ∀ X, (F X).wellFormed = true) (N : ℕ) :
    ∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧ ((∀ X, (F X).H.disjointStar = true) → O.H.disjointStar = true) ∧
      ∀ k, k.whole < N → ∀ b, (O.atoms.holds k b ↔ (F k.whole).atoms.holds k b) := by
  choose R L hR hL using fun X => exists_bounds (hF X)
  obtain ⟨O, hO, hn, hs, hag⟩ := exists_org_eq
    (organizational_byWhole fun X => organizational_atoms (hF X)) (N := N)
    (L := (Finset.range N).sup L) (R := (Finset.range N).sup R)
    (fun k b hk h => (hR _ k b ((byWhole_holds _ k b).1 h)).trans_le (Finset.le_sup (Finset.mem_range.2 hk)))
    (fun X b ℓ hX h => reaches_mono (organizational_atoms (hF X)) (Finset.le_sup (Finset.mem_range.2 hX))
      (hL X X b ℓ h))
  exact ⟨O, hO, hn ▸ Nat.le_add_right _ _,
    fun h => hs fun X => componentsDisjoint_atoms (hF X) (h X) X,
    fun k hk b => (hag k hk b).trans (byWhole_holds _ k b)⟩

/-! ## Readings -/

/-- The supplier gives every listed reading: a key, a bearer and whether the key holds of it. -/
def Fits (A : Atoms) (r : List ((Key × ℕ) × Bool)) : Prop := ∀ e ∈ r, (A.holds e.1.1 e.1.2 ↔ e.2 = true)

theorem whole_lt (r : List ((Key × ℕ) × Bool)) {e} (he : e ∈ r) :
    e.1.1.whole < (r.map fun e => e.1.1.whole).sum + 1 :=
  Nat.lt_succ_of_le (List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := fun e => e.1.1.whole) he))

theorem exists_org_change {O O₁ : Org} (hO : O.wellFormed = true) (h₁ : O₁.wellFormed = true)
    {r : List ((Key × ℕ) × Bool)} (hr : Fits O₁.atoms r) :
    ∃ O' : Org, O'.wellFormed = true ∧ O.n ≤ O'.n ∧ Fits O'.atoms r ∧
      ∀ k, k.whole < O.n → (∀ e ∈ r, e.1.1.whole ≠ k.whole) → ∀ b, (O'.atoms.holds k b ↔ O.atoms.holds k b) := by
  classical
  obtain ⟨O', hO', hn, -, hag⟩ := exists_org_byWhole
    (F := fun X => if ∃ e ∈ r, e.1.1.whole = X then O₁ else O) (fun X => by split <;> assumption)
    (O.n + ((r.map fun e => e.1.1.whole).sum + 1))
  refine ⟨O', hO', by omega, fun e he => ?_, fun k hk hne b => ?_⟩
  · have := whole_lt r he
    rw [hag _ (by omega), ite_eq_left ⟨e, he, rfl⟩]; exact hr e he
  · rw [hag k (by omega), ite_eq_right fun ⟨e, he, h⟩ => hne e he h]

theorem exists_fits_iff (r : List ((Key × ℕ) × Bool)) (N : ℕ) :
    (∃ O : Org, O.wellFormed = true ∧ N ≤ O.n ∧ Fits O.atoms r) ↔
      (∀ X b, ∃ O : Org, O.wellFormed = true ∧ Fits O.atoms (r.filter fun e => e.1.1.whole = X ∧ e.1.2 = b)) ∧
        ¬ ∃ X c b b', ((.member X, b), true) ∈ r ∧ ((.inComponent X c, b'), true) ∈ r := by
  constructor
  · rintro ⟨O, hO, -, h⟩
    refine ⟨fun X b => ⟨O, hO, fun e he => h e (List.mem_of_mem_filter he)⟩, ?_⟩
    rintro ⟨X, c, b, b', hm, hc⟩
    exact ((organizational_atoms hO).components X ⟨c, b', (h _ hc).2 rfl⟩ b).1 ((h _ hm).2 rfl)
  · rintro ⟨hloc, hno⟩
    choose O hO hfit using hloc
    have law := fun X b => organizational_atoms (hO X b)
    have fit : ∀ {k b t}, ((k, b), t) ∈ r → ((O k.whole b).atoms.holds k b ↔ t = true) := fun he =>
      hfit _ _ _ (List.mem_filter.2 ⟨he, by simp⟩)
    -- a label no reading mentions, for constituents that need a component
    let lab : Key → ℕ := fun k => match k with | .inComponent _ c => c | _ => 0
    let f := (r.map fun e => lab e.1.1).sum + 1
    let P : ℕ → Prop := fun X => ∃ c b, ((.inComponent X c, b), true) ∈ r
    let i : ℕ → ℕ → ℕ → Prop := fun X c b => (O X b).atoms.inComponent X c b
    let A : Atoms := ⟨fun X b => (O X b).atoms.constituent X b, fun X b => ¬ P X ∧ (O X b).atoms.member X b,
      fun X c b => P X ∧ (i X c b ∨ (c = f ∧ (O X b).atoms.constituent X b ∧ ¬ ∃ c', i X c' b)),
      fun b X ℓ => (O X b).atoms.reaches b X ℓ⟩
    have hA : Organizational A := by
      refine ⟨fun X b => (law X b).reaches_zero X b, fun X b => (law X b).reaches_succ X b,
        fun X b h => (law X b).constituent_of_member X b h.2, ?_, ?_⟩
      · rintro X ⟨c, b₀, hP, -⟩ b
        refine ⟨fun h => h.1 hP, fun h => ?_, ?_⟩
        · by_cases hc : ∃ c', i X c' b
          · obtain ⟨c', hc'⟩ := hc; exact ⟨c', hP, .inl hc'⟩
          · exact ⟨f, hP, .inr ⟨rfl, h, hc⟩⟩
        · rintro ⟨c', -, hc' | hc'⟩
          · exact ((law X b).components X ⟨c', b, hc'⟩ b).2.2 ⟨c', hc'⟩
          · exact hc'.2.1
      · rintro X b c₁ c₂ c₃ ⟨-, h₁ | h₁⟩ ⟨-, h₂ | h₂⟩ ⟨-, h₃ | h₃⟩
        · exact (law X b).overlap X b _ _ _ h₁ h₂ h₃
        · exact absurd ⟨_, h₁⟩ h₃.2.2
        · exact absurd ⟨_, h₁⟩ h₂.2.2
        · exact absurd ⟨_, h₁⟩ h₂.2.2
        · exact absurd ⟨_, h₂⟩ h₁.2.2
        · exact absurd ⟨_, h₂⟩ h₁.2.2
        · exact absurd ⟨_, h₃⟩ h₁.2.2
        · exact .inl (h₁.1.trans h₂.1.symm)
    obtain ⟨O', hO', hN, -, hag⟩ := exists_org_agree hA (r.map fun e => e.1.1) (r.map fun e => e.1.2) N
    refine ⟨O', hO', hN, ?_⟩
    rintro ⟨⟨k, b⟩, t⟩ he
    refine (hag k (List.mem_map.2 ⟨_, he, rfl⟩) b (List.mem_map.2 ⟨_, he, rfl⟩)).trans ?_
    have h0 := fit he
    cases k with
    | constituent X => exact h0
    | reaches X ℓ => exact h0
    | member X =>
      refine Iff.trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩ h0
      rintro ⟨c, b', hc⟩
      obtain rfl : t = true := h0.1 h
      exact hno ⟨X, c, b, b', he, hc⟩
    | inComponent X c =>
      refine Iff.trans ⟨?_, fun h => ⟨?_, .inl h⟩⟩ h0
      · rintro ⟨-, h | ⟨hf, -⟩⟩
        · exact h
        · have : c ≤ (r.map fun e => lab e.1.1).sum :=
            List.single_le_sum (by simp) _ (List.mem_map.2 ⟨_, he, rfl⟩)
          omega
      · obtain rfl : t = true := h0.1 h
        exact ⟨c, b, he⟩

theorem Examples.read_twice :
    let r : Bool → (Key × ℕ) × Bool := fun t => ((.constituent 0, 0), t)
    (∀ t, ∃ O : Org, O.wellFormed = true ∧ Fits O.atoms [r t]) ∧
      ¬ ∃ O : Org, O.wellFormed = true ∧ Fits O.atoms [r true, r false] := by
  refine ⟨fun t => ?_, fun ⟨O, _, h⟩ => ?_⟩
  · have hA : Organizational ⟨fun _ _ => t = true, fun _ _ => False, fun _ _ _ => False, fun _ _ _ => t = true⟩ :=
      ⟨fun _ _ => Iff.rfl, fun _ _ _ h => h, fun _ _ h => h.elim, fun _ ⟨_, _, h⟩ => h.elim,
        fun _ _ _ _ _ h => h.elim⟩
    obtain ⟨O, hO, -, -, h⟩ := exists_org_agree hA [.constituent 0] [0] 0
    refine ⟨O, hO, fun e he => ?_⟩
    obtain rfl := List.mem_singleton.1 he
    exact h _ (by simp) _ (by simp)
  · exact Bool.false_ne_true ((h ((.constituent 0, 0), false) (by simp)).1
      ((h ((.constituent 0, 0), true) (by simp)).2 rfl))

/-! ## The laws one by one -/

/-- The clauses of `Organizational`, the one on components in its three parts. -/
def laws (A : Atoms) : Fin 7 → Prop :=
  ![∀ X b, A.reaches b X 0 ↔ A.constituent X b,
    ∀ X b ℓ, A.reaches b X ℓ → A.reaches b X (ℓ + 1),
    ∀ X b, A.member X b → A.constituent X b,
    ∀ X c b b', A.inComponent X c b → ¬ A.member X b',
    ∀ X c b, A.inComponent X c b → A.constituent X b,
    ∀ X c b b', A.inComponent X c b → A.constituent X b' → ∃ c', A.inComponent X c' b',
    ∀ X b c₁ c₂ c₃, A.inComponent X c₁ b → A.inComponent X c₂ b → A.inComponent X c₃ b →
      c₁ = c₂ ∨ c₁ = c₃ ∨ c₂ = c₃]

theorem organizational_iff_laws (A : Atoms) : Organizational A ↔ ∀ i, laws A i := by
  constructor
  · intro h i
    fin_cases i
    · exact h.reaches_zero
    · exact h.reaches_succ
    · exact h.constituent_of_member
    · exact fun X c b b' hc => (h.components X ⟨c, b, hc⟩ b').1
    · exact fun X c b hc => (h.components X ⟨c, b, hc⟩ b).2.2 ⟨c, hc⟩
    · exact fun X c b b' hc => (h.components X ⟨c, b, hc⟩ b').2.1
    · exact h.overlap
  · intro h
    exact ⟨h 0, h 1, h 2, fun X ⟨c, b, hc⟩ b' => ⟨h 3 X c b b' hc, h 5 X c b b' hc, fun ⟨c', h'⟩ => h 4 X c' b' h'⟩,
      h 6⟩

theorem laws_independent (i : Fin 7) : ∃ A, ∀ j, laws A j ↔ j ≠ i := by
  let T : ℕ → ℕ → Prop := fun _ _ => True
  let F : ℕ → ℕ → Prop := fun _ _ => False
  let T' : ℕ → ℕ → ℕ → Prop := fun _ _ _ => True
  let F' : ℕ → ℕ → ℕ → Prop := fun _ _ _ => False
  refine ⟨![⟨F, F, F', T'⟩, ⟨T, F, F', fun _ _ ℓ => ℓ = 0⟩, ⟨F, T, F', F'⟩, ⟨T, T, fun _ c _ => c = 0, T'⟩,
    ⟨F, F, fun _ c _ => c = 0, F'⟩, ⟨T, F, fun _ c b => c = 0 ∧ b = 0, T'⟩, ⟨T, F, T', T'⟩] i, fun j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [laws, T, F, T', F'] <;>
    first
      | omega
      | exact ⟨1, by omega⟩
      | exact ⟨0, 1, by omega, 2, by omega, by omega⟩

/-! ## Few blobs -/

theorem member_of_constituent_of_one {O : Org} (hn : O.n = 1) {X b : ℕ}
    (hb : O.atoms.constituent X b) : O.atoms.member X b := by
  obtain ⟨hX, a, -, h0, hb⟩ := hb
  obtain rfl : a = ⟨X, hX⟩ := Fin.ext (by have := a.2; simp only; omega)
  exact ⟨hX, .atom h0 hb⟩

end Cascade.Organization.Supplier.Splicing
