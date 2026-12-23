import CascadeMemory.Organization.Containment.SumClosedClasses

/-!
# Constraints on realizations and their deciding members

`downRep` satisfies exactly the forced union inclusions and `coupRep` exactly the possible ones. For a class of
realizations, call an inclusion forced when every member satisfies it and possible when some member does. Four
constraints are compared.

* Nonempty fibres: `downRep` still qualifies; possibility also asks that `R` be nonempty when `L` is, and one
  realization satisfies exactly the possible inclusions (`exists_nonempty_decider`, `possible_nonempty_iff`).
  The class is closed under sums, so `joint_negations_iff_of_sum_closed` applies.
* Closure under sums, for finitely many names: a nonempty class has a member satisfying exactly the inclusions forced
  in it (`necessity_decider_of_sum_closed`), and separately realizable negations are jointly realizable.
* A fixed carrier into which the names inject keeps both deciders (`exists_carrier_deciders`). For finitely many, at least
  two, pairwise incomparable names that is also necessary: some realization on `U` satisfies exactly the
  inclusions forced on `U`, or exactly those possible on `U`, iff the names inject into `U`
  (`necessity_decider_carrier_iff`, `possibility_decider_carrier_iff`).
* Fibres of at most `s` points: `downRep` still qualifies when no name has more than `s` names below or equal to it, so
  for pairwise incomparable names whenever `s ≥ 1` (`necessity_decider_fibre`). For `s ≥ 2` and finitely many
  pairwise incomparable names a realization satisfying exactly the possible inclusions exists iff there are at most
  `s + 1` names (`possibility_decider_fibre_iff`), and in other orders the bound can force new inclusions
  (`subset_union_of_encard_le_two`).

Either bound can make separately realizable negations conflict (`Examples.ConstrainedCooccurrence`).

Still open are:

* for names some of which are comparable, when a carrier into which they do not inject keeps either deciding member
  (a finite chain keeps both on one point fewer than its names), when a fibre bound keeps one for possibility, and when
  one for necessity if some name has more than `s` names below or equal to it;
* under each bound, which accepted inclusions and negations are jointly realizable whenever each negation is separately;
* all of these for classes closed under operations other than sums, and which sum-closed classes keep a deciding
  member for possibility.
-/

set_option autoImplicit false

universe u

namespace Cascade.Organization.Containment

variable {G : Type u} [Preorder G]

/-! ## Nonempty fibres -/

theorem exists_nonempty_decider : ∃ (U : Type u) (F : G → Set U), Faithful F ∧ (∀ g, (F g).Nonempty) ∧
    ∀ L R, unionF F L ⊆ unionF F R ↔ upperBounds R ⊆ upperBounds L ∧ (L.Nonempty → R.Nonempty) := by
  refine ⟨Option G, fun g => {x | ∀ u ∈ x, u ∈ coupRep g}, fun g h => ?_, fun g => ⟨none, by simp⟩, fun L R => ?_⟩
  · rw [coupRep_faithful g h]
    simp [Set.subset_def, Option.forall]
  · rw [← coupRep_iff]
    simp [Set.subset_def, Option.forall, mem_unionF, Set.Nonempty, and_comm]

theorem possible_nonempty_iff (L R : Set G) :
    (∃ (U : Type u) (F : G → Set U), Faithful F ∧ (∀ g, (F g).Nonempty) ∧ unionF F L ⊆ unionF F R) ↔
      upperBounds R ⊆ upperBounds L ∧ (L.Nonempty → R.Nonempty) := by
  refine ⟨fun ⟨U, F, hF, hn, h⟩ => ⟨(possible_iff L R).1 ⟨U, F, hF, h⟩, fun ⟨g, hg⟩ => ?_⟩, fun h => ?_⟩
  · obtain ⟨x, hx⟩ := hn g
    obtain ⟨r, hr, -⟩ := mem_unionF.1 (h (mem_unionF.2 ⟨g, hg, hx⟩))
    exact ⟨r, hr⟩
  · obtain ⟨U, F, hF, hn, hd⟩ := exists_nonempty_decider (G := G)
    exact ⟨U, F, hF, hn, (hd L R).2 h⟩

/-! ## Classes closed under sums -/

theorem necessity_decider_of_sum_closed [Finite G] (K : ∀ U : Type u, (G → Set U) → Prop)
    (hK : ∀ U₁ U₂ F₁ F₂, K U₁ F₁ → K U₂ F₂ → K (U₁ ⊕ U₂) (sumRep F₁ F₂)) (hne : ∃ U F, K U F) :
    ∃ U F, K U F ∧ ∀ L R, unionF F L ⊆ unionF F R ↔ ∀ V F', K V F' → unionF F' L ⊆ unionF F' R := by
  let S : Set (Set G × Set G) := {ψ | ∃ V F', K V F' ∧ ¬ unionF F' ψ.1 ⊆ unionF F' ψ.2}
  have hS : S.Finite := Set.toFinite S
  obtain ⟨U, F, hF, h⟩ : ∃ U F, K U F ∧ ∀ ψ ∈ S, ¬ unionF F ψ.1 ⊆ unionF F ψ.2 := by
    rcases S.eq_empty_or_nonempty with h0 | h0
    · obtain ⟨U, F, hF⟩ := hne
      exact ⟨U, F, hF, by simp [h0]⟩
    · obtain ⟨U, F, hF, -, h⟩ := (joint_negations_iff_of_sum_closed K hK ∅ hS.toFinset
        (hS.toFinset_nonempty.2 h0)).2 fun ψ hψ => by
          obtain ⟨V, F', hF', hn⟩ := hS.mem_toFinset.1 hψ
          exact ⟨V, F', hF', by simp, hn⟩
      exact ⟨U, F, hF, fun ψ hψ => h ψ (hS.mem_toFinset.2 hψ)⟩
  exact ⟨U, F, hF, fun L R => ⟨fun hs V F' hF' => by_contra fun hn => h (L, R) ⟨V, F', hF', hn⟩ hs,
    fun H => H U F hF⟩⟩

/-! ## A fixed carrier -/

theorem exists_carrier_deciders {U : Type u} (i : G ↪ U) :
    (∃ F : G → Set U, Faithful F ∧ ∀ L R, unionF F L ⊆ unionF F R ↔ ∀ g ∈ L, ∃ r ∈ R, g ≤ r) ∧
      ∃ F : G → Set U, Faithful F ∧ ∀ L R, unionF F L ⊆ unionF F R ↔ upperBounds R ⊆ upperBounds L := by
  have hu (F : G → Set G) (L : Set G) : unionF (fun g => i '' F g) L = i '' unionF F L := by
    simp [unionF, Set.image_iUnion]
  refine ⟨⟨fun g => i '' downRep g, fun g h => ?_, fun L R => ?_⟩,
    ⟨fun g => i '' coupRep g, fun g h => ?_, fun L R => ?_⟩⟩
  · rw [Set.image_subset_image_iff i.injective, ← downRep_faithful g h]
  · rw [hu, hu, Set.image_subset_image_iff i.injective, downRep_iff]
  · rw [Set.image_subset_image_iff i.injective, ← coupRep_faithful g h]
  · rw [hu, hu, Set.image_subset_image_iff i.injective, coupRep_iff]

private theorem le_choose : ∀ {n m : ℕ}, 0 < m → m < n → n ≤ n.choose m
  | n + 1, m + 1, _, h => by
    have h0 := Nat.choose_pos (by omega : m ≤ n)
    rw [Nat.choose_succ_succ]
    rcases Nat.eq_or_lt_of_le (by omega : m + 1 ≤ n) with rfl | h'
    · simp
    · have := le_choose m.succ_pos h'
      simp only [Nat.succ_eq_add_one] at *
      omega

theorem nonempty_embedding_of_symmetric [Finite G] [Nontrivial G] (hG : ∀ x y : G, x ≤ y → x = y) {U : Type u}
    {F : G → Set U} (hF : Faithful F)
    (hσ : ∀ (σ : Equiv.Perm G) L R, unionF F L ⊆ unionF F R → unionF F (σ '' L) ⊆ unionF F (σ '' R)) :
    Nonempty (G ↪ U) := by
  classical
  have := Fintype.ofFinite G
  let N (x : U) : Finset G := {g | x ∉ F g}
  have key (x g) (hx : x ∈ F g) (σ : Equiv.Perm G) : ∃ y ∈ F (σ g), (N x).map σ.toEmbedding ⊆ N y := by
    by_contra! H
    have := hσ σ⁻¹ {σ g} (σ '' N x) fun y hy => by
      obtain ⟨_, rfl, hy⟩ := mem_unionF.1 hy
      obtain ⟨k, hk, hk'⟩ := Finset.not_subset.1 (H y hy)
      exact mem_unionF.2 ⟨k, by simpa using hk, by simpa [N] using hk'⟩
    obtain ⟨_, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, hxk⟩ := mem_unionF.1 (this (mem_unionF.2 ⟨g, by simp, hx⟩))
    simp [N] at hk hxk
    exact hk hxk
  obtain ⟨g, h, hgh⟩ := exists_pair_ne G
  obtain ⟨x₀, hx₀, hx₀'⟩ := Set.not_subset.1 fun hs => hgh (hG g h ((hF g h).2 hs))
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun A => ∃ x g, x ∈ F g ∧ N x = A) Finset.card ⟨N x₀, by simp; exact ⟨x₀, ⟨g, hx₀⟩, rfl⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, forall_exists_index, and_imp] at hA hmax
  obtain ⟨x, k, hxk, rfl⟩ := hA
  have hpos : 0 < (N x).card :=
    (Finset.card_pos.2 ⟨h, by simpa [N] using hx₀'⟩).trans_le (hmax _ x₀ g hx₀ rfl)
  have hlt : (N x).card < Fintype.card G := Finset.card_lt_univ_of_notMem (x := k) (by simpa [N] using hxk)
  have hall (B : Finset.powersetCard (N x).card (Finset.univ : Finset G)) : ∃ y, N y = B := by
    obtain ⟨B, hB⟩ := B
    have hB := (Finset.mem_powersetCard.1 hB).2
    let e := Finset.equivOfCardEq hB.symm
    obtain ⟨y, hy, hs⟩ := key x k hxk e.extendSubtype
    have hm : (N x).map e.extendSubtype.toEmbedding = B := Finset.eq_of_subset_of_card_le (fun b hb => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hb
      exact e.extendSubtype_mem a ha) (by simp [hB])
    rw [hm] at hs
    exact ⟨y, (Finset.eq_of_subset_of_card_le hs (hB ▸ hmax _ y _ hy rfl)).symm⟩
  choose f hf using hall
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (α := G) (β := Finset.powersetCard (N x).card (Finset.univ : Finset G)) (by simpa using le_choose hpos hlt)
  exact ⟨j.trans ⟨f, fun B C h => Subtype.ext (by rw [← hf B, h, hf C])⟩⟩

private theorem faithful_perm (hG : ∀ x y : G, x ≤ y → x = y) {U : Type u} {F : G → Set U} (hF : Faithful F)
    (σ : Equiv.Perm G) : Faithful fun g => F (σ g) := fun g h => by
  rw [← hF]
  exact ⟨fun hgh => (hG _ _ hgh ▸ le_rfl), fun hgh => (σ.injective (hG _ _ hgh) ▸ le_rfl)⟩

omit [Preorder G] in
private theorem unionF_perm {U : Type u} (F : G → Set U) (σ : Equiv.Perm G) (L : Set G) :
    unionF (fun g => F (σ g)) L = unionF F (σ '' L) := by
  simp only [unionF, Set.biUnion_image]

theorem necessity_decider_carrier_iff [Finite G] [Nontrivial G] (hG : ∀ x y : G, x ≤ y → x = y) {U : Type u} :
    (∃ F : G → Set U, Faithful F ∧ ∀ L R, unionF F L ⊆ unionF F R ↔
      ∀ F' : G → Set U, Faithful F' → unionF F' L ⊆ unionF F' R) ↔ Nonempty (G ↪ U) := by
  refine ⟨fun ⟨F, hF, h⟩ => nonempty_embedding_of_symmetric hG hF fun σ L R hs => ?_, fun ⟨i⟩ => ?_⟩
  · rw [h] at hs ⊢
    intro F' hF'
    simpa only [unionF_perm] using hs _ (faithful_perm hG hF' σ)
  · obtain ⟨F, hF, h⟩ := (exists_carrier_deciders i).1
    exact ⟨F, hF, fun L R => ⟨fun hs F' hF' => (forced_iff L R).2 ((h L R).1 hs) U F' hF', fun H => H F hF⟩⟩

theorem possibility_decider_carrier_iff [Finite G] [Nontrivial G] (hG : ∀ x y : G, x ≤ y → x = y) {U : Type u} :
    (∃ F : G → Set U, Faithful F ∧ ∀ L R, unionF F L ⊆ unionF F R ↔
      ∃ F' : G → Set U, Faithful F' ∧ unionF F' L ⊆ unionF F' R) ↔ Nonempty (G ↪ U) := by
  refine ⟨fun ⟨F, hF, h⟩ => nonempty_embedding_of_symmetric hG hF fun σ L R hs => ?_, fun ⟨i⟩ => ?_⟩
  · refine (h _ _).2 ⟨_, faithful_perm hG hF σ⁻¹, ?_⟩
    simpa only [unionF_perm, ← Set.image_comp, ← Equiv.Perm.coe_mul, inv_mul_cancel, Equiv.Perm.coe_one,
      Set.image_id] using hs
  · obtain ⟨F, hF, h⟩ := (exists_carrier_deciders i).2
    exact ⟨F, hF, fun L R => ⟨fun hs => ⟨F, hF, hs⟩, fun ⟨F', hF', hs⟩ =>
      (h L R).2 ((possible_iff L R).1 ⟨U, F', hF', hs⟩)⟩⟩

/-! ## Bounded fibres -/

theorem necessity_decider_fibre {s : ℕ} (hs : ∀ g : G, (Set.Iic g).encard ≤ s) :
    ∃ (U : Type u) (F : G → Set U), Faithful F ∧ (∀ g, (F g).encard ≤ s) ∧
      ∀ L R, unionF F L ⊆ unionF F R ↔ ∀ (V : Type u) (F' : G → Set V), Faithful F' →
        (∀ g, (F' g).encard ≤ s) → unionF F' L ⊆ unionF F' R :=
  ⟨G, downRep, downRep_faithful, hs, fun L R => ⟨fun h V F' hF' _ => (forced_iff L R).2 ((downRep_iff L R).1 h) V F' hF',
    fun H => H G downRep downRep_faithful hs⟩⟩

theorem subset_union_of_encard_le_two {U : Type u} {F : G → Set U} (hF : Faithful F) {a b g : G} (ha : a ≤ g)
    (hb : b ≤ g) (hab : ¬ a ≤ b) (hba : ¬ b ≤ a) (h : (F g).encard ≤ 2) : F g ⊆ F a ∪ F b := by
  obtain ⟨x, hx, hxb⟩ := Set.not_subset.1 (mt (hF a b).2 hab)
  obtain ⟨y, hy, hya⟩ := Set.not_subset.1 (mt (hF b a).2 hba)
  have hxy : x ≠ y := by rintro rfl; exact hya hx
  rw [← (Set.toFinite {x, y}).eq_of_subset_of_encard_le
    (Set.pair_subset ((hF a g).1 ha hx) ((hF b g).1 hb hy)) (by rwa [Set.encard_pair hxy])]
  rintro z (rfl | rfl)
  exacts [.inl hx, .inr hy]

theorem possibility_decider_fibre_iff [Finite G] (hG : ∀ x y : G, x ≤ y → x = y) {s : ℕ} (hs : 2 ≤ s) :
    (∃ (U : Type u) (F : G → Set U), Faithful F ∧ (∀ g, (F g).encard ≤ s) ∧
      ∀ L R, unionF F L ⊆ unionF F R ↔ ∃ (V : Type u) (F' : G → Set V), Faithful F' ∧
        (∀ g, (F' g).encard ≤ s) ∧ unionF F' L ⊆ unionF F' R) ↔ Nat.card G ≤ s + 1 := by
  classical
  have := Fintype.ofFinite G
  constructor
  · rintro ⟨U, F, hF, hc, h⟩
    have key (g h' k : G) (hgh : g ≠ h') (hgk : g ≠ k) (hhk : h' ≠ k) : F g ⊆ F h' ∪ F k := by
      have := (h {g} {h', k}).2 ⟨Option G, fun x => if x = g then {some h', some k} else if x = h' then
        {some h', none} else if x = k then {some k, none} else {some x}, fun x y => ?_, fun x => ?_, ?_⟩
      · simpa [unionF, Set.biUnion_insert] using this
      · refine ⟨fun hxy => hG x y hxy ▸ subset_rfl, fun hxy => ?_⟩
        suffices x = y from this ▸ le_rfl
        by_contra hne
        dsimp only at hxy
        split_ifs at hxy <;> simp_all [Set.subset_def]
      · refine le_trans ?_ (Nat.cast_le.2 hs)
        dsimp only
        split_ifs <;> first | exact (Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; rfl) | simp
      · simp [unionF, hgh.symm, hgk.symm, hhk.symm, Set.subset_def]
    rcases isEmpty_or_nonempty G with _ | ⟨⟨g⟩⟩
    · simp
    have hx (k : {k // k ≠ g}) : ∃ x ∈ F g, x ∉ F k :=
      Set.not_subset.1 fun hs => k.2 (hG _ _ ((hF g k).2 hs)).symm
    choose f hfg hf using hx
    have hinj : Function.Injective fun k => (⟨f k, hfg k⟩ : F g) := fun k l hkl => by
      by_contra hne
      have hkl : f k = f l := congrArg Subtype.val hkl
      rcases key g k l k.2.symm l.2.symm (fun h => hne (Subtype.ext h)) (hfg k) with h | h
      exacts [hf k h, hf l (hkl ▸ h)]
    have h1 := (ENat.card_le_card_of_injective hinj).trans (hc g)
    simp [Fintype.card_subtype_compl] at h1
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast h1
  · intro hcard
    have hle (g : G) : (coupRep g).encard ≤ s := by
      have : coupRep g ⊆ {g}ᶜ := fun u hu h => hu (h ▸ le_rfl)
      refine (Set.encard_le_encard this).trans ?_
      rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_compl, Finset.card_compl]
      simp only [Set.toFinset_singleton, Finset.card_singleton, ← Nat.card_eq_fintype_card, Nat.cast_le]
      omega
    exact ⟨G, coupRep, coupRep_faithful, hle, fun L R => ⟨fun h => ⟨G, coupRep, coupRep_faithful, hle, h⟩,
      fun ⟨V, F', hF', _, h⟩ => (coupRep_iff L R).2 ((possible_iff L R).1 ⟨V, F', hF', h⟩)⟩⟩

end Cascade.Organization.Containment
