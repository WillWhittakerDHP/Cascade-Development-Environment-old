import CascadeMemory.Withdrawal.Records.Grounds

/-!
# Records of the exact size

`Nat.clog 2 M` bits are what `M` classes need (`exists_bits_iff`).  Over families that survive every loss of fewer than
`h` sources, `1 ≤ h ≤ d`, every set of `h`-sets is an answer table (`rankTables_eq`), so the table attains the bound of
`record_card_ge`, and a record of that size tells two such families apart only by their tables (`same_state_iff`).
Comparing its state with that of `{∅}` therefore decides whether every `h`-set is survived; when the grounds are the
edges of a graph, that is whether the graph has no vertex cover of size `h`.

Without the promise, for the same `h`, the answers up to rank `h` take more values (`two_pow_lt_tables`).  The proof
adds only the table of the empty family; the lower ranks are freer than that, and at `d = 4`, `h = 2` a computation, not
proved here, gives 114 values against `2 ^ 6`.  When any set may be withdrawn, the minimal grounds are the record: they
are equal exactly when all answers are (`survives_iff_minimals_eq`), and they range over the antichains
(`range_minimals`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Grounds

open Finset

theorem exists_bits_iff {S C : Type*} (f : S → C) [Finite (Set.range f)] {b : ℕ} :
    (∃ r : S → Fin b → Bool, ∀ s s', r s = r s' → f s = f s') ↔ Nat.clog 2 (Nat.card (Set.range f)) ≤ b := by
  have := Fintype.ofFinite (Set.range f)
  rw [Nat.clog_le_iff_le_pow one_lt_two, Nat.card_eq_fintype_card,
    show 2 ^ b = Fintype.card (Fin b → Bool) by simp, ← Function.Embedding.nonempty_iff_card_le]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨fun c => r c.2.choose, fun c c' h => Subtype.ext ?_⟩
    rw [← c.2.choose_spec, ← c'.2.choose_spec]
    exact hr _ _ h
  · rintro ⟨e⟩
    exact ⟨fun s => e ⟨f s, s, rfl⟩, fun s s' h => congrArg Subtype.val (e.injective h)⟩

variable {d : ℕ}

/-- The answers on `h`-sets, as the set of those survived, that at most `m` grounds can give while surviving every loss
of fewer than `h` sources.  Their number is known at the ends (`rankTables_eq`, `rankTables_one`); no formula in
`d`, `h` and `m` is recorded for the values between. -/
def rankTables (d h m : ℕ) : Set (Finset (Finset (Fin d))) :=
  {W | ∃ G, G.card ≤ m ∧ ResilientBelow h G ∧ W = {S ∈ powersetCard h (univ : Finset (Fin d)) | survives G S}}

theorem rank_realize {h : ℕ} (h1 : 1 ≤ h) {W : Finset (Finset (Fin d))} (hW : W ⊆ powersetCard h univ) :
    {S ∈ powersetCard h (univ : Finset (Fin d)) | survives (realize h W) S} = W := by
  ext S
  rw [mem_filter, mem_powersetCard_univ]
  exact ⟨fun h => (realize_rank_eq h1 hW S h.1).1 h.2, fun h =>
    have hS := mem_powersetCard_univ.1 (hW h); ⟨hS, (realize_rank_eq h1 hW S hS).2 h⟩⟩

theorem rankTables_eq {h m : ℕ} (h1 : 1 ≤ h) (hd : h ≤ d) (hm : d.choose h + d.choose (h - 1) ≤ m) :
    rankTables d h m = (powersetCard h (univ : Finset (Fin d))).powerset := by
  ext W
  rw [mem_coe, mem_powerset, rankTables, Set.mem_ofPred_eq]
  refine ⟨fun ⟨G, _, _, e⟩ => e ▸ filter_subset _ _, fun hW => ⟨realize h W, ?_, realize_survives_small hd W,
    (rank_realize h1 hW).symm⟩⟩
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans (le_trans ?_ hm))
  simpa using card_le_card hW

theorem rankTables_one {h : ℕ} (h2 : 2 ≤ h) : rankTables d h 1 = {powersetCard h univ} := by
  have key : ResilientBelow h ({∅} : Finset (Finset (Fin d))) := fun T _ => ⟨∅, by simp, disjoint_empty_left T⟩
  have full : {S ∈ powersetCard h (univ : Finset (Fin d)) | survives {∅} S} = powersetCard h univ :=
    filter_true_of_mem fun S _ => ⟨∅, by simp, disjoint_empty_left S⟩
  ext W
  rw [rankTables, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨G, hG, hr, rfl⟩
    obtain ⟨A, hA, -⟩ := hr ∅ (by simp; omega)
    obtain rfl : G = {A} := (card_le_one_iff_subset_singleton.1 hG |>.elim fun B hB => by
      obtain rfl := mem_singleton.1 (hB hA); exact hB.antisymm (by simpa using hA))
    obtain rfl : A = ∅ := eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨B, hB, hd⟩ := hr {x} (by simp; omega)
      obtain rfl := mem_singleton.1 hB
      exact disjoint_singleton_right.1 hd hx
    exact full
  · rintro rfl
    exact ⟨{∅}, by simp, key, full.symm⟩

theorem same_state_iff {h : ℕ} (h1 : 1 ≤ h) (hd : h ≤ d) {σ : Type*} [Fintype σ]
    (hσ : Fintype.card σ = 2 ^ d.choose h) (r : Finset (Finset (Fin d)) → σ) (ans : σ → Finset (Fin d) → Prop)
    (hans : ∀ G, ResilientBelow h G → ∀ S : Finset (Fin d), S.card = h → (ans (r G) S ↔ survives G S))
    {G G' : Finset (Finset (Fin d))} (hG : ResilientBelow h G) (hG' : ResilientBelow h G') :
    r G = r G' ↔ ∀ S : Finset (Fin d), S.card = h → (survives G S ↔ survives G' S) := by
  have tab {G G'} (hG : ResilientBelow h G) (hG' : ResilientBelow h G') (e : r G = r G') (S : Finset (Fin d))
      (hS : S.card = h) : survives G S ↔ survives G' S := by
    rw [← hans G hG S hS, e, hans G' hG' S hS]
  refine ⟨tab hG hG', fun h' => ?_⟩
  let f : (powersetCard h (univ : Finset (Fin d))).powerset → σ := fun W => r (realize h W)
  have res W := realize_survives_small hd (d := d) W
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun W W' e => Subtype.ext ?_, by rw [Fintype.card_coe, hσ]; simp⟩
    rw [← rank_realize h1 (mem_powerset.1 W.2), ← rank_realize h1 (mem_powerset.1 W'.2)]
    exact filter_congr fun S hS => tab (res _) (res _) e S (mem_powersetCard_univ.1 hS)
  obtain ⟨W, hW⟩ := hf.2 (r G)
  obtain ⟨W', hW'⟩ := hf.2 (r G')
  rw [← hW, ← hW', show W = W' from Subtype.ext ?_]
  rw [← rank_realize h1 (mem_powerset.1 W.2), ← rank_realize h1 (mem_powerset.1 W'.2)]
  refine filter_congr fun S hS => ?_
  have hS := mem_powersetCard_univ.1 hS
  rw [tab (res _) hG hW S hS, tab (res _) hG' hW' S hS, h' S hS]

theorem two_pow_lt_tables {h : ℕ} (h1 : 1 ≤ h) (hd : h ≤ d) :
    2 ^ d.choose h < (univ.image fun G : Finset (Finset (Fin d)) => {S | S.card ≤ h ∧ survives G S}.toFinset).card := by
  let t (G : Finset (Finset (Fin d))) := {S | S.card ≤ h ∧ survives G S}.toFinset
  have hinj : Set.InjOn (fun W => t (realize h W)) (powersetCard h (univ : Finset (Fin d))).powerset := by
    intro W hW W' hW' e
    rw [← rank_realize h1 (mem_powerset.1 hW), ← rank_realize h1 (mem_powerset.1 hW')]
    refine filter_congr fun S hS => ?_
    have hS := (mem_powersetCard_univ.1 hS).le
    simpa [t, hS] using congrArg (S ∈ ·) e
  rw [show 2 ^ d.choose h = (powersetCard h (univ : Finset (Fin d))).powerset.card by simp, ← card_image_of_injOn hinj]
  refine card_lt_card ((ssubset_iff_of_subset fun x hx => ?_).2 ⟨t ∅, mem_image_of_mem t (mem_univ _), fun hx => ?_⟩)
  · obtain ⟨W, -, rfl⟩ := mem_image.1 hx
    exact mem_image_of_mem t (mem_univ _)
  · obtain ⟨W, -, e⟩ := mem_image.1 hx
    have := congrArg (∅ ∈ ·) e
    simp [t, realize_survives_small hd W ∅ (by simp; omega)] at this
    simp [survives] at this

theorem minimals_eq_self {G : Finset (Finset (Fin d))} (h : IsAntichain (· ⊆ ·) (G : Set (Finset (Fin d)))) :
    minimals G = G :=
  filter_true_of_mem fun _ hA _ hB hBA => h.eq hB hA hBA

theorem range_minimals : Set.range (minimals (d := d)) =
    {G : Finset (Finset (Fin d)) | IsAntichain (· ⊆ ·) (G : Set (Finset (Fin d)))} := by
  ext G
  refine ⟨?_, fun h => ⟨G, minimals_eq_self h⟩⟩
  rintro ⟨G, rfl⟩ A hA B hB hne hAB
  exact hne ((mem_filter.1 hB).2 A (mem_filter.1 hA).1 hAB)

theorem survives_iff_minimals_eq {G G' : Finset (Finset (Fin d))} :
    (∀ S, survives G S ↔ survives G' S) ↔ minimals G = minimals G' := by
  refine ⟨fun h => ?_, fun h S => by rw [← survives_minimals G, h, survives_minimals]⟩
  have below {G G' : Finset (Finset (Fin d))} (h : ∀ S, survives G S ↔ survives G' S) {A} (hA : A ∈ G) :
      ∃ B ∈ G', B ⊆ A := by
    obtain ⟨B, hB, hd⟩ := (h (univ \ A)).1 ⟨A, hA, disjoint_sdiff⟩
    exact ⟨B, hB, fun x hx => by_contra fun hn => disjoint_left.1 hd hx (by simpa using hn)⟩
  have sub {G G' : Finset (Finset (Fin d))} (h : ∀ S, survives G S ↔ survives G' S) : minimals G ⊆ minimals G' := by
    intro A hA
    obtain ⟨hAG, hmin⟩ := mem_filter.1 hA
    obtain ⟨B, hB, hBA⟩ := below h hAG
    have min {B} (hB : B ∈ G') (hBA : B ⊆ A) : B = A := by
      obtain ⟨C, hC, hCB⟩ := below (fun S => (h S).symm) hB
      exact hBA.antisymm (hmin C hC (hCB.trans hBA) ▸ hCB)
    exact mem_filter.2 ⟨min hB hBA ▸ hB, fun C hC => min hC⟩
  exact (sub h).antisymm (sub fun S => (h S).symm)

theorem antichains_card_le {σ : Type*} [Finite σ] (r : Finset (Finset (Fin d)) → σ) (ans : σ → Finset (Fin d) → Prop)
    (hans : ∀ G S, ans (r G) S ↔ survives G S) :
    Nat.card {G : Finset (Finset (Fin d)) // IsAntichain (· ⊆ ·) (G : Set (Finset (Fin d)))} ≤ Nat.card σ :=
  Nat.card_le_card_of_injective (fun G => r G) fun G G' e => Subtype.ext <| by
    rw [← minimals_eq_self G.2, ← minimals_eq_self G'.2, ← survives_iff_minimals_eq]
    exact fun S => by rw [← hans, ← hans]; exact iff_of_eq (congrArg (ans · S) e)

end Cascade.Withdrawal.Grounds
