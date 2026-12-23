import CascadeMemory.Standin.Representatives.WitnessFamilyLimits

/-!
# When a signed bound or closure answers for its carrier

For signed up-set questions, the signed join-closure of a finite nonempty carrier answers as its signed bound does
(`sjoinClosure_decides`), and both answer as the carrier does exactly when the bound is a member (`sbound_mem_tfae`).
Such a bound survives signed up-set evidence that leaves some member (`sbound_restrict`).

For one carrier and any evidence, the closure answers every up-set question of a preorder exactly when each surviving
case of the closure lies below a surviving member (`sjoinClosure_exact_iff`); the closure itself is described by the
members, coordinate by coordinate (`mem_sjoinClosure_iff`).  A question of any shape is answered exactly by the
closure of every carrier exactly when the cases failing it are signed-join-closed (`forall_sjoinClosure_exact_iff`).
Open: for one carrier and a class of questions that is not all the up-sets of a preorder, a condition simpler than
checking each question against the cases of the closure.
-/

set_option autoImplicit false

namespace Cascade.Standin.Representatives.WitnessFamilies

open Set
open Cascade.Representatives (Poss Decides)

variable {ι : Type*} {α : ι → Type*} [∀ i, LinearOrder (α i)] {σ : ι → Bool}

/-- The least signed-join-closed set containing `G`. -/
def sjoinClosure (σ : ι → Bool) (G : Set (∀ i, α i)) : Set (∀ i, α i) :=
  ⋂₀ {K | G ⊆ K ∧ SJoinClosed σ K}

theorem subset_sjoinClosure (G : Set (∀ i, α i)) : G ⊆ sjoinClosure σ G :=
  fun _ hx _ hK => hK.1 hx

theorem sjoinClosed_sjoinClosure (G : Set (∀ i, α i)) : SJoinClosed σ (sjoinClosure σ G) :=
  fun x hx y hy K hK => hK.2 x (hx K hK) y (hy K hK)

/-- For evidence `e`, apply this to the question "in `e`, and `q`". -/
theorem forall_sjoinClosure_exact_iff {Q : Type*} {sat : (∀ i, α i) → Q → Prop} {q : Q} :
    (∀ G : Set (∀ i, α i), Poss sat (sjoinClosure σ G) q ↔ Poss sat G q) ↔
      SJoinClosed σ {x | ¬ sat x q} := by
  constructor
  · intro h x hx y hy hq
    obtain ⟨z, rfl | rfl, hz⟩ := (h {x, y}).1 ⟨_, sjoinClosed_sjoinClosure _ x
      (subset_sjoinClosure _ (by simp)) y (subset_sjoinClosure _ (by simp)), hq⟩
    exacts [hx hz, hy hz]
  · refine fun h G => ⟨fun ⟨x, hx, hq⟩ => ?_, Poss.mono (subset_sjoinClosure G)⟩
    by_contra hG
    exact hx {x | ¬ sat x q} ⟨fun y hy hyq => hG ⟨y, hy, hyq⟩, h⟩ hq

theorem sle_refl (x : ∀ i, α i) : sle σ x x := fun i => by unfold cle; split_ifs <;> exact le_rfl

/-- `r = sle σ` gives the signed up-sets, and `e = univ` the case without evidence. -/
theorem sjoinClosure_exact_iff {r : (∀ i, α i) → (∀ i, α i) → Prop} (hr : ∀ x, r x x)
    (ht : ∀ {x y z}, r x y → r y z → r x z) (G e : Set (∀ i, α i)) :
    Same (fun x (U : Set (∀ i, α i)) => x ∈ U) {U | ∀ x y, r x y → x ∈ U → y ∈ U}
      (sjoinClosure σ G ∩ e) (G ∩ e) ↔ ∀ x ∈ sjoinClosure σ G ∩ e, ∃ g ∈ G ∩ e, r x g :=
  ⟨fun h x hx => (h {y | r x y} fun _ _ hxy hz => ht hz hxy).1 ⟨x, hx, hr x⟩,
    fun h _ hU => ⟨fun ⟨x, hx, hq⟩ => let ⟨g, hg, hb⟩ := h x hx; ⟨g, hg, hU _ _ hb hq⟩,
      Poss.mono (inter_subset_inter_left _ (subset_sjoinClosure G))⟩⟩

theorem sle_antisymm {x y : ∀ i, α i} (h : sle σ x y) (h' : sle σ y x) : x = y := by
  funext i
  have a := h i; have b := h' i
  unfold cle at a b
  split_ifs at a b
  exacts [le_antisymm a b, le_antisymm b a]

theorem sbound_le {G : Finset (∀ i, α i)} (h : G.Nonempty) {g : ∀ i, α i}
    (hg : ∀ x ∈ G, sle σ x g) : sle σ (sbound σ G h) g := by
  intro i
  have hi := fun x hx => hg x hx i
  unfold cle at hi ⊢
  unfold sbound
  split_ifs at hi ⊢
  exacts [Finset.sup'_le _ _ hi, Finset.le_inf' _ _ hi]

theorem sjoinClosed_setOf_sle (b : ∀ i, α i) : SJoinClosed σ {x | sle σ x b} := by
  intro x hx y hy i
  have a := hx i; have b := hy i
  unfold cle at a b ⊢
  unfold sjoin cmax
  split_ifs at a b ⊢
  exacts [max_le a b, le_min a b]

theorem mem_sjoinClosure_iff [Finite ι] [Nonempty ι] {G : Set (∀ i, α i)} {x : ∀ i, α i} :
    x ∈ sjoinClosure σ G ↔ ∀ i, ∃ g ∈ G, sle σ g x ∧ g i = x i := by
  classical
  constructor
  · refine fun hx => hx {x | ∀ i, ∃ g ∈ G, sle σ g x ∧ g i = x i} ⟨fun g hg i => ⟨g, hg, sle_refl g, rfl⟩, ?_⟩
    intro x hx y hy i
    have h : sjoin σ x y i = x i ∨ sjoin σ x y i = y i := by
      unfold sjoin cmax
      split_ifs
      exacts [max_choice _ _, min_choice _ _]
    rcases h with h | h
    · obtain ⟨g, hg, hl, he⟩ := hx i
      exact ⟨g, hg, sle_trans hl sle_sjoin_left, he.trans h.symm⟩
    · obtain ⟨g, hg, hl, he⟩ := hy i
      exact ⟨g, hg, sle_trans hl sle_sjoin_right, he.trans h.symm⟩
  · intro h K ⟨hGK, hK⟩
    choose g hg hl he using h
    have := Fintype.ofFinite ι
    have hS : ((Finset.univ.image g : Finset _) : Set (∀ i, α i)) ⊆ K ∩ {y | sle σ y x} := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact ⟨hGK (hg i), hl i⟩
    obtain ⟨y, hy, hb⟩ := exists_upper_of_finset σ (Limits.sjoinClosed_inter hK (sjoinClosed_setOf_sle x))
      (hS (Finset.mem_coe.2 (Finset.mem_image_of_mem g (Finset.mem_univ (Classical.arbitrary ι))))) _ hS
    have hxy : sle σ x y := fun i => he i ▸ hb _ (Finset.mem_image_of_mem g (Finset.mem_univ i)) i
    exact sle_antisymm hxy hy.2 ▸ hy.1

theorem sbound_mem_sjoinClosure (G : Finset (∀ i, α i)) (h : G.Nonempty) :
    sbound σ G h ∈ sjoinClosure σ (G : Set (∀ i, α i)) := by
  obtain ⟨g₀, hg₀⟩ := id h
  intro K ⟨hGK, hK⟩
  have hG' : (G : Set (∀ i, α i)) ⊆ K ∩ {x | sle σ x (sbound σ G h)} :=
    fun x hx => ⟨hGK hx, sbound_upper σ G h x hx⟩
  obtain ⟨g, hg, hb⟩ := exists_upper_of_finset σ
    (Limits.sjoinClosed_inter hK (sjoinClosed_setOf_sle _)) (hG' hg₀) G hG'
  exact sle_antisymm (sbound_le h hb) hg.2 ▸ hg.1

theorem sjoinClosure_decides (G : Finset (∀ i, α i)) (h : G.Nonempty) :
    let sat := fun (x : ∀ i, α i) (U : Set (∀ i, α i)) => x ∈ U
    Decides sat (sjoinClosure σ (G : Set (∀ i, α i))) {U | SignedUp σ sat U} (sat (sbound σ G h)) :=
  fun _ hU => ⟨fun ⟨x, hx, hxU⟩ => hU x _ (hx {x | sle σ x (sbound σ G h)}
    ⟨sbound_upper σ G h, sjoinClosed_setOf_sle _⟩) hxU, fun hb => ⟨_, sbound_mem_sjoinClosure G h, hb⟩⟩

theorem sbound_mem_tfae (G : Finset (∀ i, α i)) (h : G.Nonempty) :
    let sat := fun (x : ∀ i, α i) (U : Set (∀ i, α i)) => x ∈ U
    List.TFAE [sbound σ G h ∈ G,
      ∃ g ∈ G, ∀ x ∈ G, sle σ x g,
      Decides sat (G : Set (∀ i, α i)) {U | SignedUp σ sat U} (sat (sbound σ G h)),
      Same sat {U | SignedUp σ sat U} (sjoinClosure σ G) (G : Set (∀ i, α i))] := by
  intro sat
  tfae_have 1 → 2 := fun hb => ⟨_, hb, sbound_upper σ G h⟩
  tfae_have 2 → 1 := fun ⟨g, hg, hb⟩ => sle_antisymm (sbound_le h hb) (sbound_upper σ G h g hg) ▸ hg
  tfae_have 1 → 3 := fun hb U hU => ⟨fun ⟨x, hx, hxU⟩ => hU x _ (sbound_upper σ G h x hx) hxU, fun hq => ⟨_, hb, hq⟩⟩
  tfae_have 3 ↔ 4 := forall₂_congr fun U hU => by rw [sjoinClosure_decides G h U hU]; exact Iff.comm
  tfae_have 3 → 2 := fun hd => by
    obtain ⟨g, hg, hbg⟩ := (hd {y | sle σ (sbound σ G h) y} fun _ _ hxy hx => sle_trans hx hxy).2 (sle_refl _)
    exact ⟨g, hg, fun x hx => sle_trans (sbound_upper σ G h x hx) hbg⟩
  tfae_finish

theorem sbound_restrict {G H : Finset (∀ i, α i)} {e : Set (∀ i, α i)} (hG : G.Nonempty)
    (hb : sbound σ G hG ∈ G) (he : SignedUp σ (fun x (U : Set (∀ i, α i)) => x ∈ U) e)
    (hH : ∀ x, x ∈ H ↔ x ∈ G ∧ x ∈ e) (h : H.Nonempty) : sbound σ H h = sbound σ G hG := by
  obtain ⟨x, hx⟩ := id h
  have hbH := (hH _).2 ⟨hb, he x _ (sbound_upper σ G hG x ((hH x).1 hx).1) ((hH x).1 hx).2⟩
  exact sle_antisymm (sbound_le h fun y hy => sbound_upper σ G hG y ((hH y).1 hy).1)
    (sbound_upper σ H h _ hbH)

/-- The bound can be a member of a carrier that is not signed-join-closed. -/
theorem sbound_mem_not_sjoinClosed :
    let G : Finset (Fin 3 → Bool) := {![true, false, false], ![false, true, false], ![true, true, true]}
    sbound (fun _ => true) G (by decide) ∈ G ∧ ¬ SJoinClosed (fun _ => true) (G : Set (Fin 3 → Bool)) := by
  refine ⟨by decide, fun h => ?_⟩
  have := h ![true, false, false] (by decide) ![false, true, false] (by decide)
  revert this; decide

/-- The bound is outside the carrier, and the up-set evidence "coordinate 1 holds" moves it: the old bound answers
yes to "coordinate 0 holds", and no survivor does. -/
theorem sbound_moves :
    let G : Finset (Fin 2 → Bool) := {![true, false], ![false, true]}
    let H := G.filter (fun x => x 1 = true)
    sbound (fun _ => true) G (by decide) 0 = true ∧ sbound (fun _ => true) H (by decide) = ![false, true] ∧
      ∀ x ∈ H, x 0 = false := by
  decide

end Cascade.Standin.Representatives.WitnessFamilies
