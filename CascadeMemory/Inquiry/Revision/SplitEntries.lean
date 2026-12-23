import CascadeMemory.Inquiry.Revision.SupplierDependence

/-!
# Splitting an entry into an observation and an identification

An entry that says something of a thing identified by another source can be split into two that together say the
same: an observation that rests on nothing, and an identification that rests on whatever the entry rested on.  Where
grounds are listed with their producers, these are two grounds with different producers: the witness and the
lender.  The cases may be refined, so that the observation has a designation of its own.  While the entry stands, or
once it is itself withdrawn, the split and the whole entry leave the same cases.  When only something it rests on is
withdrawn, they do so exactly when every remaining case is compatible with the observation (`split_withdraw_iff`).
An observation with its own designation passes this test in the example of borrowed testimony; one that shares the
borrowed designation fails it, since it brings the identification back (`BorrowedIdentification.split_testimony`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision

open Cascade.Answer

variable {M X Tok : Type} [DecidableEq Tok]

/-- Entry `t` is split over refined cases, `x` refining `π x`.  Token `some t` is the identification `i` and rests on
what `t` rested on; token `none` is the observation `o` and rests on nothing.  If `t` says `c m (d m)`, with `d m` what is
designated, the observation with its own designation is `o x = c x.1 x.2` over the pairs `x`, with `i x` saying `x.2 = d x.1`. -/
def Inquiry.split (I : Inquiry M Tok) (t : Tok) (π : X → M) (o i : X → Prop) : Inquiry X (Option Tok) where
  base := π ⁻¹' I.base
  content u := u.elim o fun u x => if u = t then i x else I.content u (π x)
  rests u s := ∃ u' s', u = some u' ∧ s = some s' ∧ I.rests u' s'
  active := {u | u.getD t ∈ I.active}

/-- Withdrawing the tokens `W` withdraws the observation too if `t ∈ W`. -/
theorem Inquiry.mem_split_withdraw_fam (I : Inquiry M Tok) {t : Tok} (ht : t ∈ I.active) (π : X → M) (o i : X → Prop)
    (W : Set Tok) (x : X) :
    x ∈ ((I.split t π o i).withdraw {u | u.getD t ∈ W}).fam ↔ π x ∈ I.base ∧ (t ∉ W → o x) ∧
      ∀ u ∈ (I.withdraw W).active, if u = t then i x else I.content u (π x) := by
  have h0 (s : Option Tok) : (I.split t π o i).Depends none s ↔ s = none := by
    refine ⟨fun h => ?_, fun h => h ▸ .refl⟩
    rcases h.cases_head with h | ⟨_, ⟨_, _, h, _⟩, _⟩
    exacts [h.symm, by cases h]
  have h1 (u : Tok) (s : Option Tok) : (I.split t π o i).Depends (some u) s ↔ ∃ s', s = some s' ∧ I.Depends u s' := by
    constructor
    · intro h
      induction h with
      | refl => exact ⟨u, rfl, .refl⟩
      | tail _ hr ih =>
        obtain ⟨a, rfl, ha⟩ := ih
        obtain ⟨_, b, e, rfl, hr⟩ := hr
        cases e; exact ⟨b, rfl, ha.tail hr⟩
    · rintro ⟨s, rfl, h⟩
      exact h.lift some fun a b h => ⟨a, b, rfl, rfl, h⟩
  have a0 : none ∈ ((I.split t π o i).withdraw {u | u.getD t ∈ W}).active ↔ t ∉ W := by
    simp only [withdraw, Set.mem_ofPred_eq, h0, Option.forall]; simp [split, ht]
  have a1 (u : Tok) : some u ∈ ((I.split t π o i).withdraw {u | u.getD t ∈ W}).active ↔ u ∈ (I.withdraw W).active := by
    simp only [withdraw, Set.mem_ofPred_eq, h1, Option.forall]; simp [split]
  simp only [fam, Cascade.Support.fam, Set.mem_ofPred_eq, Option.forall, a0, a1]
  rfl

theorem Inquiry.split_withdraw_iff (I : Inquiry M Tok) {t : Tok} (ht : t ∈ I.active) {π : X → M}
    (hπ : π.Surjective) {o i : X → Prop} (h : ∀ m ∈ I.base, I.content t m ↔ ∃ x, π x = m ∧ o x ∧ i x) (W : Set Tok) :
    π '' ((I.split t π o i).withdraw {u | u.getD t ∈ W}).fam = (I.withdraw W).fam ↔
      t ∈ (I.withdraw W).active ∨ t ∈ W ∨ ∀ m ∈ (I.withdraw W).fam, ∃ x, π x = m ∧ o x := by
  have hfam (m : M) : m ∈ (I.withdraw W).fam ↔ m ∈ I.base ∧ ∀ u ∈ (I.withdraw W).active, I.content u m := Iff.rfl
  simp only [Set.ext_iff, Set.mem_image, I.mem_split_withdraw_fam ht, hfam]
  by_cases hs : t ∈ (I.withdraw W).active
  · have hw : t ∉ W := fun hw => hs.2 t hw .refl
    simp only [hs, true_or, iff_true]
    refine fun m => ⟨?_, fun ⟨hb, hc⟩ => ?_⟩
    · rintro ⟨x, ⟨hb, ho, hc⟩, rfl⟩
      refine ⟨hb, fun u hu => ?_⟩
      by_cases e : u = t
      · subst e; exact (h _ hb).2 ⟨x, rfl, ho hw, by simpa using hc u hu⟩
      · simpa [e] using hc u hu
    · obtain ⟨x, rfl, ho, hi⟩ := (h m hb).1 (hc t hs)
      exact ⟨x, ⟨hb, fun _ => ho, fun u hu => by split_ifs; exacts [hi, hc u hu]⟩, rfl⟩
  · have e (x : X) : (∀ u ∈ (I.withdraw W).active, if u = t then i x else I.content u (π x)) ↔
        ∀ u ∈ (I.withdraw W).active, I.content u (π x) :=
      forall₂_congr fun u hu => by rw [if_neg (by rintro rfl; exact hs hu)]
    simp only [e, hs, false_or]
    constructor
    · refine fun H => or_iff_not_imp_left.2 fun hw m hm => ?_
      obtain ⟨x, ⟨-, ho, -⟩, rfl⟩ := (H m).2 hm
      exact ⟨x, rfl, ho hw⟩
    · refine fun H m => ⟨?_, fun hm => ?_⟩
      · rintro ⟨x, ⟨hb, -, hc⟩, rfl⟩; exact ⟨hb, hc⟩
      · by_cases hw : t ∈ W
        · obtain ⟨x, rfl⟩ := hπ m; exact ⟨x, ⟨hm.1, fun h => absurd hw h, hm.2⟩, rfl⟩
        · obtain ⟨x, rfl, ho⟩ := H.resolve_left hw m hm; exact ⟨x, ⟨hm.1, fun _ => ho, hm.2⟩, rfl⟩

/-- With its own designation `x.2`, the witness's observation agrees with the whole entry after every withdrawal, and once
the lender is withdrawn it still fixes what the witness designated.  Sharing the lender's designation, it answers the
question again. -/
theorem BorrowedIdentification.split_testimony :
    let own := (testimony true).split 1 Prod.fst (fun x : _ × Bool => (if x.2 then x.1.1 else x.1.2.1) = true)
      fun x => x.2 = x.1.2.2
    let shared := (testimony true).split 1 id ((testimony true).content 1) fun m => m.2.2 = true
    (∀ W : Set (Fin 2), Prod.fst '' (own.withdraw {u | u.getD 1 ∈ W}).fam = ((testimony true).withdraw W).fam) ∧
      (∀ x ∈ (own.withdraw {u | u.getD 1 ∈ ({0} : Set (Fin 2))}).fam, x.2 = true) ∧
      Field (shared.withdraw {u | u.getD 1 ∈ ({0} : Set (Fin 2))}).fam passed = {false} := by
  refine ⟨fun W => (Inquiry.split_withdraw_iff _ trivial Prod.fst_surjective ?_ W).2
    (.inr (.inr fun m hm => ⟨(m, true), rfl, hm.1.1⟩)), fun x hx => ?_, ?_⟩
  · rintro ⟨p, q, d⟩ -; simp [testimony]
  · obtain ⟨⟨_, hq⟩, ho, -⟩ := (Inquiry.mem_split_withdraw_fam _ trivial _ _ _ _ _).1 hx
    have := ho (by simp)
    cases h : x.2 <;> simp_all
  · have key (x) := Inquiry.mem_split_withdraw_fam (testimony true) (t := 1) trivial id
      ((testimony true).content 1) (fun m => m.2.2 = true) {0} x
    ext a
    simp only [Cascade.Answer.Field, Set.mem_image, key]
    simp only [Inquiry.withdraw, depends_iff]
    cases a <;> simp [testimony, passed, Fin.forall_fin_two]

end Cascade.Inquiry.Revision
