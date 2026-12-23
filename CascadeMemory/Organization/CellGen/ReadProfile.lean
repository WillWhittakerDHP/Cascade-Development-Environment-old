import Organization.CellScope
import Cascade.Examples.Supplied

/-!
# Read-profile invariance over generated classifications

If two specifications have the same perspectives and classes, every candidate bearer is listed in both, the question
reads only class blobs, and the classification predicate `ClassPred` agrees at every relevant key and candidate bearer,
then the semantic answers agree (`readAgree_invariant`); nothing else relates the two classifications.
`Organization.CellGen.Spec.listing_invariant`, where listed bearers keep their classification, is a corollary, and so
is a criterion for changing entries of listed bearers (`fill_invariant`).  In that criterion the clauses for the root
and for the perspective blob are needed only when the tag of the changed class names an existing perspective
(`CellScope.Listing.completion_invariant`).  That no changed entry has its class blob read does not suffice once a
perspective blob is read (`persp_read_changes_answer`).

The finite check is `readProfile`: equal profiles suffice (`readProfile_invariant`) and are not necessary
(`readProfile_not_necessary`).
-/

namespace Cascade.Organization.CellGen.ReadProfile

open Cascade Cascade.Reference _root_.Organization.CellGen

instance classPredDecidable (S : Spec) (X b : Nat) : Decidable (S.ClassPred X b) := by
  unfold Spec.ClassPred; infer_instance

theorem classBlobBound_eq {S S' : Spec} (hnp : S'.np = S.np) (hks : S'.ks = S.ks) :
    S'.classBlobBound = S.classBlobBound := by
  have hK : S'.K = S.K := by simp [Spec.K, hks]
  unfold Spec.classBlobBound; rw [hnp, hK]

theorem holds_agree_of_classPred {S S' : Spec} (hnp : S'.np = S.np) (hks : S'.ks = S.ks)
    {k : Key} (hk : k.whole < S.classBlobBound) {b : Nat} (hb : b ∈ S.bs) (hb' : b ∈ S'.bs)
    (hc : S.ClassPred k.whole b ↔ S'.ClassPred k.whole b) :
    S.org.atoms.holds k b ↔ S'.org.atoms.holds k b := by
  have hk' : k.whole < S'.classBlobBound := by rw [classBlobBound_eq hnp hks]; exact hk
  rw [S.holds_classBlob_iff hk, S'.holds_classBlob_iff hk']
  cases k with
  | constituent X => exact and_congr (iff_of_true hb hb') hc
  | member X => exact and_congr (iff_of_true hb hb') hc
  | inComponent X c => exact Iff.rfl
  | reaches Y ℓ => exact and_congr (iff_of_true hb hb') hc

theorem readAgree_invariant {S S' : Spec} (hnp : S'.np = S.np) (hks : S'.ks = S.ks)
    (I : Input) (q : Question)
    (hb : ∀ b ∈ I.toA.candBearers, b ∈ S.bs)
    (hb' : ∀ b ∈ I.toA.candBearers, b ∈ S'.bs)
    (hk : ∀ k ∈ relevantKeys I.toA q, k.whole < S.classBlobBound)
    (hc : ∀ k ∈ relevantKeys I.toA q, ∀ b ∈ I.toA.candBearers,
      (S.ClassPred k.whole b ↔ S'.ClassPred k.whole b)) :
    semanticAnswer { I with org := S.org } q = semanticAnswer { I with org := S'.org } q := by
  rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq]
  exact semanticAnswerA_congr (fun k hk' b hb'' =>
    holds_agree_of_classPred hnp hks (hk k hk') (hb b hb'') (hb' b hb'') (hc k hk' b hb''))

/-- `Organization.CellGen.Spec.listing_invariant` from `readAgree_invariant`. -/
example {S S' : Spec} (h : Spec.ListingExtension S S') (I : Input) (q : Question)
    (hb : ∀ b ∈ I.toA.candBearers, b ∈ S.bs)
    (hk : ∀ k ∈ relevantKeys I.toA q, k.whole < S.classBlobBound) :
    semanticAnswer { I with org := S.org } q = semanticAnswer { I with org := S'.org } q :=
  readAgree_invariant h.np_eq h.ks_eq I q hb (fun b hb'' => h.listed b (hb b hb'')) hk
    (fun _ _ b hb'' => (h.classPred_iff (hb b hb'')).symm)

/-- `X` is the whole of some relevant key. -/
def Reads (I : Input) (q : Question) (X : Nat) : Prop := ∃ k ∈ relevantKeys I.toA q, k.whole = X

theorem fill_invariant {S S' : Spec} (hnp : S'.np = S.np) (hks : S'.ks = S.ks) (hbs : S'.bs = S.bs)
    (I : Input) (q : Question)
    (hb : ∀ b ∈ I.toA.candBearers, b ∈ S.bs)
    (hk : ∀ k ∈ relevantKeys I.toA q, k.whole < S.classBlobBound)
    (hfill : ∀ k < S.K, ∀ b ∈ I.toA.candBearers, S.cls k b ≠ S'.cls k b →
      ¬ Reads I q (1 + S.np + k) ∧
      (¬ Reads I q 0 ∨
        ∃ k' < S.K, S.ks.getD k' 0 < S.np ∧ S.cls k' b = true ∧ S'.cls k' b = true) ∧
      (¬ Reads I q (1 + S.ks.getD k 0) ∨
        ∃ k' < S.K, S.ks.getD k' 0 = S.ks.getD k 0 ∧ S.cls k' b = true ∧ S'.cls k' b = true)) :
    semanticAnswer { I with org := S.org } q = semanticAnswer { I with org := S'.org } q := by
  have hK : S'.K = S.K := by simp [Spec.K, hks]
  refine readAgree_invariant hnp hks I q hb (fun b h => hbs ▸ hb b h) hk ?_
  intro key hkey b hbc
  have hread : Reads I q key.whole := ⟨key, hkey, rfl⟩
  have hlt := hk key hkey
  unfold Spec.classBlobBound at hlt
  generalize key.whole = X at hread hlt
  unfold Spec.ClassPred
  rw [hnp, hK, hks]
  by_cases h0 : X = 0
  · subst h0
    simp only [ite_true]
    by_cases hall : ∀ k < S.K, S.cls k b = S'.cls k b
    · constructor
      · rintro ⟨k, hk1, hk2, hk3⟩; exact ⟨k, hk1, hk2, (hall k hk1) ▸ hk3⟩
      · rintro ⟨k, hk1, hk2, hk3⟩; exact ⟨k, hk1, hk2, (hall k hk1).symm ▸ hk3⟩
    · push_neg at hall
      obtain ⟨k0, hk0, hne⟩ := hall
      rcases (hfill k0 hk0 b hbc hne).2.1 with hn | ⟨k', hk', hp', h1, h2⟩
      · exact absurd hread hn
      · exact iff_of_true ⟨k', hk', hp', h1⟩ ⟨k', hk', hp', h2⟩
  · simp only [if_neg h0]
    by_cases h1 : X ≤ S.np
    · simp only [if_pos h1]
      by_cases hall : ∀ k < S.K, S.ks.getD k 0 = X - 1 → S.cls k b = S'.cls k b
      · constructor
        · rintro ⟨k, hk1, hk2, hk3⟩; exact ⟨k, hk1, hk2, (hall k hk1 hk2) ▸ hk3⟩
        · rintro ⟨k, hk1, hk2, hk3⟩; exact ⟨k, hk1, hk2, (hall k hk1 hk2).symm ▸ hk3⟩
      · push_neg at hall
        obtain ⟨k0, hk0, hp0, hne⟩ := hall
        have hX : 1 + S.ks.getD k0 0 = X := by omega
        rcases (hfill k0 hk0 b hbc hne).2.2 with hn | ⟨k', hk', hp', h1', h2'⟩
        · exact absurd (hX ▸ hread) hn
        · rw [hp0] at hp'
          exact iff_of_true ⟨k', hk', hp', h1'⟩ ⟨k', hk', hp', h2'⟩
    · simp only [if_neg h1]
      have hk0 : X - 1 - S.np < S.K := by omega
      by_cases hne : S.cls (X - 1 - S.np) b = S'.cls (X - 1 - S.np) b
      · rw [hne]
      · have hX : 1 + S.np + (X - 1 - S.np) = X := by omega
        have hread' : Reads I q (1 + S.np + (X - 1 - S.np)) := by rw [hX]; exact hread
        exact absurd hread' (hfill _ hk0 b hbc hne).1

/-! ## Reading a perspective blob -/

/-- One perspective with two classes (`0`, `1`), bearer `0` listed and in neither class. -/
def T0 : Spec := ⟨1, [0, 0], [0], fun _ _ => false⟩
/-- The same, with class `0` filled for bearer `0`. -/
def T1 : Spec := ⟨1, [0, 0], [0], fun k b => k == 0 && b == 0⟩
/-- One description with the single candidate `0`. -/
def Iw : Input := ⟨1, [[some 0]], T0.org, [], [], [], []⟩

theorem Iw_toA : Iw.toA = Cascade.Examples.Supplied.Ione := rfl

theorem relevantKeys_Iw : relevantKeys Iw.toA Cascade.Examples.Supplied.qExt = [.constituent 1] := by
  decide

theorem answer_of_spec (S : Spec) (hX : 1 < S.classBlobBound) :
    semanticAnswer { Iw with org := S.org } Cascade.Examples.Supplied.qExt =
      .determined (if 0 ∈ S.bs ∧ S.ClassPred 1 0 then .yes else .no) := by
  rw [Organization.Atoms.semanticAnswer_eq]
  show semanticAnswerA S.org.atoms Cascade.Examples.Supplied.Ione _ = _
  rw [Cascade.Examples.Supplied.qExt_semantic]
  have h := S.holds_classBlob_iff (k := .constituent 1) hX 0
  simp only at h
  have h' : S.org.atoms.constituent 1 0 ↔ 0 ∈ S.bs ∧ S.ClassPred 1 0 := h
  by_cases hc : 0 ∈ S.bs ∧ S.ClassPred 1 0
  · rw [if_pos (h'.2 hc), if_pos hc]
  · rw [if_neg (fun h'' => hc (h'.1 h'')), if_neg hc]

theorem persp_read_changes_answer :
    (∀ k b, T0.cls k b ≠ T1.cls k b → k = 0 ∧ b = 0) ∧
    (∀ key ∈ relevantKeys Iw.toA Cascade.Examples.Supplied.qExt, key.whole ≠ 1 + T0.np + 0) ∧
    semanticAnswer { Iw with org := T0.org } Cascade.Examples.Supplied.qExt = .determined .no ∧
    semanticAnswer { Iw with org := T1.org } Cascade.Examples.Supplied.qExt = .determined .yes := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k b h
    simp only [T0, T1, ne_eq] at h
    by_contra hc
    apply h
    by_cases hk : k = 0
    · subst hk; have : b ≠ 0 := fun hb => hc ⟨rfl, hb⟩; simp [this]
    · simp [hk]
  · rw [relevantKeys_Iw]; decide
  · rw [answer_of_spec T0 (by decide)]
    rw [if_neg]
    rintro ⟨-, h⟩
    revert h
    decide
  · rw [answer_of_spec T1 (by decide)]
    rw [if_pos]
    exact ⟨by decide, by decide⟩

/-- The bearer `0` is in class `1` of the one perspective and not in class `0`. -/
def T2 : Spec := ⟨1, [0, 0], [0], fun k b => k == 1 && b == 0⟩
/-- The bearer `0` is in both classes. -/
def T3 : Spec := ⟨1, [0, 0], [0], fun _ b => b == 0⟩

theorem fill_other_class_example :
    semanticAnswer { Iw with org := T2.org } Cascade.Examples.Supplied.qExt =
      semanticAnswer { Iw with org := T3.org } Cascade.Examples.Supplied.qExt := by
  have hcb : Iw.toA.candBearers = [0] := by decide
  refine fill_invariant (S := T2) (S' := T3) rfl rfl rfl Iw Cascade.Examples.Supplied.qExt
    (by rw [hcb]; decide) (by rw [relevantKeys_Iw]; decide) ?_
  intro k hk b hb hne
  rw [hcb] at hb
  simp only [List.mem_singleton] at hb
  subst hb
  have hK : T2.K = 2 := rfl
  rw [hK] at hk
  have hk0 : k = 0 := by
    rcases (show k = 0 ∨ k = 1 by omega) with h | h
    · exact h
    · subst h; exact absurd rfl hne
  subst hk0
  have hr : ∀ X, Reads Iw Cascade.Examples.Supplied.qExt X → X = 1 := by
    rintro X ⟨key, hkey, rfl⟩
    rw [relevantKeys_Iw] at hkey
    simp only [List.mem_singleton] at hkey
    subst hkey; rfl
  refine ⟨fun h => absurd (hr _ h) (by decide), Or.inl (fun h => absurd (hr _ h) (by decide)), ?_⟩
  exact Or.inr ⟨1, by decide, by decide, by decide, by decide⟩

/-! ## The finite read profile -/

/-- The read profile: `ClassPred` at every (relevant key, candidate bearer) pair, in order. -/
def readProfile (S : Spec) (I : Input) (q : Question) : List Bool :=
  ((relevantKeys I.toA q) ×ˢ I.toA.candBearers).map (fun kb => decide (S.ClassPred kb.1.whole kb.2))

theorem classPred_agree_of_readProfile {S S' : Spec} {I : Input} {q : Question}
    (h : readProfile S I q = readProfile S' I q) :
    ∀ k ∈ relevantKeys I.toA q, ∀ b ∈ I.toA.candBearers,
      (S.ClassPred k.whole b ↔ S'.ClassPred k.whole b) := by
  intro k hk b hb
  have := (List.map_inj_left.1 h) (k, b) (List.mem_product.2 ⟨hk, hb⟩)
  simpa using this

theorem readProfile_invariant {S S' : Spec} (hnp : S'.np = S.np) (hks : S'.ks = S.ks)
    (I : Input) (q : Question)
    (hprof : readProfile S I q = readProfile S' I q)
    (hb : ∀ b ∈ I.toA.candBearers, b ∈ S.bs)
    (hb' : ∀ b ∈ I.toA.candBearers, b ∈ S'.bs)
    (hk : ∀ k ∈ relevantKeys I.toA q, k.whole < S.classBlobBound) :
    semanticAnswer { I with org := S.org } q = semanticAnswer { I with org := S'.org } q :=
  readAgree_invariant hnp hks I q hb hb' hk (classPred_agree_of_readProfile hprof)

theorem readProfile_examples :
    readProfile T0 Iw Cascade.Examples.Supplied.qExt = [false] ∧
    readProfile T1 Iw Cascade.Examples.Supplied.qExt = [true] ∧
    readProfile T2 Iw Cascade.Examples.Supplied.qExt = readProfile T3 Iw Cascade.Examples.Supplied.qExt := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- `fill_other_class_example` from the finite check. -/
example :
    semanticAnswer { Iw with org := T2.org } Cascade.Examples.Supplied.qExt =
      semanticAnswer { Iw with org := T3.org } Cascade.Examples.Supplied.qExt :=
  readProfile_invariant (S := T2) (S' := T3) rfl rfl Iw _ readProfile_examples.2.2 (by decide) (by decide)
    (by rw [relevantKeys_Iw]; decide)

/-- A question reading the component atom `inComponent 1 0` of the bearer of `d0`. -/
def qComp : Question := ⟨.tt, .inComponent 1 0 (.d 0)⟩

theorem readProfile_not_necessary :
    readProfile T0 Iw qComp ≠ readProfile T1 Iw qComp ∧
    semanticAnswer { Iw with org := T0.org } qComp = semanticAnswer { Iw with org := T1.org } qComp := by
  refine ⟨by decide, ?_⟩
  rw [Organization.Atoms.semanticAnswer_eq, Organization.Atoms.semanticAnswer_eq]
  exact semanticAnswerA_congr (fun k hk b _ => by
    have hk' : k = .inComponent 1 0 := by
      have : relevantKeys Iw.toA qComp = [.inComponent 1 0] := by decide
      change k ∈ relevantKeys Iw.toA qComp at hk
      rw [this] at hk; simpa using hk
    subst hk'
    exact iff_of_false (T0.not_inComponent 1 0 b) (T1.not_inComponent 1 0 b))

end Cascade.Organization.CellGen.ReadProfile
