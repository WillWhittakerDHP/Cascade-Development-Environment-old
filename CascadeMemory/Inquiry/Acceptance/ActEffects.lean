import CascadeMemory.Inquiry.Acceptance.Tests
import Mathlib.Logic.Function.DependsOn

/-!
# What an act of acceptance changes, and which acts are interchangeable

An acceptance may relieve the duty to correct, meet a rule that reads "or an approved alternative", or change the
rule (`relief_alternative_amendment`).  The first two leave the same corrections owed and differ in whether the work
complies, so withdrawing them differs too (`compliance_restricts_iff`).  `agreement_settles_iff` says which operations
on a history must be tried before two acts that always agreed may be called the same.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Acceptance

open Set

/-- Two joints of width 4 under a limit of 3, the first accepted.  Relief: neither complies, and only the second is
still to be corrected.  An approved alternative: the first complies, the second does not.  A limit raised to 4: both
comply. -/
theorem relief_alternative_amendment :
    let width := fun _ : Bool => 4
    let accepted : Set Bool := {true}
    ((∀ t, ¬ width t ≤ 3) ∧ ¬ owed {t | ¬ width t ≤ 3} accepted true ∧ owed {t | ¬ width t ≤ 3} accepted false) ∧
    (comp (width true ≤ 3) (true ∈ accepted) ∧ ¬ comp (width false ≤ 3) (false ∈ accepted)) ∧
    ∀ t, width t ≤ 4 := by
  simp [owed, comp]

/-- **Withdrawing an approval that made work comply is no restriction on what is known of the work.**  Under "the rule
or approved", the pairs of a case and its compliance after withdrawal, over open cases `J'`, are among those before,
over `J`, exactly when `J'` narrows `J` and holds no approved breach.  Under relief, compliance is `c ∉ D` before and
after, and only the correction owed changes (`owed_somewhere_without_grant_iff`). -/
theorem compliance_restricts_iff {α : Type*} (J J' D K : Set α) :
    pairs id J' (fun c => comp (c ∉ D) (c ∈ (∅ : Set α))) ⊆ pairs id J (fun c => comp (c ∉ D) (c ∈ K)) ↔
      J' ⊆ J ∧ J' ∩ (D ∩ K) = ∅ := by
  have key : ∀ c ∈ J', ((c, comp (c ∉ D) (c ∈ (∅ : Set α))) ∈ pairs id J fun c => comp (c ∉ D) (c ∈ K)) ↔
      c ∈ J ∧ c ∉ D ∩ K := fun c _ => by
    simp only [pairs, comp, id, mem_image, Prod.mk.injEq, eq_iff_iff, mem_inter_iff,
      mem_empty_iff_false]
    constructor
    · rintro ⟨c, hc, rfl, e⟩
      exact ⟨hc, by tauto⟩
    · exact fun ⟨hc, e⟩ => ⟨c, hc, rfl, by tauto⟩
  rw [← disjoint_iff_inter_eq_empty, disjoint_left, subset_def (s := J'), ← forall₂_and]
  exact image_subset_iff.trans (forall₂_congr key)

/-- **Which operations tell all acts apart.**  A history has coordinates `i`, and `a s` is what an act yields in the
history `s`.  Acts that read only the coordinates in `C`, and agree in every history got from `s₀` by changing
coordinates in `I`, are the same exactly when no coordinate in `C` outside `I` can vary.

Repeating the work, signing again under another signer, withdrawing, and correcting a reading change four coordinates.
Each is needed if acts read it, as grants by the recorded and by the current reading agree until a correction
(`identification_vs_limit`).  Repeating the work shows whether an act holds for that work alone or for its type.  What
withdrawing an act restores is what the act yields in the history where it is withdrawn, so it needs no coordinate of
its own.

The four are enough only for acts that read nothing else.  Permission, waiver, exception, tolerance, approval,
acceptance and amendment may differ also in what they modify (applicability, the requirement, the duty to correct,
the evidence), in whether they come before or after the work, in the clause they relieve, in their conditions, in
what their authority reads and when, and in whether their validity depends on itself, positively or negatively
(`validity_iff`).  This list is a proposal; the theorem does not settle whether it is complete, or which of the seven
agree in all of it. -/
theorem agreement_settles_iff {ι : Type*} {X : ι → Type*} (s₀ : ∀ i, X i) (C I : Set ι) :
    (∀ a b : (∀ i, X i) → Prop, DependsOn a C → DependsOn b C → EqOn a b {s | ∀ i ∉ I, s i = s₀ i} → a = b) ↔
      ∀ i ∈ C \ I, ∀ x, x = s₀ i := by
  classical
  constructor
  · intro h i hi x
    have := h (fun s => s i = s₀ i) (fun _ => True) (fun s t e => by simp only [e i hi.1]) (fun _ _ _ => rfl)
      fun s hs => eq_true (hs i hi.2)
    simpa using congrFun this (Function.update s₀ i x)
  · intro h a b ha hb hab
    funext s
    have e : ∀ i ∈ C, s i = if i ∈ I then s i else s₀ i := fun i hi => by
      by_cases hI : i ∈ I
      · simp [hI]
      · simp [hI, h i ⟨hi, hI⟩ (s i)]
    rw [ha e, hb e]
    exact hab fun i hi => if_neg hi

end Cascade.Inquiry.Acceptance
