import CascadeMemory.Inquiry.Acceptance.Tests
import Mathlib.Data.Set.Function
import Mathlib.Logic.Function.Basic

/-!
# Who may grant, toward whom, and what a signature shows

A work can be in breach of several requirements `i`, for instance the clauses of a rule or the consumers it protects,
each relieved only by its own grant.  The first part says when grants suffice, and what distinguishes accepting a
deviation toward `i` from admitting only the cases without it.  The second takes a condition on the authority to
grant and says when a signer is sure to be within it, whether later evidence cures a void grant, and when a signature
shows that a breach was established.
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Acceptance

open Set

section Requirements
variable {α ι : Type*} (J : Set α) (D K : ι → Set α)

/-- Correction is owed under some requirement `i`: the case breaches it (`D i`) and no grant for it (`K i`) covers the
case.  `owed2` is the case of two requirements.  The requirements can also be different duties, such as to correct
and to find out.  An inspection or a referral may discharge the second, which relief from the first does not, so `K i`
holds the cases in which some act discharges `i`, and leaving the work settles everything owed only if each duty passes
its own test (`no_owedAny_iff`). -/
def owedAny (c : α) : Prop := ∃ i, owed (D i) (K i) c

theorem no_owedAny_iff : (∀ c ∈ J, ¬ owedAny D K c) ↔ ∀ i, J ∩ D i ⊆ K i := by
  simp only [owedAny, not_exists, ← no_owed_iff]
  exact ⟨fun h i c hc => h c hc i, fun h c hc i => h i c hc⟩

/-- **One authority can relieve every open case exactly when no open case breaches a requirement outside its
power** `P`. -/
theorem authority_suffices_iff (P : Set ι) :
    (∃ K : ι → Set α, (∀ i ∉ P, K i = ∅) ∧ ∀ c ∈ J, ¬ owedAny D K c) ↔ ∀ i ∉ P, J ∩ D i = ∅ := by
  classical
  simp only [no_owedAny_iff]
  constructor
  · rintro ⟨K, hK, h⟩ i hi
    exact subset_empty_iff.1 (hK i hi ▸ h i)
  · refine fun h => ⟨fun i => if i ∈ P then univ else ∅, fun i hi => if_neg hi, fun i => ?_⟩
    by_cases hi : i ∈ P <;> simp [hi, h]

/-- **Accepting the deviation toward `i` and admitting only the cases that meet `i` leave the same corrections owed
exactly when no open breach of `i` is also owed to another.**  Whether the breach of `i` is established (`J ⊆ D i`)
plays no part. -/
theorem accept_eq_admit_iff [DecidableEq ι] (i : ι) :
    {c ∈ J | owedAny D (Function.update K i univ) c} = {c ∈ J \ D i | owedAny D K c} ↔
      ∀ c ∈ J ∩ D i, ∀ j ≠ i, ¬ owed (D j) (K j) c := by
  have key : ∀ c, owedAny D (Function.update K i univ) c ↔ ∃ j ≠ i, owed (D j) (K j) c := fun c =>
    exists_congr fun j => by by_cases h : j = i <;> simp [h, owed]
  simp only [Set.ext_iff, mem_setOf_eq, key]
  constructor
  · exact fun h c hc j hj ho => ((h c).1 ⟨hc.1, j, hj, ho⟩).1.2 hc.2
  · refine fun h c => ⟨fun ⟨hc, j, hj, ho⟩ => ⟨⟨hc, fun hi => h c ⟨hc, hi⟩ j hj ho⟩, j, ho⟩, ?_⟩
    rintro ⟨⟨hc, hi⟩, j, ho⟩
    exact ⟨hc, j, by rintro rfl; exact hi ho.1, ho⟩

end Requirements

section Validity
variable {α : Type*} (J D K : Set α)

/-- `V J` holds the cases in which a grant signed on open cases `J` is valid.  Signing on `J` is within authority in
every open case.  A signer needs this where acting beyond authority is prohibited; where such an act is merely void,
signing needs nothing and the grant relieves only the cases in `V J`. -/
def WithinAuthority (V : Set α → Set α) (J : Set α) : Prop := J ⊆ V J

/-- Authority conditioned on actual breach, on a breach established when signing, and on a finding `e` entered in the
record.  The first two require an established breach; the third, when some case is open, requires only the entry,
mistaken or not.  Conditioning validity on actual breach costs the grant no relief: `K ∩ D` relieves every open breach
exactly when `K` does, so where acting beyond authority is merely void no finding is needed. -/
theorem withinAuthority_iff :
    (WithinAuthority (fun _ => D) J ↔ J ⊆ D) ∧
    (WithinAuthority (fun J => {_c | J ⊆ D}) J ↔ J ⊆ D) ∧
    (∀ e : Prop, WithinAuthority (fun _ => {_c | e}) J ↔ J = ∅ ∨ e) ∧
    ((∀ c ∈ J, ¬ owed D (K ∩ D) c) ↔ ∀ c ∈ J, ¬ owed D K c) := by
  refine ⟨Iff.rfl, ⟨fun h c hc => h hc hc, fun h _ _ => h⟩, fun e => ?_, by simp [no_owed_iff]⟩
  by_cases he : e <;> simp [WithinAuthority, he, subset_empty_iff]

/-- **Later evidence does not cure a grant that needed an established breach when signed.**  The grant `K` was signed
on `Jt`, and `Js` is open now.  A grant signed afresh is the case `Jt = Js`; a rule of ratification would let
validity depend on `Js`, which is another rule. -/
theorem established_when_signed_iff (Jt Js : Set α) :
    (∀ c ∈ Js, ¬ owed D (K ∩ {_c | Jt ⊆ D}) c) ↔ Js ∩ D ⊆ K ∧ (Js ∩ D = ∅ ∨ Jt ⊆ D) := by
  rw [no_owed_iff, subset_inter_iff]
  by_cases h : Jt ⊆ D <;> simp [h, subset_empty_iff]

/-- **When a signature shows a breach.**  If signers sign whenever the grant covers the open breaches, a signature shows
an established breach only when every case is a breach.  If they obey a rule that asks for an entered finding, where
`e J` says that one is entered when `J` is open, a signature shows an established breach exactly when entered findings
are correct; one mistaken entry defeats the inference.  Under the other two conditions of `withinAuthority_iff`,
obedience alone is enough. -/
theorem signature_shows_breach_iff :
    ((∀ J, J ∩ D ⊆ K → J ⊆ D) ↔ D = univ) ∧
    ∀ e : Set α → Prop, (∀ J, WithinAuthority (fun J => {_c | e J}) J → J ⊆ D) ↔ ∀ J, e J → J ⊆ D := by
  refine ⟨⟨fun h => eq_univ_of_forall fun c => by_contra fun hc => hc (h {c} ?_ rfl), ?_⟩,
    fun e => ⟨fun h J he => h J fun _ _ => he, fun h J hJ c hc => h J (hJ hc) hc⟩⟩
  · rintro _ ⟨rfl, h⟩
    exact (hc h).elim
  · rintro rfl J -
    exact subset_univ J

end Validity

end Cascade.Inquiry.Acceptance
