import CascadeMemory.Inquiry.Revision.Acts

/-!
# One state for the acts of an inquiry

The acts of an inquiry operate on one object, its candidates and sourced entries together with the question as now
understood. Putting entries in force restricts the family by their contents (`Inquiry.fam_enforce`): a new report or
law, first given its content. Withdrawing entries, which is also what relaxing a policy that enforced them does, takes
out with them whatever rests on them, and can only enlarge the family (`Inquiry.fam_subset_withdraw`). Upholding an
objection suspends its target alone and leaves what rests on it in force; the family under any statuses of objections
and either policy is that of one suspension (`Inquiry.famObj_eq_suspend`). It too can only enlarge the family
(`Inquiry.fam_subset_suspend`). If the objection is then defeated, enforcing the target gives back the inquiry as it
was (`Inquiry.enforce_suspend`). After a withdrawal, enforcing the withdrawn entries does not bring back what rested
on them. Adding candidates joins to the family those that fit the entries in force (`Inquiry.fam_addCandidates`).
Changing the law or the interpretation by which entries are read, or correcting them, puts one condition in place of
another on the family of the other entries (`Inquiry.fam_reread`), so
`Histories.Edits.ExactConditions.edit_trichotomy` says when it preserves, restricts or reopens. Supplying or changing
the meaning of the question leaves the family and replaces the question.

A report whose source is relied on under a premise is an entry that says "if the source is reliable, then ..." of cases
that carry the source's reliability, and the reliance is a further entry.

`reinterpret Inquiry.perform` runs mixed words of all these acts, so future equivalence applies to them: what must be
kept is the present meaning, and what each meaning needs under the other acts (`fut_reinterpret_iff`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.Inquiry

open Cascade.Family

variable {M Tok : Type}

/-- The entries `W` are given the contents `c`: by a correction, a changed law of reading, or a changed interpretation.
`Inquiry.correct` is the case of one entry. -/
def reread (I : Inquiry M Tok) (W : Set Tok) (c : Tok → M → Prop) : Inquiry M Tok :=
  { I with content := fun t m => (t ∈ W → c t m) ∧ (t ∉ W → I.content t m) }

/-- The entries `T` are put in force as well. -/
def enforce (I : Inquiry M Tok) (T : Set Tok) : Inquiry M Tok := { I with active := I.active ∪ T }

/-- The entries `T` are out of force, and what rests on them is not. -/
def suspend (I : Inquiry M Tok) (T : Set Tok) : Inquiry M Tok := { I with active := I.active \ T }

/-- The acts other than those on the question. -/
inductive Act (M Tok : Type)
  | enforce (T : Set Tok)
  | withdraw (W : Set Tok)
  | suspend (T : Set Tok)
  | reread (W : Set Tok) (c : Tok → M → Prop)
  | addCandidates (N : Set M)

def perform (I : Inquiry M Tok) : Act M Tok → Inquiry M Tok
  | .enforce T => I.enforce T
  | .withdraw W => I.withdraw W
  | .suspend T => I.suspend T
  | .reread W c => I.reread W c
  | .addCandidates N => { I with base := I.base ∪ N }

theorem fam_enforce (I : Inquiry M Tok) (T : Set Tok) :
    (I.enforce T).fam = restrict I.fam fun m => ∀ t ∈ T, I.content t m :=
  Set.ext fun _ => (and_congr_right fun _ => Set.forall_mem_union).trans and_assoc.symm

theorem fam_subset_withdraw (I : Inquiry M Tok) (W : Set Tok) : I.fam ⊆ (I.withdraw W).fam :=
  Support.fam_anti fun _ h => h.1

theorem fam_subset_suspend (I : Inquiry M Tok) (T : Set Tok) : I.fam ⊆ (I.suspend T).fam :=
  Support.fam_anti Set.diff_subset

theorem famObj_eq_suspend (I : Inquiry M Tok) (obj : Tok → Status) (skeptical : Bool) :
    famObj I obj skeptical = (I.suspend {t | ¬ keeps skeptical (obj t)}).fam := by
  simp only [famObj, fam, suspend, Set.diff_eq, Set.compl_ofPred, not_not]; rfl

theorem enforce_suspend (I : Inquiry M Tok) {T : Set Tok} (h : T ⊆ I.active) : (I.suspend T).enforce T = I := by
  simp only [enforce, suspend, Set.diff_union_of_subset h]

theorem fam_addCandidates (I : Inquiry M Tok) (N : Set M) :
    { I with base := I.base ∪ N }.fam = I.fam ∪ { I with base := N }.fam :=
  Set.ext fun _ => or_and_right

theorem fam_reread (I : Inquiry M Tok) (W : Set Tok) (c : Tok → M → Prop) :
    let others := (I.suspend W).fam
    I.fam = restrict others (fun m => ∀ t ∈ I.active ∩ W, I.content t m) ∧
      (I.reread W c).fam = restrict others (fun m => ∀ t ∈ I.active ∩ W, c t m) := by
  constructor <;> ext m <;>
    simp only [fam, Support.fam, reread, suspend, restrict, Set.mem_ofPred_eq, Set.mem_diff, Set.mem_inter_iff,
      and_assoc] <;>
    refine and_congr_right fun _ => ?_ <;> rw [← forall_and] <;> refine forall_congr' fun t => ?_ <;> tauto

end Cascade.Inquiry.Revision.Inquiry
