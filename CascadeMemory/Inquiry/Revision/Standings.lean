import Cascade.Support

/-!
# The standing of an entry beside its date of admission

An entry may be recorded as observed, reported, established, stipulated or of unknown standing, beside the date at which
it was admitted.  Which standings restrict the cases is supplied, and may differ from one use of the record to another.
All uses, at every cut, are answered by the families that the entries of each single standing leave
(`fam_standings_iff`); the dates of admission alone do not give these.  Changing the standing of an entry is, for a use
that does not count the new standing, its withdrawal, and for one that does, its admission at the old date
(`fam_regrade`).
-/

set_option autoImplicit false

namespace Cascade.Inquiry.Revision.Standings

variable {M E T S : Type} [LE T]

/-- The cases left by the entries admitted by `c` whose standing is in `P`.  Being admitted is not being counted: an
entry whose standing is outside `P` is on record and restricts nothing. -/
def famOf (base : Set M) (content : E → M → Prop) (adm : E → T) (st : E → S) (P : Set S) (c : T) : Set M :=
  Support.fam base content {e | adm e ≤ c ∧ st e ∈ P}

variable {base : Set M} {content : E → M → Prop} {adm : E → T}

theorem fam_standings_iff {E' : Type} {content' : E' → M → Prop} {adm' : E' → T} {st : E → S} {st' : E' → S} :
    (∀ P c, famOf base content adm st P c = famOf base content' adm' st' P c) ↔
      ∀ s c, famOf base content adm st {s} c = famOf base content' adm' st' {s} c := by
  refine ⟨fun h s => h {s}, fun h P c => Set.ext fun m => and_congr_right fun hm => ?_⟩
  have key (s : S) : (∀ e, adm e ≤ c ∧ st e = s → content e m) ↔ ∀ e, adm' e ≤ c ∧ st' e = s → content' e m := by
    simpa [famOf, Support.fam, hm] using Set.ext_iff.1 (h s c) m
  exact ⟨fun H e he => (key _).1 (fun u hu => H u ⟨hu.1, hu.2 ▸ he.2⟩) e ⟨he.1, rfl⟩,
    fun H e he => (key _).2 (fun u hu => H u ⟨hu.1, hu.2 ▸ he.2⟩) e ⟨he.1, rfl⟩⟩

/-- The first set on the right is the family once `e` is withdrawn.  The standing is changed as if it had always been the
new one, so an earlier answer is recomputed; to keep the answer that was given, date the change as well. -/
theorem fam_regrade [DecidableEq E] (st : E → S) (e : E) (s : S) (P : Set S) (c : T) :
    famOf base content adm (Function.update st e s) P c =
      Support.fam base content ({u | adm u ≤ c ∧ st u ∈ P} \ {e}) ∩ {m | adm e ≤ c → s ∈ P → content e m} := by
  ext m
  simp only [famOf, Support.fam, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_diff, Set.mem_singleton_iff,
    Function.update_apply]
  grind

end Cascade.Inquiry.Revision.Standings
