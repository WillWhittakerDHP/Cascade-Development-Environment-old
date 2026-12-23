import CascadeMemory.Answer.Scope.Converse.PremiseFamilies
import CascadeMemory.Answer.Scope.Converse.ConstraintKeeping
import Cascade.Answer.RelationalScope
import Cascade.Answer.SuppliedScope
import CascadeMemory.Answer.Scope.Converse.Instances

open Cascade.Answer.Scope.Converse (ofPoss_possOf_inj possOf possOf_has relationalFamCat)


/-!
# B1-A06 (formalizer-1) — the relational scope converse, unconditionally

The relational converse was first stated in Research/B1A06/ScopeInstances.lean (lab/b1a06 @ 00b8867f)
under the hypothesis that the report is not `notAnalysed`.  `Cascade.Answer.Scope.Converse.Relational.relational_scope_ne_notAnalysed`
discharges that hypothesis for every relational question, so the conditional statement is not kept:
`relational_label_iff` below is the one statement.

The relational half of `ScopeInstances` (`possOf`, `possOf_has`, `ofPoss_possOf_inj`,
`relationalFamCat`) is imported from `Answer/Scope/Converse/Instances.lean` (it was first copied
here because the lab's checker built only one level of local imports), on top of
`Cascade.Answer.Scope.Converse` (`FamCat`, `label_iff`).  The proof is the one-line combination

  `label_iff relationalFamCat h (fun w => relational_scope_ne_notAnalysed _ a tags w)`.
-/

set_option linter.unusedSectionVars false

namespace Cascade.Answer.Scope.Converse.Relational
open Cascade Cascade.Answer Cascade.Support Converse


/-- **The relational scope label is the location of the supports, with no `notAnalysed` hypothesis**:
for every answered relational question (default policy), the scope is `onlyWarranted`/`warranted` iff
the warranted premises contain a support, `restsOnAdded` iff the unadded premises contain none, and
`dependsOnUnclassified` iff only the unadded ones do. -/
theorem relational_label_iff {a : RelationalAsk} {tags : List Status} {v : Verdict}
    {r : RelationalRoute} (h : Setting.relational.askWith Setting.relational.default a = .answered v r) :
    (((askRelationalScoped a tags).scope = .onlyWarranted ∨ (askRelationalScoped a tags).scope = .warranted) ↔
        relationalFamCat.SuppIn a (warrantedSet tags)) ∧
    ((∃ b, (askRelationalScoped a tags).scope = .restsOnAdded b) ↔
        ¬ relationalFamCat.SuppIn a (unaddedSet tags)) ∧
    ((∃ b, (askRelationalScoped a tags).scope = .dependsOnUnclassified b) ↔
        (¬ relationalFamCat.SuppIn a (warrantedSet tags) ∧ relationalFamCat.SuppIn a (unaddedSet tags))) :=
  label_iff relationalFamCat h
    (fun w => Relational.relational_scope_ne_notAnalysed Setting.relational.default a tags w)

end Cascade.Answer.Scope.Converse.Relational
