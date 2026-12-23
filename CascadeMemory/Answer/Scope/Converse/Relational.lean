import CascadeMemory.Answer.Scope.Converse.PremiseFamilies
import CascadeMemory.Answer.Scope.Converse.ConstraintKeeping
import Cascade.Answer.RelationalScope
import Cascade.Answer.SuppliedScope
import CascadeMemory.Answer.Scope.Converse.Instances

open Cascade.Answer.Scope.Converse (ofPoss_possOf_inj possOf possOf_has relationalFamCat)


/-!
# The scope label of a relational report

For relational questions `label_iff` needs no hypothesis that the scope is not `notAnalysed`: an answered relational
question is always analysed (`relational_scope_ne_notAnalysed`).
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
