import CascadeMemory.Matching.Assignment
import CascadeMemory.Inherited.A001.MatchingHall
import CascadeMemory.Tooling.SameStatement

/-!
# Matching · the inherited statements, recovered

`Inherited/A001/MatchingHall.lean` is the research proof of commission A001, copied unchanged from the
workspace `a001-incidence`, where it was the only copy.  Each of its results is a theorem of the corpus
(`Matching/Assignment.lean`, whose docstring line `recovers: <declaration> @ <pin>` names the
inherited result; the memory tool reads those lines).  `SameStatement` checks here, in this build,
that the corpus theorem and the inherited one are the same type.  The inherited file calls an
assignment `InjMatching`; the two definitions unfold to the same proposition, which is what lets the
check pass.
-/

namespace Cascade.Matching.Recovers

example : Corpus.SameStatement (@assignment_iff_hall) (@A001.MatchingHall.injMatching_iff_hall) := trivial
example : Corpus.SameStatement (@matching_iff_assignment_card) (@A001.MatchingHall.matching_iff_inj_card) := trivial
example : Corpus.SameStatement (@matching_iff_hall_card) (@A001.MatchingHall.matching_iff_hall_card) := trivial
example : Corpus.SameStatement (@assignment_not_matching) (@A001.MatchingHall.inj_not_matching) := trivial

end Cascade.Matching.Recovers
