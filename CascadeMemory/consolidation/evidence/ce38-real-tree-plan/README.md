# CE-38: `consolidate.py plan --whole-tree` on the real tree (read-only)

Tools of `ce38/routine` (facts v2 `Dump.lean` from `ce38/facts`), tree as on `ce38/base` (`6cf7df6a`), the lead's
whole-tree build reused from a copy in this worktree's own data directory (nothing written to the lead's). Local,
4 cores, `-j 2`. Wall time 222 s: build 80 s (816 modules, 773 reused, the 6 failures recompiled), dump with the new
facts (1,115 units, 63,993 declarations), families regrouped, engine plan. A second identical call with `--json`:
175 s. No `apply` was run.

What it proposes: **no supported merge**. 444 families touch the tree: 329 settled by ledgers, 115 waiting on the
foundation (merged on a candidate that is not adopted, or asked of the foundation). Left to judgment by the engine:
201 "another name, small or a closed example value", 67 "also in a pinned historical copy", 8 "small shape shared
by unrelated files", 4 "also in pinned material of the tree", 3 recorded as justified differences, 2 "stated over a
copy that is not merged", and 7 newly refused because copy and survivor differ in reducibility (facts v2 `attrs`).

The report a reader receives, verbatim (1,850 characters; the verdict is the last line):

```
Target: the whole tree
Foundation build: portable-b5e28f7f3d028ad4170cb4c30a786ea757ae7ad1a79f95a4065c2f164db3c020 (portable); its results are kept apart from the live account and index
Affected set: 816 file(s) asked for or importing them, 816 with what they import.
  stages: build 816 modules (6 compiled now); dump 1115 units (1071 read now); families regrouped
Coverage of the affected set: excluded 38, failed 1, ok 773; negative controls: 4 fail as expected, 0 compile
  Tree: 811 files (`tree.py status` counts 816: with the 5 maintained file(s) they import)
  Maintained subjects (outside the tree, compiled by every dump): 20 file(s): failed 1, ok 19
  maintained failed  CascadeMemory/bridges/B007Bridge.lean:21: Function expected at IsMinU but this term has type ?m.1 Note: Expecte…  (if kept as it came: negative_controls.json `history`)
  failed  Atlas/lean/1.0.1/BuildIndex.lean:73: no such file or directory (error code: 2) file: W/graph0.txt
  Excluded as declared history, NOT COMPARED (38 file(s); negative_controls.json, `history`): 1 listed and failing: RECOVERIES/gen9-recovery/historical/gen9-final-lean/Cascade.lean; 37 blocked only behind them: RECOVERIES/gen9-recovery/historical/gen9-final-lean/CascadeGen9/Books/I.lean +36 more (--json)
Families touching the set: 444 (settled 329, waits 115)
Supported merges: none.  `apply` would change no file.
  waiting on the foundation: 115 family(ies) (merged on a candidate that is not adopted, or asked of the foundation); their members still stand here
VERDICT incomplete (exit 11): 1 file(s) fail; 1 maintained file(s) outside the tree fail: CascadeMemory/bridges/B007Bridge.lean; 115 family(ies) the engine cannot merge and no ledger has settled (115 wait on the foundation); 4 negative control(s) failing as expected; 38 file(s) excluded as declared history (not compared)
```

The seven pairs refused for reducibility (an `abbrev` against a `def`, all under other names; the check runs before
the size and closed-value rule, which would otherwise have left most of them to judgment as well):
`SchemaBridge.ResidualExample.o₁` → `B003.Refinement.XorAxis.o₁`; `SchemaBridge.ResidualExample.q` →
`Cascade.Observation.Example.q`; `Cascade.Research.B1A04.sig2` → `Cascade.Language.Boundary.sig`;
`SchemaBridge.ResidualExample.s` → `B027.HistoryRecords.Ex5.v`; `CascadeResearch.StateOps.mirrorK` and
`A009.Settle.Uncalibrated.R` → `Organization.Integrated.K₀'`; `B010.CriticComparisons.Chaotic` →
`B3A08.Step.Compose.E2`.

Readability (return 036's complaint): the whole report is 1,850 characters, so the Lab's tail shows all of it; each
list shows a few names and the count of the rest (`--json` has all); the verdict line says why the result is not
`clean` (one failing tree file that needs a data file, one failing maintained bridge, 115 families waiting on the
foundation, controls and declared history). What it does not say in words a newcomer would use: that "no supported
merge" here means the tree's duplicates are already settled by CE-36's ledgers, not that nothing was looked at.
