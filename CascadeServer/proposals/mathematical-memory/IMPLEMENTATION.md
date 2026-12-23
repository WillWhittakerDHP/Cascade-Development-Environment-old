# Engineering plan: Lean as the sole mathematical source

This is the one operative plan for the remaining engineering commissions. [DESIGN.md](DESIGN.md) says what the destination is and why. [DECISIONS.md](DECISIONS.md) records what Will settled, by number, and is cited here for reasons. [INVENTORY.md](INVENTORY.md) lists the components affected. Where older text anywhere disagrees with this file, this file wins. The Owner's decision of 23 December 2026 against historical thinking ([97–102](DECISIONS.md#no-historical-thinking)) governs every section, completed ones included: a completed step describes what was built, and gives no permission to keep a mechanism that CE-40.6 and CE-40.7 remove.

## How to read this file

Find your commission in the overview, then read only its section. Each section gives the outcome, where it starts, one numbered sequence, what completes it and what it leaves alone. Acceptance criteria sit with the step they test.

Three kinds of number appear, always written differently:

- **CE-38.3** is step 3 of commission CE-38. Steps in one commission run in order where one needs another's output, and concurrently otherwise.
- **Deploy step 50** is a script in `CascadeServer/deploy/`.
- **Stage 8** is a stage of DESIGN §12's consolidation and conversion sequence.

## Overview

| Commission | Outcome | Can start when | State, 22 Dec 2026 |
|---|---|---|---|
| [CE-37](#ce-37--commissions) | Commissions in a store of their own, recoverable without the card store | — | Production cutover done (#489). Remaining: its supporting interfaces |
| [CE-38](#ce-38--one-coherent-corpus) | The comparison engine, the permanent rename and relocation mechanism, and one corpus organized by mathematics | CE-36's final state | Done (see the steps) |
| [CE-39](#ce-39--permanent-mechanisms) | Everything that replaces the cards in ordinary use, plus automatic migration assessment | CE-38's population interface (CE-38.4) | Done, accepted 22 Dec 2026. [Follow-through](#ce-39-follow-through) below |
| [CE-40](#ce-40--transition) | Accounting against 1.0.1, switch and freeze, conversion, verification, removal of the inherited store, and an independent pass that eradicates historical thinking and what produces it | CE-38 and CE-39 complete for the switch; see its steps | Commissioned 22 Dec 2026 ([#538](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/538)). CE-40.1–3 done; conversion (CE-40.4) in progress; amended by the Owner on 23 Dec 2026 |
| [CE-41](#ce-41--edition-machinery) | One mathematical package in `Cascade` and whole-corpus discovery and consolidation in every edition | CE-38, CE-39's events and comparison view, CE-40.2 | Not issued |
| Phase C | Judges the first post-conversion edition | CE-40 complete, CE-41 machinery | Not issued |

### What crosses between commissions

| Interface | Produced by | Needed by |
|---|---|---|
| Registered commission labels, readable by CI (`ci/commission-labels.json`) | CE-37 | CE-38.6 |
| Fresh participant issuance for routed specialists | CE-37 | CE-39.11 |
| Revision identity: repository, commit, tree digest and build | CE-37 | CE-39, CE-41 |
| The comparison engine | CE-38.0 | CE-38.1 onward, CE-39.10–15, CE-40.2, CE-41 |
| One current population and its pattern-search interface | CE-38.4 | CE-39.1 |
| The organized corpus and the foundation's σ plan | CE-38.5 | CE-39.9 (sizes), CE-40.2, CE-41 |
| The shared resolver | CE-39.6 | CE-40.1, CE-40.4 |
| Readiness demonstrated, switch PR prepared | CE-39.16–17 | CE-40.3 |
| Accounting against 1.0.1 | CE-40.2 | CE-41 |
| Conversion and verification complete | CE-40.4–5 | The first post-conversion edition |
| The structural checks against historical thinking | CE-40.7 | Every later commission |

## Rules for every commission

These are stated once here. Each commission section assumes them.

- **Authority.** [ENGINEERING.md §5](../../../ENGINEERING.md#5-standing-authority). Approving a commission authorizes its implementation, verified merges and deployment. Will keeps what §5 lists and what [DECISIONS](DECISIONS.md#what-will-keeps) names: what Cascade asserts, consequential losses, edition adoption and exceptions, activating the edition arrangements, and new financial commitments. Nothing else waits for him.
- **Proportion.** [ENGINEERING.md §2](../../../ENGINEERING.md#2-how-to-work-here): the cost of a precaution matches the realistic risk. Use fixtures and negative controls for each mechanism, and let the real work exercise it. No harness, controlled study or repeated demonstration. Reuse builds and evidence. No model calls in infrastructure that organizes, examines or exposes the mathematics (decision 22).
- **Results** (decision 72). Every operation's result keeps apart whether it ran, what it established and what action is warranted under whose authority. Record inputs, revisions, tool digests, coverage and exclusions with the evidence. Bind plans to their inputs and refuse stale applications. A plan grants no authority. Retry only recoverable execution failures. A completed check that finds incompatibility has succeeded.

  | Release rule 1 | Meaning |
  |---|---|
  | Pass | The check established the expected result. |
  | Skip | Independent, documented grounds exclude the check. An unavailable test cannot justify its own exclusion. |
  | Fail | The expected result was not established. A required check that could not run, timed out or ran out of resources is a failure, with its reason kept. |
  | Owner exception | Only Will may authorize adoption despite an outstanding failure. The failure stays recorded. |

- **No historical thinking** (decisions 97–102). Nothing built or maintained here keeps, produces, serves or advertises earlier mathematical thinking, under any name. A change that adds a durable write, a tool, an index, a route or a population that investigators can reach accounts for it in the structural checks of CE-40.7, or CI refuses it. Engineering evidence stays out of what investigators read.
- **Obsolete procedures.** A PR that replaces a procedure removes the old one, its instructions and its tests. Nothing is reported separately about it.
- **Public by default.** Protect only credentials, third-party rights, and blinded evaluations while they need it (ENGINEERING.md §2).

## CE-37 · Commissions

**Done (19 Dec 2026, #489).** Commission records live in `/srv/cascade-commissions`, sealed with the research archive and checked by the restore drill. The registered labels interface is `ci/commission-labels.json`. Its regeneration must cover the top-level `COMMISSIONS/` directories the corpus actually carries (the gap reported on #489 at 13:44Z).

**Stopped 23 Dec 2026** as a finished commission left open, with no handoff or return owed. Its preservation interfaces are removed by CE-40.6 rather than completed, which also makes the last change to the [backups](#backup-follow-through). Two remainders pass to CE-40 as ordinary work under [ENGINEERING.md §5](../../../ENGINEERING.md#5-standing-authority): fresh participant issuance for routed specialists, and revision identity by repository, commit, tree digest and build.

## CE-38 · One coherent corpus

**Outcome.** One searchable body of research Lean, organized by mathematics, building against adopted 1.0.1, with a permanent way to establish what survives a change. An investigator can find one home for an idea, recover an earlier use through successive changes, and see exactly where that recovery fails.

**Starts from** CE-36's final account on [#461](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/461) and the reconciliation of [#472](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/472). The registered brief says which inherited PRs and branches to evaluate. CE-36's pins:

| Population | Pin | Standing |
|---|---|---|
| Research on 1.0.1 | [#463](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/463) at `31a6243f`, merged to `main` | 769 tree files plus five Corpus imports compiled; 38 history files; 115 families wait on foundation changes |
| Proposed foundation | [Cascade #5](https://github.com/WillWhittakerDHP/Cascade/pull/5) at `75d6f443` | Not a release; no foundation change or adoption in CE-38 |
| Research on the candidate | [#481](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/481) at `f9e4dba5` over #463 | Kept separate as candidate-only work for a future edition |
| Consolidation routine | [#480](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/480) at `10c57802`; fixes at `8a358982` | Evaluate against a real tree before relying on it |

Of 16,958 declarations in the originally compiling population, 14,970 remain on #463. Disappearance from family detection alone does not prove a merge. B007Bridge fails on both foundations. The pinned A001 LiftAlgebra and RegionRoute fail on the candidate. The Gen 9 snapshot and its 37 dependents are history.

**Sequence.** This numbering matches the CE-38 brief's delivery order.

**CE-38.0 · Facts, ownership and the comparison engine** (DESIGN §§12, 14; decisions 52–58, 75, 76, 81). The comparison engine comes first, because relocation verification is that engine restricted to M0 and M1.

- **Ownership before relying on the dump.** Use Lean's positive evidence and source ownership, never a suffix such as `inst`. Scan the integrated tree for auxiliary classifications whose ranges lie outside their parent. Join against pre-merge dumps and deletion mappings to find removed parents. Report candidates and verified duplicates separately, and keep distinct contributions. Recheck the four pairs `B_of_A`, `closed_absent_collapse_B`, `B_determines_A_of_noClosed` and `different_changes_same_later` at `42bdec58`: A01 uses `descB` where A10 uses `flip connects`. Compare source, elaborated references, digests and family formation before diagnosing a missed match. Test definitional equality where relevant.
- **Facts.** Extend `memory.py facts`, CE-36's `Dump.lean` and its canonical digests to record, per declaration:
  - structural digests of statement and definition, with sameness decided by equality under σ, never by pretty-printed signatures;
  - attributes that affect consumers' proofs (`simp`, instance status and priority, reducibility, `ext`);
  - axioms and computability;
  - private declarations and generated auxiliaries, mapped to their parents;
  - complete binders and instance constraints, local structure, transitive defining context under σ and proof grounding, each as a separate observation.
- **Outputs.** Classes M0–M3, unresolved status with its reasons, additions, the composed σ, completeness and coverage. Reconcile each source declaration with its mapped survivor, an intended removal, another demonstrated change or an explicit gap. Never certify a relocation from a same-key intersection. Standalone `migrate.py verify` stays out of relocation certification, and rejects unexplained key loss when it is used without a mapping. Each unresolved reason carries its actual kind (DESIGN §14 routing).
- **Ledger.** One format, with pinned directional recovery witnesses and their full scope. For theorems, verify the application or allowed premise transformation, including where its arguments come from. For definitions, compare aligned bodies and the relevant operations. Compose only checked joins. A failed search proves no inequivalence.
- *Acceptance, on fixtures:*
  - DESIGN §14's composition cases: double rename, merge, rename then restatement, equivalence chain, module split, reuse, workspace spanning changes;
  - the edition A → B → A compares as M0;
  - a structural match proposed and then verified, and an ambiguous match left unresolved;
  - lost computability is M3, an added `Classical.choice` is reported, an attribute change is reported;
  - an extraction failure is unresolved, never preservation or loss;
  - an iff between unrelated proved propositions is rejected as recovery. Instantiation, currying and a valid strengthening in the recovery direction are accepted. A reverse-only weakening, and an equivalence that silently drops `[Nonempty α]`, are rejected;
  - a theorem mentioning a changed definition shows the upstream change despite identical local syntax. A proof-only change affects grounding only. A valid rename beside an unexplained disappearance cannot pass as complete preservation;
  - the Lean and Mathlib boundary (DESIGN §14, Toolchain changes), on tiny paired dependencies covering both Mathlib and Lean core/standard-library ownership:
    - a pin or proof change with axioms fixed is M0 and changes no class;
    - a checked refactor of an external body is reported once with both affected consumers, without cascading M3;
    - an upstream rename with a verified mapping followed by an incompatible type change leaves the broken build unresolved with its diagnostic. A proposed rename alone proves nothing;
    - an external function with unchanged name and type whose result changes from `n + 1` to `n + 2` behind a wrapper gives M3 for that operation, while an unaffected control stays M0;
    - withholding a required observation gives unresolved, explicit coverage and no final number;
  - Release rule 1 on small fixtures, including an independently justified skip, a required check that could not run, and the difference between a check that established incompatibility and one that failed to run.

**CE-38.0 done** ([#509](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/509)): facts v2 (`Dump.lean`: ownership from Lean's own records, attributes from the declaring module's extension entries, name literals and quotation namespaces as references), the comparison engine `compare.py` (M0–M3, unresolved with its kind, σ composed from `ledger/relocations.jsonl`, the decision 72 result shape) with the fixtures above, and the four pairs at `42bdec58`: `descB = flip connects := rfl` both ways, so each pair is M2 with that witness (`CascadeMemory/consolidation/evidence/four-pairs-m2.json`).

**CE-38.1 · Rename and relocation** (DESIGN §12, permanent mechanisms; decisions 11, 12, 44, 45). Extend CE-36's callable routine and `migrate.py` with `rename` and `move`, taking a batch mapping σ, through one planning and execution path. Resolve references from the dump and Lean's `.ilean` data. Verify with the engine under σ. Run the residue check over non-Lean text and write the ledger entry. Lean's own rename request may supply reference sites. It never replaces the verification. Restrict relocation to M0/M1. The tool runs from a Lab workspace through `python_script`.

Before corpus compression resumes, complete these repairs. Keep their evidence in the ordinary operation results.

- **A/B.** Two small namespaces with `Slot`, an authored `Slot.inst`, `Slot.conn`, `Slot.body`, a suffix such as `elim`, and generated components. Check ownership and ranges. Prove recovery under `NoClosed`, and separation of closed from absent without it, before and after migration.
- **C.** Preserve a unique theorem over the merged type. Verify identities under σ, authored destinations and generated children. Reject a deliberately stranded `Slot.inst`, a shadowing alias and a same-structure substitution. Pin removed experiments and their import restrictions in the existing evidence.
- **D.** A failure beside safe work. First demonstrate a copy-only `@[simp]` dependency under the pinned Lean build. Reject attribute mismatches in normal operation. Inject the bad plan in tests to exercise rollback. Keep the trial text and diagnostics, including unused-simp warnings. Verify attribution and dependency reasons, exclude incidental hypothesis names, and keep unrelated safe changes.
- **E.** Record tried inputs even after partial success. Recreate eight unrelated deletions in the failing file beside the other kept edits. No redundant second attempt when resolution and the relevant inputs agree. An unchanged repeat makes zero edits or attempts, reports blocked counts and refreshes verified results. A changed proof, shadowing, instance, engine or build reopens the affected work. Exercise an interrupted resume and a relevant ledger change. Distinguish running from interrupted, include maintained failures in coverage, and keep long report summaries readable.
- **G.** Once, in disposable isolation, replay the old failing render at `42bdec58` with complete diagnostics **before** testing the repaired engine. Capture the unused-simp warning and investigate `PairCoh` and `Maximal`. Compare the fixed result, retained work, remaining blocks and repeat behaviour. Explain unresolved evidence. There is no quota of 74 merges, and historical copies are not restored to the active tree. Scope probes to affected files. Assess cross-workspace compilation costs separately before adding caching.

*Acceptance:*

- the fixture tree passes: rename, swap, namespace move, module move, shadowing by `open`;
- both negative controls are refused: a reference retargeted to a different constant of the same structure, and a dropped declaration;
- **final-name disjointness:** each corpus module and declaration mapped to its final name (`CascadeMemory.` → `Cascade.`) is refused if it collides with a foundation module's or declaration's planned final name, on a fixture of each kind of collision;
- **verified prefix substitution:** a fixture tree carried from `CascadeMemory.…` to `Cascade.…` as an M1 move, with imports, private names and auxiliaries mapped;
- **private and generated declarations:** moving a module that holds private declarations, instances and generated auxiliaries verifies under σ, and a fixture with one private reference retargeted is refused;
- **the foundation's σ plan:** the planned final organization of the foundation is a σ plan, checked by the engine against 1.0.1 without editing the foundation. The Architect's structural tools show the prospective organization of all of Cascade, with planned final names;
- the Lab call path works.

**CE-38.1 done** ([#509](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/509), [#510](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/510) and the CE-38 close-out): `relocate.py` plans, executes and certifies rename, move and set-aside batches through one path, B exactly σ(A) by the engine, with the subjects' references and the residue over non-Lean text; repairs A–E and G are in `consolidate_test.py` (routine, slot, σ and withdrawn-condition tests); the foundation's σ plan is `foundation-plan.json`, checked against 1.0.1 without editing it, and `existing.py organization` shows the planned organization of all of Cascade with planned final names. The Lab call path is tested through the gateway (`consolidation_test`); its live use waits on a deploy and on Will's workspace freeze (#504).

**CE-38.2 · One corpus.** Merge `Corpus/` and `Successor/` with `move` in verified batches recorded in the ledger. Module paths keep the temporary root `CascadeMemory`, and the `Corpus` level goes. Every declaration takes its final name in the `Cascade` namespace (decision 45). **Done** with CE-38.5: one tree under the module root `CascadeMemory`, `Corpus/` and `Successor/` gone, every authored declaration under its final `Cascade.` name except the four scan commands and their four elaboration rules kept by ruling (`relocate.py`, `organize/out/report.json`).

**CE-38.3 · Continue compression** (stages 2–3; decisions 81–84). Continue equivalence and deductive consolidation with the existing engine. Migrate every dependent of a genuine duplicate to one name and remove the redundant copies. Verify the declaration sets against the intended changes, including for ordinary merges. Refuse an unaccounted deletion even when every survivor still compiles with unchanged digests. Use significant differences in proof dependencies as leads to independent arguments worth keeping. Preserve original uses through chains of changes, with any checked instantiation or translation. Generate the migration record from the ledger, builds and verification. Where real work exposes a defect in the mechanism, repair the mechanism; no manual substitute for a supported move. There is no numerical deletion target.

*Acceptance:* the dropped-declaration control is refused for a merge. Following `A_noPersp` through a rename reaches `A False`. `A True` would reintroduce the withdrawn condition and is rejected for that use. **Done:** both controls hold (`consolidate_test.py`, [#510](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/510)). Over the organized tree the routine's whole-tree plan finds 444 families: 330 settled and 114 waiting on foundation changes, with no supported merge left. The three it proposed, the B002 T2/T4 derivations in `Assembly/FieldLocality/TreeCut.lean`, it took back itself because the file's scan refuses a derivation that reaches the adopted theorem; they are independent arguments, kept in `ledger/kept.json`, which now follows relocations. The before/after account (`ACCOUNT.md`) follows the relocations too: 831 to 731 tree files, 31 removed by merges and 5 set apart.

**CE-38.4 · Pattern search and the Loogle question** (stage 3; decision 15). Extend `search_theorems` `pattern` and `related` to the one current population. Compare with Loogle over that same population on about 20–30 representative queries: hypothesis-to-conclusion patterns, constant mentions, subterm patterns, and actual calls from recent commissions. Record recall and latency in a short finding in this directory. Build the self-index on the existing Loogle infrastructure only if pattern search misses what matters. Otherwise drop it. Make the population and comparison interfaces available to CE-39 as they stabilize. **Done:** [PATTERN-SEARCH-FINDING.md](PATTERN-SEARCH-FINDING.md). Over the current population, Loogle finds more than corrected pattern search (pooled recall 0.998 against 0.971 with one index; Loogle reads `?P ?a` as any predicate and lists a constant's definition), and pattern search answers the generic and constant-free queries Loogle cannot. So both are served. Once CE-38 left each name declared once, the whole corpus became one Loogle index served by one process (1,031 modules, 420 MB, 290 s at a 10.3 GiB peak). Deploy step 73 builds it from each deployed commit, and `search_theorems(match="loogle")` serves it. The first version of the finding dropped the self-index on the strength of the three-index cost. That was wrong, and the finding records the correction (22 December 2026). The population and its search interface are in the [consolidation README](../../../CascadeMemory/consolidation/README.md#population-and-search-interface); the query set and re-runnable comparison are [pattern-queries.json](pattern-queries.json) and `CascadeMemory/consolidation/pattern_compare.py`.

**CE-38.5 · Organize by mathematics** (stage 4). Design the organization for the whole body: the corpus's module homes, and the foundation's planned homes in its σ plan. Derive homes from shared constructions, dependencies and separating witnesses, not from commission or card divisions. Rename module paths and namespaces with the mechanism, in verified batches, until none carries a commission, recovery or role label. Leave inherited theorem readings, recovery markers and historical commentary identified for CE-40's conversion. Keep primitive glosses, modelling conventions and proof comments. Run the unused-distinction and shared-witness scans as consolidation leads. Module paths are locations, so later moves need nothing beyond the engine (DESIGN §13). **Done:** six certified batches (ledger `relocations.jsonl`: set-aside, layout, set-aside, σ over 731 modules and 30,900 declarations, set-aside, σ for `BookIIQ`), 745 of 745 modules building on 1.0.1. No module path or namespace carries a commission label; history, inherited copies, bridges and pins keep theirs and are identified for CE-40 (`History/`, `integrity.json` `historical_dirs`).

**CE-38.6 · Integrity** (DESIGN §6; decision 21). `memory.py check` refuses transitive `sorry`, axioms outside `propext`, `Classical.choice` and `Quot.sound`, duplicate homes, final-name collisions, and, once CE-38.5 leaves none, registered commission labels in module paths and namespaces. The check runs on `main` and on pull requests into `main`, and leaves `lab/*` revisions and workspaces alone. Labels come from `ci/commission-labels.json` plus `COMMISSIONS` and `RECOVERIES`. **Done:** all five checks pass on the organized corpus, from a fresh dump and from the checked-in record, and are enforced (`integrity.json`); refused controls in the real checkout: a labelled module path, an edited corpus file against the record, a second file for one module name, and a commission the labels file has not registered. `memory.yml` runs on pull requests into `main` and pushes to it, never on `lab/*`.

*Acceptance:* the check passes on the reorganized corpus. It refuses a rejected dependency on a non-standard axiom. It refuses a fixture with each spelling of a registered ID (hyphenated, compact, lower case, followed by a word). It passes a mathematical name containing the same letters, and a label followed by further digits. A push to `lab/*` alone does not run it. A PR into `main` does.

**Done when** the corpus revision on `main` builds against 1.0.1 under the checks above, and the final account states what changed, what remains unresolved, the search finding, and the interfaces CE-39 can use.

**Out of scope:** subject investigations; new mathematics beyond a necessary replacement, distinction or loss; foundation changes or adoption; the card switch; full conversion; environment renaming; CE-39's infrastructure.

## CE-39 · Permanent mechanisms

**Outcome.** Everything needed to work without cards: whole-corpus facts and status, `Wanted`, digest-keyed reviews, generated views, search, the shared resolver and re-sourced consumers, consolidation in ordinary use, mathematical orientation, and automatic migration assessment. Ends with the readiness demonstration and a prepared switch PR. All of it is mechanical: no model-written readings, embeddings or model calls (decisions 22, 24).

**Starts from** CE-38’s organized corpus and handoff at `67a489fd`, with the subsequent Loogle integration [#517](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/517) at `12427cee`. Use the current verified revision. The later integration supersedes the handoff’s search conclusion. Workspace creation was frozen while it ran ([#504](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/504)), so its live demonstrations on new workspaces are in the follow-through below.

**Sequence.**

**CE-39.1 · One current population** (DESIGN §4; decisions 13, 30). Use CE-38's population and pattern-search interface for the remaining `search_theorems` modes, the sweep, the structural finder and `existing`, from one extraction shared with consolidation. Do not repeat the Loogle comparison. Per-commit experimental Lean serves conversion only and leaves in CE-40.6. Add a population parameter naming a workspace or revision, labelled in results. It reads only what the caller could already read under the commission, participant and exposure rules, and refuses otherwise: naming confers no access. Every answer states its population, coverage limits and currency.

- **Source placement ([#515](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/515)).** Make `sources.py` use the active tree settings and organization for both inclusion and alternates. Replace the test that assumes `Successor/` with a replay and a new input under the current layout. Show that neither path recreates the retired tree.
- **Live search.** Through a fresh client on the deployed gateway, run `search_theorems(match="loogle", query="Cascade.Relational.comp ?R ?S")` and confirm a known corpus hit against the served index and build. Follow a running job to completion. Check coverage, exclusions and currency, and distinguish corpus results from basic library hits or fallback. Investigate the observed cancellation, fix reproducible failures and verify the result. Confirm complementary pattern search on a query Loogle cannot answer. Record evidence with the existing operation results.

**CE-39.2 · Refresh and currency** (DESIGN §6; decisions 14, 29). A server job runs on corpus advance, foundation change, and any change to a generator, extraction tool or configuration they read: incremental build, dump, families, index, sweep, population (`population.py build` for pattern and related search), the corpus Loogle index (reuse deploy step 73 and its cache), landscape and views. Each artifact records the code and configuration digests that produced it. The last coherent edition keeps serving on failure. Every answer carries the `current` stamp, and `lab_status` shows index states. Read current external evidence at query time, or invalidate affected views on store changes. Keep tried withdrawals and their diagnostics in engineering evidence; `existing` reports the present relation and its currency (decision 82; CE-40.6 brings the tool into line). Distinguish unpublished or unindexed inputs from mathematical absence. Document it in `CascadeServer/OPERATIONS.md` and the consolidation README.

- **Loogle refresh.** Check stale, rebuilding and failed states without repeating the benchmark or forcing a full rebuild for testing. Correct step 73’s misleading memory peak ([#518](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/518)). Identify the measured process or scope and units, report unavailable measurements honestly and verify with a small control or the next necessary build. Keep the existing memory limit.

**CE-39.3 · Sweep filters** (decision 15). Exclude compiler-generated declarations everywhere. In the unused-hypothesis kind, consider only explicit `Prop` hypotheses of theorems, never instance-implicit or underscored binders. Set a size floor for repeated constructions. Point `answers_question` at `Wanted`. Read a sample of about thirty leads of each kind before and after, and drop any kind still dominated by noise.

**CE-39.4 · Facts and status over the whole corpus** (DESIGN §9; decision 2). One extraction: roles, kinds, references, digests including glosses, `Wanted` and its computed settlement, proposed partial resolutions, and limit-to-hypothesis matches as leads.

- **Effective attributes ([#515](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/515)).** Test an attribute added then erased in the declaring module, including `attribute [-simp] X`, alongside a retained control. Ensure extracted facts and consolidation decisions reflect Lean’s effective state. Resolve both parts of the issue before closing it.

**CE-39.5 · Evidence stores and views** (DESIGN §§4, 6, 9). Reviews keyed to statement, definition-closure and gloss digests, filed atomically against the expected digests, with a concurrent edit exercised. Conclusions about the world kept in the bank ledger, with no separate store. Generated views with editions and last coherent edition. Ranked word search over names split into words, glosses, docstrings and the constants a statement mentions (decision 24). The Atlas re-keyed to corpus revisions. Statement-only first reads for blind back-translation, withholding comments, glosses, prior judgments, the original claim and leads on every path, with the first reading recorded before staged disclosure (decision 79). Distinguish Library citations of existing declarations, checked bridges, and current and stale assessments (the conjectured proposal goes in CE-40.6). No automatic review queue.

- **C and trial routing.** Register and route Phase C and CT trials to isolated corpus revisions, tested without card editions. A trial never falls back to production.

**CE-39.6 · The shared resolver and re-sourced consumers** (DESIGN §12; decisions 34–38). One resolver for the bank, Library, reviews and Laboratory receipts. It follows name and digest, with source pin and path where needed, through CE-36's mapping and CE-38's ledger. It returns verified identity, checked translation or instance, or unresolved correspondence. It applies to exposure and draw exclusions as well as display. Past citations and validation stay at their original digests, and a rewritten name neither grants validation nor restores independence. Re-source through it: the experimental index's work list, the sweep's open questions (to `Wanted`), bank `claim_record` (declaration name and digest, resolved at read time), Lab registry links and Library records.

- Bind a known claim identity privately at sealing, and resolve it through σ for eligibility without disclosing it. Missing identity cannot certify claim-specific independence. Test exclusion of a witness source across a rename and across another commission. Keep the existing answer-before-unseal protections. Check bank source dependence ([#309](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/309)) before claiming independent coverage.
- Library records cite existing declarations. No new bridge Lean. A bridge that `existing` shows to restate a corpus declaration becomes a reference when its record is next touched, with no sweep commissioned for it (decision 35).
- Nothing instantiates conditional theorems or keeps specialized copies when a `Wanted` is settled. Discharging an unnecessary hypothesis is ordinary consolidation (decision 36).

**CE-39.7 · First-class tools** (DESIGN §12; decision 16). `existing` as a read-only Lab tool. CE-36's routine as one migration tool (read-only plan by default; authorized execution, rename, move and verify), bound to a workspace, commission and participant, writing only in that workspace. Build, dump and index stay server jobs.

*Acceptance F* (decision 84): an existing check gains forbidden modules or declaration prefixes. A fixture transfer passes independently, and fails the boundary check when a direct or indirect forbidden dependency is what makes it compile, with the path reported. Import restrictions are checked separately from transitive constant use.

**CE-39.8 · Point-of-use delivery and opening leads** (DESIGN §5; decisions 17, 31, 77).

- At `lean_check` and `workspace_publish`, match changed declarations against current `existing` and sweep results. Reuse work by revision, scope and access. Bound and rank notices, suppress repeats across both calls, and keep the complete results callable. Test an exact match, a repeat, a stale index, a newly relevant change and a restricted first reading.
- Opening leads for the Architect and the Lexicographer: short, ranked, currency-stamped, by role, from the sweep, families, residuals, the convention and label checks and build status. Deliver them with the dispatch for each genuinely new scope, keyed to commission, participant, scope and index revision. Generate dependency exhibits and coverage from existing views, with no hand-authored Architect data file. Nothing is owed by the recipient.
- Give jurors permitted comparison consequences once, and withhold interpretations and recovery terms during independent work.

*Acceptance:* a fresh dispatch of each of the two specialists, outside blind work and on a real scope, starts with its leads in context, stamped to match `lab_status`. A repeat on the same scope and revision gets only what changed. The tools can actually be called from those dispatches and from a fresh companion, checked against the deployed gateway's tool list and parameters.

**CE-39.9 · Mathematical orientation** (DESIGN §4; decisions 23, 25–28).

- **Measure first.** On the organized corpus, generate both landscape forms and three representative development views, record their sizes, and set the delivered forms and budgets from them. DESIGN's estimates are only starting points.
- **Landscape generator**, compact and extended, from the module tree, whole-corpus facts and primitive glosses, refreshed with the other indexes.
- **Budgeted development view** as the default rendering, with the full rendering and single groups on request.
- **Read-only tools** `landscape` and `development` in the gateway under existing read scopes. `inspect_definition` returns the declaration view. The connector's server instructions name `landscape` first.
- **Delivery without repetition.** The compact landscape goes to each lead at commission start through the opening-leads mechanism, keyed to commission, participant and landscape revision. A later session of the same participant gets only changed developments, or nothing. Dispatched workers don't receive it automatically.
- **Applications** (decisions 32, 33). Record an application against an existing case in the bank ledger through `claim_record`, with the declarations and digests, the premises each requires, the evidence supplied, outstanding conditions and any built-from relationship. A declaration's applications are read by one access-controlled bank query reusing the bank's exposure, draw, reservation, sealing and holdout logic. It withholds what the requester may not see, with a notice, and records exposure for what it shows. Views carry at most counts. The existing draw and review requirements for model adequacy stand.

*Acceptance:*

- Sizes measured and budgets set from them.
- Five ordinary-language questions, written by Will or taken from past briefs, without Cascade's terms. A fresh agent with only the compact landscape and the read-only tools: record whether it found a relevant development and a statement it didn't know of, without loading proofs or searching exhaustively. For some of them, follow a link to another development and explain a consequential connection, qualification or counterexample. Will judges relevance by reading the result. A small CT-02-style question (necessity against sufficiency, citing generated integration consequences) may serve as one of the five.
- A second dispatch of the same participant receives no repeated landscape.
- Changing a generator or configuration value makes affected answers report `current: false` until regenerated artifacts serve.
- Naming a workspace the caller can't read is refused.
- Through the synthetic bank path only, never genuine families: a test family's application is withheld from a requester holding it, shown and recorded as exposure for another, and a renamed declaration's bank entry resolves to its survivor. A family used to construct the result stays ineligible as independent evidence after a rename or merge, even in another commission. A changed meaning or gloss inherits no earlier assessment.

If the questions expose a deficiency, report the specific failure, and investigate organization, ranking, terminology and navigation first. Model-written readings and embeddings need a separate decision.

**CE-39.10 · Integration assessment** (DESIGN §14; decisions 60, 62).

- A required check on pull requests into `main` (`memory.yml`, `research-lean.yml`) runs the engine on head against merge-base, whatever kind of commission opened the PR. It attaches the comparison record and refuses the conditions DESIGN §14 lists. Until activation, the transition gate refuses M2 or M3 changes to adopted declarations outside a candidate (decision 49).
- The server's refresh (CE-39.2) runs the engine after any advance of `main`, foundation or edition change, toolchain change, or tool or configuration change. It publishes the comparison against the last edition and the composed migration evidence.
- Comparison records are keyed by revision pair and tool digests. Residual questions are keyed by declarations and evidence digest, with supersession, staleness and no loops (DESIGN §14).

**CE-39.11 · Routed dispatch** (DESIGN §14; decisions 61, 68–70, 78, 93).

- Each residual question's kind selects a specialist from DESIGN §14's table. A specialist given a question of another kind returns it as a referral. The dispatched specialist gets its own participant ID under the dispatcher's commission and authority ceiling (CE-37).
- The server holds each question's state, so it survives an unavailable dispatch with no further record. It surfaces outstanding questions compactly in `commission_status`, `lab_status` and the PR check, and suppresses repeats for unchanged evidence. Exposure alone creates no assignment.
- A Claude Code hook injects the dispatch instruction and evidence packet at session start and after `workspace_publish`. In an engineering session the same injection names an open commission with no live session. Nothing is added at Stop, and nothing may block a turn or compaction.
- Questions with no active mathematical commission are delivered at the next engineering session's start. No hosted, scheduled or paid invocation.

*Acceptance:* in a fresh Claude Code session on a disposable commission, an eligible question of each kind the engine actually emits leads to the right specialist being dispatched without the investigator asking. A Migration Assistant dispatched from that research commission names an engineering operation as a warranted action rather than performing it. A second session doesn't repeat an answered question. With dispatch impossible, the question stays visible and the edition comparison reports it unresolved. Dormant routes are recorded as unexercised. Live questions are never manufactured for coverage.

**CE-39.12 · Synchronization** (decision 63). `workspace_sync` and revision rebase compose σ from the workspace's pin and present a plan: what is rewritten, what conflicts, which names are reused. They apply it only when the investigator asks, as a verified operation. This takes up [#455](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/455).

*Acceptance:* a workspace pinned before a rename, a merge and a reuse receives a correct plan. Nothing changes until it is applied, and the reused reference is reported, not rewritten.

**CE-39.13 · The comparison against the last edition**, as a generated view refreshed with the other indexes and stamped with the edition tag and revision. It carries classes, σ, coverage, unresolved items and the lower bound or calculated number.

**CE-39.14 · The self-report** (DESIGN §14; decisions 65, 85), generated from comparison records, residual-question states and specialists' labels. It shows items settled mechanically, items that needed a model (dispatched, answered, still open), each question's kind, labelled response and current disposition, independent discovery as a separate flag, and obstruction–remedy pairs that recur with the same settled deterministic remedy, as candidate operations. Show judgments, disputes, reframings and discoveries separately as leads, never scores. Count by question key, and treat missing labels as unknown. Disputed or reframed requirements stay open until settled or shown inapplicable. Challenges to the machinery's premises go to engineering without repeat routing on unchanged evidence.

*Acceptance:* every question in the existing trials is accounted for, and a repeated reproducible remedy appears as a candidate while a repeated judgment does not.

**CE-39.15 · Toolchain events** (decision 64). Reuse the weekly detector (Routine 6) to emit one event per new stable Lean and matching Mathlib pair, instead of running two paths. If it cannot, build a minimal detector. Check a newer pair, a repeat, a release candidate and an unavailable source, and distinguish unknown from unchanged. The trial build (deploy step 50) and the engine produce the comparison at CE-38.0's external boundary. Route only eligible unresolved requirements to the engineering session.

**CE-39.16 · The switch PR** (decisions 6, 92). Prepare one PR that edits the live files (`.claude/`, `GUIDANCE/`, entry points, connector server instructions, `commission_status` text) to describe what was actually built. The drafts formerly in `staged/` were the source material (last present at `7d48bf5d`). Reconcile with specialist tool allowlists, return parsing and hooks. The account-level phase skills stay stubs that read the repository. The PR ([#533](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/533)) waited for CE-40.3 and deletes `staged/`.

- **Current references ([#513](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/513)).** Correct obsolete paths and names in active instructions, examples and tooling documentation as those consumers change. Use the relocation ledger to check references in context. Leave pinned evidence intact. Carry remaining inherited prose and source comments to CE-40.4.

**CE-39.17 · Readiness, demonstrated once** (DESIGN §§6, 7). Regenerate the reference views twice from a clean checkout and compare. Show a hand edit refused, and generated material deleted without loss. Then show the seven readiness criteria in one fresh session working only in the replacement environment. The demonstration stands while its conditions are unchanged.

**Done when** CE-39.17 has passed and the switch PR is ready.

**Out of scope:** activating instructions or freezing cards; stopping card writes; new investigator procedures; specialist procedures attached to leads, orientation or currency.

### CE-39 follow-through

Will accepted CE-39 on 22 December 2026 with its limitations carried forward. Each has one disposition here.

**Settled: do as ordinary engineering, in any session.**

- **Live demonstrations: done** on 22 December at `69962bec` ([#504](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/504), closed with the results). The second end-to-end run passed 127 of 127, and repeated runs add no workspace account. In `cascade-research`, `workspace_sync` planned, assessed and merged the corpus in, after [#537](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/537) let it read the mirror. Acceptance F refused a direct forbidden dependency with its path. Only offline tests cover applying a rewrite to a committed file, the `migrate` operation and acceptance F for an indirect dependency.
- **Regeneration records.** Done in CE-40 (`CascadeMemory/consolidation/README.md`, on `BUILD.json`): equality is `outputs` in `EDITION.json`. Traced: two regenerations give the same dump, families, population and views. The records beside them differed because they held elapsed times and the checkout's absolute path, and the dump's directory names hashed that path. Paths are now relative to the checkout and times stay out of hashed inputs.
- **Abbreviations in the duplicate finder.** Built in CE-40 (`CascadeMemory/consolidation/README.md`, “Facts” and the family list). As settled: add a lead kind to `families.py`, `same_after_unfolding`: a second digest, taken after unfolding reducible Cascade definitions, stored beside the present one and used only to propose candidates. The present digests, which decide preservation, stay as they are. A trial over 8,833 definitions joined 23 groups the present digest keeps apart, 7 of them outside examples, `RFut` with `MeetFut` among them.
- **Shared sources** ([#309](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/309)). The field and the draw's warning exist. A banker tags the seven known families through reviewed label corrections, as Will ruled on 9 December.
- **Toolchain** ([#528](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/528)). A trial build under the existing runbook, when an engineering session next has room. It decides nothing about an edition.

- **Archives of end-to-end slots.** Reuse stops accounts from growing, not storage: each run still leaves about five retired checkouts with their Git directories, by the 13 December inventory's averages (59 MB and 30 MB) near half a gigabyte a run. With 413 GB free this is months away, not urgent. Keep the last few archives of each `e2e-pool-*` slot and delete older ones, after measuring one real run. Research and probe archives stay until CE-40.6.

**Belongs to CE-40.** #513 (old names in prose), #514 with `B007Bridge.lean` (removed: it imported modules that no longer exist, and of its nine statements four are true by definition, one stood in the corpus, and the four that did not are now in `Support/Grounds/Grounds.lean`), the Atlas page's card vocabulary, and what is left of #455, which concerns cards and subjects and becomes moot at CE-40.6. The Atlas wording changed on the `atlas` branch, and its edition of the frozen cards goes in CE-40.6.

**Waits for a foundation change.** #516. #481 is a separate candidate and settles none of it.

**Left visible, nothing to do.** Specialist routes and jury behaviour that no real question has exercised stay marked unexercised.

**Orientation, adopted by Will on 22 December.**

- **The landscape names parts.** Each area is given with the names of its parts (the second level of the module tree) in place of its three most-used constructions, and the wholly adopted areas share one line. `views.py` generates it, with nothing written by hand. In a trial with 60 past commission questions, readers given such a page (5,900 characters) chose the right area among their first three as often as readers of the earlier page (25,700 characters), or somewhat more often, and could also choose the right part. Adding theorem names, or the commissions' own questions, did not help. Constructions, sizes and links are in the extended landscape.
- **Word search reads file headers.** Each file's opening comment is in the index at low weight, and an answer names the best parts of the corpus as well as declarations. On the same questions the home was among the first three parts for 38%, against 25% without the headers, and among the first three parts met in the list of declarations for 35%, against 23%.

## CE-40 · Transition

**Outcome.** Complete accounting against 1.0.1. The switch and freeze together. The mathematics and evidence of every inherited record recovered, with an accountable disposition. Fresh readers show that the mathematics and its capabilities survive without the inherited text. The inherited store removed from the live environment, with nothing in its place. Then an independent pass shows, on the live system, that historical thinking neither reaches an investigator nor is manufactured.

**The objective** (Owner, 23 December 2026): eliminate historical thinking from the investigative environment. A future investigator inherits everything mathematically established without inheriting how earlier investigators thought about it. Separating authoritative mathematics from labelled history is not enough.

**Sequence.**

**CE-40.1 · Dry run of stage 8**, read-only, against an unfrozen snapshot, using the shared resolver. It can run as soon as CE-39.6 exists. It measures the volume and grouping of unmatched material.

**CE-40.2 · Account against 1.0.1** (decisions 58, 59, 95). Classify every declaration of the first comparison's population, or leave it unresolved with its reason, with coverage stated and σ composed from the foundation's σ plan and the corpus ledgers. Count attempted theorem-iff recoveries rejected and locally identical items affected upstream. Prepare no candidate and adopt nothing. This needs CE-38 and CE-39.10–13, not the switch, and CE-41 can begin once it is done.

*Result.* 31,855 declarations: 12,971 M0, 18,050 M1, none M2 or M3, and 834 unresolved, all from four instance names. The number calculated is at least 1.1.0 ([evidence](../../../CascadeMemory/consolidation/evidence/ce40-accounting/README.md)).

**CE-40.3 · Switch and freeze, together** (DESIGN §7; decisions 7, 96). Once Will has commissioned CE-40, CE-39.17 has passed and reversal is verified: merge the switch PR, have the server refuse card writes, tag the memory repository at the frozen head, and let a restore drill at that moment verify the bundle. Freeze subject accounts the same way. There is never a period in which the same mathematics is kept in two places.

*How it is held.* `deploy/files/cards.state` says `frozen`; deploy step 74 makes the service refuse every card write, tags the head `cards-frozen-<head>` on the private memory repository and seals a backup, which the restore drill then checks against that tag. `CascadeMemory/subjects/FROZEN.json` holds the subject accounts' digests, and CI refuses any change to them. Each is reversed by its one file ([RECOVERY](../../RECOVERY.md#frozen-cards-ce-403)): writes resume on the frozen head, and step 74 lists the corpus changes made since. CE-40.4 may still remove a whole subject.

*Done, 23 December 2026.* Frozen on 22 December at `1213d0c4d6e5` with the trial edition at `de3aeb23e1e3`. e2e passed 128 of 128 with every card write refused. The restore drill at the freeze (`backup-20261223T034339Z-227ef2`) restored that head under its tag, and every check passed.

**CE-40.4 · Convert** (DESIGN §12, stages 8–11; decisions 9, 40, 90).

- Finish [#513](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/513) by reviewing remaining comments, old names and the `BookIIQ` rename residue, including redundant opens and empty namespace blocks. Remove references to commissions, records and earlier states. Check affected Lean files after cleanup.
- Reconcile [#514](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/514) against the current tree. Recover what is mathematics in `History/`, `Inherited/`, `bridges/` and the Generation 9 replay source ([#547](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/547)), and remove the rest from the tree. Account for each disposition, retire corresponding `historical_dirs` exceptions as material moves or goes, and rerun the build and label check.
- Run the mechanical stages in full, with no model calls: historical records (no successor, checked against the relation that superseded them); citation resolution through the shared resolver, with verified identity required for tier 0 and ambiguous, missing and multiple targets tested alongside the `A False` example; exact duplicates grouped for one reading; grouping by shared survivors, cited objects, concept terms and the CE-35 map; exposure records for every case an application or case-derived construction uses.
- Apply DESIGN §12's per-part dispositions to cards, subject accounts, relevant objections and inherited Lean commentary, including items no card cites, and changes since the dry run. A matching conclusion never disposes of different mathematics in an argument. Recover definitions, constructions, theorems, useful intermediate results, alternative formulations, limitations, counterexamples, objections that can be stated mathematically, and open questions that can be stated exactly. Keep nothing else: interpretation, motivation, narrative, a preferred or abandoned approach, the reasons for a formulation and the account of a discovery are left behind on purpose, and nothing is manufactured to hold them (decision 98). That covers docstrings and module introductions, examples and names, bank notes, Library records and lists of questions, including any this commission wrote before 23 December. The bank ledger itself is never edited: a note that carries interpretation is withheld from every reading tool, and its exposure record stays in force.
- Inventory historical A, B and RR returns mechanically as a source, including those before `UNCOVERED_SINCE` and those of commissions never stopped. They are raw input. No Archivist pass is owed for them. They are in the commission store, not the card store, and CE-40.6 takes them out of service.
- **Workers.** Run decidable stages on the Lab with persistent JSON manifests per family or batch: pinned inputs, output paths and a validator. Reuse completed work only when its inputs still match. Use economical workers to classify residue by family, checking schema and declaration references against the index. At the start of each family, an independent reader with strong mathematical judgment samples the original material, including parts proposed for elimination, looking for mathematics hidden in informal arguments. If it finds missed content, revisit the affected classifications. Use strong judgment for extraction, formalization and independent fidelity review, with the formalizer's reasoning hidden from the examiner (DESIGN §12, fidelity tiers).
- Convert a few representative families first and use them to check that economical classification is reliable and the method sound, then convert the rest. This is engineering evidence, not a spending checkpoint (decision 90).
- Consequential losses of mathematics or evidence go to Will as grouped decisions (decision 9). Routine choices are not losses, and neither is narrative.
- **Independent check of the new prose.** Readers who wrote none of it examine every comment, docstring, module introduction, bank note and Library record the conversion wrote or changed, for historical thinking in mathematical dress, over a population listed mechanically.

**CE-40.5 · Verify with fresh readers** (decision 41). Reuse the representative old questions and the withdrawal account's shower inquiry. Give a fresh investigator the question and the replacement tools alone. The trial runs before CE-40.6, so the frozen store is still readable on an ordinary connection: the reader's own connection must therefore carry no reader of it, and the trial states which tools it was given. A trial whose reader could reach the inherited cards measures the wrong environment, whatever the reader did. Vary the question, the observation, a ground and the possibilities. Can the reader distinguish retaining some answer from retaining the particular answer, identify independent support after visibility is withdrawn, and say which new observations or simultaneous sources require a changed model? Check the mathematics of `stain-other-explanations` and `stain-variations-not-modelled` against its dispositions. An explicit limit of the model is a valid answer. The trial asks what a reader can establish, distinguish and refute. It never asks the reader to reproduce an earlier interpretation, route or conclusion. Mathematics available before and lost in conversion blocks removal until addressed. Keep expected answers and trial identities out of public materials and briefs.

**CE-40.6 · Remove the inherited store** (DESIGN §7, step 6; decisions 10, 96). Once CE-40.5 passes, and after C and trial routes run on corpus revisions (CE-39.5):

- **The store and its readers.** Remove card tools, views, the `maintained` field and the card indexes; the historical search, the experimental index of past Lean, the card Atlas and its editions; the historical source collections (`History/`, `Inherited/`, `RESEARCH/`, commission trees, subject accounts, recovery and consolidation material nothing current reads); and the inherited workspaces, retired ones included. Delete obsolete code paths, workflows and instructions, closing the open `engineering` issues they make moot. No archive is served in their place. Old public links answer with a short page that says the material has gone and points to the present mathematics.
- **The commission store.** The inherited returns, handoffs and transcripts are here, not in the card store. Replace the live registry with one holding only identities, `continues` links, the questions commissioned, states, participants and exposure. The `continues` identifier stays for exposure and draw exclusions. Seal the old registry, its Git history and its transcripts with the frozen store.
- **What produces historical memory.** Remove openings, reflective returns, handoffs, preservation passes, digests, unread queues, predecessor text in `commission_status`, transcripts and completion reports about mathematics (DESIGN §5). `return_file` goes with them: a specialist sent for a residual question records its label and disposition through a call that takes no text (DESIGN §14). Publishing a mathematical workspace accepts Lean and evidence files, not notes, and no tool shows one commission's free text to another (DESIGN §5).
- **Tools that still carry reasons.** `existing` stops returning withdrawn merges and the ledger's prose. The `why` in the consolidation ledger becomes a structured reason (separating witness, independent proof dependencies, attribute difference) that names declarations. The Library's `conjectured` proposal goes: a correspondence that can be stated is a `Wanted`. Reviews that narrow or fail carry a named ground (DESIGN §9).
- **Past revisions and archives.** Provision workspaces with the current tree only: no past commits, no other branches, and no base or resumed branch outside the commission's own. Refuse `exp:` and `revision:` sources to investigators and specialists, except a revision their brief names. No tool lists or fetches another commission's `lab/*`, `claude/*`, `research/*` or `experimental/*` branch. Remove `shared/historical-archives` and the `archive:` source from service. Refuse `BOOK/` in every reader and leave it out of the foundation mounted in workspaces; the released archive's bytes are unchanged. Engineering can still replay a receipt or application at its pinned commit. Git's branches and history are not rewritten.
- **What is sealed.** The frozen store stays sealed in the off-server backup, for disaster recovery only. Give the commission store an archive kind of its own, so that restoring it unpacks nothing historical. The restore procedure and `apply.sh` no longer clone, start or index the card store or its atlas editions, and a restored host passes CE-40.7's checks before it serves. Archive the private repository `Cascade-Research-Memory`, revoke the server's key to it, and leave no agent session or connector with access; anything only Will's account can remove goes to him as one step.
- **The conversion's evidence.** Once CE-40.7 has verified the dispositions, seal the conversion's private evidence with the frozen store. The resolver keeps one bare map, from old identifier to declaration name and digest, inside the gateway and the bank, for citations, exposure and draw eligibility. No tool displays it.

Record retiring tool names and any successors in INVENTORY for later renaming. The commit that removes step 74 sets `cards=archived` in `deploy/files/cards.state`, or `apply.sh` refuses it while the cards are frozen (RECOVERY, Frozen cards).

**CE-40.7 · Independent eradication pass** (decisions 97–102; the last substantive step). A multi-agent investigation, repair and mechanical verification, after the recovery, the fresh-reader verification and the removals.

*Examinations.* Independent agents with different, overlapping remits. Each uses the lowest responsible model and effort, with strong judgment where meaning has to be classified. Each derives its inventory from the actual system and follows real reading and execution paths.

| Group | Examines |
|---|---|
| A · Entry and guidance | Everything an investigator can meet: README, CLAUDE, AGENTS, phase guidance, skills, launch prompts and templates, orientation, environment instructions, tool descriptions and examples, generated context, default answers and links, followed recursively |
| B · Specialists and dispatch | Every role, dispatch mechanism, assignment, opening, answer format, routine and escalation. This covers the Architect, Lexicographer, Archivist, Migration Assistant, Critics, Librarians, Bankers and all the rest. A responsibility or role with nothing legitimate left is removed. Whether a specialist can fetch earlier thinking for someone else |
| C · Commissions and continuity | The payloads actually delivered to a fresh lead, a continuing one, a replacement lead and a dispatched specialist, through creation, status, stopping, reopening, succession, reviews, queues, journals and automatic injection |
| D · Corpus | The whole live tree and every maintained source: Books, Generation 9 and its replay source, inherited and bridge material, snapshots, old workspaces, commission trees, comments, docstrings, glosses, names and generated documentation |
| E · Search, services and data | The deployed tools, searches, readers, indexes, databases, caches, routes, sites, Library and bank contents, workspace provisioning, Git access, jobs, schedules, backups and restoration, including stale deployed copies |
| F · Production | Working apart from the others: every durable write, automatic output, publication and indexing step through which a new investigation could leave thinking that a different investigator later meets, including maintenance, release, migration, recovery and documentation |
| G · Adversaries | After the repairs, fresh examiners who designed and built none of them, with an ordinary investigator's or specialist's access and no list of known defects, trying to find earlier thinking through realistic work, and challenging the completeness of the other groups' inventories |

The groups challenge one another's conclusions. The lead reconciles them, integrates the repairs at their sources and repeats the affected examinations.

*Mechanical acceptance.* Inventories come from the system: registered and deployed tools, roles and capabilities, reachable guidance, commission and dispatch payloads, stores and indexes, workspace contents and provisioning, indirect and general-purpose access, durable writes, and regeneration, redeployment and restoration paths. Synthetic markers of historical thinking, planted in isolated fixtures, show where practicable that the old mechanisms exposed them and that the corrected ones do not. The fixtures exercise a fresh lead, a replacement lead, continuing work, dispatch, consultation between specialists, search, source reading, commission status and a successor.

*Live demonstration.* A representative investigation runs to completion and what it left behind is inspected. A separate fresh investigation then shows what it can discover. The same runs show that an investigator can still find, understand, challenge, extend and consolidate the mathematics, use independent evidence and collaborate. Static checks, fixture tests and live demonstrations are reported apart. A judgment of meaning that no check can settle gets an independent reading, with the completeness of the population read checked mechanically.

*Permanent protection.* The checks are structural, hold no historical material and ask nothing of Will. They are bound to what the repository can actually decide, not to a declared inventory of everything that persists: writes happen in services on the host, in workspace jobs and in private repositories, which CI here cannot observe, and "accounted for" is a judgment that nothing regenerates from the system — an unread entry in such an inventory becomes the next remnant, with machine-readable authority behind it. §2's rule against parallel manifests applies to this check as much as to anything else. So a check earns its place by having a closed registry and an oracle, as the label check does:

- **Every configured path resolves.** Each path named in `CascadeMemory/consolidation/settings.json`, in `integrity.json`'s `maintained_dirs` and `historical_dirs`, and in the consolidation tools' defaults exists in the tree. A tree that was deleted, renamed or never created cannot sit in a live configuration being read as architecture.
- **Every exception names the material it covers, and expires with it.** An `historical_dirs` entry carries the paths it exempts; the check fails when they are gone or empty, so the exemption cannot outlive them. CE-40.4 retires those entries as its material moves, and this is what makes that mechanical rather than remembered.
- **The served surface matches the deployed registration**, and no tool reads the commission store's prose unless it is in the pinned set. This is what makes decision 4's successor enforceable instead of remembered.
- **A completed step is a pointer.** A step of this plan marked done carries no body beyond a pointer line, or names an `evidence/` path that exists. Finishing work then shrinks the plan instead of growing it. Without it nothing converges: deletion is never what real work shows a need for, so anything deletion-shaped left to a later docket is not taken up.

A route that none of these can close is reported as remaining exposure under decision 101, not covered by a broader check that cannot run.

*Known starting points, not a complete list.* Decision 4's former search; `search_history`; the Books, research sources and commissions the README advertised; the guidance's earlier thinking and unread returns; Phase A's earlier work; the Lexicographer's returns and Books; the Architect's route of discovery; the return contract; predecessor text in `commission_status`; the Generation 9 replay source; the withdrawn merges and ledger prose in `existing` and `ledger/kept.json`; this commission's own bank notes, Library records, question lists and docstrings; public Git history through workspaces, shells and links.

*Boundaries that cannot be closed.* Where a general-purpose capability, such as reading a public repository's old commits, makes exclusion impossible, say so specifically with the strongest practical isolation (decision 101). Such a route stays listed as remaining exposure. The lead does not declare CE-40 complete over it: CE-40 is reported as blocked on that route, with the isolation in place, until Will decides.

*Report to Will.* What existed, what was eliminated, what production stopped, what remains and precisely why, what was verified mechanically and what live, what the examiners found, and any remaining exposure or decision. It goes to Will. It is not placed where investigators read. The detailed evidence is kept for verification outside the investigative environment.

*What is not enough.* None of these completes CE-40: Lean being the sole source; ordinary search leaving history out while another route returns it; material being labelled, optional, separately stored or reachable through a specialist; old material gone while new commissions still produce it; the documents being right while the live system differs. A search for a word, tests over a hand-made list of removed endpoints, or an instruction to ignore something is not evidence.

**Done when** CE-40.7 has passed on the live environment. If a material route remains, CE-40 is reported incomplete or blocked on that route, and the independent work continues.

**Out of scope:** preparing an edition candidate; adoption; CE-41; rewriting Git history.

## CE-41 · Edition machinery

**Outcome.**

- One Lake package of mathematics in `Cascade`, with the corpus moved in, and the prefix substitution and the foundation's σ plan applied as verified migrations.
- Engineering components separated into versioned components that run against an edition (decision 48).
- No `BOOK/` prose in the unifying edition (it is out of service from CE-40.6). Generated documentation is reference views of the Lean, with no historical summary (decision 97).
- Edition production: the manifest and its closure check, a generated release table, the runtime bundle and kernel checks through existing workflows, and the Migration Assistant invoked by the machinery to prepare and check a candidate, build the migration package and compute the number. Every release check runs as a server job or CI workflow, including the protected-bank receipt, so no release step needs SSH.
- A migration package and a release table that carry names, digests, classes and witnesses, and no account of why anything changed.
- Workspaces as `Cascade` checkouts, keeping CE-40.6's provisioning (the current tree only), and provisioned from the server's refreshed build of `main` so that no workspace rebuilds the mathematics.
- The activation step that ends the transition gate.

**Starts when** CE-38, CE-39.10–15 and CE-40.2 are done. It does not wait for conversion. It is not issued before CE-40 is complete unless Will says so, and the checks of CE-40.7 apply to everything it builds.

### Discovery and consolidation for every edition

CE-41 builds this into the ordinary preparation of **every candidate**, including the first unified edition. The Migration Assistant starts the pass before final comparison, numbering and Phase C review. No separate commission or Owner prompt is needed. Carry the procedure into the permanent release runbook and server checks so it continues after CE-41.

1. **Search the whole candidate.** Pin the source tree, dependencies, build and tool versions. Refresh the complete declaration population, family index and structural sweep. Run the whole-tree consolidation plan. Compare old with old, new with old and new with new across module boundaries, including adopted mathematics and recovered material. Reuse verified results where all inputs still match. Include leads already shown to investigators. A list of recent changes or unread notices cannot establish coverage.
2. **Investigate the relationships.** Group related findings and route substantive questions to mathematical investigators within preparation. Check identity after unfolding abbreviations, proved and possible equivalences, special cases, common generalizations, repeated constructions and shared proofs. Look for results that settle open statements, unnecessary hypotheses and counterexamples that establish limits. Use related, shape and pattern searches, Loogle and Mathlib where relevant. Examine whether common constructions belong together. Require Lean evidence for a mathematical change. Preserve meaningful differences, independent arguments and separating witnesses. A similarity score alone never justifies a merge.
3. **Consolidate and verify.** Apply supported merges in the candidate, complete warranted migrations by hand where necessary, redirect every affected caller and remove redundant definitions and obsolete bridges. Rebuild, check preservation and rerun discovery across the resulting tree until no actionable consolidation remains within scope. Keep changes requiring separate authority distinct. Recompute the comparison, migration package and edition number against the final tree. Adoption remains Will's decision.
4. **Check completion mechanically.** Use the existing manifest and generated comparison evidence to show coverage, before-and-after counts, verified migrations, retained distinctions and open or blocked families. Keep identifiers, digests, status codes and witness references only, under CE-40.7. No investigative narratives or historical search. Refuse readiness for missing, partial or stale coverage, skipped review of a substantive family, a failed migration or an outstanding required consolidation. An examined conjecture may remain open. No quota for discoveries or reductions applies.

**Acceptance.** Exercise the normal preparation path twice, including a later edition with an unchanged duplicate pair, a new cross-module equivalent, a genuine distinction and a plausible but unproved generalization. Demonstrate discovery, caller migration, preservation and correct retention. Show that skipping the pass or changing a relevant input invalidates readiness, and that an unchanged rerun introduces no further edits. Verify the checks on the full candidate before Phase C.

**Foundation-dependent families ([#516](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/issues/516)).** Carry the checked `foundation-plan.json` mapping through the edition machinery. Keep the 114 families recorded at CE-38 visible in residuals until Will opens a suitable foundation candidate. Recompute on that candidate, verify any consolidations and dependent migrations through the ledger, and account for remaining distinctions. Keep [#481](https://github.com/WillWhittakerDHP/Cascade-Development-Environment/pull/481) separate pending that review. No change to adopted mathematics follows from scheduling this work.

**Three distinct acts** (decisions 49, 66, 91):

- **Implementation** is CE-41's work and needs no further decision.
- **Activation** of the edition arrangements is Will's explicit decision. It ends the transition gate. Until then the gate and the existing Owner authority boundary stay in force. Once he activates, the ordinary execution that follows is authorized.
- **Adoption** of an edition is Will's. The first post-conversion edition needs CE-40's conversion and verification complete. Phase C judges the candidate and its calculated number, and folds in or withdraws pending candidates such as `1.0.2-rc.1`.

## Backup follow-through

The arrangement itself is in [RECOVERY.md](../../RECOVERY.md). It needs nothing from Will when it works. Every archive kind stays sealed. Those holding inherited cards, returns, transcripts, atlas editions or retired workspaces are sealed to keep them outside investigative access, whatever their confidentiality (decision 97), so the earlier plan to unseal them is withdrawn. What remains is CE-40.6's separation of the commission store from the inherited research archive.

Done separately on 19 December: backups daily, restore drill monthly (its schedule since 23 December is in [Routine 5](../../../.claude/specialists/MIGRATION_RUNBOOK.md#routine-5-the-backup-drill)), local retention 14 per kind, and failed or stale operations raised as `alert` issues.

## After CE-41

No engineering is planned. Each item below is taken up only if real work shows a need, by an ordinary brief.

<a name="workspace-reassessment"></a><a name="the-operations-commission"></a>

- **Operations.** The proposals in [DESIGN §5](DESIGN.md#operations-proposals) (reconciliation, deploy planning, upstream and pin checks, candidate evidence) are kept as ideas. Adopt one only for recurring work that still costs effort after CE-41.

<a name="coordinated-environment-renaming-after-ce-41"></a>

- **Environment names** (DESIGN §13). Rename surviving components where a change is actually warranted. Generate the affected-callers list at the time, from the served surface and the rename itself; no hand-kept inventory of old and new names is maintained for it, and none is revived once CE-40.6 has removed the one that served this purpose. Verify that callers, workspaces and citations still resolve. This may precede the first post-conversion edition.

<a name="deferred-specialist-review"></a>

- **Specialists** (decision 86). CE-40.7 settles which roles remain. A later change follows from a need met in actual work. No comparison of past answers is made, and none are kept for one.

<a name="phase-d-readiness"></a>

- **Phase D.** Before opening Phase D, check what ToolBox, Bench and CE-39's application protections actually support against Phase D's own requirements. Report an actionable gap or recommend no build. Opening Phase D is Will's decision.
