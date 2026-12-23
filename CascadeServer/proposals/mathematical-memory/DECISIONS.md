# Decisions: Lean as the sole maintained mathematical source

The register of what Will has settled, by number. Commission briefs cite these numbers, so they never change. Where a later decision amended an earlier one, the earlier entry says so and gives its current effect: read an entry, not the history behind it. The operative plan is [IMPLEMENTATION.md](IMPLEMENTATION.md), and [what Will keeps](#what-will-keeps) is at the end. The design was developed with Claude and reviewed with ChatGPT over 17 December 2026, when Will approved the destination architecture, the implementation sequence and the decisions below. This register is for engineering. Investigators get the environment it produces, never the register, and nothing they read points here.

**Principle.** The environment bears the cost of maintaining mathematical coherence so that investigators are free to investigate.

<a name="no-historical-thinking"></a>

**No historical thinking (97, Owner, 23 December 2026).** It governs every other entry here, and wins wherever one of them reads otherwise.

> Preserve the mathematics. Preserve legitimate independent evidence. Give investigators the question. Let them think for themselves.

An investigator inherits everything mathematically established and nothing of how earlier investigators thought about it. That covers leads, specialists, dispatched workers, successors, fresh sessions and roles not yet invented. The environment doesn't keep, produce, serve, advertise or hand on earlier mathematical thinking, under any name and with any label: a label doesn't stop a text from influencing whoever reads it. What decides is the information carried and what it does for its reader, not what it is called. Git's past revisions are the only history. They are not rewritten, and research agents don't mine them.

## Settled decisions

| # | Decision | Settled |
|---|---|---|
| 1 | Separate the commission registry from the card store | Yes. Choose the simplest architecture that establishes operational independence and recoverability; a separate service is not required (DESIGN §7). |
| 2 | Open mathematics | `Cascade.Wanted` is the maintained representation of open mathematical statements. `proof_wanted` stays available as development scaffolding and is not tracked (DESIGN §9). |
| 3 | Corpus | One coherent research corpus in `CascadeMemory/`, organized by mathematics, with mathematical module names, keeping the distinction between adopted foundation and corpus (DESIGN §3) |
| 4 | Historical search | None (97). There is no historical search, archive, reference collection or navigation in the environment, for anyone. Specialists' reports are working communication within one investigation and are not kept for a later one (DESIGN §4, §5). |
| 5 | Authored theorem readings | Eliminated. Authored text is limited to the necessary interpretation of primitives, modelling conventions and clarification of terminology. Ordinary proof comments stay (DESIGN §3). |
| 6 | Revised guidance | Adopted after reconciliation with the mechanisms actually built. Until then it stays staged, not live. *Amended by 92:* the switch PR edits the live files directly, using the staged drafts as source material. |
| 7 | Freeze | The readiness conditions are approved. The switch and the freeze happen together once the conditions are demonstrated and reversal is verified, with no further decision (DESIGN §7; 96). |
| 8 | Conversion spending | The mechanical conversion runs first. *Amended by 90:* no separate authorization of the full conversion. Representative families are converted first as engineering evidence, not as a spending checkpoint. |
| 9 | Losses | Genuinely consequential losses of **mathematics or evidence** come to Will as grouped decisions. Dispositions account for each part of a mixed record (DESIGN §12). The loss of narrative, motivation, interpretation or an account of how something was found is intended and needs no decision (97). |
| 10 | The inherited store | Removed from the live environment after successful conversion and verification, with no further decision (96). No archive of it is served: old public links say that the page has gone and point to the present mathematics. What recovery of the infrastructure needs is sealed outside investigative access (97; DESIGN §7). |

## Backup and recovery (Owner decision, 19 December 2026)

| Decision | Settled |
|---|---|
| The Owner's recovery-key drill is removed as a condition of CE-37, of host moves and of every migration. It supersedes the earlier requirement in DESIGN §7, the CE-37 brief and guidance. Cutover conditions that remain are the server's own: the latest scheduled backup succeeded, the off-server copy is current and byte-identical, the automated restore drill passed, and restoration and reversal are rehearsed. | Will, 19 Dec 2026 |
| Backup and recovery are automatic and need no Owner participation when they work; Git history is used wherever it recovers adequately; encryption remains for material with a confidentiality reason (bank, secrets, restricted texts, readers' data) and for the inherited material that must stay outside investigative access (97). Plan: [IMPLEMENTATION](IMPLEMENTATION.md#backup-follow-through). | Will, 19 Dec 2026 |
| Restore drills run monthly, once at the beginning of a commission, and once at the freeze of the inherited store, and at no other routine time. | Will, 23 Dec 2026 |
| No private GitHub mirror of Commissions unless a recovery requirement the existing arrangement cannot satisfy is found. None is found. | Will, 19 Dec 2026 |
| The participant attribution fields (`issuer_participant`, `requested_by`) stay exposed through the gateway. The preservation routes are removed (97). | Will, 19 Dec 2026 |

## Administration (Owner decision, 19 December 2026)

Will approved the administrative reassessment of 18–19 December with these decisions, as standing authorization. [ENGINEERING.md](../../../ENGINEERING.md) §§2, 5, 6, 8 and 9 carry them for engineers.

| Decision | Settled |
|---|---|
| Principle | Will directs the research and decides what Cascade asserts. The agents administer the environment and complete the ordinary consequences of approved decisions. Approval of an outcome authorizes its implementation, verification and ordinary follow-through. Agents finish their own administration and leave unfinished work discoverable; Will never relays, remembers outstanding tasks or ratifies an implementation choice an approved decision determines. The relay test and the encounter rule apply. |
| Engineering authority | Implement approved designs, make ordinary engineering decisions, amend investigator-facing tools, maintain instructions, repair defects, merge verified PRs after CI and deploy merged commits through Cascade Ops, including inherited work and other agents' work. |
| Spending | No spending threshold, no routine cost estimates, no expenditure checkpoints for ordinary commissions. Server plan, provider and other new financial commitments stay Will's. |
| Publication | Public is the default for all Cascade material that is Will's to publish, including workspaces, returns, experimental inputs, the 46 files of #473 §3, CE-36's raw inputs and the pre-Lab archives. Safeguards remain only for credentials and secrets, third-party rights, and blinded experiments or protected evaluations, for as long as they need it. Never ask Will again whether he is comfortable with his own work being public. This settles confidentiality only: it is no reason to place, keep or link earlier thinking in the live tree, a site or a tool (97). |
| Commission lifecycle | `stopped` is the ordinary final state; `closed` stays for historical compatibility and exceptional immutable records. No routine closure, no Owner-only gate: leads and successors administer states. No commission owes a preservation pass, a handoff or a completion report to a successor (97). |
| Workspaces | Specialists and leads retire their own workspaces when finished. Engineering retires inherited ones once their mathematics is accounted for. Recovery and replay workspaces stay only while conversion needs them, and no investigator can read another line of work's workspace (97). A reviewer, or a commission whose brief names a revision, reads that revision's Lean and evidence and nothing else. |
| Preservation and conversion | CE-40 inventories historical A/B/RR returns mechanically, including those before `UNCOVERED_SINCE`, recovers the mathematics and evidence in them, and keeps nothing else of them. There is no preservation obligation in the destination and no machinery for one (97). |
| Operations | The four Cascade Ops tools move to Always allow once their safeguards are verified. The deploy guard comes first: no interference with active research or concurrent deploys; overriding it is break-glass. Failed or stale backups and other failed scheduled operations become GitHub issues labelled `alert`, deduplicated and closed on recovery. The backup simplification is completed. |
| Instructions and commissioning | One authoritative source for instructions: the Phase A and B skills live in the repository, and the account-level skills become stable stubs that point to them. The registered brief is canonical: no duplicated GitHub brief, no repeated verification, no routine Owner lists. The engineering launch template carries standing merge and deployment authority. |
| Historical archives | The six pre-Lab archives' absence is a recorded coverage limitation. They are not sought (97). |

## Final corrections, settled with the decisions

- **`Wanted` and discharge.** A proof of P discharges a hypothesis P. A proof of ¬P discharges a hypothesis ¬P. A refutation of P leaves theorems conditional on P valid: it establishes neither their conclusions nor the negations, and those results are kept for what they show would have followed. A proof under extra conditions is a conditional result. An equivalence between open statements answers neither. Structural matches are leads, and views assert only what the mathematics establishes (DESIGN §9).
- **Evidential rule, deliberately refined.** A mathematical implication, an equivalence of definitions, or an impossibility or separation is established by proof, or by theorem and witness. Fidelity of a statement to the intended claim is a question of fidelity. Adequacy of a model to a class of situations needs independent case-bank draws and substantive independent review under the existing standard; a concluded sealed examination supplies the draws. That a situation satisfies the premises rests on evidence about that situation. Implementation needs implementation verification. Draws are not a prerequisite for purely mathematical questions. Mixed questions are resolved part by part. There is no new classification exercise or approval ceremony (DESIGN §9; staged `GUIDANCE/README.md#conclusions-and-resolution`).
- **Specialists.** Ordinary contributions need no specialist. Consultations are optional, including the Migration Assistant for porting. Juries are available for consequential replacement in Phase C where wanted. ENACT keeps its established scope. Equivalence consolidation is required, and either the Lexicographer or an investigator able to do it may carry it out. A lead whose context has been compacted still stops. There is no preservation pass: the commission's brief and its corpus revision are the state a replacement starts from (97; DESIGN §5).
- **Explanation.** Reference material is exact. Generated teaching material is traceable, with interpretation and assumptions distinguishable. Ordinary conversation is free. There is no sentence-level citation requirement. The requirement for mathematical representation concerns the maintained corpus (DESIGN §6).

## Continuous consolidation, settled later on 17 December

Will accepted the assessment of the proposal *Continuous Mathematical Consolidation*, with the clarifications below and decision 21 that followed. The work goes into CE-38 and CE-39. There is no separate commission ([IMPLEMENTATION.md](IMPLEMENTATION.md#ce-38--one-coherent-corpus)).

| # | Decision | Settled |
|---|---|---|
| 11 | Rename and relocation | Permanent capabilities to rename declarations and namespaces and to relocate modules are built **before** CE-38 reorganizes the corpus by mathematics, so the reorganization exercises the mechanisms that stay (DESIGN §12, permanent mechanisms). |
| 12 | Preservation under renaming | Verification establishes that a rename preserved the mathematics *under the intended renaming*, including every reference in dependent declarations. A name-blind digest comparison isn't enough on its own (DESIGN §12). |
| 13 | One population | Canonical searches of the corpus read one current mathematical population: the adopted foundation and the corpus at its current revision. Coverage limits are stated in every answer. Mathematics under active investigation is reachable by those working on it. Historical copies are not in the environment (97; DESIGN §4). |
| 14 | Currency | Refreshing the indexes and showing whether an answer is current are infrastructure responsibilities, not specialist procedures (DESIGN §6). |
| 15 | Sweep | The sweep drops generated declarations and noise-prone matches as recommended. CE-38 investigates whether extending the existing pattern search makes a separate Loogle self-index unnecessary, and builds the self-index only if it doesn't (DESIGN §12, stage 3). |
| 16 | Callable tools | `existing` and the other reusable consolidation capabilities become first-class Lab tools where that fits their use (DESIGN §12). |
| 17 | Opening leads | The Architect and the Lexicographer start work with a concise, current, mechanically generated set of leads relevant to their assignment. How they investigate those leads is their call. Nothing is required of them about the leads: no marking, reporting or coverage obligation (DESIGN §5). |
| 18 | Archivist | The Archivist uses the same tools for its particular assignments and acquires no general consolidation remit. |
| 19 | Lexicographer | The Lexicographer's charter widens to the vocabulary of formalized mathematics: names of declarations, namespaces and modules, and the glosses, kept to one current vocabulary, mechanically discoverable and repairable. It does not extend to stabilizing every interpretation during investigation. |
| 20 | Where it lives | The permanent mechanisms and specialist responsibilities are written into the guidance and tool documentation that outlive the commissions, not only into commission briefs. |
| 21 | Commission labels | Once CE-38 has completed the reorganization, the corpus integrity check refuses a commission label in any module path or namespace of the canonical corpus. Labels are the registered commission IDs in any spelling, not broad naming heuristics. Commission workspaces and revisions are not checked. Commission numbers identify episodes in the development of the mathematics, not elements of its structure, so there is no reason to permit their reintroduction (DESIGN §6). |

Implementation stays proportionate. It reuses the CE-36 machinery, and testing and expense stay reasonable.

## Mechanical infrastructure and mathematical orientation

Will accepted the assessment of *Mathematical Orientation and Progressive Disclosure* on 17 December, with the decisions below (29–33 settled after review). The work stays within CE-39 ([IMPLEMENTATION.md](IMPLEMENTATION.md#ce-39--permanent-mechanisms)).

| # | Decision | Settled |
|---|---|---|
| 22 | Mechanical infrastructure | The infrastructure that organizes, examines and exposes the mathematics is mechanical wherever possible. That covers vocabulary inventories, structural analysis and opening leads, the landscape and development views, statement extraction, classification, dependency analysis, ranking and navigation, and search indexes, refresh, currency and invalidation. It makes no model calls and keeps no separately maintained description of the mathematics. Its contents are generated from the Lean, the primitive glosses, the corpus's mathematical organization and mechanically extracted relationships. Mathematical judgment stays with the agents doing the investigation (DESIGN, opening). |
| 23 | Orientation | A compact and an extended landscape, a budgeted development view, and read-only `landscape` and `development` tools, available to investigators, specialists and the commissioning companion (DESIGN §4, orientation). |
| 24 | Search | Ranked word search over names, glosses, docstrings and statement constants. Model-written readings and embeddings are removed from the authorized scope. A shortfall in mechanical orientation or retrieval is reported as a specific deficiency for a separate decision, after better organization, ranking, terminology or navigation have been investigated. |
| 25 | Sizes | The actual sizes are measured after CE-38, and the delivery budgets are set from the measurements. |
| 26 | No repetition | Automatic delivery doesn't repeat large orientations. The general landscape isn't repeated across a participant's follow-up assignments, and isn't delivered to dispatched workers (see 31 for opening leads). |
| 27 | Case-bank protections | Orientation and every retrieval path preserve existing protections. Under decision 33 this needs no filtering of the corpus, because the corpus refers to no case. A declaration's applications are read by an access-controlled bank query, withheld where the bank's rules withhold them, and recorded as exposure when shown. The landscape and development views carry at most counts (DESIGN §4). |
| 28 | Acceptance | Measured sizes, five ordinary-language questions answered by a fresh agent with the compact landscape and read-only tools, a non-repetition check and a synthetic-bank protection check. No harness. |
| 29 | Invalidation | A change to any generator, extraction tool or configuration they read invalidates and regenerates the artifacts that depended on it. `current` reflects code and configuration as well as the corpus revision and foundation build (DESIGN §6). |
| 30 | Named populations | Naming a workspace or revision confers no access to it. It is read only where the caller could already read it, under the existing commission, participant, exposure and case-bank rules (DESIGN §4). |
| 31 | Opening leads for dispatched specialists | Withholding the general landscape from dispatched workers doesn't remove the Architect's or Lexicographer's role-specific opening leads. They are delivered for each genuinely new assignment scope, keyed to commission, participant, scope and index revision, so a repeated scope gets only what changed (DESIGN §§4, 5). |
| 32 | Evidence | The case bank is the only maintained source of empirical evidence. Corpus declarations state mathematical premises and consequences. They never restate case facts, say whether a premise holds, or refer to a case (DESIGN §3). |
| 33 | Direction of reference | The case bank refers to the Lean, never the reverse. The corpus contains the mathematics. The bank contains empirical evidence, modelling correspondence, assessments of premises, applications and conclusions about the world, citing declarations by name and digest through its existing `claim_record`. An application to another case is not new mathematics because the case differs. New Lean is warranted only by distinct mathematical content, written with no reference to a case. Views show the relationship in either direction through access-controlled retrieval, with no duplicate references. Renames resolve through the survivor mapping at read time. A bank entry has no field for argument or interpretation. There are no application declarations or application modules, and no separate conclusion store (DESIGN §§3, 4, 9). |

## Relationships recorded once

Will settled these on 17 December, generalizing decision 33. They reduce CE-38 and CE-39 rather than adding to them ([IMPLEMENTATION.md](IMPLEMENTATION.md#ce-39--permanent-mechanisms)).

| # | Decision | Settled |
|---|---|---|
| 34 | Principle | No declaration is created merely to record a relationship to existing mathematics. A **mathematical** relationship with distinct content is established in Lean. An **evidential or referential** relationship is recorded in its external store (case bank, Library, review store, Laboratory), citing declarations by name and digest. A **mechanically derivable** relationship is generated when needed, never maintained. External stores reference and contextualize mathematics, and generated views expose relationships without creating maintained material. Useful corollaries and specialized formulations remain legitimate where they give real mathematical utility (DESIGN, opening). |
| 35 | Library | Where outside mathematics is already expressed in Cascade, the Library cites the existing declaration. A bibliographic correspondence needs no Lean. A formal bridge is warranted only when it establishes a substantive mathematical relationship between genuinely distinct formulations. A Library record is an external source, a citation of existing declarations or a checked bridge. It never carries a Cascade investigator's reading, conjecture or open question about it (97). |
| 36 | Specializations and settled `Wanted` | Maintained theorems are not manufactured to expose consequences mechanically obtainable from existing declarations. Settling a `Wanted` doesn't call for specialized copies of conditional theorems. Where a hypothesis has become unnecessary, the theorem is consolidated, the hypothesis discharged and its consumers migrated, rather than keeping both formulations (DESIGN §9). |
| 37 | Provenance across change | For a case-derived construction, the case's identity and empirical details stay in the bank, and Lean keeps only the necessary abstraction. Provenance and exposure follow renames and consolidation through the survivor mapping. Changed mathematics never inherits earlier validation: reviews, examinations and conclusions stand at the digest they examined. |

## Preservation and use

The coherence review clarified how the existing decisions apply during implementation. These checks belong to CE-38 to CE-40.

| # | Decision | Settled |
|---|---|---|
| 38 | Recover the original use | Carry verified renames, translations and instantiations through one resolver. A survivor name alone cannot establish identity. Preserve exposure across changes and keep validation at the evidence it examined. |
| 39 | Preserve mathematics | Account for every deletion. Use different proof dependencies as leads to valuable independent arguments. Losing one proof route does not establish loss of the conclusion. |
| 40 | Recover mixed material | Apply the per-part dispositions to subject accounts, objections and inherited Lean commentary as well as cards. Recover their mathematics and evidence, precisely stated questions included, before removing their old homes. What cannot be stated as mathematics is not kept as prose somewhere else (97). |
| 41 | Demonstrate usefulness | Use the existing ordinary-language questions to demonstrate discovery of adjacent mathematics. Use the existing fresh-reader checks to vary the question, observation, grounds and possibilities. An accurately identified limit of the model is a meaningful result. A reader is never required to reproduce an earlier investigator's interpretation, route or conclusion (97). |

The [implementation plan](IMPLEMENTATION.md) assigns these checks. Consolidation tools generate the migration evidence. Specialists supply judgment where it matters. No new reporting or testing programme follows.

## Editions, the mathematical namespace and automatic migration

Will accepted these on 17 December, after two consultations with Claude and a review with ChatGPT. They began with a missed version number and ended with a single capability: calculating, examining and, in important cases, formally verifying the relationship between any two revisions of the mathematics (DESIGN §§13, 14). The work is spread across CE-37 to CE-41 ([IMPLEMENTATION.md](IMPLEMENTATION.md#overview)). No new consultation is needed.

| # | Decision | Settled |
|---|---|---|
| 42 | One source tree | The destination is one mathematical source tree in `WillWhittakerDHP/Cascade`: one Lake package holding mathematics only. CascadeDev remains the development environment (DESIGN §14). |
| 43 | Namespace | `Cascade` is the common mathematical namespace, regardless of adoption status. This includes the mathematics inherited from the adopted releases, whose other top-level namespaces move under `Cascade` in the unifying edition (DESIGN §13). |
| 44 | Names and module paths | Declaration names express mathematical identity, so adoption never renames a declaration. Module paths are locations, relocatable by verified migration, with no compatibility promise. This replaces the former DESIGN §13 provision that a corpus module path is a public name (DESIGN §13). |
| 45 | Temporary module root | Lean 4.36.0 resolves an import by its first component, in the first search-path entry that has it. This was verified in `src/Lean/Util/Path.lean` and by experiment. So, until the unifying edition: corpus declarations take their final `Cascade` names in CE-38; corpus modules keep the root `CascadeMemory`, with paths that differ from their final ones only in that component; and a final-name disjointness check refuses collisions with the foundation's planned final names. The unifying edition applies the prefix substitution as a verified migration. The mathematics is organized once (DESIGN §14). |
| 46 | The whole body | CE-38 designs the organization of all of Cascade. The foundation's planned final organization is recorded as a migration plan and checked against 1.0.1 without editing it. The Architect's structural tools can display the prospective organization, with planned final names (DESIGN §14). |
| 47 | Editions | An edition is an immutable, reproducible revision of the mathematics: a tag, its runtime bundle and its version-registry entry. An ordinary edition is the whole of `main` at the selected revision. An exceptional exclusion is permissible where it is mathematically justified, provided the edition's dependency closure is checked mechanically. The edition manifest of library roots is the only authored release artifact (DESIGN §14). |
| 48 | Engineering components | Mathematical releases are separated from the Audit, executables, benchmarks, controls, clients, tests and other engineering components. Those keep their own versions and never produce an edition (DESIGN §14). |
| 49 | Authority | Changes to mathematics in earlier editions eventually become ordinary changes to the current mathematics, subject to the ordinary integration arrangements. Will retains exclusive authority over edition adoption. The entire existing Owner authority boundary stays in effect until Will expressly activates the replacement arrangements. Until then the integration gate refuses M2 or M3 changes to adopted declarations outside a candidate. The gate enforces that boundary and does not replace it (DESIGN §14). This amends decision 3's "keeping the distinction between adopted foundation and corpus" for the period after activation. |
| 50 | Foundation and corpus | They stop naming separate mathematical bodies at the unifying edition. The relevant distinctions are then an edition and the current mathematics (DESIGN §§3, 13). |
| 51 | Commissions | **Commissions** is the name of the operational facility (commissions, participants, operational records), not Registry. The coordinated environment renaming follows CE-41 (DESIGN §13; [after CE-41](IMPLEMENTATION.md#after-ce-41)). |
| 52 | One comparison engine | One mechanical function compares two revisions, given their facts and the migration evidence between them. Relocation verification, integration assessment, workspace synchronization, the edition comparison and toolchain compatibility all use it. It makes no model calls (DESIGN §14). |
| 53 | Compatibility classes | M0 identical, M1 verified migration, M2 checked restatement or strengthening (75–76), M3 changed or removed. M3 means a demonstrated formal difference without evidence of preservation, not a demonstrated change of meaning. **Unresolved** is a separate status with recorded reasons. It never becomes demonstrated preservation or loss, and the coverage statement reports it (DESIGN §14). |
| 54 | Axioms, computability, attributes | Non-standard axioms stay refused. A newly required permitted axiom raises a comparison to at least minor. Lost computability is M3 unless Will rules an exception. Attribute changes that affect consumers' proofs are reported and count as minor (DESIGN §14). |
| 55 | Endpoints decide | The class comes only from comparing the endpoint revisions. Migration history supplies evidence for relating the endpoints, never a class (DESIGN §14). |
| 56 | Matching digests | A structural match between a removed declaration and a new one is a lead. It proposes a mapping, which is verified like an intentional rename before it counts (DESIGN §§12, 14). |
| 57 | Migration composition | Every integration writes a ledger entry, with directional M2 recovery witnesses pinned at their revision. Entries compose between editions. Deliberate reuse of a name is permitted. Automatic migration never crosses an incompatible reuse. An edition promises consumers what DESIGN §14 lists, and nothing about their proofs beyond M1 (DESIGN §14). |
| 58 | Version number (amended by 95) | Three digits are retained, and the proposed number is calculated mechanically (DESIGN §14). Patch preserves the prior body with no additions. Minor covers additions, verified migrations, newly required permitted axioms and attribute changes. Major is any M2 or M3 change to a declaration of the previous edition, a checked strengthening included. While anything is unresolved, no number is calculated, only a lower bound. Changes made and undone between editions have no effect. The first post-conversion edition's number is established by the comparison, not assumed (DESIGN §14). |
| 59 | First comparison | The first comparison's population is 1.0.1's mathematics, excluding the `Audit`, `tests`, `controls`, `bench` and `clients` components and including `Cascade.Cases`. Inclusion obliges the comparison to account for what happens to a declaration, not to retain it (DESIGN §14). |
| 60 | Events | Changes to mathematical content are assessed whatever kind of commission made them. A required check runs on pull requests into `main` before integration. The server's refresh runs after any integration, edition or build change, toolchain change, or tool or configuration change. Ordinary additions and changes whose preservation is mechanically established need no model (DESIGN §14). |
| 61 | Automatic dispatch (amended by 68 and 93) | When an eligible residual question arises, the existing session machinery requests a fresh specialist of the appropriate kind automatically. It is bounded by the commission's authority: one dispatch per question per session, with an evidence packet of bounded size. Two routes: the active commission, and the engineering session for questions with no commission. Scheduled invocation is left for future consideration. There is no hosted or paid automatic invocation. Where dispatch is unavailable, the question survives for the next eligible session. CE-39 establishes that the existing mechanisms produce this reliably before anything more elaborate is considered (DESIGN §14). |
| 62 | Blocking and visible | Integration is refused for incoherence or lost evidence: the corpus checks, broken callers in `main`, cited declarations vanishing with no ledger entry, a change whose own comparison is unresolved, and the transition gate of decision 49. Everything else is made visible for later examination (DESIGN §14). |
| 63 | Synchronization | Workspaces stay pinned until their investigator synchronizes. Synchronization presents a verified migration plan and applies it only when the investigator does. Active work is never rewritten silently (DESIGN §14). |
| 64 | Toolchains | Lean and Mathlib releases use the same engine and events: a trial build, a comparison expected to be all M0, and residual questions dispatched to the engineering session. This is not a separate monitoring project (DESIGN §14). |
| 65 | Self-report | The machinery reports, automatically, how much work was completed mechanically, how much required a model, and what prevented the remainder from being mechanical, with each case's label and disposition. Only recurring settled deterministic remedies suggest operations (decision 85). The report counts items, not tokens, workers or cost. The environment should get cheaper to operate as its mathematics is better understood (DESIGN §14). |
| 66 | Edition preparation | Phase C judges whether to recommend an edition and what it includes. Once authorized, the Migration Assistant, invoked through the edition machinery, prepares and checks the candidate, builds the migration package and computes the proposed number. Will adopts (DESIGN §14). |
| 67 | Commissions sequence (amended by 91) | CE-37: revision identity independent of repository location. CE-38: comparison engine, permanent mathematical organization, migration evidence and verification. CE-39: event integration, automatic assessment and dispatch, synchronization, the generated edition comparison and the self-report. CE-40: complete accounting against 1.0.1. CE-41: unified mathematical source, edition production and activation machinery. Phase C judges the first post-conversion edition. Reassess the working environment after CE-41 before scheduling coordinated renaming (decision 87). |

## Specialist routing and callable operations

Will accepted these on 17 December, after an assessment of the Migration Assistant and a review with ChatGPT. What began as automatic invocation of one specialist turned out to be a general capability: directing each eligible unresolved question to the specialist suited to it. The Migration Assistant is the first deliberate example of separating what a specialist calculates through reasoning from what ought to be a program ([IMPLEMENTATION.md](IMPLEMENTATION.md#the-operations-commission)).

| # | Decision | Settled |
|---|---|---|
| 68 | Routing by kind | Decision 61 is amended. An eligible residual question goes automatically to the specialist suited to its kind. Names and intended successors go to the Lexicographer. Equivalence of formulations goes to the Formalizer. Preservation of what was needed goes to the Critic. The Architect is available for dependency reasoning. That automatic route stays dormant until a producer supplies such a requirement. Why something no longer compiles or executes, and whether it can be carried into the next edition, go to the Migration Assistant. The kind is the one the self-report records. A specialist given a question of another kind returns it as a referral. Everything else in decision 61 stands (DESIGN §14). |
| 69 | Expertise and authority | Routing identifies expertise and never grants operational authority. A dispatched specialist inherits the dispatcher's commission and authority ceiling. Issue a fresh participant ID with the question key as purpose. Attribute contributions and exposure separately. Defer if identity cannot be issued. A fresh identity cannot remove prior exposure. A mathematical investigation that meets an engineering problem acquires no engineering privileges: engineering operations are returned as warranted actions (DESIGN §14). |
| 70 | A general mechanism | The routing is not designed exclusively around migration. Any mechanical operation producing residual questions with a kind, key and evidence packet can use it. No such extension is commissioned now (DESIGN §14). |
| 71 | Callable operations · deferred | The proposals for reconciliation, deploy planning, upstream and pin checks and candidate evidence assembly are kept as ideas, taken up only for recurring work that still costs effort [after CE-41](IMPLEMENTATION.md#after-ce-41). |
| 72 | Result shape | Every operation's result separates three questions: whether it ran, what it established, and what action is warranted under whose authority. An examination that finds a discrepancy, or a trial that establishes incompatibility, succeeded. Show inputs, coverage, exclusions and a way to inspect the evidence. Separate refusal, interruption, execution failure and a negative finding. Retry only recoverable execution failures. Release rule 1 is unchanged (DESIGN §14). |
| 73 | The operations commission · deferred | No operations commission is planned (94). The Migration Assistant retains DEPLOY and RECONCILE. CE-38 applies decision 72 directly. CE-39 owns the toolchain event source. Neither requires CE-42. |
| 74 | Other specialists | *Amended by 86 and 97.* The examination covered all nine specialists. CE-40.7 examines each again for responsibilities that depended on historical thinking. No separate modernization commission. |

## Specialist review and mathematical preservation

Approved by Will following the independent consultation. These amend the preceding decisions within the existing sequence.

| # | Subject | Decision |
|---|---|---|
| 75 | Recovery under M2 | Pin the checked transformation and its direction. For theorems start with instantiation and explicit premise transformations recovering the old use from the new. For constructions check bodies and operations at aligned scope. Mutual provability of closed theorems alone warrants neither M2 nor consolidation. Preserve all binder constraints, including instances. Only a verified two-way relationship supports interchangeability (§§12, 14). |
| 76 | Context and accounting | M0/M1 require the definition closure under the applicable mapping. Expose local identity with upstream changes and distinguish proof grounding. Account for every source declaration, losses and gaps included. A changed digest alone does not establish semantic loss. |
| 77 | Delivery | Compute completely where practical. Return the smallest sufficient answer, offer relevant detail and keep full evidence inspectable. Deliver bounded, nonrepeating matches and leads at the point of use. Delivery, examination and disposition differ. Exposure never assigns work. |
| 78 | Eligible dispatch (amended by 93) | Route only unresolved requirements of authorized work by actual reason and kind. Test emitted routes. The hook automatically defers outstanding questions without blocking the lead, including at compaction. Keep once-per-session bounds, isolation and existing integration gates. |
| 79 | Independence | Restrict first views before delivery. Pin verdicts to examined digests. Protect blind case exclusions through migrations. Give jurors admissible integration facts while leaving independent reconstruction to them. |
| 80 | Common machinery | Evidence belongs in operation results. Keep Lean authoritative, generate structural exhibits, attribute verdicts to their readers and remove superseded procedures. No additional evidence store, no kept commentary and no background model execution (97). |

## Consolidation after CE-36 · 18 December

| # | Subject | Decision |
|---|---|---|
| 81 | Ownership and preservation | No unintended loss, duplication or substitution. Use Lean metadata and source ownership. Account for every affected authored declaration, including retained contributions. Verify surviving names and references under the intended mapping for merges too. |
| 82 | Withdrawals | Keep trial diagnostics in generated evidence, outside what investigators read. Record withdrawals from every round and reconsider by relevant declaration, resolution and build inputs. Route confirmed content discrepancies by kind. |
| 83 | Partial success | Report completed passes with blocked work as `blocked`, refresh the verified results and distinguish interruptions and missing coverage. |
| 84 | Independent transfer | Pin experiment inputs and restrictions before removing copies. Check dependency boundaries explicitly. Reconstruct experiments from one source as needed. |

CE-38 owns migration repairs before corpus compression. CE-39 owns persistent presentation and boundary checks. CE-37 retains its scope.

## Specialist consultation and engineering roadmap · 18 December

| # | Subject | Decision |
|---|---|---|
| 85 | Judgment and discovery | CE-39 separates question disposition, specialist-labelled response and independent discovery. Only recurring settled deterministic remedies suggest automation. Disputes and reframings leave the requirement open until settled or shown inapplicable. Challenges to the machinery go to its owner without repeat specialist routing on unchanged evidence. Counts are leads, never scores (DESIGN §14, decisions 65 and 78). |
| 86 | Specialist roles | Each role stands or falls on legitimate present work. A responsibility that presupposes earlier thinking is removed, and so is a role with nothing left (97). No later comparison of specialists' returns is made: they are not kept. Protect bank access, sealing and blindness even for leads. Exposure alone creates no assignment. See [DESIGN §5](DESIGN.md#specialist-goals-and-deferred-work). |
| 87 | Workspace reassessment | *Amended by 94:* no formal reassessment. Work after CE-41 is taken up only where real work shows a need ([IMPLEMENTATION](IMPLEMENTATION.md#after-ce-41)). A renaming keeps the old-to-new tool-name mapping. |
| 88 | Provisional work | *Amended by 94:* the CE-42 to CE-45 labels are withdrawn. The [items after CE-41](IMPLEMENTATION.md#after-ce-41) authorize nothing by being listed. |

## Reconciliation and proportionate administration · 19 December

Will settled these after reviewing the planning documents for contradictions. They are integrated into [IMPLEMENTATION.md](IMPLEMENTATION.md), [DESIGN.md](DESIGN.md) and [ENGINEERING.md](../../../ENGINEERING.md).

| # | Subject | Decision |
|---|---|---|
| 89 | One operative plan | IMPLEMENTATION is the single operative plan. Each commission has one sequence, numbered CE-nn.k, distinct from deploy steps and DESIGN §12 stages. Amendments are integrated into the operative text, not layered. Superseded text is removed; Git history keeps it. |
| 90 | Conversion spending | No separate authorization of the full conversion (amends 8). Ordinary token use is covered by the existing arrangements. Representative families are converted first where they give useful engineering or mathematical evidence. |
| 91 | CE-41 and the first edition | CE-41's machinery proceeds once its engineering dependencies and CE-40's accounting against 1.0.1 are complete. The first post-conversion edition needs completed conversion and verification. Implementation (CE-41's work), activation (Will's explicit decision, ending the transition gate) and adoption (Will's, of each edition) are distinct. Decision 49's protections stand (amends 67). |
| 92 | Instructions at the switch | The switch PR edits the live repository files directly, using the staged drafts as source material, and deletes `staged/`. No staged copy is maintained and `CHANGES.patch` is not regenerated. The account-level phase skills stay stubs that read the repository (amends 6). |
| 93 | Simpler dispatch records | The server holds each residual question's state, so an undispatched question survives with no hook record: there is no Stop-hook deferral record and no PreToolUse dispatch record. Dispatch instructions are injected at session start and after `workspace_publish`. Questions keep their kind, specialists still label their answers, and the self-report keeps those labels (amends 61, 78). |
| 94 | Proportionate administration | A standing engineering principle ([ENGINEERING.md §2](../../../ENGINEERING.md#2-how-to-work-here)). The cost of a precaution is proportionate to the realistic risk and consequence of failure. Unnecessary work is removed, not automated. A successful verification stays good while its conditions are unchanged. Commission completion carries as little ceremony as possible. No operations commission, formal workspace reassessment or provisional commission labels are kept (amends 73, 87, 88). |
| 95 | Version calculation | DESIGN §14's mechanical calculation is retained. Any M2 or M3 change to a declaration of the previous edition is major, a checked strengthening included. Adding a stronger theorem beside an adopted one is an addition (minor), and replacing the adopted one with it is M2 (major). While anything is unresolved, only a lower bound is given (amends 58). |
| 96 | Switch, freeze and removal | The switch and freeze follow automatically once the readiness conditions are demonstrated and reversal is verified. Removal of the inherited store follows successful verification. Neither waits for a further decision (clarifies 7 and 10). CE-40.7 follows removal (102). |

## No historical thinking · 23 December

| # | Subject | Decision |
|---|---|---|
| 97 | Principle | As stated [at the top](#no-historical-thinking). It supersedes every conflicting decision, instruction, acceptance criterion and assumption, and applies to the whole life of information, beginning with its creation. |
| 98 | Nothing is manufactured | Openings, reflective returns, handoffs, digests, accounts of abandoned approaches, advice to successors, reasons for choosing a formulation, kept reviewer commentary and completion reports about mathematics are not made optional: the machinery and the expectations that produce them are removed. Declarations, `Wanted` statements, comments, glosses, bank notes and Library records are never containers for them (DESIGN §5). |
| 99 | Collaboration | Within an active investigation the lead and specialists communicate, criticize and exchange work freely, and the lead explains the outcome to Will. None of it becomes a research resource, is indexed or reaches a later investigation (DESIGN §5). |
| 100 | What remains | Current Lean and what is mechanically derived from it; current observations and governed case evidence; external literature and sources; the question Will commissioned; operational state; and engineering for correctness, access, independence, reproducibility and recovery. Provenance establishes identity, independence, dependence and reproducibility, and carries no opinion or reasoning. A verdict that narrows or fails a declaration counts only with its ground named (DESIGN §9). |
| 101 | Boundaries are stated honestly | A route is closed at the appropriate architectural boundary. Where a general-purpose capability makes exclusion impossible, that is reported as such with the strongest practical isolation. Guidance is never presented as an enforced boundary, and no route is exempted because closing it is inconvenient. Whether CE-40 may finish while such a route remains is Will's decision. |
| 102 | Eradication pass | CE-40 ends with CE-40.7, an independent, multi-agent examination, repair and live verification that historical thinking neither reaches investigators nor is manufactured. CE-40 is not complete until it passes. Its structural checks stay in ordinary CI, on synthetic markers, with no recurring audit or task for Will. |

## What Will keeps

Everything else is ordinary engineering under [ENGINEERING.md §5](../../../ENGINEERING.md#5-standing-authority), including merging, deployment, naming, recoverable cleanup and inherited work.

- What Cascade asserts: changes to adopted statements or definitions, and to what counts as evidence, independence or settlement.
- Grouped decisions on consequential losses of mathematics or evidence in conversion (decision 9).
- Any exception to a calculated classification, such as lost computability, and any adoption despite a failed check (Release rule 1).
- Activating the edition arrangements (decision 49), and adopting each edition.
- Whether CE-40 may finish while a route to earlier thinking remains that cannot be closed (101).
- Opening Phase D.
- New financial commitments, credentials and access grants, irreversible destruction of unique work, and break-glass operations, as ENGINEERING.md §5 lists them.
