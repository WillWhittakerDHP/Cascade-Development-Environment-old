# Phase C — Consolidating

A accumulates, B batches, C consolidates, D deploys. A Phase C commission maintains and compresses a bounded part of the corpus, and owes a decision about every mathematical commitment assigned to it. It leaves the corpus smaller or better organized where the mathematics permits. The lead's skill is [`phase-c-consolidator`](../.claude/skills/phase-c-consolidator/SKILL.md); this page is depth for when a question arises, not a sequence.

## What C maintains

Vocabulary: one name for one construction, chosen by what it is. Equivalences: every proved equivalence consolidated. Redundant hypotheses: a hypothesis a theorem does not need is dropped, and its users are simplified. Duplicate constructions and witnesses: copies merged, uses migrated, the copies deleted. Shared obstructions: where existing limits already rest on, or are instances of, a common result, that is made visible. Dependencies: a module tree organized by mathematics, with each declaration at one home. Consequences of changed definitions: what a change reaches, and what has to follow. Unused distinctions: a distinction on which no question depends, that no witness separates and that no application uses has no recoverable significance and is a candidate for removal.

Compression is measured in the maintained sources: definitions, statements, proofs and lines of Lean. Generated views cost nothing to maintain and are not counted. Removing a `Wanted` that nothing uses and no one would miss is ordinary consolidation. When a `Wanted` is resolved, what it discharges is computed, so nobody maintains instantiated copies of the conditional results. Where a theorem's hypothesis has become unnecessary, consolidate it: discharge the hypothesis in place, migrate the consumers and delete the conditional formulation, rather than keeping both. Remove the `Wanted` when nothing else needs its name. A conditional form stays where it carries its own value.

## A consolidation is bounded

The brief names the modules or the family of constructions and the commitments. Inside that boundary everything may change: organizing concepts, common definitions, the direction of dependencies, which declarations exist and where they live. Outside it nothing does, except the uses a migration must carry. When the work shows that the boundary is wrong, say why in the return and let a successor take the wider or narrower scope. Nothing reopens automatically.

## Decide every commitment

For each assigned commitment say which it is: established (by which declaration, at what scope), answered elsewhere, ruled out (by which limit), required and missing, wanted, or outside scope. For each declaration in scope, the revision either keeps it, rewords it, moves it, changes its meaning or removes it, and `migrate(action="assess")` shows which, with what each change reaches. 
## Isolation and recovery

Develop corpus Lean in the commission's revision, in a Lab workspace of the commission, isolated from `main` until integration ([where the work lives](README.md#where-a-phase-a-b-or-c-commissions-work-lives)). Until the edition arrangements are activated, for a change to the adopted foundation, use a probe: a release-shaped checkout of Cascade on a `probe/*` branch, built offline against the server's shelf. Use `lake build` to test callers and `release_check` to verify the candidate, including the Audit and axiom changes. `release_workspace_create` and `release_check` for a probe use `lean`; `release_publish` needs `release` and refuses probes. Adoption is Will's. If callers are broken, record the exact files and outstanding repairs in a return.

Recover predecessor workspaces with `workspace_list(commission=…)`, and read the revision there: its base, its edits and `migrate(action="assess")`. The returns say what was settled and left unfinished. Recover probes and specialist work with their source pins, receipts and filed returns. Continue inherited work under your own commission, with its actual build and source revision visible. A server workspace outlasts the client, and a job has its own timeout and result lifetime.

A release check of a probe keeps, beside its receipt, the patch from the release tag to the tree it built (`source` in the receipt). A theorem checked there is verified against that particular candidate: the receipt names the base commit, the patch digest, the Lean tree digest, the toolchain and the Mathlib revision, and the server's backups hold both. That is verification, not adoption.

## Compaction in cloud sessions

The stop hooks run when Claude Code itself compacts a session. A session cannot be compacted from outside: `/compact` sent by another session arrives as a message, not a command. An engineering test that needs the stop route uses `commission_stop` (and the interrupted lead's own user to confirm the stop procedure); the hooks' own behaviour is covered by `scripts/tests/cascade_stop_test.py`.

## Juries and enactment

The lead and specialists write mathematics in the revision directly. A proved equivalence is consolidated: one construction, one name, dependents migrated, duplicates deleted, and a technical distinction kept as cases of one construction. The Lexicographer can carry it out, and an investigator who can do it directly is free to, within the revision. A consequential replacement changes or removes a declaration others use, or changes what a statement means. It may be prepared for an independent jury where one is wanted; [jury service in C](../.claude/specialists/COLLABORATION.md#jury-service-in-c) describes the readings. Preparers are witnesses for what they built; jurors read independently first. Judgment is by part, and integration is a part. A counterexample defeats the affected claim whatever else agrees. Judgment names the version of the declarations read. The Archivist's ENACT applies exactly the settled portions of such a replacement to the revision's base, in the commission's workspace only, and names what landed after a partial failure. Bringing the revision into `main` follows the existing merge authority. What settles a question depends on its kind ([conclusions and resolution](README.md#conclusions-and-resolution)).
