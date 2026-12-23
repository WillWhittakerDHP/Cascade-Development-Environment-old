# Consolidation of Cascade's Lean

One definition, one name, every caller migrated, the duplicate deleted. This directory holds the tools that
find duplicate mathematics across Cascade's Lean, answer what already exists, and execute a consolidation in the
research tree, with the ledger of what was done.

Two kinds of use are kept apart. **Asking** reads a stored index and changes nothing: anyone with a research
workspace can do it. **Changing mathematics** builds, migrates and verifies candidate sources in a workspace, by
someone with authority over those sources. After changing a definition, a file or a module, one call says where
it stands and another carries out what the engine can: [the consolidation routine](#the-consolidation-routine).

## Ask what already exists (read-only)

Run `existing.py` with the Lab's `python_script` in any research workspace: `script` is
`CascadeMemory/consolidation/existing.py` and `args` the words below. The Lab lists the same reader in its
capability index as `existing`: `lab(args=["existing", ...])`, or `CascadeLab/bin/cascadelab existing ...` in a
checkout, passes the same words to this script and returns its answer unchanged.

| Question | `args` | Cost |
|---|---|---|
| Is there already a declaration equal or proved equivalent to this one? Where does its family stand, which member survives, who calls it? | `["name", "Cascade.Observation.Resolves"]` (add `"--callers"` for callers by file; a last component such as `"Resolves"` also works; a deleted name answers with its survivor) | about a second, no Lean |
| Does the file I am writing restate something that exists? | `["file", "CascadeMemory/Mine/Draft.lean"]` (several files allowed; `"--all"` also lists declarations with no match; `"--summary"` gives the totals and one line per declaration) | elaborates only those files and the workspace files they import: 3 s for a file over the foundation, plus 30 s once per workspace to compile the reader |
| Show one family in full: members, evidence, survivor, callers, standing with its reason | `["family", "E-021f805225de6b8f"]` (the start of an id is enough; ids come from `name`, `file` and `residuals`, and a family that was merged whole leaves the index) | about a second |
| Which families remain, and why? | `["residuals"]`, narrowed with `"--class"`, `"--standing"`, `"--limit"`, `"--offset"` | about a second |
| What does the search cover, from which revision and build, and what did consolidation remove? | `["coverage"]`; the same account is the generated [index/REPORT.md](index/REPORT.md) | about a second |
| How is all of Cascade organized, and under which final name will a declaration or module stand? | `["organization"]` (areas; `"--depth", "3"` for finer), `["organization", "Cascade.Form"]` (the modules of an area, their current names and leading namespaces), `["organization", "--name", "Form.Joint.SF.inst"]` | about a second |

Reading an answer:

- `was_consolidated_into` (from `file`) and `deleted` (from `name`) say that the declaration existed and was merged:
  they give its survivor, the ledger and the reason. A draft is matched to a deleted declaration by the digest that
  declaration last had; each refresh of the index carries those digests forward for what it removes, for as long
  as the foundation build and the digest tools stay the same. Write the survivor.
- `file` matches a whole declaration as Lean elaborates it, so the order of its binders counts as well as its
  body. A notion written out afresh, or an existing definition applied to arguments under a different signature,
  is not matched. When `file` is silent, ask `name` with the word you would call the notion (a deleted name
  answers too), and `search_theorems(match="shape")` for statements of the same form.
- The server's structural sweep (`sweep_candidates`, and `structural_leads` on `inspect_definition`) is a separate
  instrument. It proposes candidates from the statements of the adopted build and of published research commits
  and records whether each was examined. It does not read this index, and this index does not read it.
- `copies` and `already_exists_as` have the same *canonical digest*: the same construction or statement once
  every Cascade constant is identified by what it is, not what it is called. That is structural identity.
- A *family* adds what a compiled theorem relates (`equivalence_proof`, `alias_definition`) and lower-ranked
  leads (`definitional_copy_loose`, `relabelled_type`, `same_after_unfolding`, `converse_implications`, `half_of_iff`, reordered or
  swapped statements, `special_case`). `special_case` and `alias_definition` are where an existing more general
  declaration shows. A lead is something to read, never a finding.
- `standing` says what was decided about a family and why: merged in part, merged on the foundation candidate
  (it takes effect when that candidate is adopted), a justified difference with its separating reason, blocked,
  needs-foundation, left by the engine, pinned history, untouched, not examined.
- For statements of the adopted build, the server's `search_theorems(match="related")` gives generalizations and
  specializations by instantiation, and `trace_dependencies` gives users; both complement this index.
- The canonical digest does not unfold an abbreviation: two definitions that differ only in writing `Issue W` or
  `Set (Set W)` are not copies of each other. They are the lead `same_after_unfolding`, from a second digest taken
  after Cascade's `@[reducible]` definitions are written out (not projections, instances or structures written out:
  `Abbrevs` in [Dump.lean](Dump.lean) gives the rule). `file` reports it for a draft, under that name, where it finds
  no copy. It proposes and decides nothing: no copy, merge, comparison or preservation verdict reads it. An
  ordinary `def` is still not unfolded.
- An empty answer says only what the index holds. Every answer carries the tree revision, foundation build and
  date of the index, and one line when units were left out of it.
- The Lab returns the end of what a script prints. A long `file` answer therefore ends with a `totals` block that
  repeats its counts and the indexed revision, and `file --summary` is short enough to arrive whole.
- `organization` shows the prospective organization of all of Cascade with planned final names (CE-38). The
  corpus's names are its own: declarations are already under `Cascade.` and modules take `Cascade` for their
  temporary root `CascadeMemory`. The foundation's are *planned*: [foundation-plan.json](foundation-plan.json) is a
  σ plan over adopted 1.0.1, checked by `relocate.py plan-check` without editing the foundation, and applied here
  through the same expansion. Each answer says which names are planned and which are current.
- `after_a_change`, in a `file` answer and in a `name` answer whose family nobody has settled, is the call to make
  once the mathematics has changed: `consolidate.py plan <file>`, read-only,
  [the consolidation routine](#the-consolidation-routine).

## The index, and how it is refreshed

[index/](index/) is generated by `index.py build` and committed, so a fresh workspace has it. It holds the
canonical digest of every declaration read, the families with their standing, deleted names with their
survivors, coverage and compression, and `META.json` with the provenance: tree revision, foundation build,
date, digests of the dump, families and account it was built from, and the hashes of the tools a digest
depends on (`Dump.lean`, `families.py`, `equivalences.py`). Never edit it. `index.py check` refuses an index
that was edited, was built by other versions of those tools, belongs to another foundation build, or no longer
matches the tree's Lean files, or the workspace's dump, families or account; its `compared` line says which of
these it could compare where it ran (a checkout without the tree compares the first three).

**On the server the index is not read from the checkout.** The corpus refresh ([below](#refresh)) makes one from the
corpus head whenever the corpus, the tools or the foundation build change, and `lab_status`, `inspect_definition` and
`search_theorems` read that one. The committed copy is what a workspace's own `existing.py` reads, and what the server
falls back to while it serves no edition.

To write the committed copy again: in a workspace on the revision to be
indexed, after the stages of [Continue a run](#continue-a-run) have produced the build, dump, families, coverage,
account and residuals, run these through `python_script`:

| Step | Script | Arguments |
|---|---|---|
| Write the index into the checkout | `index.py` | `["build", "--source-revision", "<full commit of the tree>", "--workspace", "<workspace name>"]` |
| Verify it against the workspace | `index.py` | `["check"]` |
| Try it | `existing.py` | `["coverage"]` |

Then commit `CascadeMemory/consolidation/index/` from the workspace (`workspace_publish`, or read each file
with `file_read`: every file is under the 2 MB limit and `META.json` lists their digests). A build takes about
half a minute to a minute on a population of 63,000 declarations; the stages before it are the expensive part and are not needed
for an ordinary question.

**Unpublished sources.** Files that reached the tree only from an unpublished Lab workspace are listed by
`population.workspaces.json` and `alternates.json` (their `successor` entries). `index.py build` leaves those
units out by default: no name, path, digest or statement of a declaration whose only source is one of them is
written, families and survivor records that would name one are dropped or reduced, and `META.json` (`left_out`)
counts what was left out. `--include-unpublished` writes everything, from the same inputs. A build stops when it
finds neither list and was not told to include everything.

## Facts

The finder's reader, [Dump.lean](Dump.lean), writes one JSON line per constant of every compiled module
(`<data>/dump/<tier>/<key>/<module>.jsonl`, listed by `INDEX.json`, schema `CASCADE-CONSOLIDATION-DUMP-2`). The
finder, the routine and the comparison engine read the same rows. Besides the skeleton digests (`type`, `value`:
`{d, d0, c, n, nl, sl, ns}`, with `c` the ordered list of constants named), `kind`, `module`, `range` and the
statement fields, each row has the facts in the table below (version 2, CE-38). Three lists, each present only when
non-empty and each in first-occurrence order, hold the literals that are references:

- `nl`: the constants a value names by a *name literal* (`` `Mac.termTwice!_ `` as a `Lean.Name.mkStr` chain: a
  syntax kind's own name in its parser, its `macro_rules` and its unexpander, a quotation's preresolved
  declarations, or `` `foo `` in a meta program). The literal's builders (`Name.mkStr4`, `mkStr6`) are not
  constants of the value: only the reference remains, so a name that grows by two components under σ is the same.
- `sl`: the constants a value prints by a *string* whose text is exactly the constant's full name (a derived `Repr`
  writes `"Old.Ns.T.a"` for each constructor). Kept apart from `nl` so that a reader can tell printed names from
  name literals.
- `ns`: the namespaces a quotation preresolves (`Syntax.Preresolved.namespace`: the current namespace and the
  opened ones, which follow the source's `namespace` and `open`) when they name no constant. A name literal
  written by hand that names a namespace (`` `Cascade `` in a list of library roots) stays verbatim: nothing
  says it follows σ.

A literal is a reference only to what the declaring module itself sees (its imports, transitively), never to what
else was imported beside it, so a row does not depend on how modules are grouped for reading; a literal that names
nothing the module sees stays verbatim in the digest. The canonical digests of `families.py` name `nl` and `sl`
exactly as they name `c`, and count `ns` (a namespace has no content to be named by). The comparison engine maps
all three under σ, position by position (`tn`, `ts`, `tns`, `vn`, `vs`, `vns` in its slim rows): a namespace goes
where its declarations go, when they keep their names under one prefix, or by σ's namespace entry, and a namespace
whose declarations σ sends under two prefixes is unresolved. A string that σ would rename but the source did not
rewrite (relocation edits identifiers, not strings) is refused with the reason `a string naming X was not renamed
to Y`; one that σ leaves in place is accepted.

| Field | Meaning |
|---|---|
| `own` | Who owns the declaration: `{"kind", "parent", "by", "range_independent"}`. `kind` is `generated` when Lean records it as a component of another declaration (`by`: `constructor`, `recursor`, `aux_recursor`, `no_confusion`, `projection`, `matcher`, `ctor_idx`, `reserved_name`, `parent_projection`), or when its declaration range lies strictly inside another declaration's (`range_within_parent`: derived instances, `where` and `let rec` helpers, `@[ext]` lemmas). Names Lean gives to what it generates (`lean_scheme:<s>` for `injEq`, `sizeOf_spec`, `noConfusionType`, …; `internal_name` for `_proof_1`, `_sizeOf_1`, …) count only with `no_range` or `range_within_parent` beside them. `authored` is a declaration with a range of its own outside any other (`independent_range`; a generated-looking name it carries is kept as `name:<tag>`, never as evidence). `ambiguous` has no range and no record: `parent` then names the nearest prefix that is a constant, as a candidate (`prefix_constant`), not as an established owner. `range_independent` is `null` without a range. A suffix, a namespace prefix or a missing range alone never makes a row `generated`. |
| `auxiliary`, `parent` | The earlier fields, kept for older readers: `auxiliary` = `own.kind == "generated"`, `parent` = `own.parent`. |
| `attrs` | `{"simp", "instance", "inst_prio", "reducibility", "ext"}`: the attributes the declaring module attaches, read from that module's own entries in Lean's simp, instance and ext extensions (never from whatever else the reader imported), and the reducibility status. An attribute another module attaches (`attribute [simp] X` elsewhere) is not `X`'s: it is in `attributes_added.jsonl`, under the module that adds it. An erasure (`attribute [-simp] X`) is not subtracted: Lean applies it to the rest of its own file and does not export it, so an importer still has the attribute (`tests/facts_test.py`, `Own/Erased.lean`). A `scoped` attribute counts, and `attrs.scoped` names its namespace per attribute (`{"instance": "A.Local"}`); `inst_prio` is `null` for a non-instance. |
| `axioms` | The axioms the declaration depends on, transitively, sorted (what `#print axioms` reports). Lean stores them for every imported declaration when the module is compiled, so the reader looks them up and walks nothing twice. |
| `comp` | `computable`, `noncomputable` (a `noncomputable` definition) or `na` (a proof, type, constructor, recursor or axiom). |
| `bind` | The complete binder list of the type, outermost first: `[{"bi": "d|i|s|c", "t": {"d", "c", "v"}}]`; `v` lists the earlier binders the binder's type mentions, by position. Instance constraints such as `[Nonempty α]` are data here (`"bi": "c"`). |
| `unfolded` | Only where the statement, body or a constructor names an abbreviation of Cascade's: `{"by", "type", "value", ctor…}`, the skeletons of the parts that do, after the abbreviations named in `by` are written out. For leads (`same_after_unfolding`); no digest, fact, external or comparison reads it (CE-40). |

Beside the rows, `externals.jsonl` (in the dump directory, named by `INDEX.json` `externals`) holds one row for
every constant outside the dumped population that a row's `type`, `value` or `bind` names: `{"name", "root",
"module", "kind", "type": {"d", "c"}, "value_d"}`, with `root` the library (`Init`, `Lean`, `Mathlib`,
`Cascade`, …) and `value_d` a digest of a definition's body or an inductive type's constructors, named (`null` for
a theorem, axiom or constructor). The defining context of a declaration stops at these rows. Each module's
`.attr` file the attributes it attaches to other modules' declarations, and its
`.ext` file holds the rows of the constants of other modules that its rows name (a function of its imports,
reused with its rows); `externals.jsonl` keeps those whose module was not read. `tests/facts_test.py` checks every field on a synthetic
population (two namespaces with a structure `Slot` and authored `Slot.inst`, `Slot.elim`, … beside what Lean
generates).

**The ownership audit.** `ownership.py audit [--old-dump DIR] [--before-tree DIR --before-label REV]` lists the
declarations somebody wrote that the earlier reader (facts version 1, by suffix) took for generated ones: those
in the tree now, and those written at the baseline and deleted since, joined with `mapping.json` and the ledger
(deleted with an entry of their own, verified duplicates, or candidates for an unintended loss). It writes
[OWNERSHIP.md](OWNERSHIP.md) and `OWNERSHIP.json`; `--before-tree` is a directory holding the tree's Lean sources at
the baseline commit, where it was still at `CascadeMemory/Successor` (e.g. `git archive <commit> CascadeMemory/Successor | tar -x -C DIR`).

### Status over the whole corpus (`facts.py`)

`facts.py build` reads the same dump, runs [Status.lean](Status.lean) once over every compiled module, and writes one
row per declaration somebody wrote (`facts.jsonl`, schema `CASCADE-FACTS-1`), the open statements (`wanted.json`), each
file's opening comment (`headers.json`, which word search reads) and `FACTS.json`. `facts.py show NAME` prints one row. The module's docstring lists the fields and defines each role by the
shape of the statement or proof it is read from. Nothing is set by hand.

- **Digests.** `statement` is the statement as written. `closure` replaces every definition it unfolds through by its
  content, so a rename alone leaves it unchanged. `gloss` covers the docstrings of the primitives it is stated with.
  A review stands while `closure` and `gloss` stand.
- **Open statements.** A constant of type `Cascade.Wanted` is one. Lean's own definitional equality decides which
  theorems prove it, refute it, assume it, hold it under further hypotheses or are equivalent to it. Only a theorem
  with standard axioms and no `sorry` settles it. A refutation leaves the results that assume it valid.

The gateway loads these rows with the edition. The structural sweep takes from them its open statements, its limits
matched to hypotheses, and which hypotheses are explicit propositions. `tests/status_test.py` (needs Lean) checks a
fixture of each role and each way of settling.

### The shared resolver (`resolver.py`)

A citation made before a rename, a move or a merge still names its declaration as it was then. `resolver.py build`
composes CE-36's ledgers, `mapping.json` and `ledger/relocations.jsonl` with the facts into one table, and
`resolver.py ask NAME [--module M | --file F] [--digest D]` answers from it:

- `identity`: the same mathematics under its present name. `statement` says whether a cited digest is still the
  present one; a review or an examination stands only at the digest it examined.
- `correspondence`: a recorded merge into a declaration that is not the same statement. It says where to read and
  establishes nothing at the original scope.
- `unresolved`, with the reason and any candidates. An ambiguous name, a reused name, a removal and a pattern in an
  old ledger all end here. A caller that protects independence treats it as a possible match.

### Opening leads (`leads.py`)

`leads.py build` lists what an Architect or a Lexicographer might look at first, computed from the index, the facts, the
resolver and the dump: families nobody has consolidated or explained, files that do not compile, imports none of a
module's terms refer to, theorems stated without any of Cascade's notions, names that carry a label or call themselves
old, retired names still written in a comment, departures from the naming conventions. The file's opening text defines
each kind. The server adds the sweep's candidates and gives a specialist the few that touch its scope
([OPERATIONS.md](../../CascadeServer/OPERATIONS.md), Notices). They are leads: an import can be there for something no
term shows, and a statement in Mathlib's terms may still be new.

### Generated views (`views.py`)

`views.py build` writes readable accounts of the corpus from those rows and nothing else: a landscape of every
development (compact and extended), one page per development (within a size budget, in full, and by construction) and the
open statements. A development is a first-level area of the module tree, foundation and research together. Its
constructions are ordered by how much is stated with them, with worked examples last. What a page has no room for is
named or counted. The compact landscape gives each development the names of its parts (the second level of the module
tree), largest first; the extended one adds sizes, main constructions and links. `atlas.json` is the same corpus as a map: its modules in their developments, what each rests on, and
a fixed place for each, drawn by the Atlas page at `/atlas/lean/`. The settings are in [views.json](views.json); the texts are never edited, and `views.py check DIR`
reports any that differ from what the facts give.

Measured on 26,484 written declarations in 83 developments: the compact landscape is 5,500 characters (about 1,700
tokens) and the extended one 109,000. A development's page is at most 27,500; the full page of the largest is over
500,000, which is why the budgeted page is the default.

## The comparison engine

[compare.py](compare.py) (CE-38, DESIGN §14) answers one question mechanically, with no model calls: *what is the
relationship between revision A and revision B?* Relocation verification, merge verification, integration
assessment, synchronization, the edition comparison and toolchain compatibility all call it. Its inputs are
facts, with I/O only at the edges: `compare(a, b, evidence, config)` is pure.

**Inputs.** A and B are each a dump directory (`INDEX.json`, rows, `externals.jsonl`, and optionally
`observations.jsonl` and `IDENTITY.json` naming the repository, commit, tree digest and build) or a `.json`/`.jsonl`
file of rows. Evidence is a list of ledger entries (`CASCADE-MIGRATION-LEDGER-1`, below), plans, bare mappings or
CE-36's ledgers (`--legacy DIR` reads `ledger/*.json` and `mapping.json` as merges, in CE-36's phase order). A
survivor given as a pattern, a list or nothing stays an unresolved correspondence and is never a mapping.

**Classes.** Every declaration of A gets M0 (identical, literally and in its defining context), M1 (equal only
under σ: moved, renamed, references renamed, or attributes changed), M2 (a checked recovery witness connects the
endpoints), M3 (a demonstrated difference with no preservation evidence, a recorded removal or an unexplained
gap) or the status *unresolved*. Unresolved always carries its kind: `extraction_failed`, `build_failed`,
`migration_evidence_missing`, `sigma_ambiguous`, `dependency_unavailable`, `recovery_chain_broken` or
`observation_withheld`. It never counts as preservation or as loss. The engine decides sameness by name under σ:
the skeleton digests must be equal and B's ordered constant list, and its lists of literals that are references, must be σ of A's, position by position. A reference
retargeted to a different constant with the same structure is therefore a difference. Private names map with their
module. Generated children (`own.kind == "generated"`) map with their parents. Lean writes the main module into
a hygienic name (`SF.match_on_same_ctor._@.<Module>.<h>._hygCtx._hyg.81` from `deriving DecidableEq`), so the
engine moves that module part with σ's module moves, for children and other names alike. A σ entry for a generated
child must name what this derivation gives; if it names something else, or records a removal of a child that Lean
regenerates, the child is `sigma_ambiguous` and lists both names. An `ambiguous` row's candidate
parent is never used. On-demand components (matchers, equation lemmas) take their parent's standing. The defining
context (statements and the definitions they use, through Cascade, stopping at `externals.jsonl`) and proof
grounding are reported separately. A declaration whose own text is unchanged while its context changed is shown as
*locally identical, upstream changed*: it is M3 unless a witness at its own scope makes it M2. Dependents of a
change recovered both ways are unresolved by default (`interchangeable_upstream`). A proof-only change touches
grounding only. Several cases apply to the declaration itself and are not propagated to its dependents: lost
computability, a changed observation (`observations.jsonl`) and an external body changed under the same name and
type without checked preservation (unresolved until it is observed or preserved). A unique structural match for an
unrecorded disappearance is a *proposed* mapping. It counts only once it verifies as a rename (`proposals`:
`verify`, `report` or `off`). Several candidates leave it unresolved.

**Result** (`CASCADE-COMPARISON-1`, decision 72): `execution` (`completed|refused|interrupted|error` with its reason),
`inputs` (identities and facts digests of A and B, evidence entries and digest, tool digests, config, a key over
all of them), `coverage` (declarations, classified, unresolved by reason, authored/generated/private counts,
exclusions, observations), `finding` (classes, additions, merges, reused names, σ summary and digest, `complete`,
gaps, proposed mappings, upstream changes reported once each with their affected declarations, attribute changes,
new axioms, computability lost, evaluation changed, the version as `proposed` or `lower_bound` with what blocks a
number), `records` (one per declaration of A: class or reason, σ target, local/closure/grounding, attribute, axiom,
computability and observation differences, witness) and `action` (what is warranted, granting no authority). A
negative finding is a completed execution. A run that could not complete is a failed check, never a skip
(`check_record`, `as_check` and `release_rule_1` apply Release rule 1).

**Ledger** (`CASCADE-MIGRATION-LEDGER-1`, `ledger_entry(...)`) has one entry per integration, with these fields:
`base` and `head` (revision identities), `kind` (`rename|move|merge|split|restate|remove|reintroduce`), `mapping`
(`declarations` old→new as a dict or as `[{old, new, old_module, new_module}]`, `namespaces`, `modules` old→[new],
`externals` for upstream renames), `removals` with reasons, `reintroduced`, `witnesses`
(`CASCADE-RECOVERY-WITNESS-1`), `preservations` (checked external body changes), `required_observations`,
`evidence`, `authority` and `tools`. Entries compose in order (σ₂∘σ₁). A name that is vacated and later occupied by
a declaration of another origin is marked **reused**. Renaming back is not reuse. A plan (`make_plan`) records the
facts digests and tool digests it was made on. Applying or verifying it against other inputs is refused as
`stale_plan`. A plan grants no authority.

**M2 witnesses** come from `compare.py recover` (Lean, [Recover.lean](Recover.lean), with `Dump.lean`'s digest code
inserted so that its digests are the facts' digests). For a theorem, the adapter must apply the new result at the old
binders. Allowed are instantiation, pairing and projections (currying and uncurrying), abstraction, application of
a hypothesis, `Iff.mp`/`Iff.mpr`, projections of the conclusion and dropped premises. Arbitrary proofs, unused
citations, `sorry` and the deleted result are rejected. A proof argument that uses no hypothesis of the adapter's
context is also accepted (Owner's ruling, CE-38 step 3). It may use only binders it introduces itself and the data
binders that fix its proposition, as in `fun h : False => h.elim` for the premise `False → 0 < n` of `A False`. Such
an argument proves the instantiated premise outright, which only strengthens the recovered use. The witness
records it as `discharged_outright`, with the premise as the proof states it. A proof built with a constant from a
hypothesis of the context is still refused, whether that hypothesis is an old binder or one introduced elsewhere.
A converse adapter makes the witness `both_ways`. For a
definition, a pointwise `=` or `↔` must be proved at the old definition's own parameters. Extra binders become the
witness's recorded `constraints`, which must equal the declared ones, so a dropped `[Nonempty α]` is refused. A
`both_ways` witness with constraints is not interchangeability for dependents. An `Iff.intro` whose direction
ignores its hypothesis is a bare iff between proved propositions and is refused. The printed old statement must be
A's under σ, and the new one B's. A rejection establishes nothing about inequivalence.

**A declaration replaced by an expression.** A ledger's `mapping.replacements` (`{"descB": "flip connects"}`)
records a declaration that has no successor name because the head uses an expression in its place. That declaration
is M3 with accounting `replaced_by_expression`. Its replacement is shown, along with the witnesses that check it.
A statement that uses it cannot be decided by structure: without a witness it is unresolved
(`migration_evidence_missing`), never M0, M1 or M3. A `recover` request can rebuild the replaced declaration from
source (`defs`). The rebuilt declaration's type and body digests must be A's under σ; an abstracted `_proof_n`
counts by position only. The request can also add `bridges` (`descB = flip connects`) that are proved by
definitional unfolding alone. The old statement is then written with the rebuilt declaration and recovered as usual.

*The four pairs at 42bdec58* ([evidence/four-pairs-m2.json](evidence/four-pairs-m2.json)) were first reported by
the facts engineer. They are `B_of_A`, `closed_absent_collapse_B`, `B_determines_A_of_noClosed` and
`different_changes_same_later`, in B3-A01's `preparation/Accounts.lean` against B3-A10's transfer copy
`histories/TransferAccounts.lean`. No pair shares a digest, because A01 states them with `descB` and A10 with
`flip connects`; the finder was right by its own rule. I built only the 15 modules involved, with `-j 1`, in a
disposable worktree of 42bdec58, and dumped A = {Stages, Accounts} and B = {Transfer, TransferAccounts} with facts
v2. σ moves the namespace `Cascade.State` to `CascadeResearch.Transfer.State` and records `descB`, `atReportTime`
and `atEvalTime` as replaced by `flip connects`, `leaksAt _ 0` and `leaksAt _ 1`. It also records three removals
that the copies' docstrings give. Results without witnesses: the four pairs and A10's two `readings_*` theorems
are unresolved. Results with the six witnesses from `compare.py recover`: all six are **M2, checked both ways**.
Each adapter applies the A10 theorem, and its converse applies the A01 statement, both by `rfl` unfolding of the
rebuilt definition. The comparison is then complete: 194 M1, 6 M2, 7 M3 (3 recorded removals, 3 replaced
definitions, one equation lemma of `descB`) and 0 unresolved.

```
compare.py run --a FACTS --b FACTS [--evidence LEDGER ...] [--legacy DIR] [--config FILE] [--out DIR] [--json]
compare.py verify-relocation --a FACTS --b FACTS --sigma FILE [--out DIR]      exit 0 certified, 1 not, 2 not run
compare.py synchronize --pin FACTS --workspace FACTS --target FACTS [--evidence LEDGER ...]
compare.py compose LEDGER ... [--legacy DIR]
compare.py recover --a FACTS --b FACTS --requests FILE --imports MODULE ... [--lean-path DIR]
compare.py observe --requests FILE --imports MODULE ... --out observations.jsonl
compare.py selftest
```

From a Lab workspace, run it through `python_script`: `script` is `CascadeMemory/consolidation/compare.py` and
`args` are the words above, with dump directories under the data directory (`tree.py` settings). It uses the
standard library only, no network and no git. The report is short and ends with the `VERDICT:` line, because the
Lab returns the tail. `--out DIR` writes `result.json` and `records.jsonl`, and `--json` prints everything. On the
whole dump (63,993 declarations) a self-comparison takes about 8 s.

**What it does not establish.** It cannot say that two different statements mean the same thing without a checked
witness, and it does not search for one: a failed search is no proof of inequivalence. History never decides a class:
the endpoints do (A → B → A is M0). It does not decide whether a consumer's *proof* still compiles beyond M1, or
whether an M3 is a change of meaning. External proof changes are invisible (`value_d` is `null` for theorems).
Observations are only as complete as the requests that produced them. Coverage needs facts version 2: a version 1
dump compares structure only, and its missing attributes, axioms, computability and externals are blocking
exclusions. Unread modules of A are a blocking exclusion unless `allow_missing_facts` names `unread_modules`, and
that leaves the exclusion recorded. Tests: `tests/compare_test.py`. The classification, composition and
Release rule 1 tests take about 6 s without Lean. The Lean-backed recovery and boundary fixtures take about 80 s
and skip when Lean is absent.

### Before a change joins main (`assess.py`)

Every pull request that touches Lean is compared with the base it would join (`memory.yml`, job `assessment`), and so is every push to `main`. The job reads both revisions with one reader, compares them with the engine and the ledger entries the change adds, and keeps the comparison as an artifact.

It refuses a change when:

- a file that compiled before no longer does;
- a declaration that a review, a Library record, a bank application or a Laboratory instrument cites is gone or renamed, and the ledger doesn't say so. If the server can't say whether it is cited, that is refused too;
- the comparison of the change itself is unresolved;
- it changes adopted mathematics outside a candidate (M2 or M3), until the edition arrangements are activated;
- it brings in an axiom the corpus doesn't accept.

Everything else is shown: other changes in meaning, uncited removals, attributes, computability, reused names. Make a rename with `relocate.py` and it records itself. Record a removal with `assess.py remove NAME --reason TEXT`.

`relocate.py` renames declarations where they stand and moves whole modules. To move one declaration into another existing module, move it by hand, build, and record it: `assess.py moved OLD=NEW --reason TEXT`. The entry only says which is which; the comparison decides whether the statement is the same, and shows a changed proof. Anything that cites the old name is then led to the new one.

`assess.py pair --base COMMIT [-j N]` runs the same check here. `judge` compares two dumps, or two files made by `compare.py pack`. What the comparison could not settle becomes a question with a key and the expertise it asks for. The key stays the same while the evidence does.

The server answers one thing for this check, without a token: `POST /status/cited {"names": […]}` returns those names that a record cites, and nothing about which record. Memory cards are not counted.

`assess.py published` makes the comparisons an edition carries: against the edition before it, and of the whole corpus against the adopted release.

### The release against the prospective whole body (`accounting.py`)

`accounting.py run` compares the adopted release's mathematics with the body the unifying edition would have: the foundation under `foundation-plan.json` and the corpus under one root, projected from today's facts until there is a compiled one to give it (`--unified`). It counts the population a second way, sets aside the merges made only on a foundation candidate, and plants two defects to see them caught. `accounting.py recoveries` tries those merges as checked recoveries. The result, and what it leaves for CE-41, is in [evidence/ce40-accounting](evidence/ce40-accounting/README.md).

### Bringing a workspace up to date (`sync.py`)

`sync.py plan --pin REVISION --target REVISION` reads a workspace's changed files over the kept reading of the revision it began from, composes the ledger between the two, and says which names it can rewrite at the sites Lean itself resolved, and what is left: a declaration both sides changed, a name `main` has since taken, a use of a name now given to something else. `apply --plan ID` makes those edits and has the engine compare the workspace's own declarations before and after; any class but M0 or M1 refuses, except where the plan had already said it could not rewrite. `assess` is the check before a merge, for a workspace. On the server these are `workspace_sync(main=…)`.

## Population and search interface

The canonical searches read **one current population** (DESIGN §4): the adopted foundation's own modules, every
compiling module of the research tree (`tree_root`) and the maintained subjects, at the revision and build the
consolidation dump records. `population.py` makes it searchable by statement pattern without a second unit list or
build: it reads the dump's `INDEX.json`, imports every dumped unit into import-all modules, and traces them once
with CascadeLab's DeclTrace (statement trees, CASCADE-STREE-1).

| Step | Script | Arguments |
|---|---|---|
| Make the population (after the build and dump of [Continue a run](#continue-a-run)) | `population.py` | `["build"]` (the server form: `["build", "--no-foundation"]`, the foundation being served from the adopted build's own index) |
| Is it the one made from the dump now present? | `population.py` | `["status"]` |
| Search it here, with the gateway's own code | `population.py` | `["search", "pattern", "Relation.ReflTransGen ?E ?a ?b → ?P ?a"]`, `["search", "related", "<declaration>"]` |
| Compare with Loogle over the same population | `pattern_compare.py` | `["run", "--loogle", "<command starting Loogle on CascadePopulation<k>>", ...]` (one per group; without `--loogle`, the pattern side only) |

Two files of the research tree declaring one name cannot be imported together (a commission's file and its
inherited maintained copy, for example), so the units are grouped: as few import-all modules
(`CascadePopulation0`, `1`, …) as keep each group free of a collision. On the tree of 19 December 2026 that is three
(1,047, 21 and 3 modules). The build takes 2 min 22 s to 2 min 46 s at one Lean process (two local runs): 8–13 s to
compile the import-all modules and 116–133 s to trace them, for 49,453 traced declarations.

It writes `<data>/population/`: `POPULATION.json` (schema `CASCADE-POPULATION-1`: tree root, revision, foundation
build, digests of the dump index, of `DeclTrace.body.lean` and of `population.py`, generation time, every unit left
out with its first error or reason, cost) and `structure.jsonl` (one row per declaration: statement tree, kind,
module, unit, file, line, tier). A Lake-style `.trace` beside each import-all `.olean` lets a cache keyed to it
(Loogle's on-disk index) be reused for this population and rebuilt for the next.

**How a caller names the population** (`search_theorems`, every `match` but `loogle`, which has its own index of the
same corpus; `name` also covers Mathlib):

| `population` | Reads | When it is not served |
|---|---|---|
| omitted | the current population | the adopted build (and, for pattern and related, the experimental index), with the reason in `population.current_population` |
| `"current"` | the current population | refused, saying why (absent, unreadable, or made for another foundation build) |
| `"adopted"` | the adopted build; pattern and related add the experimental index | |
| anything else | refused | |

Naming a `build` keeps that build's own index. **What is returned:** every answer carries `population`: its name,
what it holds, tree root, revision, foundation build, dump digest, generation time, `current`, and coverage
(units by tier, units left out, each with its first error or reason: did not compile, blocked by one that did not, a
negative control or declared history). Rows carry `corpus` (`foundation:<build>`, `research:<revision>`,
`maintained:<revision>`), `file` and `line`. A pattern of constants alone (`"Finset.sum"`, `"Finset.card,
Set.Finite"`) finds every statement mentioning them, as Loogle does. Per-commit experimental Lean is not part of the
current population: deliberate historical search keeps `population="adopted"`. **What is refused:** an unserved
population name, `population="current"` when none is served or it was made
for another foundation build, a pattern that does not parse.

**On the server.** The gateway reads the served corpus edition's population ([Refresh](#refresh)), checks the file
against its digest and the population's foundation build against the active build, and stamps every answer with the
edition's currency. `$CASCADE_POPULATION_DIR` overrides the place. The sweep reads the same population.

## Refresh

`refresh.py build --out DIR --source-revision SHA` makes one **edition**: everything generated from the corpus, from one
tree build and one dump, in this order.

| Stage | Tool | In DIR |
|---|---|---|
| tree, dump | `tree.py build`, `finder.py dump` | |
| families, residuals | `finder.py families`, `account.py residuals` | |
| index | `index.py build` and `check` | `index/` |
| population | `population.py build --no-foundation` | `population/` |
| facts | `facts.py build` | `facts/` |
| resolver | `resolver.py build` | `resolver/` |
| views | `views.py build` | `views/` |
| leads | `leads.py build` | `leads/` |

`EDITION.json` is written last. It names the revision and foundation build and, for every stage, the digests of the code
and settings that made it, of what it read and of what it wrote. The scratch directory is kept between runs: the tree
and dump redo only the files that changed, and a later stage is reused when its code, settings and inputs are the same.
A family's standing comes from the ledgers; the engine's own reasons for leaving a family are carried from the committed
index by the family's digest, so a family that changed since is `not examined`.

A tree file that does not compile is left out and named. A file that failed for a reason outside its text (an import
that is not installed, a compiler that was stopped) ends the run instead, because the edition would silently lack it.

On the server `cascade-corpus-refresh` runs this and `loogle_corpus.py` whenever an input changes
([OPERATIONS.md](../../CascadeServer/OPERATIONS.md), Corpus refresh). To run it locally, set
`CASCADE_CONSOLIDATION_PORTABLE=1`, `CASCADE_FOUNDATION` (provisioned with `--full`: the tree imports more of Mathlib
than the foundation does) and `CASCADE_CONSOLIDATION_DATA`.

## Settings

The tree root, the scratch directory and the index directory are settings, read by `tree.py`:

| Setting | Value here (`settings.json`, else the default) | Environment |
|---|---|---|
| `tree_root` | `CascadeMemory` | `CASCADE_CONSOLIDATION_TREE` |
| `data` | `.work/consolidation` (git-ignored); a workspace that already holds `.work/ce36` keeps using it | `CASCADE_CONSOLIDATION_DATA` |
| `index` | `CascadeMemory/consolidation/index` | `CASCADE_CONSOLIDATION_INDEX` |
| `pinned` | `["Pinned/"]`: paths under the tree root (a directory ends with `/`) | `CASCADE_CONSOLIDATION_PINNED` (comma-separated) |
| `module_root` | `.`, the repository: `CascadeMemory/A/B.lean` is module `CascadeMemory.A.B` | `CASCADE_CONSOLIDATION_MODULE_ROOT` |
| `exclude` | the directories under the tree root that are not part of it, listed below | `CASCADE_CONSOLIDATION_EXCLUDE` (comma-separated) |
| `compiled` | `{"CascadeMemory/Inherited": ".", "CascadeMemory/Tooling": ".", "CascadeMemory/Pinned": "CascadeMemory"}`: repository directories outside the population whose files are compiled where a tree file imports them, named from the given directory | `CASCADE_CONSOLIDATION_COMPILED` (`dir=base,…`) |

The layout (CE-38). With `"tree_root": "CascadeMemory", "module_root": "."` the file `CascadeMemory/Support/X.lean`
is module `CascadeMemory.Support.X`, an import resolves as plain Lean resolves it (the name as a path from the
module root), nothing is "outside" the tree, and `exclude` keeps directories out of the population
(`Controls`, `History`, `Inherited`, `Pinned`, `Tooling`, `bridges`, `consolidation`, `recovery`, `subjects`,
`tools`). A `compiled` directory (Inherited copies, pinned sources, tooling) is outside the population but
compiled where a population file imports it, with its own module names (pinned sources keep `Pinned.…`): it is
read with the tree and never edited, moved or renamed, and a batch that renames a module such a file imports is
refused. Bridges are checked at their own pin (`memory.py bridge`), not here. The build passes `-i` to Lean, so every
compiled row leaves an `.ilean` (Lean's reference data) beside its `.olean`; a row missing either is compiled
again, and the artifacts, the layout and the file's module name are in its key and in `BUILD.json`. A row keeps
every diagnostic (`messages`: errors and warnings with kind and position, up to 200, with the total when cut).

`pinned` names material brought into the tree at a verified pin and kept as it came. The engine and the routine
never delete a declaration from a pinned file, never rewrite one and never move a caller onto one: a pinned
declaration takes no part in a merge, as copy or as survivor. A family whose other members are all pinned stands
as `pinned history`, which is settled, not actionable and not blocked. A merge whose caller is in a pinned file
is left to judgment, and `migrate.py run` stops before writing anything if a pinned file would change.

A Lab job starts with an empty environment, so in a workspace the settings are changed by a `settings.json`
beside the tools (`{"tree_root": "CascadeMemory"}`); the environment variables serve portable runs. When
the research Lean moves to another root, that one entry changes and the index is refreshed.

## Corpus integrity

`memory.py check corpus` (run by `memory.yml` on pull requests into main and pushes to main, never on a `lab/*`
push alone) runs `integrity.py check` over the tree root above and the maintained subjects' directories:

| Check | Refuses | Without Lean |
|---|---|---|
| `sorry` | a declaration whose transitive axioms include `sorryAx` | left |
| `axioms` | an axiom outside the standard three, with one dependency path to it | left |
| `duplicates` | a declaration name with two home modules; a module name (any letter case) with two files | module names |
| `final_names` | a corpus module or declaration whose `Cascade.` final name collides with the foundation plan's (`relocate.final_name_check`, plan `foundation-plan.json`) | left |
| `labels` | a module path or namespace component that is a registered commission label in any spelling, or one followed by a non-digit (`ci/commission-labels.json`, `COMMISSIONS`, `RECOVERIES`) | module paths |

The checks run twice in `memory.yml`. The quick job has no Lean: it decides what the files alone can, and says the
rest is left. The job that compares the corpus before and after a change has just read all of it, so it runs every
check on that reading (`integrity.py check --dump`), whenever the change touches corpus Lean, these settings, the
labels, the foundation plan or the release. Nobody regenerates or commits anything for them.

`integrity.json` says which checks are enforced; a reported check never fails the run, an enforced one fails on a
finding or when it could not run. *Could not run* covers a dump that is not current, a labels file that lacks a
commission whose `COMMISSIONS/<ID>` directory the check can see, a missing plan and an absent
`relocate.final_name_check`; a file that did not compile leaves the declaration checks *incomplete*. Role words
(`role_words`) are listed as Lexicographer leads, never refused.

```
integrity.py check [--dump .work/consolidation/dump]
integrity.py labels [--dump DIR] [--accept-stale-labels] [--report-out FILE]   # labelled components grouped by label
```

## Rename and relocation (`relocate.py`, `migrate.py rename|move`)

DESIGN §12 "Rename and relocation". One batch is a mapping σ over declarations, namespaces and module paths
(JSON: `{"declarations": {old: new}, "namespaces": {old: new}, "modules": {old: new}, "module_prefixes": {old: new}}`,
or the convenience flags `--decl`, `--namespace`, `--module`, `--module-prefix`, each `OLD NEW`, repeatable).

    relocate.py dump                                   build the tree with reference data and dump it (planning input)
    relocate.py plan --namespace Alg Cascade.Algebra [--out PLAN.json] [--json]       read-only
    relocate.py apply --plan PLAN.json --commission CE-38 [--participant P]           or --batch SIGMA.json ...
    relocate.py verify --a DUMP --b DUMP --sigma FILE  the engine's relocation check
    relocate.py final-names --corpus DUMP --foundation DUMP --plan FOUNDATION-SIGMA.json [--corpus-sigma FILE]
    relocate.py plan-check --foundation DUMP --plan FOUNDATION-SIGMA.json [--corpus DUMP]
    relocate.py residue --namespace OLD NEW            non-Lean text that names an old name or path
    relocate.py set-aside --moves MOVES.json [--phase P] --commission CE-38    take files out of the population
    migrate.py rename plan ... / migrate.py move apply ...   the same, with the ledger kind fixed

From a Lab workspace: `python_script` with `CascadeMemory/consolidation/relocate.py` and the same arguments.

**Plan** (default, read-only). σ is expanded over the dump to declaration level, deterministically: explicit
entries, then generated children with their parent, then predicted names of auto-named instances, then namespace
rules (longest prefix); a private name follows its module. Every site comes from the `.ilean` reference data:
declaration names, references, fields and constructors, dot notation, `open`/`export` lists, attributes, notation
bodies. Each rewritten reference takes the shortest form that a model of Lean's name resolution (enclosing
namespaces, root, open namespaces, over the dump and every constant the reference data names) resolves to exactly
σ(target), else `_root_.` and the full name; unchanged references whose resolution a new name could capture are
checked again. `namespace`/`end` lines and `open`/`export` namespace tokens follow namespace rules; imports and
file paths follow module moves (and a destination layout given with `--to-layout`). Backticked full names in
comments are rewritten; other mentions are listed. The plan refuses before anything is edited on: σ naming what A
does not have, a collision (with the digest relation: duplicate for the merge routine, or genuine conflict), a
stranded authored child (`Slot.inst` left behind its moved parent), a shadowing alias (`export`), unread modules
other than declared and untouched ones, and any site the reference data cannot decide (name literals, quotation
and macro bodies without reference data, dot notation or fields whose target leaves its type's namespace, a
namespace moved outside its enclosing one, overlapping edits). A plan is bound to the sources, build, facts and
tools, grants no authority, and a stale plan is refused.

**Apply** (explicit, with `--commission`, as `consolidate.py apply`). Per batch, all or nothing: edits and moves,
a rebuild of the changed files and everything importing them into a trial build (sharing unchanged artifacts), a
fresh dump, and `compare.verify_relocation(A, B, σ)` over the whole dumped population. Certified: the trial build
and dump become the tree's, one `CASCADE-MIGRATION-LEDGER-1` entry is appended to `ledger/relocations.jsonl`
(σ at declaration level with modules, base and head identities, facts digests, tool digests, the verification,
the residue left). Otherwise every tree file is restored byte for byte, and the trial's diagnostics (warnings
included) are kept under the data directory. A later batch is planned on what the earlier ones left. An
unchanged retry does no work: a certified σ is "done before"; a failed one on the same inputs is "blocked".

σ may also carry `"file_namespaces": {module: {old: new}}` for a namespace split across files: in that module's file
`namespace`/`end` lines follow the rule, its declarations take the longest matching rule (file rule winning a tie),
and its auto-named instances are predicted from it. An `open F (a b)` whose names go to several namespaces becomes
one `open` per target namespace; an `open F` of a namespace σ empties opens every namespace its members went to.
When a batch changes modules, namespaces or sources a subject names, `subjects/*/subject.json` (`modules`,
`namespaces`, `display_strip`) is rewritten in the same batch, and `memory.py facts SUBJECT --portable` and
`memory.py check all` must pass or the batch rolls back. Frozen subjects (`subjects/FROZEN.json`) are left as they are. `negative_controls.json` follows file moves.

**Set-aside.** History, scratch, negative controls, pinned sources and tooling leave the population verbatim, each
with its reason (`history`, `scratch`, `negative control`, `pinned`, `tooling`) and destination: an excluded
directory, or a compiled one for a file the population imports (its importers' import lines follow when its module
name changes). Its check: the remaining population's facts are M0 under the identity, every file is
byte-identical at its destination, and nothing left in the build imports a file set aside out of it. The ledger
records a `remove` entry. `organize/sigma_build.py` writes the CE-38 steps (`moves.json` by phase, `layout.json`,
`sigma.json`) from the survey plan and `organize/overrides.json`.

# Changing mathematics

Everything below builds or edits candidate sources. It runs in a workspace on those sources, by someone with
authority to change them, and never as part of a question.

The candidate tree (the `tree_root` setting), its ledgers and its account travel with the tree's own branch. A
checkout without them has the tools and the read-only part above.

## What is where

| | |
|---|---|
| `../` (less the excluded directories) | The research corpus: every live research Lean file, in one buildable tree organized by mathematics. A file's module name is its path from the repository, so any file can import any other. Consolidation happens here. |
| `population.json` | The fixed population the tree was assembled from: every research `.lean` path over all fetched branches, the commit of its live version, alternates, and what was excluded and why (`assemble.py`). |
| `tree.py` | `normalize`, `graph`, `build`, `status`: the tree's import graph and an incremental parallel build against the adopted foundation. |
| `finder.py`, `Dump.lean`, `families.py`, `equivalences.py`, `coverage_report.py` | The finder: reads every compiled declaration (foundation and corpus) and groups them into families — definitional copies, duplicate statements, proved equivalences between definitions, aliases, and lower-ranked leads. Nothing is read from names or text except constructor and field labels. |
| `migrate.py` | The engine: executes the merges that need no judgment and proves they changed nothing but names. |
| `consolidate.py` | [The routine](#the-consolidation-routine): one call over the tools above and below, read-only by default, with a verdict. |
| `negative_controls.json` | Optional. Tree files that are meant to fail, each with the error it must fail with; the routine counts them apart. |
| `ledger/*.json` | What each run or engineer merged, deleted, took back or left, with reasons. |
| `baseline.build.json`, `baseline.declarations.json` | Build status and written declarations of the tree as first assembled. |
| `baseline.stats.json` | The file and line counts of that tree (`account.py base-stats --base 0c710500`), so that a workspace without git can make the account. |
| `account.py`, `ACCOUNT.md`, `RESIDUALS.md`, `mapping.json`, `residuals.json` | The before/after account; every family the finder still reports with where it stands; every deleted declaration with its survivor. |
| `facts.py`, `Status.lean`, `views.py` | [Facts](#status-over-the-whole-corpus-factspy) about every written declaration, and the [views](#generated-views-viewspy) made from them. |
| `resolver.py` | [The shared resolver](#the-shared-resolver-resolverpy): what a declaration cited earlier is now. The bank, the Library, the research service and the gateway read its table. |
| `sync.py` | [Bringing a workspace up to date with `main`](#bringing-a-workspace-up-to-date-syncpy) by name, with a plan first. |
| `assess.py` | [What a change does to the existing mathematics](#before-a-change-joins-main-assesspy), and whether it may join `main`. |
| `leads.py` | [Opening leads](#opening-leads-leadspy) for the Architect and the Lexicographer. |
| `refresh.py` | [One coherent edition](#refresh) of the index, population, facts, resolver and views from one build; what the server serves. |
| `index.py`, `index/` | The stored index an ordinary question reads, generated from the dump, families and account, with its provenance. |
| `existing.py` | The reader: by name, by file being written, by family; residuals and coverage. Read-only. |
| `configuration.py` | These settings against the tree: every configured path exists, and no `historical_dirs` exemption outlives the material it covers. Needs no Lean, no build and no network. `--self-test` plants each defect and verifies it is refused. |

## The consolidation routine

`consolidate.py` is the one call to make after changing a definition, a file or a module, or for the whole tree.
It runs the stages of [Continue a run](#continue-a-run) in order, only as far as their inputs have changed, and
ends with one verdict. It implements none of them: the build is `tree.py`, the reading and grouping `finder.py`,
the merges and their proof `migrate.py`, the standing of each family `account.py`, the stored index `index.py`.

Run it with the Lab's `python_script` in a research workspace that holds the tree: `script` is
`CascadeMemory/consolidation/consolidate.py`, and `args` are:

| Purpose | `args` |
|---|---|
| **Plan** (the default; edits no tracked file): where does this stand, and what would `apply` do? | `["plan", "CascadeMemory/Support/Grounds/Grounds.lean"]`. The target is a file or directory of the tree (with or without the tree's prefix), a module name or prefix (`"Research.B005"`), or a declaration name (`"Cascade.Observation.Resolves"`); several are allowed; `"--whole-tree"` takes everything. `"--no-build"` reports from the results already in the workspace and marks what is stale or missing. `"--no-widen"` does not ask the stored index about copies in files outside the built set. `"--json"` gives one JSON document. |
| **Apply**: carry out the supported merges, in rounds, until none is left | `["apply", "--label", "grounds", "--commission", "C001", "CascadeMemory/Support/Grounds/Grounds.lean"]` (or `"--whole-tree"`); `"--max-rounds", "N"` (default 8), `"--participant", "ID"`. In a Lab job, which has no git, add `"--source-revision", "<the workspace's base commit>"` so that the refreshed index can name the tree. |
| Continue a label after a stop or an interruption | `["apply", "--label", "b005-scope", "--resume"]`; with `"--whole-tree"` it widens the label to the whole tree |
| What is running now, the last finished result and the checkpoints | `["status"]`, or `["status", "--label", "b005-scope"]`; `"--json"`; `"--expect-build", "<build id>"` to be sure the answer is that build's |

The other options of `plan` and `apply`: `"-j", "N"` compiles N files at a time (default 4); `"--fresh"` does not
reuse a recorded clean result. Of `apply` only: `"--out", "DIR"` writes the account and the index under DIR
instead (never inside the live directories for a build that is not the adopted one); `"--workspace", "NAME"`
records the Lab workspace in the index; `"--base-stats", "FILE"` gives other saved baseline figures than `baseline.stats.json`, which the
before/after account needs where there is no git; `"--include-unpublished"` is passed to `index.py build` and
keeps in the index what the lists of [unpublished sources](#the-index-and-how-it-is-refreshed) would withhold, so
use it only for an index that is not published.

On another foundation than the adopted one, add `"--expect-build", "<build id>"`; the routine passes it to every
stage. Against a candidate foundation it is started as `candidate.py run --commit <sha> -- consolidate.py ...
--expect-build <candidate build id>` and runs unchanged: see
[Building against a candidate foundation](#building-against-a-candidate-foundation).

**What a plan covers.** The affected set is the target's files, every file that imports one of them, directly or
not, and what all of those import. For that set the scratch build, the dump and the families are brought up to
date (a file whose text and imports are unchanged is not compiled again), and the report gives: coverage (`ok`,
`failed`, `blocked`, `stale`, `missing`), the families touching the set, the merges the engine supports, the
families it cannot merge with the reason, and what `apply` would rewrite. A changed foundation build or a changed
tool makes every earlier result stale. A file that compiles and that the finder could not read (its reader
failed on it) is in no family and is compared with nothing: it is named, and the verdict is `incomplete`.

**Copies in files that are not built here.** A plan of part of the tree compares the target with the files it
builds, and a copy of one of the target's declarations can sit in a file that neither imports the target nor is
imported by it. The plan therefore asks the stored index, with `existing.py`'s own lookup, about every declaration
of the target files, and adds to the affected set each tree file outside it that the index names as holding a
copy (same digest, or a loose copy), with what that file imports: `Added N file(s) that the stored index says
hold copies of the target's declarations: ...`. They are built, read and compared like the rest, so the merge
shows as supported and `apply` can make it. The index asked is this build's own where the routine has written
one, else the one in the checkout; it must be whole, made by the same digest tools, on this foundation build and
for this tree. When there is none, or it is another build's, the report says that the lookup was **not made**
and why, and a plan of part of the tree is then never `clean`: it is `incomplete`, or `actionable` when the files
it did build hold supported merges, with the same sentence among the reasons. `--whole-tree` builds and compares
everything, and `--no-widen` (like `--no-build`) asks nothing, adds nothing and says in the verdict line that
copies in the other files were not looked for. Nothing is asked when every tree file is already built here, since
the comparison is then with all of them, or when no file of the target compiles, since there is then no
declaration to look up and the failure is what the report gives. `apply` takes the same files in. The index
describes the revision it was made from: a copy written since, in a file not built here, is not in it, and the
report says when the tree has changed since.

**The files it counts.** The report gives the number of tree files, and `tree.py status` counts a few more: the
files of the import graph, which are the tree's own and the files of a `compiled` directory that a tree file
imports. What is kept beside the tree (`Inherited`, `bridges`) is not made of tree files: `finder.py dump` compiles every one of them at each dump, whatever the target,
and reads them like tree files. The routine counts and names them in every report (`Maintained subjects ...: 20
file(s): ok 19, failed 1`). One that fails, or is blocked behind one that fails, keeps the verdict from `clean`
exactly as a tree file does, unless `negative_controls.json` declares it. A bridge imports tree files; in a plan
of part of the tree where those are not built, the bridge could not be compiled, which is said (`not judged
here`) and is not held against it. A round of `apply` after which a maintained file that compiled no longer does
is not kept.

**Negative controls and declared history.** `negative_controls.json`, when present, declares two kinds of tree
file that do not compile on purpose:
`{"schema": "CASCADE-CONSOLIDATION-NEGATIVE-CONTROLS-1", "controls": [{"file", "reason", "expected_error"}],
"history": [{"file", "reason"}]}`; `history` is optional. A tree file is named by its path under the tree root
(the tree's prefix may be written); a maintained file outside the tree, such as a bridge kept as it came, by its
path in the repository (`CascadeMemory/bridges/NAME.lean`).

- A **control** is meant to fail. One that fails with its recorded error is expected and is counted apart from
  the failures. One that fails otherwise is a failure. One that compiles is a failed check, and so is one that
  is recorded and not in the tree (renamed or removed), whatever the target: the check it makes is not made.
  A control **set apart** outside the tree (`CascadeMemory/Controls/`, or a directory the layout excludes; named
  by its path in the repository) is compiled on its own, outside the population, against the tree's build, the
  maintained files' build and the foundation, for every plan, and judged the same way. Its result is kept in
  `controls-build/STATUS.json`, keyed by its text, the oleans it imports and the foundation. One that cannot be
  judged here (a tree file it imports is not built and current, `--no-build` with no kept result, no Lean) is
  `not_read`, and the verdict is not clean.
- **History** is a snapshot that is kept and not maintained. A listed file that fails, and every file blocked
  only behind listed files, is *excluded*: counted as `excluded`, named in every report, and said to be **not
  compared** in the report and in the verdict line (`... clean ...; 4 negative control(s) failing as expected; 38
  file(s) excluded as declared history (not compared)`). Excluded files are never counted as covered. A file
  blocked behind a listed file and behind an ordinary failure as well stays `blocked`, and the verdict
  `incomplete`. A listed file that compiles is a notice to remove the exclusion, and is compared like any file.
  History set apart outside the tree (`CascadeMemory/History/`) is excluded as it is (`excluded_history.set_aside`):
  named, not compiled, not compared, and not missing. Only a listed file that is nowhere is reported missing.

Anything else that fails keeps the verdict `incomplete`.

**Verdicts.** The last line of `plan` and `apply` is `VERDICT <word> (exit N): <reasons>`, and the exit status is
the verdict's. Only `clean` is a pass. `status` only reads what was recorded: it shows the last verdict line, with
the exit that run had, and itself exits 0, so read its line and not its exit. With `--expect-build` it exits 3,
and shows nothing, when the place it was asked in is not on that build.

The report a person reads is short: every list of names shows the first few and says how many more there are
(`A, B, C +35 more (--json)`), a whole-tree result stays well under 3000 characters, and the verdict is the last
line. The Lab returns the end of
what a script prints, so a longer report would lose its beginning. `--json`, and `status --json`, list everything.

| Verdict | Exit | Meaning |
|---|---|---|
| `clean` | 0 | Every file of the affected set and every maintained file compiles (expected negative controls and declared history aside, both named in the line), every result is current, nothing to merge, no family unsettled, and for part of the tree the stored index was asked about copies elsewhere (or `--no-widen` said not to, which the line states). After `apply`, also: the account and the index describe the tree as it is. |
| `actionable` | 10 | The engine supports merges; `apply` would make them. |
| `incomplete` | 11 | Results are stale or missing, a compiled file was not read by the finder, the lookup of copies outside the built set could not be made, a file of the tree or of the maintained subjects fails or is blocked by a failing import, or the account and index could not be refreshed. |
| `blocked` | 12 | A family needs a merge the engine cannot carry out, and no ledger has settled it as a justified difference, as pinned history or as already done. A hand merge with its ledger, or an entry in `ledger/kept.json`, settles it. A family merged on a foundation candidate that is not adopted, or asked of the foundation, also counts, and is reported as waiting on the foundation: on the released foundation its members still stand. Also: every merge the engine would plan was already tried by an `apply` on this same tree, with the same tools and ledgers, and taken back; the report names the label, the round, the engine's reason and the checkpoint. |
| `stopped` | 13 | A failed check (a negative control compiles or is not in the tree, `migrate.py verify` found a changed declaration, a file that compiled no longer does, a rewritten file the finder cannot read, a control that no longer fails as recorded, a changed pinned file, a deleted name still there), an error of the routine itself, no progress, or `--max-rounds`. |
| `refused` | 14 | The call did not start. `plan` or `apply`: another plan or apply is at work in this workspace (`status` says which, since when and at what stage). `apply`: no commission; uncommitted changes it cannot tell from its own; a git repository that cannot answer; without git, a checkpoint of this label that the tree no longer matches (and no `--resume`); an interrupted round of this label without `--resume`, or of another label; another apply at work in the workspace; a checkpoint from another foundation build; `--out` inside the live directories. |
| | 2, 3 | A usage error; a tool that could not run (no tree in this checkout, no Lean environment, a stage that failed). |

When several hold, the verdict is the first of: a failed check, stale or missing results, supported merges,
failing files (and a lookup that was not made, or an account and index not refreshed), unsettled families or
merges already tried; the line names the others. Families that are only leads (something to read)
do not block.

**Who may run `apply`.** `apply` edits Lean sources and deletes declarations, so it belongs to whoever holds
authority over those sources under a commission: the Archivist carrying out a DIGEST or an ENACT, the Phase C
consolidator, an engineering lead, or a specialist the lead of that commission has dispatched to do it (the
dispatch is the authority; pass the specialist's participant id with `--participant`, and it is recorded with
the commission). It confers no authority and refuses to start without `--commission`, which it
records in each round's ledger (`authority`) and in the checkpoint. It starts only on a working revision whose
state it can tell. With git, the tree and the ledgers must hold no uncommitted change that is not this label's
own, and a repository that is there and cannot answer (damaged, or one git will not read) is a refusal, never
taken for "no git". Without git, as in a Lab job, the first run of a label records the tree's content digest,
and a later run of that label without `--resume` is refused when the tree or the ledgers are no longer as its
checkpoint left them. One apply runs in a workspace at a time, and no plan beside it: a run holds a lock that the
tools it starts inherit, so an engine that outlives a killed run still holds it and the next call is refused
until that engine has ended.
No label starts or resumes while another label has an interrupted round, because that round's unverified edits
are in the tree. It never commits, pushes or publishes: the edits stay in the working revision for the caller to
review and to commit with their ledgers.

**A round, and what stops it.** Each round plans, copies aside the files the engine can rewrite (the files
losing a declaration and every file that imports one of them), runs `migrate.py run --label LABEL-rN`, runs
`migrate.py verify` on the dump before and after, and then checks, in this order: every file that compiled still
compiles; every maintained file outside the tree that compiled and was read still is (a bridge or a corpus file can
name what the round deleted); every file the finder read before the round, and every file the round could
rewrite, is read after it (the comparison speaks only for what was read); every negative control still fails as recorded; no pinned file
changed, and no file beyond the round's reach changed while it ran; every deleted name is gone from its file and
from every file that could see it. Only then is the round kept and recorded. A `migrate.py verify` that does not
finish is a tool failure, not a changed declaration, and an error of the routine itself inside a round is caught
and reported as `stopped`, with its traceback in the logs.

**What a rollback does.** A round that fails a check, is interrupted, or meets an error is undone file by file:
only the files its engine could rewrite are put back as they were before it. No file is removed. No other file
is touched: a file changed, added or removed elsewhere since the round began is named and left as it is. Before
a file is put back, the text it has (the round's edits, and any edit made by hand since) is copied to
`overwritten/` in the round's directory, so nothing written by hand is lost; the report names the files and that
directory. The round's ledger is moved into the checkpoint. Every stop says how many verified rounds are kept,
that their edits (and nothing else of the label) are in the working tree, and the exact command that continues.
A round that deletes nothing, or a plan that already failed on the same tree with the same tools and ledgers,
stops as no progress. The checkpoint keeps the merges of such a round, and a later `plan` on the same tree, tools
and ledgers does not count them as supported: it lists them as `tried in LABEL round N and taken back: <the
engine's reason>` and ends `blocked`, because each needs a hand merge or an entry in `ledger/kept.json`. A change
to any Lean file of the tree, to a ledger, to `negative_controls.json` or to the tools makes them count as
supported again.

**Withdrawals (CE-38).** When a trial fails, the engine keeps the rendered text and every message Lean gave for it
(warnings included, such as an unused simp argument) under `.work/consolidation/consolidate/trials/LABEL/itN/`, maps
each error to the declaration that holds it and withdraws only the live merges that declaration depends on
(`suspected`); merges stated over a withdrawn one follow it (`dependent`, with the predecessor named); a failure no
declaration can be placed in withdraws every merge touching the file (`precautionary`). Names printed in a goal
display or bound in the failing proof establish nothing. An `Ambiguous term` error (an opened survivor meeting a
root declaration the removed local one used to shadow) is repaired by writing the name in full. Each withdrawal
carries its *basis*: the facts of the copy, the survivor, the failing declaration and what it depends on, the names
in those files that could shadow them, the tools and the build. Withdrawals are recorded from every round, kept
edits or not; while a basis is unchanged neither `plan` nor `apply` counts that merge as supported or tries it again,
and a run that kept edits and left such merges ends `blocked` with them counted (decision 83). A changed proof,
shadowing name, instance, attribute, engine or build reopens exactly the merges that rest on it; an unrelated edit in
the same file does not. Before compiling, a merge is refused when an authored declaration under its name (`Slot.inst`
beside `Slot`) is not merged with it, and when copy and survivor differ in `simp`, instance status or priority,
reducibility or `ext`. After a round, every declaration read before must be read after or be a deletion the ledger
names; an unaccounted disappearance stops the round even when every survivor compiles unchanged. `account.py
residuals` writes `withdrawals.json` from the ledgers. CE-36's failing replay and its repair are in
`evidence/ce38-g-replay/`. When no supported
merge is left, the account and the index are refreshed.

**Merges under σ (CE-38, repair C).** Before a round is kept, `migrate.certify` expresses its merges as σ: each
deleted copy maps to its survivor, and each declaration generated under a copy maps to the same name under the
survivor. It then has `compare.py` compare the dumps before and after under σ. The round stays only when every
declaration is M0 or M1, no attribute differs, no axiom is gained, nothing is unresolved, and every declaration after
the round is σ of one before. Equation lemmas Lean generates on demand in a consumer are accounted with their
parents. Declarations of files declared as history in `negative_controls.json` are excluded (counted, not compared). An axiom lost (a survivor whose proof needs fewer) is recorded in the certificate (`fewer_axioms`), not
refused. A digest check cannot see a reference that now reaches another constant of the same structure, such as a
shadowing alias or a substituted survivor; σ can. The certificate is `rounds/rN/certificate.json`, and the ledger's
`authority.certificate` carries its classes and key.

**Proof leads (CE-38, step 3).** When a theorem copy's proof rests on significantly different constants from its
survivor's, the plan lists it under `proof_leads`. Constants count by canonical identity, so a constant and its
copies count as one. "Significantly" means at least 2 constants differ and the Jaccard distance |A △ B| / |A ∪ B| is
at least 0.5 (`LEAD_MIN_DIFFERENT`, `LEAD_DISTANCE` in `migrate.py`). A lead is an independent argument possibly worth
keeping, and it does not block the merge.

**What a stop leaves unsaid elsewhere.** A run that stops, or that holds only part of the tree, does not refresh
the stored index and the account, and says so in its last lines: they describe the tree before the deletions the
label has kept, so `existing.py name` still shows the deleted names as live declarations until an apply over the
whole tree runs to its end (it refreshes them whatever its verdict). Every apply that kept a round also lists the
files it rewrote. The engine changes declarations and the names their callers use and nothing else: the prose
and the headers of those files were not edited, and they should be read.

**While it runs.** A plan or an apply of a large target takes minutes, and a client stops waiting after about
one: that is normal. The job goes on, and a client timeout stops nothing. `status` answers at once and says which
of three holds. *Running*: `RUNNING: apply --label L has been running since T; stage: round 2: the engine at work
on the tree (since T2)`; a second plan or apply is `refused` until it ends. *Finished*: the last result with its
verdict line. *Interrupted*: the run ended without a result (its process and its tools are gone), at the stage
named; what it built is kept, a plan is simply run again, and an apply continues with `--resume`. Running is told
from interrupted by a lock the run and its tools hold, never by a process id. What `status` prints ends with what
matters most, because the Lab returns the end: the checkpoints come first (one line each, the most recent in
full), then the last finished result with its verdict line, then the `RUNNING` or `INTERRUPTED` lines when there
are any. A candidate foundation's runs keep
their marker, results and checkpoints in the candidate's own scratch directory, so ask `status` the way the run
was started (`candidate.py run ... -- consolidate.py status --expect-build <id>`).

**Checkpoints.** Everything the routine keeps is in the scratch directory, under `consolidate/`: `last.json` (the
last result), `running.json` and `RUN.lock` (the run at work, removed when it ends), `results/` (clean results
and the inputs they were found on), `logs/` (each stage's output), `lookup/` (what the lookup in the stored index
read) and `apply/LABEL/` (`state.json`; per round, `pre/` with the text of every file the round changed as it was
before the round, `overwritten/` with the text a rollback replaced, and the ledger of any round that was not
kept). `status` reads them. A clean result is reused, without building, as long as the files of its affected set,
the dump they were compared in (so a file elsewhere that was built since, perhaps with a copy), the maintained
subjects, the foundation build, the tools, the settings, `negative_controls.json`, the lists that cut the index
(`population.json`, `population.workspaces.json`, `alternates.json`), the stored index that was asked about
copies elsewhere and the ledgers are what they were; an
`apply` reuses its result only for the same index directory, the same `--include-unpublished` and `--workspace`,
and the same revision. `--fresh` asks again.

**Whose index.** Only the adopted ordinary build (`server-ordinary`) writes the committed `index/` and the
account files beside the tools. Any other build writes them to a directory of its own, named by its build id
under the scratch directory (`candidates/<build id>/`), a candidate foundation to the index directory
`candidate.py` gives it, or to `--out DIR`; none of them can be the live directories. The index names a revision:
the last commit of the tree, with a note when that commit is not the whole story: the routine's edits are not
committed yet (run `apply` again after committing and the note goes), or, in a Lab job, the revision was named
by whoever ran the routine as the workspace's base. The final lines quote the note. It is refreshed only when the build holds the whole tree; otherwise the routine
says so, ends `incomplete`, and gives the `--resume --whole-tree` command that builds the rest. `index/REPORT.md`
then carries the routine's last result, so a reader with no tools sees the verdict. Only the account files this
run made are copied: `account.py residuals` is run again for the refresh, and `ACCOUNT.md`, `account.json` and
`account.names.json` are copied, and given to the index, only when this run made them with `account.py report`.
What an earlier run left in the scratch directory, which every build of the workspace shares, is moved to
`account/not-current/` there. If the destination already holds a before/after account that this run could not
make again, the verdict is `incomplete` and says so.

**What is not automatic.** Nothing runs at session start, on a hook or as part of a question. The routine does
not decide a family the engine leaves: a merge under another name, a justified difference and a hand migration
remain a person's decision, recorded in a ledger. It does not commit, publish, adopt or release, does not change
the foundation, and does not publish the refreshed index (commit `index/` as
[the refresh steps](#the-index-and-how-it-is-refreshed) say). The before/after account needs
`baseline.declarations.json`, and in a job without git also `--base-stats FILE`.

**Its tests.** `tests/consolidate_test.py` makes a small checkout of its own in a temporary directory (the tools,
a tree of nine files, a foundation of one module compiled on the spot, a git repository) and runs the routine
there, one process per call: plan, apply, reuse and what ends it, a failing file, a negative control (failing,
compiling, absent), a file the finder could not read, a blocked family, an interrupted round, each check of a
round failing in turn (through the real engine with one planted fault), an engine that outlives the routine, a
hand edit before a resume, two labels, a git that cannot answer, declared history, pinned material, a checkout
without git, stale account files, a plan after a round that was taken back, a copy in a file that is not built
(found through the stored index, and what is said without one), a maintained file outside the tree that fails,
is declared, or is broken by a round, and `status` while a run is at work. It needs only `lean` on the PATH (or a
Lab foundation) and git, takes about twenty minutes, and skips that part elsewhere; its checks of where results
go, of the rollback, of the pinned guard, of the maintained files' coverage, of running against interrupted, of
the report's length and of what is said without a tree or without Lean run anywhere, CI included.

**Where the tree is.** The routine reads the tree named by the `tree_root` setting, a directory of the checkout
that holds these tools. A checkout without that directory has no tree, and `plan` says so and points to
`existing.py`. A repository that holds only Lean does not carry these tools: the routine runs on it when it is
placed inside a checkout of this repository and named by `tree_root`. Its module names are then its paths under
that root, and its own git answers for its state. The foundation's own Lean is not a tree in this sense; a
candidate foundation is used through `candidate.py`.

## Continue a run

Use the existing Lab workspace and its pinned build, or create a workspace from the exact published revision
of the tree. Record the workspace name, current source revision and working-tree state, published branch and commit,
and the full build ID reported by the Lab. In the examples, pass your own `commission` and `participant_id`.
The ordinary workspace already supplies Lean, the foundation, and compiled Mathlib.

Run these stages in order in the same workspace. The scripts and arguments below are the `script` and `args` fields
of `python_script`. Keep the default directories for the whole sequence.

| Purpose | Script under `CascadeMemory/consolidation/` | Arguments |
|---|---|---|
| Compile the corpus | `tree.py` | `["build", "-j", "4", "--quiet", "--expect-build", "<build-id>"]` |
| Compile a batch and every module that depends on it | `tree.py` | `["build", "--only", "Support/Grounds", "--dependents", "--expect-build", "<build-id>"]` |
| Read the current build totals | `tree.py` | `["status"]` |
| Read compiled declarations | `finder.py` | `["dump", "--expect-build", "<build-id>"]` |
| Group families and read coverage | `finder.py` | `["families"]`, then `["coverage"]` |
| Inspect a proposed family | `finder.py` | `["show", "<family-id>"]` |
| Plan a migration | `migrate.py` | `["plan"]` |
| Report residual families | `account.py` | `["residuals"]` |

`tree.py`'s own header lists `--keep-going` for `build`. The build takes no such option and rejects it: it always
goes on past a file that fails, records the failure and marks what imports it `blocked`.

The default output is `.work/consolidation`, which Git ignores (an existing `.work/ce36` is used instead). `build/BUILD.json` records the exact foundation ID,
the Lean and Lake pins, the source and tool hashes, the selected modules (including dependency closure), and
the digest of `build/STATUS.json`. Git metadata can be outside the job sandbox. In that case the checkout field
is empty and the receipt identifies the source by content. Keep the Lab's workspace identity alongside it.
Records name files from the repository, give a machine's directories by name (`<build>`, `<foundation>`), and keep
elapsed times out of whatever is digested. Lean too is given each file's name from its module root, because an
`.olean` keeps that name with its linter warnings. So two builds of one revision, from any two checkouts on the same
foundation, have equal receipts, dump directories and stage outputs: compare `outputs` in two editions'
`EDITION.json`, or each stage's `output` there to find where they part. Only `POPULATION.json` and the index's
`META.json` say when they were made, and `refresh.py` leaves that out of their digests.
`dump/INDEX.json` ties elaborated declarations back to that build and the maintained-source input hash.
Families and coverage carry this provenance. `server-ordinary` identifies the foundation named by the checkout's
adopted release. An explicitly selected alternate workspace pin produces `server-alternate` evidence. The
successor tree and any proposed changes to it are candidate work in either workspace.

Use the job result and the matching completed receipt to confirm a stage finished. A client timeout leaves the job's
outcome open. Check for its completion before retrying. For the routine a client timeout is normal on a `plan` or
an `apply` of any size: the job continues, and `consolidate.py status` says whether it is running (since when,
at which stage), finished (with its verdict) or interrupted. Server jobs have time and resource limits. A build retry
reuses only matching compiled rows, and reruns failed compiles. Use `--only` batches and keep the same workspace
and output directories between jobs. Keep separate evidence directories for separately reviewed revisions or
foundations. Archive the completed build receipt and matching output before reusing its directory for other inputs.

`migrate.py plan` and `run` take `--touching-file LIST` (one tree path per line): only merges whose copy or
research survivor is in a listed file, and the merges those are stated over, are planned, and `run` requires and
rebuilds only the files that could be rewritten and what they import. The routine uses it for a target smaller
than the tree.

`migrate.py run --label NAME --expect-build BUILD_ID` changes the successor tree. Begin from a verified checkpoint
and a complete current build and dump. When the sandbox has no Git metadata, confirm the working tree through
the Lab before passing `--dirty`. Review the ledger and resulting branch as candidate evidence. Use
`migrate.py verify DUMP_BEFORE DUMP_AFTER` to compare two saved dumps.

## Building against a candidate foundation

A research workspace is created on one of the server's registered builds. A foundation commit that is not adopted
(an integration branch of Cascade, a release candidate before its build is registered) is not one of them, so
`candidate.py` compiles it inside the workspace: Cascade's `NATIVE/LEAN` at that commit goes into the workspace's
git-ignored scratch area and is compiled there, module by module, against the workspace build's own toolchain and
packages. Nothing on the server changes, nothing is published, and no permission beyond an ordinary research
workspace is used. The candidate must pin the same `lean-toolchain` and `lake-manifest.json` as the workspace's
build (so Mathlib is exactly the one it names); otherwise it is refused, and needs a registered build.

The sequence, for candidate commit `SHA` of Cascade and workspace `WS` (a research workspace created from the exact
revision of the tree to build). Step 1 runs where a checkout of Cascade is; the rest are `python_script` calls in
`WS`, script `CascadeMemory/consolidation/candidate.py`. Steps 1 to 4 are also one command from that machine:

    python3 CascadeMemory/consolidation/candidate.py prepare --workspace WS --cascade <Cascade checkout> \
        --commit SHA --commission C --participant-id P

It sends, stages and compiles, asks again while the build runs, and prints the build ID and the arguments of step 5.
Add `--with-tools` when the workspace's revision predates `candidate.py`: it first writes this checkout's `tree.py`,
`candidate.py` and `index.py` into the workspace as uncommitted files. The Lab calls it makes are `file_write` and
`python_script`, with a cloud session's own credentials or `CASCADE_LAB_TOKEN`.

| Step | Where | Command or arguments |
|---|---|---|
| 1. Send the sources | a machine with Cascade checked out | `python3 CascadeMemory/consolidation/candidate.py upload --workspace WS --cascade <Cascade checkout> --commit SHA --commission C --participant-id P` prints the source digest and the arguments of step 2 |
| 2. Stage them | `WS` | `["stage", "--commit", "SHA", "--tree-sha256", "<digest>"]` |
| 3. Compile the candidate | `WS` | `["build", "--commit", "SHA", "-j", "6"]` prints `build_id` when complete |
| 4. Read its build ID again | `WS` | `["id", "--commit", "SHA"]` |
| 5. Run any stage against it | `WS` | `["run", "--commit", "SHA", "--", "tree.py", "build", "-j", "8", "--quiet", "--expect-build", "<candidate build id>"]`, and likewise `finder.py dump`, `tree.py status`, `finder.py families`, and the rest of the table above |

- **The digest in step 2 is the content pin.** It is `release_check`'s `lean_tree_sha256` (every `.lean` file of the
  project by content and path). `upload` computes it from the commit; when a probe workspace of the same commit has
  a `RELEASE_CHECK.json`, compare the two, because that receipt is where the candidate's own rules (imports, books,
  `sorry`, axioms, the Audit) are checked. Staging is refused unless the uploaded sources have the stated digest.
- **Step 3 is the tree builder on the candidate's own files.** It compiles the libraries among the lakefile's default
  targets (their globs, with what they import) and writes `CANDIDATE.json` only when every one compiled. It is
  incremental; a request cut off by the gateway leaves the job running, so ask again (a second job answers
  `the build directory is in use` while the first runs) or read the state with step 4. Executables are not linked.
- **The build ID** is `candidate-<12 of SHA>-<16 hex>`: a digest over the declared commit, the source digest, the pins,
  every compiled artifact, the workspace build whose packages were used and the compiler. `tree.lean_env` recomputes
  all of it on every use and reports the kind `server-candidate`; any difference is a refusal.
- **A candidate is never the default.** A tool sees it only when started through `run` (which sets
  `CASCADE_CONSOLIDATION_CANDIDATE` for that one command) and given `--expect-build` with the candidate's ID. The
  same tools started directly in the same workspace use the workspace's adopted build as before. With a candidate
  selected the adopted Cascade is not on Lean's path at all: a module the candidate lacks is an error, not a fallback.
- **Results stay with the candidate.** Under `run` the scratch directory is `.work/candidate/<12 of SHA>/data` and the
  index directory `.work/candidate/<12 of SHA>/index`; `lean_env` refuses a candidate whose results would go to
  `.work/consolidation`, `.work/ce36` or the committed `index/`. Receipts, dump and families carry the candidate's
  build ID and kind, and `families.py` treats only `server-ordinary` as the adopted foundation.
- **A later commit of the candidate** repeats steps 1 to 5 with the new `SHA`: it gets its own directory and build
  ID, and the earlier candidate and its results are untouched. A candidate belongs to the workspace it was compiled
  in, so a new revision of the tree in a new workspace prepares it again (about ten minutes for Cascade today).
- **A changed tool is a changed build.** The tree builder's receipts carry the hash of `tree.py`; after replacing it
  in a workspace, the tree is compiled again. A completed candidate is not: `build` checks and reports it.

What this establishes: the research tree and the maintained subjects elaborate, or fail to, against the candidate's
compiled libraries on the server. What it does not: it is not a Lake build, a native check or an adoption, and the
committed index and the ordinary directories still describe the adopted build.

Other routes, and where they stop today:

- `workspace_create(build=…)` takes only a build registered in `VERSIONS.json` and installed by a deploy
  (`build … is not present on this server`). A registered candidate build is the Owner's step; with one, a
  workspace created on it is the existing `server-alternate` kind and needs none of this.
- A probe workspace (`release_workspace_create(probe=true)`, `release_check`) builds the candidate with Lake and
  checks its rules, and `python_script` runs there, but its checkout is Cascade's: the tree and tools would have to
  be written into it file by file, would enter the source patch every later receipt keeps, and its build ID
  (`release-<Mathlib shelf>`) names no foundation. Use the probe for the receipt, and this route for the tree.
- `release_check` with default targets links Cascade's executable, which needs native objects of every Mathlib
  module it imports; the shelf holds those of the adopted release only. A candidate that imports a further Mathlib
  module passes with library targets (`["Books", "Cascade", "Organization", "Audit"]`) and fails on the executable
  until a build for it is registered.

## Acquire inputs or replay saved ones

Git-only operations require a full clone holding the history they read. For a fresh population, fetch all branch
heads and tags, then run `assemble.py pin --out FILE` in that clone. For replay, use the saved `population.json`
and resolve its exact ref commits and admitted blob IDs. `assemble.py tree --population FILE --root DIR` writes
the pinned files without fetching or running Lean. Use a clean assembly directory and normalize imports before
compiling a freshly assembled tree. A continuation of the consolidated tree starts from its published Git revision.
To prepare the before/after account for the sandbox, run `account.py base-stats --base FULL_SHA --out FILE` in
the Git clone holding that baseline. Run `account.py report --before SAVED_DECLARATIONS --base-stats FILE` in
the workspace holding the current build and dump. Account files are written under `account/` in the data directory.

Acquiring new workspace-only sources requires the authorized Lab read transport and the pinned Git history.
Use the configured session proxy where available. An existing `CASCADE_LAB_TOKEN` from the CLI environment
can authenticate the read calls against the production Lab API. The sweep rejects endpoint overrides when
using that token and does not follow redirects. Computation stages use the Lab workspace's own tool permissions.
`sources.py --sweep-dir DIR workspaces` saves the listing. `sources.py --sweep-dir DIR sweep --commission ID
--participant-id ID` saves one receipt per workspace and private workspace-only blobs by SHA-256. Resume with
the same saved listing and population. Choose a new directory for a new read. The receipts describe the
individual reads, whose source workspaces may have changed during collection. Retain the listing, input receipt,
workspace receipts and blob directory together. Replay `include` and `alternates` as
Git-only assembly steps against those inputs. A replay needs the population's pinned commits in the clone
(`git fetch origin` the commits in `population.json` `refs`). Neither command writes into the organized tree. A
source an earlier run placed is recorded with its present home, through the relocation ledger, and is not written
again. New material is written under `CascadeMemory/Incoming/` (`holding` in `settings.json`, outside the tree, its
build and its checks) with `beside` naming the present file it is a version of. Check it with `existing.py file`,
organize it as any other change, and remove the held copy. `coverage.py` writes the source account to `SOURCES.md`
in the data directory. Leave out of a saved sweep only what is not Will's to publish (bank text,
a live blinded experiment, secrets, third-party texts), listed in its `withheld.json`.

The inputs of the population indexed here are saved in the repository at `sweeps/ce36-2026-12-17/` (the Owner's
decision of 19 December 2026 made them publishable, #472); they are the complete archive (725 files). Its `README.md` says what they are and how
they were verified. Replay `include` with `--sweep-dir` pointing there.

For reconciliation use a saved CE-35 recovery snapshot. `sources.py citations` takes that snapshot's
`objects.json` and saved Lab status, and `finder.py coverage --sweep FILE` reads the exact saved `sweep.jsonl`.
Retain these inputs with the receipts for the run. Coverage that cannot resolve an experimental commit's blob has
only a name and path for comparison. A sweep foundation member can be matched only against the same adopted build.

Independent CI or deliberate portable reproduction can opt in with `CASCADE_CONSOLIDATION_PORTABLE=1` and
an absolute `CASCADE_FOUNDATION` path to a prebuilt project. Put its installed toolchain on PATH and keep
its output distinct using `CASCADE_CONSOLIDATION_DATA` (default `.work/consolidation`) or
`CASCADE_CONSOLIDATION_BUILD` (default `build` under the data directory). Portable receipts identify the
compiled inputs by content and are labeled `portable`.

## The rule

Every equivalence proof found or made is an invitation to consolidate: unify, move all dependencies, delete
the duplicate.

1. **One survivor.** An adopted foundation declaration survives a research copy. The pinned copies under `../Inherited/` are
   historical sources, like the branches the tree was assembled from: nothing is moved onto them and they are
   not edited. Among research files the
   survivor is the original the copies were taken from: the file earlier in the import order, least like a copy,
   most used. The survivor keeps its name unless the name is a copy or version marker.
2. **Callers move.** A file that used the deleted name imports the survivor's module and reaches it by
   `open Survivor.Namespace (name)` or by the survivor's qualified name. No `abbrev old := new`, no `export`,
   no forwarding theorem, no `@[deprecated]` spelling.
3. **The duplicate goes**, and so do theorems that existed only to connect the two (`old ↔ new`, `old = new`).
   A characterization worth having is kept as a theorem about the survivor; an alternative proof worth having is
   kept as a proof of the survivor's statement.
4. **Technical cases.** Two definitions that differ only in a technical case become one definition with the
   cases explicit, under one name. If only theorem hypotheses differ, the cases go in the theorem. A failed
   unconditional substitution alone does not justify keeping two definitions.
5. **Real scope.** A conditional equivalence is used at its condition. An isomorphism whose two sides have
   different computational uses, a relabelled type with its own vocabulary, a closed example value that happens
   to coincide with another: these are recorded as justified differences, with the reason.
6. **Nothing is lost silently.** Prose, counterexamples and open questions stay. A file that fails to build, a
   source that is missing, a caller that could not be moved is unfinished work, recorded with its evidence.

## What the engine does, and its two checks

`migrate.py` merges members of one family when no judgment is needed: the same construction or statement (equal
canonical digest) under the same last name, or under another name when it is a theorem or a function, predicate
or type of some size; never a small shape shared by unrelated files, a closed example value, a private-only
family, or two files that declare one name differently. A merge is made only if every copy it is stated over is
merged too. Then:

* every file that compiled before must compile — a file that does not is given the `open` its errors ask for,
  and failing that the merges its errors name are taken back, to a fixpoint;
* every surviving declaration must have the canonical digest it had before — a merge may change which constant
  a statement names, never what it says.

Merges that need a proof to change (replacing a definition by an equivalent one, unifying technical cases,
reconciling diverged versions of one file) are made by hand, by the Lexicographer or an engineer, with the same
build check; there the digests of dependents change by design, and the evidence is the build, the absence of
`sorry` and of new axioms, and the ledger entry.

## Ledger

`ledger/<label>.json`, one per engine run (`CASCADE-CONSOLIDATION-LEDGER-2`: `plan`, `result`, `families` with
`survivor`, `deleted`, `taken_back` and reasons, `aliases`, `left_to_judgment`) or per engineer
(`CASCADE-CONSOLIDATION-LEDGER-HAND-1`, a list of entries):

```
{"family": "E-…", "class": "equivalence_proof", "decision": "merged" | "justified-difference" | "blocked" | "untouched",
 "scope": "unconditional" | "conditional: …",
 "survivor": {"name": "…", "file": "…"},
 "deleted": [{"name": "…", "file": "…", "kind": "definition"}],
 "bridges_deleted": ["…"], "retained": [{"name": "…", "why": "…"}],
 "callers_rewritten": {"file": count}, "why": "one line", "commit": "sha"}
```
