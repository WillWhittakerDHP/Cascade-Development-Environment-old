# Coverage of the finder (CE-36)

Foundation: portable-b5e28f7f3d028ad4170cb4c30a786ea757ae7ad1a79f95a4065c2f164db3c020 (portable).

## Units

| source | state | units |
|---|---|---:|
| foundation | ok | 284 |
| maintained | failed | 1 |
| maintained | ok | 17 |
| research | ok | 732 |

The research population pins 767 paths; 43 alternate versions of 37 of them are not in the tree and are not read.

Groups excluded from the tree (the maintained subjects among them are read in place, as `maintained`):

- `CASCADE/` — 323 paths, 323 versions: foundation: the in-tree copy of Cascade's own sources from before the Cascade repository; the foundation is searched and changed in WillWhittakerDHP/Cascade
- `CascadeLab/` — 14 paths, 18 versions: tooling: the Lab's own Lean (instruments, tests, examples)
- `CascadeMemory/Corpus/` — 12 paths, 13 versions: maintained subjects: already one home per statement; searched, changed in place
- `CascadeMemory/Inherited/` — 6 paths, 6 versions: inherited statements kept verbatim for SameStatement checks
- `CascadeMemory/bridges/` — 1 paths, 1 versions: maintained subjects' bridge to an inherited source
- `CascadeMemory/revisions/` — 19 paths, 19 versions: revision bases: snapshots a subject revision started from
- `CascadeRuntime/` — 4 paths, 4 versions: tooling: runtime closure and tests
- `CascadeServer/` — 10 paths, 10 versions: tooling: server probes, proposal trials and fixtures
- `ce22/` — 67 paths, 79 versions: trial evidence: CE-22's competing implementation trials solve the same tasks several times by design; consolidating them would destroy the comparison (#456)
- `ci/` — 2 paths, 2 versions: tooling: CI smoke files
- `sources/` — 531 paths, 531 versions: historical archive: preserved source corpora on their own historical foundations

## Declarations read

| source | declarations | written by someone | generated |
|---|---:|---:|---:|
| foundation | 31964 | 10276 | 21688 |
| maintained | 1080 | 428 | 652 |
| research | 30916 | 15782 | 15134 |

Written declarations by kind: foundation: abbrev 172, definition 3816, inductive 161, instance 28, opaque 2, structure 163, theorem 5934; maintained: abbrev 10, definition 108, inductive 8, instance 3, structure 10, theorem 289; research: abbrev 225, definition 4693, inductive 181, instance 133, opaque 3, structure 90, theorem 10457

Units with a direct `sorry`: 0.

## Units not read

- `CascadeMemory/bridges/B007Bridge.lean` — failed, line 1: unknown module prefix 'Research' No directory 'Research' or file 'Research.olean' in the search path entries: view build maintained-build /root/.cascade/lab-wor

## Reconciliation against the server's structural sweep

No sweep snapshot was available; this part was skipped.

## What the search covers, and what it cannot see

Covered: every constant of every compiled unit, read from the elaborated environment (`Expr`), statements and
bodies alike, proofs included (a theorem's proof term is read from `.thmInfo`, never `value?`); generated
auxiliaries are folded into the declaration they belong to on both sides of every reference.

- **Equality is syntactic on elaborated terms.** Two definitions are one family when their elaborated types and
  values coincide once every population constant is replaced by its own digest. Definitions equal only after
  unfolding, reduction, eta, a different binder order, a different (but equal) instance argument, or a different
  universe-parameter order are *not* found as copies; they are found only when a theorem states the equivalence
  (class 3) or a side of a theorem is literally another definition's body.
- **Theorems are compared by statement.** Proofs are compared only to say whether they coincide. Statements equal
  up to binder order or to symmetric restatement inside a larger formula are not matched (swapped sides of the
  whole conclusion, and a direction of an iff, are leads).
- **An explicit equivalence is recognized by shape**: both sides are constants applied to distinct variables of
  the theorem (instance arguments aside). `P x ↔ ∀ y, Q x y`, equivalences stated through `Function.Bijective`,
  `Nonempty (A ≃ B)`, or between instantiated forms (`Foo sys x ↔ Bar sys x` for a fixed `sys`) are not
  recognized; nor is an equivalence that needs two theorems which are not each other's exact converse.
- **Constructor and field labels are part of an inductive type's identity** (the one place a name is read);
  label-free twins are the `relabelled_type` leads, and what is built on two differently labelled twins is
  not merged.
- **Axioms and opaque constants are their names**: two copies under one name coincide, under two names they do not.
- **Mathlib, Lean core and Std are names, not structure**: duplicates inside Mathlib, or a research definition
  that copies a Mathlib definition's body, are not searched (a theorem equating a research constant with a
  Mathlib one is reported, `with_external`).
- **Units that do not compile are not read** (listed above with their first error or their blocking import), and
  an alternate version of a path that is not the one pinned in the tree is not read.
- **Declarations without a source range of their own** (generated by `deriving`, matchers, `@[simps]`…) are never
  members; a declaration written inside another's range is folded into it.
- **Special cases (class 5) are leads**: the conclusion digests agree and the hypothesis digests nest, but the
  variables of different hypotheses are not tied to each other, so each must be read.

