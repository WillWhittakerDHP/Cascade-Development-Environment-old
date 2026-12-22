# Pattern search over the current population, and the Loogle question (CE-38 step 4)

**Finding (corrected 22 December 2026).** Loogle over Cascade finds more than pattern search does, so Cascade is
indexed with Loogle and both are served. On a fixed set of 23 pattern queries over the one current population,
Loogle found 1,047 of the 1,049 relevant declarations (0.998) and pattern search found 1,019 (0.971). Loogle reads a
higher-order variable as any predicate (h1: 30 hits against pattern search's 2) and lists a constant's own
definition (m1, m6). Pattern search answers the two queries Loogle cannot: one constant-free pattern Loogle refuses
(h3, the real k7b4qheq question) and one generic pattern on which it runs out of heartbeats (h2). Each tool covers
the other's misses, so neither replaces the other. Since CE-38 the corpus declares each name once, so the whole
corpus is one Loogle index served by one process: 1,031 modules, a 420 MB index, built in 290 s at a 10.3 GiB peak.
Deploy step 73 builds it from each deployed commit, and `search_theorems(match="loogle")` serves it.

The first version of this finding recommended retiring the Loogle self-index. That recommendation was wrong. It
treated Loogle's higher recall as a gap that a differently written pattern could close, and it counted the cost of
three indexes, a cost that the one-corpus work then removed. The recommendation has been replaced. The measurements
are unchanged.

## Population

The adopted foundation 1.0.1 (portable build `portable-b5e28f7f…`, Lean 4.36.0) and the research tree
`CascadeMemory/Successor` with the maintained subjects, at tree revision `a45c5e23`, as the consolidation dump read
them: 1,071 dumped units (284 foundation, 768 research, 19 maintained). 44 units are left out: 37 blocked behind a
failure, 4 negative controls, 2 declared history (the Gen 9 snapshot, `B007Bridge`) and 1 failure
(`Atlas/lean/1.0.1/BuildIndex.lean`, which reads a missing file). Each is listed with its reason in
`POPULATION.json`. `CascadeMemory/consolidation/population.py` imported every dumped unit and traced it once with
DeclTrace's statement trees. That gives 49,453 declarations, of which pattern search indexes 27,408 theorems and
definitions (generated lemmas excluded, as in the adopted index).

The tree cannot be imported as one environment. Some files exist twice under two paths, for example a commission's
file and its inherited maintained copy, so one name is declared twice. The units therefore form three import-all
modules (1,047, 21 and 3 modules). 86 names stand at two homes, research and maintained, and both copies are indexed.
This is a consolidation matter, not a search one.

## Method

- **Queries.** There are 26 queries in [pattern-queries.json](pattern-queries.json): 6 constant mentions, 5 subterm
  patterns, 6 statement patterns, 6 hypothesis-to-conclusion patterns, and 3 `related` queries, for which Loogle
  has no counterpart. 7 come from real use: the `search_theorems` documentation examples, the Loogle acceptance
  queries in OPERATIONS.md (`?a + ?b = ?b + ?a`, `List.reverse_reverse`, `Finset.card_filter_le`) and the
  k7b4qheq question about difunctionality under another name. The others use the population's own vocabulary.
- **Real calls.** `lab_usage` over 30 days, which holds calls back to 9 December, counts 27 `search_theorems`
  pattern calls, 31 related calls and 224 `find_related_mathlib_results` calls. It does not return their text. The
  usage record keeps a `search_theorems` query (120 characters) only on the server, and it never records a Loogle
  pattern. Issue #383 concerns `usage.consults()`, which these counts do not use. The calls' own texts were
  therefore not used. They can be read on the server with
  `jq -c 'select(.tool=="search_theorems" and (.args.match=="pattern" or .args.match=="related")) | .args' /srv/cascade/state/usage/*.jsonl`
  and added to the query file.
- **Loogle.** Loogle was run at the pinned commit `9f11169a` on Lean 4.36.0, built locally in 22 s. It ran with
  one on-disk index per import-all module (`--module CascadePopulation<k>`) in interactive mode, over the same
  population plus Mathlib and core.
- **Relevance.** Relevance is mechanical: the union, by declaration name, of both tools' hits among the 27,408
  indexed declarations. Loogle's hits outside the population (Mathlib, core) and of other kinds (inductives,
  constructors) are counted apart and do not enter recall. No hit was judged by reading.
- **Latency.** Pattern cold means building the index and then answering the query. Pattern warm is the best of two
  repeats in the same process. For Loogle, first and warm are summed over the three groups. A Loogle process is
  ready 1.2–4.6 s after start, with the index read from disk and the page cache warm.
- **Machine.** All runs were on one shared machine with 4 cores and 15 GB of memory, one Lean process at a time.
- **Rerun.** `python3 CascadeMemory/consolidation/pattern_compare.py run --loogle "<command for group k>" …`
  repeats the comparison. [pattern-comparison.json](pattern-comparison.json) holds the full result.

## Results

The first table shows the 23 pattern queries after the matcher corrections described below.

| id | kind | origin | pattern hits | Loogle hits (in population / outside) | recall pattern | recall Loogle | pattern warm s | Loogle warm s |
|---|---|---|---|---|---|---|---|---|
| m1 | constant | vocabulary | 224 | 225 / 0 | 0.996 | 1 | 0.002 | 0.003 |
| m2 | constant | vocabulary | 98 | 98 / 225 | 1 | 1 | 0.001 | 0.002 |
| m3 | constant | vocabulary | 82 | 82 / 7,624 | 1 | 1 | 0.001 | 0.141 |
| m4 | constant | vocabulary | 79 | 79 / 1,920 | 1 | 1 | 0.001 | 0.017 |
| m5 | constant pair | vocabulary | 3 | 3 / 332 | 1 | 1 | 0.001 | 0.026 |
| m6 | constant | real (docs) | 38 | 39 / 0 | 0.974 | 1 | 0.001 | 0.000 |
| s1 | subterm | vocabulary | 7 | 7 / 100 | 1 | 1 | 0.043 | 4.16 |
| s2 | subterm | real (docs) | 38 | 38 / 0 | 1 | 1 | 0.002 | 0.010 |
| s3 | subterm | vocabulary | 55 | 55 / 443 | 1 | 1 | 0.019 | 0.829 |
| s4 | subterm | vocabulary | 60 | 60 / 88 | 1 | 1 | 0.003 | 0.022 |
| s5 | subterm | vocabulary | 74 | 74 / 7,147 | 1 | 1 | 0.005 | 2.62 |
| c1 | statement | real (acceptance) | 0 | 0 / 51 | – | – | 0.044 | 58.0 |
| c2 | statement | vocabulary | 45 | 45 / 268 | 1 | 1 | 0.009 | 1.28 |
| c3 | statement | vocabulary | 1 | 1 / 31 | 1 | 1 | 0.016 | 3.59 |
| c4 | statement | vocabulary | 10 | 10 / 1,545 | 1 | 1 | 0.013 | 3.22 |
| c5 | statement | real (e2e) | 0 | 0 / 3 | – | – | 0.002 | 0.637 |
| c6 | statement | real (acceptance) | 0 | 0 / 3 | – | – | 0.002 | 0.370 |
| h1 | hypotheses | real (docs) | 2 | 29 / 45 | 0.069 | 1 | 0.004 | 0.042 |
| h2 | hypotheses | vocabulary | 1 | 0 / 44 (heartbeats) | 1 | 0 | 0.013 | 49.8 |
| h3 | hypotheses | real (k7b4qheq) | 1 | refused | 1 | 0 | 0.661 | 0.005 |
| h4 | hypotheses | vocabulary | 31 | 31 / 1,832 | 1 | 1 | 0.004 | 0.631 |
| h5 | hypotheses | vocabulary | 21 | 21 / 4,171 | 1 | 1 | 0.003 | 2.73 |
| h6 | hypotheses | vocabulary | 139 | 139 / 2,390 | 1 | 1 | 0.014 | 0.795 |

**Pooled recall.** The union holds 1,038 declarations. Pattern search found 1,009 of them (0.972) and Loogle 1,036
(0.998). Before the corrections, measured the same day on the same population and queries, the union held 1,035:
pattern search found 940 (0.908) and Loogle 986 (0.953). Loogle's earlier statement queries used `⊢`, which limits
the match to conclusions, and were rerun in the anywhere form. The earlier pattern recall on s2 was 0.711, s3 0.655,
s4 0.817 and s5 0.689.

**Related.** Loogle has no search by instantiation, so the three `related` queries were measured on the pattern side
only. r1 (k7b4qheq) returned nothing. r2 returned 2 foundation generalizations. r3 returned 1 same-statement
equivalent in the foundation (`Cascade.TreeFamily.Tree.fieldEq_cut`), which is a consolidation lead. Each answered in
0.007–0.043 s warm.

**Costs.**

| | pattern search | Loogle |
|---|---|---|
| Index for the population | 4 s to build in memory (0.5 GB resident, both tiers) | 304 + 269 + 47 s to build three on-disk indexes (0.9 GB) |
| Cold, per process | 3.5 s (gateway: once per population) | 1.2–4.6 s per group (index read, warm cache) |
| Warm, per query | 0.001–0.66 s | 0.000–58 s over three processes |
| Memory | resident in the gateway | 7.4–9.2 GB resident per process, mostly file-backed `.olean` pages |

**Shared extraction.** The extraction that both tools need is shared. `population.py build` takes 2 min 22 s to 2 min 46 s at
one Lean process (two runs): 8–13 s to compile the import-all modules and 116–133 s to trace them.

## What each misses, and why

- **Pattern search, before correction: subterms under inner binders.** A subterm that mentions a variable bound
  inside the statement was never tried. Examples are `Relation.TransGen R x y` under `∀ x y`, `Γ ∩ o ⁻¹' {c}`
  under `∀ c`, and `(u, v) ∈ …` in a set-builder. Loogle matches these. Written patterns searched anywhere now try
  every subterm, and a pattern variable may stand for a term over inner variables. `related` is unchanged.
- **Pattern search, before correction: a variable in head position.** `?P ?a` bound `?P` to the head constant alone.
  It now stands for the function part, the head with all but the last argument.
- **Pattern search, still: higher-order variables (h1).** Loogle solves `?P ?a` by higher-order unification, so
  it matches any conclusion, including `∃ c ∈ S, f c = k`. Pattern search reads `?P ?a` as an application whose last
  argument is `?a`. The 27 statements that Loogle alone finds all have a `ReflTransGen` hypothesis and an arbitrary
  conclusion. Pattern search finds all of them, 30 in total, when the conclusion is written `_`:
  `Relation.ReflTransGen ?E ?a ?b → _`. The tool's description now says so. This difference concerns how the
  pattern is read, not what the index covers.
- **Pattern search, still: the defining declaration (m1, m6).** Loogle lists the definition of a constant among the
  declarations that mention it. Pattern search lists only statements that mention it.
- **Loogle: generic patterns.** h2 (`?a ≤ ?b → ?b ≤ ?a → ?a = ?b`) exhausted Loogle's 200,000 heartbeats in each
  group and returned nothing. Pattern search found `ASIMath.tle_antisymm` in 0.013 s. c1 (`?a + ?b = ?b + ?a`) took
  58 s, and its `⊢` form matched `1 + 1 = 2` up to unfolding, a definitional artifact.
- **Loogle: patterns without constants.** For h3, the real k7b4qheq question
  (`?R ?a ?b → ?R ?c ?b → ?R ?c ?d → ?R ?a ?d`), Loogle refused: "No constants or name fragments in search pattern".
  Pattern search found `Research.DifunctionalUnfold.Difunctional.close`.
- **Both: no definitional unfolding.** Pattern search compares statements modulo binder names and instances and
  unfolds nothing. Loogle unifies at reducible transparency. On this query set, unfolding contributed only the
  `1 + 1 = 2` artifact.

## One index over the whole corpus (22 December 2026)

After CE-38's relocations, the 1,031 compiled modules (every one except the tree's executable `Main`, which
declares a `main` of no mathematical content) import together into one module, `CascadeLoogle`, without a clash.
The comparison was rerun with one Loogle index of that module (`pattern_compare.py run --population … --loogle
"loogle --module CascadeLoogle --index-mode read --index-file … --interactive"`), on the same machine:

- **Recall over the 23 pattern queries.** The union is 1,049 declarations: Loogle found 1,047 (0.998), pattern
  search 1,019 (0.971). Loogle reached recall 1 on every query with hits except h2 (heartbeats, 35 s) and h3
  (refused). Pattern search reached 1 everywhere except h1 (0.067), m1 (0.996) and m6 (0.974).
- **Latency.** Loogle was ready 15.7 s after start. Warm queries took 0.000–2.8 s, except c1 (31.5 s, heartbeats) and
  h2 (34.9 s). Pattern search answered in 0.001–0.9 s.
- **Cost.** The index was built in 290 s at a 10.3 GiB peak and is 420 MB. It runs as one process. Beside the foundation it reads the compiled corpus, 258 MB. A rebuild from a kept tree build took 376 s end to end: 88 s to check the tree (all 745 modules reused), 9 s for the import-all module and 276 s to index.

## Recommendation and its grounds

Index Cascade with Loogle and serve both tools.

- **Loogle finds more.** Its pooled recall (0.998) is higher, and the difference is in kind. Higher-order
  unification matches `?P ?a` against any conclusion, which is how people write these patterns. Unfolding at
  reducible transparency can also find statements that pattern search, which unfolds nothing, cannot reach.
- **Pattern search covers Loogle's refusals.** It answers patterns with no constant and generic patterns that exhaust
  Loogle's heartbeats, and it is faster on structural patterns. It also offers `related`, which Loogle has no
  counterpart for.
- **The cost objection no longer applies.** It assumed three indexes and three processes because names collided.
  The corpus now has one index and one process, rebuilt by a deploy step only when `CascadeMemory`, the ordinary
  build or Loogle changes. Each rebuild takes about 5 minutes of indexing after the tree build.

`find_related_mathlib_results(pattern=…)` keeps serving Loogle over Mathlib alone.

**What would change this.** Loogle's index growing faster than the corpus does, so that each rebuild competes with
research for memory (the build is capped by `index_memory_max` and deferred below `index_min_available_gib`).
Another possibility is the recorded real queries showing that one tool's answers are never used.

**Not measured.**

- the server's latency and memory (all figures are local);
- the real recorded query texts (above);
- precision (hits were not read);
- Loogle's cold start with an evicted page cache, which OPERATIONS.md puts at 42–92 s on the server.

## What the server needs

**Loogle over Cascade** is built by deploy step 73 (`CascadeServer/deploy/73-loogle-corpus.sh`), which runs
`CascadeMemory/consolidation/loogle_corpus.py build` and writes `shared/loogle/corpus/<key>/` and its `current.json`.
The `cascade-job` `loogle` profile reads it for a `corpus--` key, and `search_theorems(match="loogle")` serves it.
When CascadeMemory changes, the previous index keeps serving, labelled not current, until the new index is built.

**Pattern search's population:**

The gateway serves the population from `$CASCADE_POPULATION_DIR`, else `/srv/cascade/state/population/current`, once
a deploy installs this gateway (step 60). It refuses a population traced against a foundation build other than the
active one. Nothing writes that directory yet.

CE-39's refresh job will:

1. build the tree;
2. dump it;
3. run `population.py build --no-foundation` into a fresh directory;
4. rename that directory into place.

The foundation then comes from the adopted build's own reference index, which already carries statement trees (deploy
step 55). Until the job exists, `pattern` and `related` answer from the adopted build and the experimental index
and say why in `population`. The interface is documented in
[the consolidation README](../../../CascadeMemory/consolidation/README.md#population-and-search-interface).
