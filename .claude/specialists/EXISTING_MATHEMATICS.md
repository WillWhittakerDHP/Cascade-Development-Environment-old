# Does this mathematics already exist?

“Is there already a definition equal to this one, perhaps under another name?” and “Does my new file restate something we have?” have a direct answer. Cascade keeps an index of its Lean, foundation and corpus together, that identifies each definition and statement by what it is, not by what it is called, and groups the ones that are equal, proved equivalent or worth reading together into families. Asking is read-only and takes about a second. Nobody is required to ask.

## Asking

Call the Lab tool `existing` with one of the arguments below. It is read-only and needs no workspace, except with `files`, which elaborates what you are writing in the workspace you name.

| You wonder | `existing(…)` |
| --- | --- |
| What is equal or proved equivalent to this declaration, and where does that family stand? | `name="Cascade.Observation.Resolves"`; a last component such as `"Resolves"` works, and `callers=true` adds the callers by file |
| Does the Lean I am writing restate something that exists? | `workspace="<name>", files=["<path of the module you are writing>"]`; only that file and what it imports from the workspace is elaborated |
| What is in this family, on what evidence, and what was decided about it? | `family="<id>"` |
| Which families remain unconsolidated, and why? | `residuals=true` |
| What does the index cover, and what has consolidation removed so far? | `coverage=true` |

The [tools’ own page](../../CascadeMemory/consolidation/README.md#ask-what-already-exists-read-only) gives the options and the costs.

## Which mathematics an answer describes

Answers describe one population: the adopted foundation build and the corpus at its current revision on `main`. Each declaration appears once, at its home. Every answer names the revision, the build and the time it was generated, and says `current: true` when the corpus revision, adopted build and the deployed generators and configuration all match the inputs that produced the answer. Otherwise it says why it isn't current. The server refreshes the index whenever its inputs, generators or configuration change, so there is nothing to rebuild or check before asking. Every answer also states what the index couldn't cover: units that didn't compile, and anything left out, counted.

Mathematics under active investigation is reached on purpose. `files` compares a module you are writing, and `search_theorems(population="workspace:<name>")` or `"revision:<commit>"` searches that Lean. Hits are labelled by population. Naming a workspace gives no access to it: it is read only if you could already read it, and the answer says so when you can't. Lean at earlier commission commits is reached with `inspect_experimental` and never appears here. Where `inspect_definition` or `search_theorems` returns a `consolidation` field, it is the same family information, attached to the declaration you were already reading.

## What an answer warrants

- **The same digest** (`copies`, `already_exists_as`) is structural identity: the same construction or statement once every Cascade constant is identified by its content. Check the intended use. A deleted name can resolve to an exact survivor, a translation or instance, or an unresolved correspondence.
- **A proved equivalence or an alias** is a compiled theorem relating the members. The family’s `standing` says what was decided about it: merged, or kept apart as a justified difference with the separating reason. Read that reason before proposing to merge or to keep both.
- **A lead** (a loose or reordered match, converse implications, half of an iff, a special case) is something to read. It establishes no relation. `special_case` and `alias_definition` are where an existing more general declaration shows.
- **No match** says only what the index holds. Every answer names the revision, build and date of the index and says in one line when some units were left out. Lean written since then is compared through `files`.

For generalizations and specializations by instantiation use `search_theorems(match="related")` and `match="pattern"`. For users use `trace_dependencies`. These complement the index.

## Changing mathematics is separate

`migrate` merges (`consolidate`), renames declarations and namespaces (`rename`) and moves modules (`move`) in a workspace, carrying every user along. A call plans and changes nothing. `apply=true` does it, for whoever may publish that workspace. The first rename or move in a workspace needs `prepare`, which takes most of an hour. To move one declaration into another existing module, move it by hand, build, and record it with `assess.py moved OLD=NEW --reason TEXT`. Verification accounts for every disappeared declaration, checks survivors and verifies each rename against the intended mapping. The generated record carries translations or arguments needed to recover an earlier use. A retired name can denote a specific instance, as `A_noPersp` denotes `A False`. Check what was established and what remains unresolved. A significant difference in proof dependencies can point to an independent argument worth retaining. The server refreshes the index on integration. The method is on [the tools’ page](../../CascadeMemory/consolidation/README.md#the-consolidation-routine).
