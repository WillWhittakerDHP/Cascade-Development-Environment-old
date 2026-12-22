# Reading a batch of the inherited store

For the workers of the conversion (CE-40.4; [DESIGN §12](../../CascadeServer/proposals/mathematical-memory/DESIGN.md)).
A batch is a set of related records. Every block of every record gets one accountable home. The judgment asked of you
is what a passage says and whether the corpus already says it. Nobody downstream will read what you mark `none`, so
read the argument and not only the conclusion.

**You get** `batches/KEY.md` (the records, their blocks numbered `[n]`, their relations, and what each cited
declaration is now), `batches/KEY.json` (the blocks owed) and `decls.txt` (every present declaration: name, kind,
module, signature, docstring; search it with `grep -i`).

**You write** `results/KEY.json`, then run `convert.py check` on it until it prints `ok`:

```json
{"batch": "KEY", "records": [{"id": "…", "parts": [
  {"blocks": [3, 4], "content": "what these blocks say, in one mathematical sentence", "disposition": "expressed",
   "targets": ["Cascade.…"], "note": "…"}]}]}
```

Group consecutive blocks only when they say one thing. Titles and headings need no entry.

| `disposition` | When | Also give |
| --- | --- | --- |
| `expressed` | A present declaration states this content, at least as generally, in a reading you checked against its signature. For an argument: the construction or steps are in the Lean, not only the conclusion. | `targets` |
| `extract` | The content is not in the corpus and can be stated | `form`: `theorem`, `definition`, `limit` (a counterexample or impossibility), or `wanted` (an open question or unproved claim); `statement`: the exact mathematics with every hypothesis; `argument`: the proof idea or witness if the record has one; `near`: closest declarations |
| `route` | A case, a source, or a computation | `to`: `bank`, `library` or `laboratory`; `what` |
| `none` | Nothing mathematical would be lost | `reason`, `why`, and `of` for a duplicate or superseded passage |
| `loss` | Worth keeping, and stating it would cost disproportionate work | `lost`, `cost` |

`reason` is one of `duplicate`, `superseded`, `vacuous`, `historical` (who did what, when, status of work),
`not-statable` (exploratory, with no claim precise enough to state), `incorrect`, `withdrawn`.

## What gets lost

- **A counterexample or explicit construction** inside a paragraph about something else. Always extract it.
- **A qualification**: "only when", "at finite horizons", "this does not give". If the present statement omits it and is
  still true without it, say so in `note`. If it is a separate limit, extract it.
- **The reason two notions are kept apart.** A separating case is a `limit`.
- **An open question or objection**, including one attached to a finished result. It is `wanted`, unless you name the
  declaration that answers it.
- **An interpretation**: what a construction is a model of, and what it leaves out. If a declaration's docstring says
  it, that is `expressed`. If not, use `extract` with `form: definition` or `limit`, `near` the declaration, and say
  that a gloss is what is missing.
- **A second proof** by a different method. Extract it when the method is reusable.

## Rules

- A citation shown as `identity` accounts for that citation only. The prose around it still needs its own reading.
- `unverified` and `unresolved` citations are leads. Check the signature before calling the content expressed.
- A present name that resembles the passage is not evidence. Compare the hypotheses.
- If you cannot tell whether something is expressed, use `extract` and say in `note` what you could not settle.
- Do not quote private identities or bank material in `content` or `statement`.
