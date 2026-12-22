# What the finder still reports (CE-36)

Every family in the finder's current output, by class and by where it stands. `residuals.json` lists each
one with its members and the reason; `mapping.json` lists every deleted declaration with the survivor its
callers now use. Regenerate with `finder.py dump && finder.py families && account.py residuals`.

| class | already-done | foundation | justified-difference | merged on the foundation candidate | needs-foundation | pinned history | all |
|---|---:|---:|---:|---:|---:|---:|---:|
| alias_definition | 1 | 0 | 0 | 8 | 0 | 0 | 9 |
| converse_implications | 0 | 0 | 2 | 3 | 0 | 0 | 5 |
| definitional_copy | 2 | 1 | 128 | 37 | 0 | 28 | 196 |
| definitional_copy_loose | 0 | 0 | 7 | 0 | 1 | 0 | 8 |
| duplicate_statement | 0 | 0 | 15 | 16 | 0 | 46 | 77 |
| duplicate_statement_loose | 1 | 0 | 1 | 4 | 1 | 0 | 7 |
| duplicate_statement_reordered | 0 | 0 | 13 | 3 | 0 | 0 | 16 |
| duplicate_statement_swapped | 0 | 0 | 0 | 1 | 0 | 0 | 1 |
| equivalence_proof | 0 | 0 | 51 | 22 | 0 | 0 | 73 |
| half_of_iff | 0 | 0 | 3 | 12 | 0 | 0 | 15 |
| relabelled_type | 0 | 0 | 15 | 2 | 0 | 0 | 17 |
| special_case | 0 | 0 | 16 | 4 | 0 | 0 | 20 |
| **all** | 4 | 1 | 251 | 112 | 2 | 74 | 444 |

Deleted declarations with a named survivor: 2580.
Merges the engine withdrew, recorded in its ledgers: 745 (unattributed 745); `withdrawals.json` gives each one's reason, failing declaration, predecessor and kept trial.

