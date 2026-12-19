# CE-38 G: replay of the failing render at 42bdec58

Facts and diagnostics only. Nothing here is restored to the active tree; the diffs are the rendered trial text
against the tree at `42bdec58bc6a5ff3ec3517e156b1545d699a5585`.

## How it was replayed

- A detached, disposable worktree at `42bdec58` with its own data directory (`.work/consolidation`), the tools
  *as they were at that commit*, Lean 4.36.0 and the adopted foundation 1.0.1 in portable mode (build
  `portable-b5e28f7f…c020`).
- Scope: return 036's C3/C4 target files: `COMMISSIONS/B3-A01/preparation/{Stages,Accounts}.lean`,
  `COMMISSIONS/B3-A10/histories/{Transfer,TransferAccounts}.lean`. Only the 15 files that scope needs were built
  (`consolidate.py plan`, which builds and dumps that scope). No whole-tree build.
- `consolidate.py plan …` → `actionable (exit 10)`: 74 supported merges in 2 files, 9 blocked families, 2
  settled. The same numbers as return 036 C3.
- `consolidate.py apply --label ce36-s2-fresh-1 --commission CE-36 --participant archivist-1 --source-revision
  42bdec58… <the four files>` → `stopped (exit 13)`: round 1 kept 33 deletions (15/15 scoped builds ok) and
  took back 41; round 2 deleted nothing and took back all 41. Output: `apply.replay.out.txt`.
- The files left behind were byte-identical to the trial's: `Transfer.lean` sha256 `6c7650fb…` (4674 bytes),
  `TransferAccounts.lean` sha256 `484c3144…` (15068 bytes), the values return 036 records. The replay is
  therefore exact, and the live workspace `eng-ce36-s2-fresh` was not needed to pin it.
- Round 0's trial text was not kept by the tools at that commit. It was re-rendered with the same `Plan` and
  `Render` (no merge off) and compiled with `lean --json` against the scoped build, keeping every message:
  `round0.TransferAccounts.diff`, `round0.Transfer.diff`, `round0.aliases.json`,
  `round0.TransferAccounts.diagnostics.jsonl`. `Transfer.lean` compiles with no message.

## What the render did and why it failed

Three messages in `TransferAccounts.lean` (full text in `round0.TransferAccounts.diagnostics.jsonl`):

| line | severity | kind | message |
|---|---|---|---|
| 58 | error | `Tactic.unsolvedGoals` | in `B_determines_A_of_noClosed`: `⊢ (Slot.opened b✝¹).inst = (Slot.opened b✝).inst` |
| 65 | warning | `linter.unusedSimpArgs` | `This simp argument is unused: Slot.inst` in `simp_all [Slot.inst, Slot.conn]` |
| 120 | error | (anonymous) | `Ambiguous term Maximal`: `_root_.Maximal` (Mathlib) or `Cascade.State.Accounts.Maximal` |

**`Slot.inst`: an authored declaration stranded by a suffix rule.** The dump at that commit classified
`CascadeResearch.Transfer.State.Accounts.Slot.inst` as `auxiliary: true, parent: …Slot` although it has its own
source range (lines 43–46, a `def` with its own docstring). The planner groups only top-level declarations, so it
never proposed merging `Slot.inst`; the merge of `Slot` carried it only as a "bare" child name. The renderer
deleted `Slot`, `Slot.body`, `Slot.conn` (each merged on its own) but left the local `def Slot.inst` in place and
also opened `Cascade.State.Accounts (… Slot.inst …)`. Inside the namespace the local `Slot.inst` shadows the opened
one, so `simp_all [Slot.inst, …]` received the stranded copy (stated over the opened `Slot`, hence the unused-argument
warning), while `(w s).inst` with `w s : Cascade.State.Accounts.Slot` resolves by dot notation to the survivor's
`Slot.inst`, which simp was never told to unfold. No `@[simp]` attribute is involved: neither file declares one,
and the copy-only `@[simp]` hypothesis is not the cause here.

**`Maximal`: a bare name that became ambiguous once its local declaration was removed.** Before, the local
`CascadeResearch.Transfer.State.Accounts.Maximal` shadowed Mathlib's `_root_.Maximal` inside the namespace. The
renderer replaced it with `open Cascade.State.Accounts (Maximal)`; an opened alias does not shadow a root
declaration, both elaborate at the same type, and Lean reports the term as ambiguous. `PairCoh` is merely the
argument printed inside that message.

**Confirmed by isolation** (bounded probes on the round-0 text, each one Lean run):

- `probeA`: the stranded `def Slot.inst` removed, nothing else → only the `Maximal` ambiguity remains.
- `probeB`: `Maximal` written as `Cascade.State.Accounts.Maximal`, nothing else → only the unsolved goal and the
  unused simp argument remain.
- `probe`: both → the full 74-merge render compiles with no message at all.

So all 74 merges were sound mathematics; two rendering defects (an authored declaration owned by suffix, and an
alias that cannot shadow a root name) caused every withdrawal.

## Why six name matches gave 35 more withdrawals

`take_back` collected every identifier in the text of *all* errors of the file (goal displays included) and took
back each live merge whose old or new name, or last component, appeared there. The goal display printed
hypothesis types: `w w' : World`, `hw : NoClosed w`, `h : flip connects w = …`, `b✝¹ : Cascade.State.Accounts.Body`;
the ambiguity message printed `Maximal` and `PairCoh`. So `connects, PairCoh, World, Maximal, Body, NoClosed` were
taken back (all six attributed to the *first* error's text, `unsolved goals`, even the two that came from the
second message). Only `Maximal` was a real cause; `Slot`, whose stranded child caused the first error, was not
named because the goal printed `Slot.opened`, whose last component is `opened`. Then `Plan.close` took back every
merge stated over a taken-back copy, transitively: 35 dependents (`Slot` among them, through `Body`), recorded as
"stated over a merge that was taken back" with no predecessor named. With `Slot` taken back the rest built (round 1:
33 kept). Round 2 planned the same 41, rendered the same stranded `Slot.inst`, failed identically (`line 61` of the
post-round-1 text) and took back all 41; `stopped (exit 13)`. Its repeat would do the same work again.

`rounds.taken-back.json` lists every withdrawal of both rounds with the reason the tool recorded.

## Cost

Local, 4 cores, at most 2 Lean processes: scoped plan 81 s (build + dump of 15 files, 13 reused); apply 10 min
30 s wall (2 rounds, each a scoped rebuild of 1–2 files plus dumps and verification). The server's trial took
about 4 minutes for the same apply.

## Second half: the repaired routine on the same scope

The tools of `ce38/routine` at commit 0db05a57 (with facts v2 `Dump.lean` merged from `ce38/facts`) copied into the
same disposable worktree, the tree restored to `42bdec58`, the same four target files:

| | 42bdec58 tools | repaired tools |
|---|---|---|
| scoped plan | 74 merges, `actionable` | 75 merges (authored `Slot.inst` now its own family), `actionable`, 116 s |
| apply, round 1 | 74 tried; 33 kept, 41 withdrawn (6 by message words, 35 dependents) | 75 tried; attempt 0 fails with only the `Maximal` ambiguity, repaired by writing `Cascade.State.Accounts.Maximal` in full; attempt 1 builds 15/15; **75 kept, 0 withdrawn**; verify: 478 surviving declarations unchanged |
| apply, round 2 | 41 tried again, 0 kept, `stopped (exit 13)` | none needed |
| verdict | `stopped (exit 13)` | `incomplete (exit 11)`: only because the stored index was built with the earlier digest tools and cannot be compared, so copies in the 802 files not built here were not looked for (said, never `clean`) |
| apply time | 10 min 30 s | 6 min (358 s, `-j 4`) |
| unchanged repeat (kept edits committed in the disposable worktree) | `stopped (exit 13)` after redoing round 2 | 89 s, no round, no edit, "Supported merges: none" |

The attempt-0 trial text and its complete diagnostics were kept by the routine itself
(`.work/consolidation/consolidate/trials/ce38-g-fixed-r1/it0/…TransferAccounts.lean{,.diagnostics.json}`, the one
`Ambiguous term Maximal` error). No `Slot.inst` was stranded: the local `def Slot.*` are all gone from
`TransferAccounts.lean`, which uses the opened survivors.

Unresolved evidence: none in this scope. The 9 blocked families are the same as before (the engine cannot merge
them and no ledger settles them); they are not withdrawals.

Two observations for the report wording, not engine faults: the repeat's report still said the label's edits were
"uncommitted" after they were committed in the disposable worktree (the checkpoint's `edited` flag, not git, decided
that sentence; since the follow-up, git decides it, and where no repository speaks for the tree the report says so;
SlotTest step 3 checks it); and a fresh apply under the same label while the kept edits are uncommitted is refused (exit 14)
by design, so "repeat unchanged" means after committing the kept round or with `--resume`.

### Compilation cost, before any caching

In this scope a cross-workspace cache has little to save. The scoped build compiles 15 modules for 69 s of
compiler time in total (1.4–10 s each); each engine attempt recompiles only the rewritten files (2 modules, then 1:
10 s and 5 s), reusing 13–14. Most of the apply's wall time is in the finder's dumps and the routine's own
checks, which a build cache would not touch. A shared cache would save at most the first scoped build (about a
minute) in a fresh workspace. No caching was added.

## Pins of the removed experiments

`pins.json` pins the B3-A10 transfer experiments this scope deleted from (decision 84). It records the files, their
intact sha256 (at `42bdec58` and before `08c593b7`), the import restriction their headers state ("locked N-r2 and
Mathlib only") as allowed imports and forbidden modules or prefixes, the engine round `08c593b7` that first breached
it, and `d2db6e9d`, the commit that removed both files together with two other whole-file copies that stated no
restriction. It only pins them. The independent-transfer question is decided elsewhere.
