# Staged destination instructions (source material, not live)

Drafts of the investigator, specialist, commissioning-companion and entry-point instructions for the destination in [DESIGN.md](../DESIGN.md), approved in direction by Will on 17 December 2026. **Nothing reads them.** Current investigators and specialists keep using the live files.

They are source material for the switch PR (IMPLEMENTATION CE-39.16, decision 92). That PR edits the live files directly to describe what was actually built, takes what is useful from these drafts, and deletes this directory. Nobody maintains these drafts in parallel with the live files or regenerates a diff of them. Each file names the mechanisms it assumes in one `needs:` comment. The drafts already carry decisions 17–41 and 42–80; reconcile them with later changes to the live files (including #475's tool discovery) when they are used.

## Why the names differ from the live paths

A `.claude/` directory or a `CLAUDE.md` anywhere in the repository can be loaded by Claude Code, and that would activate these drafts. So `.claude/` is staged as `dot-claude/`, and the three root entry points are staged as `*.staged.md`. Relative links inside the files are written for their live paths, so they resolve only after activation.

## Where each draft goes

The account-level phase A and B skills are stubs that read the repository copies, so nothing outside the repository changes at the switch.

| Live path | Staged as |
|---|---|
| `.claude/agents/cascade-architect.md` | `dot-claude/agents/cascade-architect.md` |
| `.claude/agents/cascade-archivist.md` | `dot-claude/agents/cascade-archivist.md` |
| `.claude/agents/cascade-banker.md` | `dot-claude/agents/cascade-banker.md` |
| `.claude/agents/cascade-critic.md` | `dot-claude/agents/cascade-critic.md` |
| `.claude/agents/cascade-formalizer.md` | `dot-claude/agents/cascade-formalizer.md` |
| `.claude/agents/cascade-lexicographer.md` | `dot-claude/agents/cascade-lexicographer.md` |
| `.claude/agents/cascade-librarian.md` | `dot-claude/agents/cascade-librarian.md` |
| `.claude/agents/cascade-migration-assistant.md` | `dot-claude/agents/cascade-migration-assistant.md` |
| `.claude/agents/cascade-teacher.md` | `dot-claude/agents/cascade-teacher.md` |
| `.claude/skills/phase-a-investigator/SKILL.md` | `dot-claude/skills/phase-a-investigator/SKILL.md` |
| `.claude/skills/phase-b-synthesizer/SKILL.md` | `dot-claude/skills/phase-b-synthesizer/SKILL.md` |
| `.claude/skills/phase-c-consolidator/SKILL.md` | `dot-claude/skills/phase-c-consolidator/SKILL.md` |
| `.claude/specialists/COLLABORATION.md` | `dot-claude/specialists/COLLABORATION.md` |
| `.claude/specialists/EXISTING_MATHEMATICS.md` | `dot-claude/specialists/EXISTING_MATHEMATICS.md` |
| `.claude/specialists/MIGRATION_RUNBOOK.md` | `dot-claude/specialists/MIGRATION_RUNBOOK.md` |
| `.claude/specialists/README.md` | `dot-claude/specialists/README.md` |
| `.claude/specialists/RESEARCH_MEMORY.md` | `dot-claude/specialists/RESEARCH_MEMORY.md` |
| `.claude/specialists/RETURN_CONTRACT.md` | `dot-claude/specialists/RETURN_CONTRACT.md` |
| `.claude/specialists/ROUTINES.md` | `dot-claude/specialists/ROUTINES.md` |
| `.claude/specialists/SUBJECTS.md` | `dot-claude/specialists/SUBJECTS.md` |
| `AGENTS.md` | `AGENTS.staged.md` |
| `CLAUDE.md` | `CLAUDE.staged.md` |
| `CascadeMemory/README.md` | `CascadeMemory/README.md` |
| `GUIDANCE/CHATGPT.md` | `GUIDANCE/CHATGPT.md` |
| `GUIDANCE/PHASE_A.md` | `GUIDANCE/PHASE_A.md` |
| `GUIDANCE/PHASE_B.md` | `GUIDANCE/PHASE_B.md` |
| `GUIDANCE/PHASE_C.md` | `GUIDANCE/PHASE_C.md` |
| `GUIDANCE/PHASE_D.md` | `GUIDANCE/PHASE_D.md` |
| `GUIDANCE/README.md` | `GUIDANCE/README.md` |
| `README.md` | `README.staged.md` |
