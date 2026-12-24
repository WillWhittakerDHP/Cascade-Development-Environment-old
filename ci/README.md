# Cascade CI files

`commission-labels.json` is the list of commission labels a corpus module or namespace may not carry (read by
`CascadeMemory/consolidation/integrity.py`). `tree.json` is the register, read by
`scripts/check_tree.py`, of the directories and, by name, of every file that is neither code nor data.

## The Lean smoke package (`lean-smoke/`)

This deliberately small, independent Lake package uses the exact Lean 4.35.0
toolchain and nine dependency revisions from Books I–II (Version N; N-r2 keeps the same pins)
(archive SHA-256 023f045e45a3603fd3925efcbc02cd70dac1260d7e9bbb3f71edf159da025e91;
native manifest SHA-256 554151c131ae7bf823ec2376f4d99ca79223685dcffcee4654b50722497934d2).
The dependency lock is adapted only to the smoke package name. It does not
import or modify Cascade. The check proves a small theorem, verifies the
checked-out revisions, and demands rejection of a deliberately false proof.

The workflow uses leanprover/lean-action v1.7.1 at a fixed commit, with
GitHub and Mathlib caches enabled. It uses GitHub-hosted Linux, read-only
workflow permissions, and no secrets or Mac access. GitHub Actions usage
and cache storage may be billable. No schedule is configured.

It establishes nothing about Cascade itself; native verification is a separate check.
