#!/usr/bin/env python3
"""The frozen subject accounts (CE-40.3).  subjects/FROZEN.json, when it is there, records the sha256 of every file
under subjects/ as they were when frozen; while it is there none of them may change, and none may be added.

    subjects_frozen.py freeze --at COMMIT   write FROZEN.json from the files as they stand (COMMIT: the revision of main
                                            that last changed them, or later)
    subjects_frozen.py check [--base REF]   exit 1 naming what changed; with --base, also when FROZEN.json is not the
                                            one REF has, so a change cannot bring its own digests; and when
                                            REF has one and this tree has none, the accounts must be as REF froze them

Taking accounts away is allowed, as CE-40 converts them to Lean: a whole subject, any shared file beside them, or all of
subjects/.  Part of a subject is not.  To reverse the freeze, remove FROZEN.json alone: the accounts are then as frozen
and every command works again.  Without FROZEN.json the check passes and says so.  Standard library only.
"""
import argparse
import hashlib
import json
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
NAME = "FROZEN.json"


def frozen(subjects=HERE / "subjects"):
    return (pathlib.Path(subjects) / NAME).is_file()


def digests(subjects):
    return {p.relative_to(subjects).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(subjects.rglob("*")) if p.is_file() and p != subjects / NAME and "__pycache__" not in p.parts}


def overall(files):
    return hashlib.sha256(json.dumps(files, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def problems(subjects, rec):
    """What differs from the frozen record; [] when nothing does."""
    want, have = rec["files"], digests(subjects)
    out = [] if overall(want) == rec["sha256"] else [f"{NAME} does not carry the digest of its own file list"]
    out += [f"changed: {f}" for f in sorted(want) if f in have and have[f] != want[f]]
    out += [f"added: {f}" for f in sorted(set(have) - set(want))]
    kept = {f.split("/")[0] for f in have if "/" in f}
    out += [f"removed, while the rest of its subject stays: {f}" for f in sorted(set(want) - set(have))
            if "/" in f and f.split("/")[0] in kept]
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("command", choices=["freeze", "check"])
    ap.add_argument("--at", metavar="COMMIT"); ap.add_argument("--base", metavar="REF")
    ap.add_argument("--subjects", type=pathlib.Path, default=HERE / "subjects")
    a = ap.parse_args(argv)
    f = a.subjects / NAME
    if a.command == "freeze":
        if f.exists():
            sys.exit(f"{f} is there already: the accounts are frozen")
        if not a.at:
            sys.exit("freeze --at COMMIT")
        files = digests(a.subjects)
        f.write_text(json.dumps({"format": "CASCADE-FROZEN-SUBJECTS-1", "commission": "CE-40", "at": a.at,
                                 "sha256": overall(files), "files": files}, indent=1) + "\n", encoding="utf-8")
        print(f"frozen: {len(files)} files, sha256 {overall(files)}")
        return 0
    if a.base:
        was = subprocess.run(["git", "-C", str(a.subjects.parent), "show", f"{a.base}:./{a.subjects.name}/{NAME}"], capture_output=True)
        if was.returncode == 0 and f.is_file() and f.read_bytes() != was.stdout:
            print(f"the frozen accounts: {NAME} differs from {a.base}'s; it is written once, and removed to reverse the freeze")
            return 1
        if was.returncode == 0 and not f.is_file():
            bad = problems(a.subjects, json.loads(was.stdout)) if a.subjects.is_dir() else []
            print(f"{NAME} is removed, and the accounts are " + ("not as it froze them:\n  " + "\n  ".join(bad)
                  + "\nReverse the freeze in one change and edit the accounts in a later one." if bad else "as it froze them"))
            return 1 if bad else 0
    if not f.is_file():
        print("the subject accounts are not frozen")
        return 0
    bad = problems(a.subjects, json.loads(f.read_text(encoding="utf-8")))
    if bad:
        print("the subject accounts are frozen (CE-40.3) and this tree changes them:\n  " + "\n  ".join(bad)
              + "\nMathematics is maintained in the corpus Lean. A whole subject may be removed once it is converted.")
        return 1
    print(f"the frozen subject accounts are as frozen ({json.loads(f.read_text(encoding='utf-8'))['sha256'][:12]})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
