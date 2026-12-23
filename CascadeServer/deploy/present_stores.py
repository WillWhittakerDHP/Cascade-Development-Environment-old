#!/usr/bin/env python3
"""Take what investigators wrote to one another out of the live stores, once (deploy step 76).

    present_stores.py gateway [--apply]             as cascade-gw, the gateway stopped: its records and logs
    present_stores.py workspaces [--apply]          as cascade-gw, at any time: each live workspace's checkout and Git store
    present_stores.py library --root DIR [--apply]  as cascade-library: sources, cards and question records

Without --apply it only counts. It prints counts and never a text. Step 76 seals the originals first (cascade-backup
seal-before-present). What it does not touch is withheld when it is read: the bank's ledger (hash-chained), bridges,
formalizations and assessments (an assessment is pinned to a digest of what it judged) and the commissions' store.
Running it again changes nothing.
"""
import argparse
import json
import os
import shutil
import sys
from pathlib import Path

LIBRARY = {"source": ("stance", "bears_on", "rivals", "notes"), "card": ("our_reading", "cascade_relevance")}


def read(p):
    try:
        return json.loads(p.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return None


def replace(p, text):
    st = p.stat()
    tmp = p.with_name(f".{p.name}.{os.getpid()}.tmp")
    with open(tmp, "w", encoding="utf-8") as f:
        os.fchmod(f.fileno(), st.st_mode & 0o777)
        f.write(text); f.flush(); os.fsync(f.fileno())
    os.replace(tmp, p)


def logs(folder, clean, apply):
    """Rewrite the records of a daily log whose text goes. The gateway writes these, so it is stopped meanwhile."""
    n = 0
    for p in sorted(folder.glob("*.jsonl")):
        before = p.read_text(encoding="utf-8")
        out = []
        for line in before.splitlines():
            try:
                new = clean(json.loads(line))
            except ValueError:
                new = None
            text = line if new is None else json.dumps(new, sort_keys=True)
            n += new is not None and json.loads(line) != new
            out.append(text if new is not None and json.loads(line) != new else line)
        text = "".join(x + "\n" for x in out)
        if apply and text != before:
            if p.read_text(encoding="utf-8") != before:
                raise SystemExit(f"{p.name} is being written: run this again")
            replace(p, text)
    return n


def gateway(apply):
    sys.path.insert(0, os.environ.get("CASCADE_GATEWAY_CODE", "/opt/cascade/gateway"))
    from cascade_gateway import core as C, usage as U
    done = {}

    def edit(files, change):
        n = 0
        for p in files:
            doc = read(p)
            if doc is not None and change(doc):
                n += 1
                if apply:
                    replace(p, json.dumps(doc, indent=1))
        return n

    def purpose(m):
        return m.pop("purpose", None) is not None

    def marks(led):
        hit = False
        for e in led.values() if isinstance(led, dict) else ():
            for m in e.get("marks") or [] if isinstance(e, dict) else ():
                hit |= m.pop("note", None) is not None
        return hit

    def answers(q):
        return any([a.pop(k, None) is not None for a in q.get("answers") or [] for k in ("remedy", "discovery")])

    meta = sorted((C.STATE / "workspaces").glob("*.json"))
    done["workspace purposes"] = edit(meta, purpose)
    sweep = C.STATE / "sweep"
    done["sweep ledgers with notes"] = edit([p for p in (sweep / "ledger.json", *sorted((sweep / "editions").glob("*.json"))) if p.is_file()], marks)
    done["questions with remarks"] = edit(sorted((C.STATE / "questions").glob("Q-*.json")), answers)

    def usage(r):
        args = r.get("args") if isinstance(r.get("args"), dict) else {}
        kept = {k: (v if k == "keys" else U._short(v)) for k, v in args.items() if k == "keys" or k in U.SAFE_KEYS or k == "args"}
        return {**r, "args": kept, "error": U.own_words(r.get("error"))}
    done["usage records"] = logs(U.USAGE, usage, apply)
    done["job records"] = logs(C.ROOT / "state/jobs", lambda r: {**r, "args": U.words_only(r.get("args"))} if "args" in r else r, apply)
    old = C.STATE / "expindex"
    done["per-commit index files"] = sum(1 for p in old.rglob("*") if p.is_file()) if old.is_dir() else 0
    if apply and old.is_dir():
        shutil.rmtree(old)
    return done


def workspaces(apply):
    """Live research workspaces: the current tree without the prose of past work, their own commits and nothing before them. A file
    somebody changed stays as it is. A commit goes only when it is on main, or its branch's tip is in the server's mirror."""
    sys.path.insert(0, os.environ.get("CASCADE_GATEWAY_CODE", "/opt/cascade/gateway"))
    from cascade_gateway import core as C
    live, left = 0, []
    for ws in sorted(p.stem for p in (C.STATE / "workspaces").glob("*.json")):
        m = read(C.ws_meta_path(ws)) or {}
        if m.get("retired_at") or m.get("system") or (m.get("kind") or "research") != "research" or m.get("base") == "atlas" or not (C.WS_ROOT / ws / "repo").is_dir():
            continue
        live += 1
        if not apply:
            continue
        try:
            C.leave_out_prose(ws)
            C.git(ws, "sparse-checkout", "reapply")
            own = {m.get("branch"), "main"}
            for line in C.git(ws, "for-each-ref", "--format=%(refname) %(objectname)", "refs/remotes/origin").splitlines():
                ref, commit = line.split()
                if ref.removeprefix("refs/remotes/origin/") not in own and C.git(
                        "mirror", "-c", f"safe.directory={C.MIRROR}", "rev-list", "-1", commit, bare_dir=C.MIRROR, check=False).strip():
                    C.git(ws, "update-ref", "-d", ref)
            C.trim(ws)
        except Exception as e:  # noqa: BLE001 — one workspace that cannot be cut is left whole, and named
            left.append(f"{ws} ({type(e).__name__})")
    return {"live research workspaces": live, **({"workspaces left as they were": left} if left else {})}


def library(root, apply):
    done = {}
    for typ, keys in LIBRARY.items():
        n = 0
        for p in sorted((root / "records" / typ).glob("*.json")):
            r = read(p)
            if r is None or not any(k in r for k in keys):
                continue
            n += 1
            if apply:
                replace(p, json.dumps({k: v for k, v in r.items() if k not in keys}, indent=1, ensure_ascii=False))
        done[f"{typ} records with remarks"] = n
    q = sorted((root / "records/question").glob("*.json"))
    done["question records"] = len(q)
    if apply:
        for p in q:
            p.unlink()
    return done


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("store", choices=("gateway", "workspaces", "library"))
    ap.add_argument("--root", type=Path, default=Path("/srv/cascade-library"))
    ap.add_argument("--apply", action="store_true")
    a = ap.parse_args()
    done = library(a.root, a.apply) if a.store == "library" else (gateway if a.store == "gateway" else workspaces)(a.apply)
    print(json.dumps({"applied": a.apply, **done}, indent=1))
    return 1 if done.get("workspaces left as they were") else 0


if __name__ == "__main__":
    raise SystemExit(main())
