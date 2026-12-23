#!/usr/bin/env python3
"""Take what investigators wrote to one another out of the live stores (deploy step 76).

    present_stores.py gateway [--apply]             as cascade-gw, the gateway stopped: its records and logs, and
                                                    the foundation's books in the workspaces' homes
    present_stores.py workspaces [--hold|--apply]   as cascade-gw: each live workspace's checkout and Git store
    present_stores.py library --root DIR [--apply]  as cascade-library: sources, cards and question records

Without --apply it only counts, at any time, and exits 1 if there is something to take out: step 76 decides by that whether to
run. For workspaces it names each whose Git store cannot be read, and exits 1 for those, which is worth knowing before a deploy. It prints counts and never a text. Step 76 seals the originals first (cascade-backup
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


def live(C, ws, m):
    return not (m.get("retired_at") or m.get("system") or (m.get("kind") or "research") != "research" or m.get("base") == "atlas") and (C.WS_ROOT / ws / "repo").is_dir()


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
        return not m.get("system") and m.pop("purpose", None) is not None

    def behind(p):
        m = read(p) or {}
        if not live(C, p.stem, m) or (m.get("commission") or "").startswith("CE-"):
            return False
        try:
            return not C.served(C.main_base(p.stem, "HEAD"))
        except C.GatewayError:                                # its store cannot be read: `workspaces` names it
            return False

    def answers(q):
        return any([a.pop(k, None) is not None for a in q.get("answers") or [] for k in ("remedy", "discovery")])

    meta = sorted((C.STATE / "workspaces").glob("*.json"))
    done["workspace purposes"] = edit(meta, purpose)
    if not apply:                                             # `workspaces --apply` renews them
        done["workspaces on a tree no longer served"] = sum(map(behind, meta))
    sweep = C.STATE / "sweep"
    ledgers = [p for p in (sweep / "ledger.json", *sorted((sweep / "editions").glob("*.json"))) if p.is_file()]
    done["sweep ledgers"] = len(ledgers)                      # what somebody thought of a candidate: nothing reads it
    for p in ledgers if apply else ():
        p.unlink()
    done["questions with remarks"] = edit(sorted((C.STATE / "questions").glob("Q-*.json")), answers)

    def usage(r):
        args = r.get("args") if isinstance(r.get("args"), dict) else {}
        kept = {k: (v if k == "keys" else U._short(v)) for k, v in args.items() if k == "keys" or k in U.SAFE_KEYS or k == "args"}
        return {**r, "args": kept, "error": U.own_words(r.get("error"))}
    done["usage records"] = logs(U.USAGE, usage, apply)
    done["job records"] = logs(C.ROOT / "state/jobs", lambda r: {**r, "args": U.words_only(r.get("args"))} if "args" in r else r, apply)
    # The index of past commits goes. `units` stays: compiled references of a file set, which named.py looks up by the
    # digest of the files a commission may read, and would only compile again.
    old = [p for p in (C.STATE / "expindex").glob("*") if p.name != "units"]
    done["per-commit index files"] = len(old)
    for p in old if apply else ():
        shutil.rmtree(p) if p.is_dir() and not p.is_symlink() else p.unlink()
    homes = [p.stem for p in meta if not (read(p) or {}).get("retired_at") and C.extracted(p.stem)]
    done["workspaces holding an extracted foundation"] = len(homes)
    for ws in homes if apply else ():
        C.at_work(ws) or C.drop_extracted(ws)                 # one at work: when its job ends, or at the next deploy
    return done


def workspaces(apply, hold=False):
    """Live research workspaces, each cut to its own commits and the present tree (core.cut). `hold` only bundles the commits that
    a cut would drop and nothing else has, so that the seal holds them. One whose store cannot be read is left whole, named,
    and marked: the gateway serves nothing from it until this runs clean on it, or it is retired. One at work is cut when
    its job ends."""
    sys.path.insert(0, os.environ.get("CASCADE_GATEWAY_CODE", "/opt/cascade/gateway"))
    from cascade_gateway import core as C
    n, held, broken, owed = 0, 0, [], []
    for ws in sorted(p.stem for p in (C.STATE / "workspaces").glob("*.json")):
        m = read(C.ws_meta_path(ws)) or {}
        if not live(C, ws, m):
            continue
        n += 1
        try:
            C.git(ws, "rev-parse", "--verify", "HEAD^{commit}")
            C.git(ws, "rev-list", "--objects", "--quiet", "--all", "HEAD")          # everything it refers to is there
            if hold:
                held += C.hold_commits(ws)
            elif apply:
                C.cut(ws) or owed.append(ws)
            elif C.at_work(ws):
                owed.append(ws)
        except Exception as e:  # noqa: BLE001
            broken.append(f"{ws} ({type(e).__name__})")
            if apply:
                C._mark(ws, unreadable=type(e).__name__)
    return {"live research workspaces": n, **({"commits bundled that nothing refers to": held} if hold else {}),
            "Git stores that cannot be read": broken, "at work": owed}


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
    ap.add_argument("--hold", action="store_true")
    a = ap.parse_args()
    done = library(a.root, a.apply) if a.store == "library" else gateway(a.apply) if a.store == "gateway" else workspaces(a.apply, a.hold)
    print(json.dumps({"applied": a.apply, **done}, indent=1))
    left = done["Git stores that cannot be read"] if a.store == "workspaces" else any(done.values())
    return 1 if left and not (a.apply or a.hold) else 0


if __name__ == "__main__":
    raise SystemExit(main())
