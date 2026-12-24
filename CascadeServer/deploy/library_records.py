#!/usr/bin/env python3
"""The Library holds sources and their texts, and no other record (deploy step 78).

    library_records.py ledger WD                       as cascade-bank: which entries of the case bank's ledger, or the
                                                       applications they record, refer to a record that goes. Exits 1
                                                       and names the entries if there are any
    library_records.py records ROOT [--apply]          as cascade-library: the other records, what requests/ and the
                                                       journal hold of them, and their counters. Without --apply it
                                                       only counts, and exits 1 if there is any
    library_records.py unserved ROOT SERVICE           as cascade-library: the id and title of each source the service
                                                       (its file) does not serve

It prints counts, ids and those titles, and never a text. Sources, their history and the texts are not opened for
writing. Running it again finds nothing.
"""
import importlib.util
import json
import os
import re
import shutil
import sys
from pathlib import Path

GONE = {"card": "CARD", "formalization": "FRM", "bridge": "BRG", "question": "OQ"}
OF_ONE = re.compile(rf"({'|'.join(GONE.values())})-\d{{4,6}}")
CITED = re.compile(r"\b(?:CARD|FRM|BRG)-\d{4,6}\b")


def about(entry):
    """Whether a journal line or a request's result is of a record that goes."""
    return entry.get("type") in GONE or any(isinstance(v := entry.get(k), str) and OF_ONE.fullmatch(v)
                                            for k in ("id", "record", "formalization", "bridge"))


def replace(p, text):
    st, tmp = p.stat(), p.with_name(f".{p.name}.{os.getpid()}.tmp")
    with open(tmp, "w", encoding="utf-8") as f:
        os.fchmod(f.fileno(), st.st_mode & 0o777)
        f.write(text); f.flush(); os.fsync(f.fileno())
    os.replace(tmp, p)


def ledger(wd):
    entries = json.loads((wd / "LEDGER.json").read_text())["events"]
    where = {e["application_id"]: e["seq"] for e in entries if e.get("application_id")}
    hits = {e["seq"] for e in entries if CITED.search(json.dumps(e))}
    for p in sorted((wd / "applications").glob("*.json")):
        if CITED.search(p.read_text()):
            hits.add(where.get(p.stem, f"application {p.stem}"))
    print(json.dumps({"ledger entries": len(entries), "that refer to a record that goes": sorted(hits, key=str)}))
    return bool(hits)


def records(root, apply):
    done = {}
    for typ in GONE:                                    # the requests and the journal first: a run cut short is seen by the records
        done[f"{typ} records"] = len(list((root / "records" / typ).glob("*.json")))
    kept, gone = [], []
    for p in sorted((root / "requests").glob("*.json")):
        r = json.loads(p.read_text())
        if isinstance(r.get("result"), dict) and about(r["result"]):
            gone.append(p)
    done["requests"] = len(gone)
    left = [p for d in ("requests", "records/source") for p in (root / d).glob(".*.tmp")]
    done["unfinished files"] = len(left)
    if apply:
        for p in gone + left:
            p.unlink()
    journal = root / "journal.jsonl"
    lines = journal.read_text().splitlines(keepends=True) if journal.exists() else []
    for line in lines:
        try:
            entry = json.loads(line)
        except ValueError:                              # half a line, from a write that was cut off
            entry = {"type": "card"} if re.search(OF_ONE.pattern.split("-")[0] + "-", line) else {}
        if not about(entry):
            kept.append(line)
    done["journal lines"] = len(lines) - len(kept)
    if apply and len(kept) < len(lines):
        replace(journal, "".join(kept))
    ids = root / "ids.json"
    counters = json.loads(ids.read_text()) if ids.exists() else {}
    done["counters"] = len(set(counters) - {"source"})
    if apply and done["counters"]:
        if "source" in counters:
            replace(ids, json.dumps({"source": counters["source"]}, indent=1))
        else:
            ids.unlink()                                # the service makes it again from the journal and the records
    folders = [d for typ in GONE if (d := root / "records" / typ).exists()]
    if apply:
        for d in folders:
            shutil.rmtree(d)
    keeps = {"sources": len(list((root / "records/source").glob("*.json"))),
             "texts": len([d for d in (root / "restricted").glob("SRC-*") if d.is_dir()])}
    print(json.dumps({"deleted" if apply else "to delete": done, "kept": keeps}, indent=1))
    return not apply and bool(any(done.values()) or folders)


def unserved(root, service):
    spec = importlib.util.spec_from_file_location("library_service", service)
    S = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(S)
    rows = [json.loads(p.read_text()) for p in sorted((root / "records/source").glob("*.json"))]
    rows = [r for r in rows if not S.established(r)]
    print(f"{len(rows)} source record(s) not served, having neither an identifier outside this repository nor a text held here")
    for r in rows:
        print(f"  {r['id']}  {r.get('title')}")
    return 0


if __name__ == "__main__":
    what, *rest = sys.argv[1:] or ["-h"]
    if what == "ledger" and len(rest) == 1:
        sys.exit(ledger(Path(rest[0])))
    if what == "records" and rest[1:] in ([], ["--apply"]):
        sys.exit(records(Path(rest[0]), bool(rest[1:])))
    if what == "unserved" and len(rest) == 2:
        sys.exit(unserved(Path(rest[0]), rest[1]))
    sys.exit(__doc__)
