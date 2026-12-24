#!/usr/bin/env python3
"""Deploy step 78 on synthetic stores: exactly the records that go are deleted, with what the requests and the journal
hold of them; sources and texts stay byte for byte; a second run does nothing; and it stops where it should.
    python3 CascadeServer/tests/library_records_test.py        (needs zstd)
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

SERVER = Path(__file__).resolve().parents[1]
T = Path(tempfile.mkdtemp(prefix="library-records-"))
MARK = "PLANTED statement of a card"
passed = failed = 0


def ok(cond, name, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + name + (f"  [{str(extra)[:900]}]" if not cond else ""))


def put(p, doc):
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(doc if isinstance(doc, str) else json.dumps(doc))
    return p


def tree(d):
    return {str(p.relative_to(d)): p.read_bytes() for p in sorted(d.rglob("*")) if p.is_file()}


# ---- the stores
lib, bank, opt = T / "library", T / "bank", T / "opt"
source = lambda n, **k: {"id": f"SRC-000{n}", "type": "source", "title": f"Work {n}", "identifiers": {"doi": f"10.1000/x{n}"},  # noqa: E731
                         "access": {"holding": "record-only"}, "history": [{"at": "t", "action": "create"}], **k}


def fill():
    for d in ("records", "requests", "restricted", "inbox"):
        shutil.rmtree(lib / d, ignore_errors=True)
        (lib / d).mkdir(parents=True)
    put(lib / "records/source/SRC-0001.json", source(1, access={"holding": "stored", "sha256": "a" * 64}))
    put(lib / "records/source/SRC-0002.json", source(2, title="CARD-0001 is part of a title"))
    put(lib / "records/source/SRC-0003.json", source(3, title="Known nowhere", identifiers={}))
    put(lib / "restricted/SRC-0001/pages.json", {"pages": ["CARD-0001 on a page"]})
    put(lib / "restricted/SRC-0001/original.txt", "CARD-0001 on a page")
    for typ, i in (("card", "CARD-0001"), ("card", "CARD-0002"), ("formalization", "FRM-0001"), ("bridge", "BRG-0001"), ("question", "OQ-0001")):
        put(lib / f"records/{typ}/{i}.json", {"id": i, "type": typ, "statement": MARK})
    stay = {"source-1": {"id": "SRC-0002", "type": "source", "record": source(2, title="CARD-0001 is part of a title")},
            "delivery-1": {"source": "SRC-0001", "delivery": {"passages": "owner"}}}
    go = {"card-1": {"id": "CARD-0001", "type": "card", "record": {"statement": MARK}}, "review-1": {"formalization": "FRM-0001", "review": {"by": MARK}},
          "assess-1": {"bridge": "BRG-0001", "event": {"evidence": MARK}}, "build-1": {"record": "BRG-0001", "event": {}}}
    for k, r in {**stay, **go}.items():
        put(lib / f"requests/{k}.json", {"fingerprint": "f", "result": r})
    put(lib / "requests/begun-1.json", {"fingerprint": "f"})
    put(lib / "requests/.card-9.json.tmp", '{"result": {"id": "CARD-0009", "sta')
    keep = [{"op": "register", "type": "source", "id": "SRC-0002"}, {"op": "read", "id": "SRC-0001", "pages": [1, 1]}, {"op": "delivery", "id": "SRC-0001"}]
    away = [{"op": "register", "type": "card", "id": "CARD-0001"}, {"op": "review", "id": "FRM-0001"}, {"op": "assessment", "id": "BRG-0001"}, {"op": "build", "id": "BRG-0001"}]
    rows = [json.dumps(x) + "\n" for x in (keep[0], *away, *keep[1:])]
    put(lib / "journal.jsonl", "".join(rows) + '{"op": "register", "id": "CARD-0')
    put(lib / "ids.json", {"source": 7, "card": 2, "formalization": 1, "bridge": 1, "question": 1})
    return [json.dumps(x) + "\n" for x in keep]


def led(*events, cases=(), **apps):
    shutil.rmtree(bank, ignore_errors=True)
    put(bank / "wd/working/collection.json", {"cases": [{"id": "case-0", "source_ref": "SRC-0001, p. 3"}, *cases]})
    put(bank / "wd/LEDGER.json", {"events": [{"seq": i, **e} for i, e in enumerate(events)]})
    for k, v in apps.items():
        put(bank / f"wd/applications/{k}.json", v)


# ---- the step, as a deploy runs it: root, systemd, age and step 66 stand in
stub, said, dep, archives = T / "stub", T / "said", T / "server/deploy", T / "backup/repo"
for name, body in {"id": "echo 0", "sudo": 'shift 2; exec "$@"', "systemctl": f'echo "$*" >> {said}', "systemd-run": ":", "age": 'for f; do :; done; cat "$f"'}.items():
    put(stub / name, f"#!/bin/sh\n{body}\n").chmod(0o755)
dep.mkdir(parents=True)
for f in ("78-library-records.sh", "library_records.py"):
    shutil.copy(SERVER / "deploy" / f, dep)
put(dep / "lib.sh", (SERVER / "deploy/lib.sh").read_text().replace("/usr/local/bin/age", str(stub / "age")))
service = put(T / "server/library/cascade_library_service.py", (SERVER / "library/cascade_library_service.py").read_text())
put(dep / "66-library.sh", f'echo "step 66: $(ls {lib}/records)" >> {said}\nmkdir -p {opt}/library; cp {service} {opt}/library/\n')


def archive(kind, bad=False):
    d = T / "a"
    shutil.rmtree(d, ignore_errors=True)
    if kind == "library":
        (d).mkdir()
        subprocess.run(["tar", "-C", str(lib), "-cf", str(d / "library.tar"), "."], check=True)
    else:
        for name, inner in (("gateway-state.tar", "gateway"), ("etc-cascade.tar", "cascade")):
            put(d / "x" / inner / "f", "x")
            subprocess.run(["tar", "-C", str(d / "x"), "-cf", str(d / name), inner], check=True)
        shutil.rmtree(d / "x")
    out = archives / kind / "1.tar.zst.age"
    out.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(f"tar -C {d} -cf - . | zstd -q > {out}", shell=True, check=True)
    if bad:
        out.write_bytes(b"x")
    return out


def step():
    said.write_text("")
    p = subprocess.run(["bash", str(dep / "78-library-records.sh")], capture_output=True, text=True, env={
        **os.environ, "PATH": f"{stub}:{os.environ['PATH']}", "CASCADE_OPT": str(opt), "CASCADE_ROOT": str(T), "CASCADE_BANK_ROOT": str(bank),
        "CASCADE_LIBRARY_ROOT": str(lib), "CASCADE_BACKUP_ROOT": str(T / "backup"), "PYTHONDONTWRITEBYTECODE": "1"})
    return p.returncode, said.read_text().split("\n")[:-1], p.stdout + p.stderr


keep = fill()
was = tree(lib)
clean = {"event": "note", "reference": "SRC-0001", "text": "a DISCARD-0001x and CARDS"}
app = {"event": "application", "application_id": "app-1"}
for what, args, names in (("an entry of the ledger", ((clean, {"event": "note", "reference": "CARD-0002"}), {}), "[1]"),
                          ("an entry of a reconciled branch", (({"event": "reconcile", "events": [{"reference": "FRM-0001"}]}, clean), {}), "[0]"),
                          ("the application an entry records", ((clean, clean, app), {"app-1": {"premises": [{"evidence": "BRG-0001", "says": MARK}]}}), "[2]"),
                          ("where a case says it was read", ((clean,), {"cases": [{"id": "case-7", "original": MARK, "source_ref": "CARD-0012, p. 3"}]}), '["case case-7"]')):
    led(*args[0], **args[1])
    code, did, out = step()
    ok(code == 1 and names in out and MARK not in out and did == [] and tree(lib) == was, f"it stops at a reference in {what}, naming the entry and no words", out)
led(clean, app, **{"app-1": {"premises": [{"evidence": "SRC-0002"}]}})
(bank / "wd/LEDGER.json").rename(bank / "away")
code, did, out = step()
ok(code == 1 and did == [] and tree(lib) == was, "and where the ledger cannot be read", out)
(bank / "away").rename(bank / "wd/LEDGER.json")
(bank / "wd/working/collection.json").rename(bank / "away")
code, did, out = step()
ok(code == 1 and "collection.json cannot be read" in out and did == [] and tree(lib) == was, "or its cases cannot", out)
(bank / "away").rename(bank / "wd/working/collection.json")
for kind in ("library", "lab"):
    archive(kind)
put(lib / "requests/half-1.json", '{"result": {"id": "SR')
code, did, out = step()
ok(code == 1 and "half-1.json cannot be read" in out and "no service stopped" in out and did == [], "where the Library's store cannot be read it stops no service", out)
(lib / "requests/half-1.json").unlink()
for kind in ("library", "lab"):
    for k in ("library", "lab"):
        archive(k)
    for how in ("missing", "old", "broken"):
        f = archive(kind, how == "broken")
        if how == "missing":
            f.unlink()
        if how == "old":
            os.utime(f, (f.stat().st_mtime - 31 * 3600,) * 2)
        code, did, out = step()
        ok(code == 1 and f"newest {kind} archive" in out and did == [] and tree(lib) == was, f"it stops when the {kind} archive is {how}", out)
    archive(kind)

code, did, out = step()
ok(code == 0 and did == ["stop cascade-gateway cascade-library", "step 66: source", "start cascade-gateway"],
   "the services stop, the records go, the new Library starts, then the gateway", out + str(did))
now = tree(lib)
gone = {*(f"records/{x}.json" for x in ("card/CARD-0001", "card/CARD-0002", "formalization/FRM-0001", "bridge/BRG-0001", "question/OQ-0001")),
        *(f"requests/{x}.json" for x in ("card-1", "review-1", "assess-1", "build-1")), "requests/.card-9.json.tmp"}
ok(set(was) - set(now) == gone and not set(now) - set(was), "exactly those files are deleted", set(was) ^ set(now) ^ gone)
ok({k for k in now if now[k] != was[k]} == {"journal.jsonl", "ids.json"}, "every source, text and other request is byte for byte the same")
ok(now["journal.jsonl"].decode() == "".join(keep) and json.loads(now["ids.json"]) == {"source": 7}, "the journal keeps its other lines, and the sources their counter", now["journal.jsonl"])
ok(all(MARK.encode() not in b for b in now.values()) and not any((lib / "records" / x).exists() for x in ("card", "formalization", "bridge", "question")), "nothing of their text is left")
ok('"card records": 2' in out and '"requests": 4' in out and '"journal lines": 5' in out and '"counters": 4' in out and '"sources": 3' in out and '"texts": 1' in out, "it prints the counts", out)
ok("SRC-0003  Known nowhere" in out and "SRC-0002  " not in out and "1 source record(s) not served" in out and MARK not in out, "and each source that is not served", out)
code, did, out = step()
ok(code == 0 and did == ["step 66: source"] and tree(lib) == now and "nothing to delete" in out and "SRC-0003  Known nowhere" in out, "a second run changes nothing, and only installs the Library", out)
install = (dep / "66-library.sh").read_text()
put(dep / "66-library.sh", install + "exit 3\n")
code, did, out = step()
ok(code != 0, "and fails when that does, however often it is run", out)
put(dep / "66-library.sh", install)
(lib / "records/source").rename(lib / "away")
code, did, out = step()
ok(code == 1 and did == [] and "has no source" in out, "a store without sources is not taken for the Library's", out)
(lib / "away").rename(lib / "records/source")
fill()
code, did, out = step()
ok(code == 0 and tree(lib) == now, "after a restore of an older store it does the same again", out)
fill()
put(dep / "66-library.sh", "exit 3\n")
code, did, out = step()
ok(code != 0 and did[-1] == "start cascade-library cascade-gateway", "if it fails half way both services start", did)
fill()
for f in (".journal.jsonl.77.tmp", ".ids.json.77.tmp"):
    put(lib / f, "half")
subprocess.run([sys.executable, str(dep / "library_records.py"), "records", str(lib), "--apply"], capture_output=True)
ok(tree(lib) == now, "what a run killed while it rewrote the journal or the counters left behind goes too")
fill()
(lib / "ids.json").write_text(json.dumps({"card": 2}))
ok(subprocess.run([sys.executable, str(dep / "library_records.py"), "records", str(lib), "--apply"], capture_output=True).returncode == 0
   and not (lib / "ids.json").exists(), "a counter file that never counted sources is made again by the service")

print(f"\n{passed} passed, {failed} failed")
if not failed:
    shutil.rmtree(T)
sys.exit(bool(failed))
