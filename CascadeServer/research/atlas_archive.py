#!/usr/bin/env python3
"""The card atlas as files, made once before the cards are removed (CE-40.6). Goes with the inherited store.

    atlas_archive.py build OUT --page FILE --page-commit SHA [--also COMMIT ...]
    atlas_archive.py compare DIR [--socket SOCK]

build    As cascade-research, with the service's environment (research.env), over the frozen repository. Lays out the
         editions named by --also if nobody has yet, then writes OUT: page.html (the page given, with a banner),
         editions/ and citations/ (byte copies), cards/<sha256>.json (each distinct public answer once, without its
         commit), index/<commit>.json (card id: hash), ARCHIVE.json and SHA256SUMS. Only the fields named below may
         enter; anything else stops it.
compare  Checks DIR against its own checksums and against the running service: every edition and its citations byte for
         byte, the digest it gives of its answer for every card of every edition, and each distinct card once in full.
"""
import argparse, hashlib, importlib.util, json, os, shutil, socket, sys, time
from pathlib import Path

FIELDS = {"id", "title", "body", "frontmatter", "version_flag", "lean", "retired", "heads"}
FRONTMATTER = {"kind", "grade", "state", "version", "version_source", "checked_against", "concepts"}
BANNER = ('<p style="position:fixed;left:0;bottom:0;margin:0;z-index:9;padding:.3rem .7rem;background:#fff3d6;color:#222;font-size:12px">'
          'Historical: the research cards as they were frozen in December 2026. Cascade\'s mathematics is now in '
          '<a href="/atlas/lean/">the Lean corpus</a>.</p>')


def service():
    spec = importlib.util.spec_from_file_location("svc_archive", Path(__file__).with_name("cascade_research_service.py"))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def allowed(answer):
    """Only the fields anyone can read today."""
    return set(answer) == FIELDS and set(answer["frontmatter"]) <= FRONTMATTER


def public(m, answer):
    """The answer as it is kept."""
    if not allowed(answer):
        raise SystemExit(f"{answer.get('id')}: fields that are not public today: "
                         f"{sorted(set(answer) ^ FIELDS | set(answer['frontmatter']) - FRONTMATTER)}; nothing was written")
    return m.atlas_kept(answer)


def build(a):
    m, out = service(), Path(a.out)
    new = out.with_name(out.name + ".new")
    fz = m.frozen()
    if not fz or not fz.get("head") or fz["head"] != m.head():
        raise SystemExit("the cards are not frozen at this head: nothing was written")
    page = Path(a.page).read_text(encoding="utf-8")
    if page.count("<body>") != 1:
        raise SystemExit("the page has no <body> to put the banner in: nothing was written")
    shutil.rmtree(new, ignore_errors=True)
    for d in ("editions", "citations", "cards", "index"):
        (new / d).mkdir(parents=True)
    for at in [fz["head"], *a.also]:
        commit = m._atlas_commit({"at": at})
        if not (m.ATLAS_DIR / f"{commit}.json").exists():
            m._atlas_build(m._atlas_prepare(commit))
    editions, active = m._atlas_editions(), m.versions()[0]
    for e in editions:
        c = e["commit"]
        shutil.copyfile(m.ATLAS_DIR / f"{c}.json", new / "editions" / f"{c}.json")
        (new / "citations" / f"{c}.json").write_bytes(m.atlas_citations({"at": c}))
        recs, _ = m.load_at(c)
        index = {}
        for rid in sorted(recs):
            raw = public(m, m.atlas_answer(rid, recs))
            index[rid] = hashlib.sha256(raw).hexdigest()
            f = new / "cards" / f"{index[rid]}.json"
            if not f.exists():
                f.write_bytes(raw)
        (new / "index" / f"{c}.json").write_text(json.dumps(index, separators=(",", ":")))
    (new / "page.html").write_text(page.replace("<body>", "<body>" + BANNER), encoding="utf-8")
    (new / "ARCHIVE.json").write_text(json.dumps({
        "schema": "cascade.atlas-archive/1", "head": fz["head"], "page_commit": a.page_commit, "active_release": active,
        "built_at": m.now(), "editions": editions}, indent=1) + "\n")
    files = sorted(p for p in new.rglob("*") if p.is_file())
    (new / "SHA256SUMS").write_text("".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(new)}\n" for p in files))
    shutil.rmtree(out, ignore_errors=True)
    os.replace(new, out)
    print(json.dumps({"archive": str(out), "head": fz["head"], "editions": len(editions),
                      "cards": len(list((out / "cards").iterdir())), "files": len(files)}))


def ask(sock, path, body):
    s = socket.socket(socket.AF_UNIX); s.settimeout(600)
    for i in range(30):                    # a busy or restarting service may refuse a connection for a moment
        try:
            s.connect(sock); break
        except OSError:
            if i == 29:
                raise
            time.sleep(1)
    raw = json.dumps(body).encode()
    s.sendall(f"POST {path} HTTP/1.1\r\nHost: r\r\nContent-Length: {len(raw)}\r\nConnection: close\r\n\r\n".encode() + raw)
    parts = []
    while (c := s.recv(1 << 20)):
        parts.append(c)
    s.close()
    return b"".join(parts).split(b"\r\n\r\n", 1)[1]


def compare(a):
    d, bad, n, read = Path(a.out), [], 0, set()
    sums = dict(reversed(x.split("  ", 1)) for x in (d / "SHA256SUMS").read_text().splitlines())
    held = {str(p.relative_to(d)): p for p in d.rglob("*") if p.is_file()}
    held.pop("SHA256SUMS")
    bad += [f"file {x}" for x in sorted(sums.keys() ^ held.keys())]
    bad += [f"checksum {x}" for x, p in held.items() if x in sums and hashlib.sha256(p.read_bytes()).hexdigest() != sums[x]]
    doc = json.loads((d / "ARCHIVE.json").read_text())
    live = json.loads(ask(a.socket, "/atlas/editions", {}))
    if live["head"] != doc["head"]:
        bad.append(f"head: archived {doc['head']}, live {live['head']}")
    kept = {e["commit"] for e in doc["editions"]}
    for c in sorted(kept) if not bad else ():
        edition = (d / "editions" / f"{c}.json").read_bytes()
        if ask(a.socket, "/atlas/edition", {"at": c}) != edition:
            bad.append(f"edition {c}")
        if ask(a.socket, "/atlas/citations", {"at": c}) != (d / "citations" / f"{c}.json").read_bytes():
            bad.append(f"citations {c}")
        index = json.loads((d / "index" / f"{c}.json").read_text())
        bad += [f"card {x['id']} at {c}: not kept" for x in json.loads(edition)["cards"] if x["id"] not in index]
        said = json.loads(ask(a.socket, "/atlas/digests", {"at": c})).get("cards") or {}
        bad += [f"card {rid} at {c}" for rid in sorted(said.keys() | index.keys()) if said.get(rid) != index.get(rid)]
        n += len(index)
        for rid, h in index.items():
            if h in read:
                continue
            read.add(h)
            raw = (d / "cards" / f"{h}.json").read_bytes()
            kept_ = json.loads(raw)
            if hashlib.sha256(raw).hexdigest() != h or not allowed(kept_) or \
                    json.loads(ask(a.socket, "/atlas/card", {"id": rid, "at": c})) != {"ok": True, "commit": c, **kept_}:
                bad.append(f"card {rid} at {c}: in full")
    print(json.dumps({"ok": not bad, "editions": len(kept), "answers": n, "read_in_full": len(read), "differences": len(bad), "first": bad[:20],
                      "laid_out_since": sorted(e["commit"] for e in live["editions"] if e["commit"] not in kept)}))
    return 1 if bad else 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=("build", "compare"))
    ap.add_argument("out")
    ap.add_argument("--page"); ap.add_argument("--page-commit"); ap.add_argument("--also", action="append", default=[])
    ap.add_argument("--socket", default="/run/cascade-research/research.sock")
    a = ap.parse_args()
    if a.cmd == "build" and not (a.page and a.page_commit):
        ap.error("build needs --page and --page-commit")
    return {"build": build, "compare": compare}[a.cmd](a) or 0


if __name__ == "__main__":
    sys.exit(main())
