#!/usr/bin/env python3
"""Move the Commissions records out of the card repository into a store of their own, and back (CE-37).

    commissions_migrate.py export  --research-root ROOT --commissions-root CROOT [--force]
    commissions_migrate.py verify  --research-root ROOT --commissions-root CROOT
    commissions_migrate.py reverse --research-root ROOT --commissions-root CROOT
    commissions_migrate.py import-edition --research-root ROOT --commissions-root CROOT --edition-root ED --edition-socket SOCK

ROOT is the research service's root (ROOT/repo is the card repository, ROOT/transcripts the transcripts); CROOT the
new store's (CROOT/repo, CROOT/transcripts). The service must not be mutating commissions while `export` or `reverse`
runs: pause it first (POST /commission/pause, principal "cutover:<who>"). Card writes may go on.

export   Copies research/commissions/ byte for byte into CROOT/repo/commissions/, copies the transcripts, and writes
         legacy/: ARCHIVE.json (the card HEAD it was taken at, and a digest of every file copied), commissions.json
         (the card commit that filed each brief and return, and every version of each handoff with its blob),
         events/<ID>.json (every commissioned write the card repository logged, with its original commit id, so a
         COVERS marker that names one still resolves). One commit. Nothing in the card repository is changed.
verify   Compares the two stores file by file and commission by commission, and prints one JSON account: equal,
         only before, only after (written since the export), different. Exit 1 on any difference that is not a
         write made since the export.
reverse  After intervening commission writes in the new store: replays each commit made there since the export onto the
         card repository (research/commissions/), once, with its original author, date and trailers plus a
         Cascade-Research-Alias trailer naming the store's commit, so markers that name it still resolve. A second run
         replays nothing. Writes the replay map to CROOT/repo/legacy/REVERSED.json (committed).
import-edition [--expect ID,ID] [--check]  (CE-40.6)
         Copies the Phase C commissions of a frozen working edition into the store, with their events, evidence and
         transcripts, and the map of former card ids. Says first what the edition holds. Then, under its own pause of
         commission writes: one commit, and both services are asked for each commission's log, preservation and status;
         if any answer differs the commit is taken back. A run that finds a killed import's pause goes back to the head
         that pause recorded and imports again. Once imported, a run only compares, as --check does: it reads the
         committed files, writes nothing, and exits 3 if they differ now.

No private data leaves the server: this reads and writes only the two roots it is given.
"""
import argparse, datetime as dt, fcntl, hashlib, importlib.util, json, os, re, shutil, signal, socket, subprocess, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
SRC = "research/commissions"
DST = "commissions"
PHASE_C = re.compile(r"C\d{3}|CT-\d{2,3}")


def run(repo, *args, check=True, input=None, env=None):
    e = {"PATH": "/usr/bin:/bin", "HOME": str(repo), "LC_ALL": "C.UTF-8", "GIT_TERMINAL_PROMPT": "0", **(env or {})}
    p = subprocess.run(["git", "-C", str(repo), "-c", "core.hooksPath=/dev/null", "-c", "commit.gpgsign=false", *args],
                       env=e, input=input, capture_output=True, text=True, timeout=600)
    if check and p.returncode:
        raise SystemExit(f"git {args[0]} failed in {repo}: {(p.stderr or p.stdout).strip()[-400:]}")
    return p


def service(research_root):
    """The research service module, configured for the card store at research_root (for its own log reader)."""
    os.environ.update(CASCADE_RESEARCH_ROOT=str(research_root), CASCADE_RESEARCH_SOCKET=str(research_root / "unused.sock"),
                      CASCADE_RESEARCH_REMOTE="")
    os.environ.pop("CASCADE_COMMISSIONS_ROOT", None)
    spec = importlib.util.spec_from_file_location("svc_migrate", HERE / "cascade_research_service.py")
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def sha256(b):
    return hashlib.sha256(b).hexdigest()


def tree_files(root):
    """{relative path: sha256} of every file under root (not .git)."""
    out = {}
    for p in sorted(Path(root).rglob("*")):
        if p.is_file() and ".git" not in p.relative_to(root).parts:
            out[str(p.relative_to(root))] = sha256(p.read_bytes())
    return out


def card_files(card, head):
    """{path relative to research/commissions: sha256} as the card repository holds them at `head`."""
    names = run(card, "ls-tree", "-r", "--name-only", head, "--", SRC).stdout.splitlines()
    out = {}
    for n in names:
        raw = subprocess.run(["git", "-C", str(card), "show", f"{head}:{n}"], capture_output=True, check=True).stdout
        out[n[len(SRC) + 1:]] = sha256(raw)
    return out


def history(card, h0, cid):
    """What a commission's files alone do not carry: the commits that filed its brief and returns, and its handoffs."""
    base = f"{SRC}/{cid}"
    added = run(card, "log", h0, "--diff-filter=A", "--format=%H", "--", f"{base}/COMMISSION.md").stdout.split()
    entry = {"brief_commit": added[-1] if added else None, "handoff_versions": [], "returns": {}}
    for c in run(card, "log", h0, "--format=%H", "--", f"{base}/HANDOFF.md").stdout.split():
        blob = run(card, "rev-parse", f"{c}:{base}/HANDOFF.md", check=False).stdout.strip()
        if blob:
            entry["handoff_versions"].append({"commit": c, "blob": blob})
    for rel in sorted(run(card, "ls-tree", "-r", "--name-only", h0, "--", f"{base}/returns").stdout.splitlines()):
        if not rel.endswith(".md"):
            continue
        last = run(card, "log", "-1", h0, "--format=%H", "--", rel).stdout.strip()
        first = run(card, "log", h0, "--diff-filter=A", "--format=%aI|%an", "--", rel).stdout.strip().splitlines()
        when, by = (first[-1].split("|", 1) + [None])[:2] if first else (None, None)
        entry["returns"][Path(rel).stem] = {"commit": last or None, "filed_at": when,
                                            "filed_by": (by or "").replace(" via CascadeResearch", "") or None}
    return entry


def export(a):
    root, croot = Path(a.research_root), Path(a.commissions_root)
    card = root / "repo"
    store = croot / "repo"
    if (store / "legacy" / "ARCHIVE.json").exists() and not a.force:
        raise SystemExit("already exported (legacy/ARCHIVE.json exists); verify it, or use --force to redo an "
                         "export that nothing has been written to since")
    m = service(root)
    h0 = run(card, "rev-parse", "HEAD").stdout.strip()
    cids = sorted(p.parent.name for p in (card / SRC).glob("*/commission.yaml"))
    store.mkdir(parents=True, exist_ok=True)
    if not (store / ".git").exists():
        run(store, "init", "-q", "-b", "main")
        run(store, "config", "user.name", "CascadeCommissions"); run(store, "config", "user.email", "cascade-research@localhost")
    elif run(store, "status", "--porcelain").stdout.strip() or run(store, "rev-list", "--count", "HEAD", check=False).stdout.strip() not in ("", "0", "1"):
        if not a.force:
            raise SystemExit("the store has writes beyond its empty start: refusing to overwrite")
    # 1. the files, exactly as the card repository holds them at h0 (not the working tree: a half-written file is not a record)
    dest = store / DST
    if dest.exists():
        shutil.rmtree(dest)
    dest.mkdir(parents=True)
    before = card_files(card, h0)
    for rel in before:
        raw = subprocess.run(["git", "-C", str(card), "show", f"{h0}:{SRC}/{rel}"], capture_output=True, check=True).stdout
        (dest / rel).parent.mkdir(parents=True, exist_ok=True)
        (dest / rel).write_bytes(raw)
    # 2. history the files alone do not carry
    legacy = store / "legacy"
    if legacy.exists():
        shutil.rmtree(legacy)
    (legacy / "events").mkdir(parents=True)
    meta = {}
    for cid in cids:
        meta[cid] = history(card, h0, cid)
        ev = m._trailer_events(m.git, cid, h0, None)
        (legacy / "events" / f"{cid}.json").write_text(json.dumps(ev, indent=1) + "\n")
    (legacy / "commissions.json").write_text(json.dumps(meta, indent=1, sort_keys=True) + "\n")
    # 3. transcripts live outside the repository; copy them whole
    tsrc, tdst = root / "transcripts", croot / "transcripts"
    if tsrc.is_dir():
        tdst.mkdir(exist_ok=True)
        for p in sorted(tsrc.rglob("*")):
            if p.is_file():
                (tdst / p.relative_to(tsrc)).parent.mkdir(parents=True, exist_ok=True)
                if not (tdst / p.relative_to(tsrc)).exists():
                    shutil.copy2(p, tdst / p.relative_to(tsrc))
    manifest = {k: v for k, v in sorted(before.items())}
    (legacy / "ARCHIVE.json").write_text(json.dumps({
        "schema": "cascade.commissions.archive/1", "card_head": h0, "card_branch": run(card, "rev-parse", "--abbrev-ref", "HEAD").stdout.strip(),
        "exported_at": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"), "commissions": len(cids),
        "files": len(manifest), "manifest_sha256": sha256(json.dumps(manifest, sort_keys=True).encode()),
        "note": "Every commission record, copied from the card repository at card_head. Commit ids in legacy/events and "
                "in earlier COVERS markers are that repository's: keep it (read-only) to read what they name."},
        indent=1) + "\n")
    run(store, "add", "-A")
    run(store, "commit", "-q", "-m", f"Import of {len(cids)} commissions from the card repository at {h0[:12]}\n\n"
        f"Cascade-Research-Op: commissions_import\nCascade-Research-Principal: cutover")
    print(json.dumps({"exported": len(cids), "files": len(manifest), "card_head": h0,
                      "store_head": run(store, "rev-parse", "HEAD").stdout.strip()}))


def verify(a):
    root, croot = Path(a.research_root), Path(a.commissions_root)
    card, store = root / "repo", croot / "repo"
    arch = json.loads((store / "legacy" / "ARCHIVE.json").read_text())
    before = card_files(card, arch["card_head"])
    after = dict(tree_files(store / DST))
    after.pop(".gitkeep", None); before.pop(".gitkeep", None)
    only_before = sorted(set(before) - set(after))
    changed_or_new = sorted(k for k in after if before.get(k) != after[k])
    differ = [k for k in changed_or_new if k in before]
    only_after = [k for k in changed_or_new if k not in before]
    # a file that differs is a write since the export if the store committed it after the import commit
    imp = run(store, "log", "--format=%H", "--grep=^Cascade-Research-Op: commissions_import$", "-E").stdout.split()
    written_since = set()
    if imp:
        written_since = {n[len(DST) + 1:] for n in run(store, "diff", "--name-only", f"{imp[0]}..HEAD", "--", DST).stdout.splitlines()}
    unexplained = [k for k in differ if k not in written_since]
    per = {}
    for cid in sorted({k.split("/", 1)[0] for k in before if "/" in k}):
        b = [k for k in before if k.startswith(cid + "/")]
        per[cid] = {"files_before": len(b), "files_equal": sum(1 for k in b if after.get(k) == before[k])}
    out = {"card_head": arch["card_head"], "files_before": len(before), "files_after": len(after),
           "equal": sum(1 for k in before if after.get(k) == before[k]),
           "only_before": only_before, "only_after_since_export": sorted(only_after), "different": differ,
           "different_without_a_later_write": unexplained,
           "manifest_sha256_matches": sha256(json.dumps(dict(sorted(before.items())), sort_keys=True).encode()) == arch["manifest_sha256"],
           "commissions": len(per), "per_commission_unequal": {k: v for k, v in per.items() if v["files_before"] != v["files_equal"]}}
    out["ok"] = not only_before and not unexplained and out["manifest_sha256_matches"]
    print(json.dumps(out, indent=1))
    return 0 if out["ok"] else 1


def reverse(a):
    root, croot = Path(a.research_root), Path(a.commissions_root)
    card, store = root / "repo", croot / "repo"
    mapf = store / "legacy" / "REVERSED.json"
    done = json.loads(mapf.read_text()) if mapf.exists() else {}
    imp = run(store, "log", "--format=%H", "--grep=^Cascade-Research-Op: commissions_import$", "-E").stdout.split()
    if not imp:
        raise SystemExit("no import commit in the store: nothing to reverse")
    commits = run(store, "rev-list", "--reverse", f"{imp[0]}..HEAD").stdout.split()
    replayed, skipped = [], []
    for c in commits:
        if c in done:
            skipped.append(c); continue
        if run(store, "show", "-s", "--format=%B", c).stdout.find("Cascade-Research-Op: commissions_reversed") >= 0:
            continue
        files = run(store, "diff-tree", "--no-commit-id", "--name-only", "-r", "--no-renames", c).stdout.split()
        if not any(f.startswith(DST + "/") for f in files):
            done[c] = None; continue                      # the store's own bookkeeping (legacy/), nothing to replay
        patch = run(store, "diff-tree", "-p", "--binary", "--no-renames", c, "--", DST).stdout
        pr = subprocess.run(["git", "-C", str(card), "apply", "--directory=research/", "--whitespace=nowarn", "-"],
                            input=patch.encode(), capture_output=True)
        if pr.returncode:
            raise SystemExit(f"cannot replay {c[:12]} onto the card repository: {pr.stderr.decode()[-300:]}")
        info = run(store, "show", "-s", "--format=%an%x1f%ae%x1f%aI%x1f%B", c).stdout.rstrip("\n").split("\x1f", 3)
        msg = info[3].rstrip() + f"\nCascade-Research-Alias: {c}\n"
        run(card, "add", "-A", SRC)
        run(card, "-c", f"user.name={info[0]}", "-c", f"user.email={info[1]}", "commit", "-q", "--date", info[2], "-m", msg,
            env={"GIT_COMMITTER_DATE": info[2]})
        done[c] = run(card, "rev-parse", "HEAD").stdout.strip()
        replayed.append(c)
    tdst, tsrc = root / "transcripts", croot / "transcripts"
    copied = 0
    if tsrc.is_dir():
        tdst.mkdir(exist_ok=True)
        for p in sorted(tsrc.rglob("*")):
            if p.is_file() and not (tdst / p.relative_to(tsrc)).exists():
                (tdst / p.relative_to(tsrc)).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(p, tdst / p.relative_to(tsrc)); copied += 1
    mapf.write_text(json.dumps(done, indent=1, sort_keys=True) + "\n")
    run(store, "add", "-A")
    if run(store, "diff", "--cached", "--quiet", check=False).returncode:
        run(store, "commit", "-q", "-m", "Reversal replay map\n\nCascade-Research-Op: commissions_reversed\nCascade-Research-Principal: cutover")
    print(json.dumps({"replayed": len(replayed), "already_replayed": len(skipped), "transcripts_copied": copied,
                      "card_head": run(card, "rev-parse", "HEAD").stdout.strip()}))


def ask(sock, path, body):
    s = socket.socket(socket.AF_UNIX); s.settimeout(300); s.connect(str(sock))
    raw = json.dumps(body).encode()
    s.sendall(f"POST {path} HTTP/1.1\r\nHost: r\r\nContent-Type: application/json\r\nContent-Length: {len(raw)}\r\n"
              "Connection: close\r\n\r\n".encode() + raw)
    d = b""
    while (c := s.recv(65536)):
        d += c
    return json.loads(d.split(b"\r\n\r\n", 1)[1])


WHO = "cutover:edition-import"
FORMER = "legacy/former-ids.json"


def _head(repo):
    return run(repo, "rev-parse", "HEAD").stdout.strip()


def _blob(repo, at, name):
    return subprocess.run(["git", "-C", str(repo), "show", f"{at}:{name}"], capture_output=True, check=True).stdout


def _undo(croot, before):
    """Put the store back at `before`, the head recorded under this tool's own pause. Only what the import can have
    left is taken back: nothing committed, or its one commit on that head."""
    store = croot / "repo"
    flag = croot / "commissions-paused"
    if not (flag.exists() and flag.read_text().startswith(WHO + " ") and f" head {before}" in flag.read_text()):
        raise SystemExit(f"the pause taken at {before[:12]} is gone: the store was left as it is")
    now_ = _head(store)
    if now_ != before and run(store, "log", "-1", "--format=%P %(trailers:key=Cascade-Research-Op,valueonly)").stdout.split() \
            != [before, "edition_import"]:
        raise SystemExit(f"the store is at {now_[:12]}, which is not this import on {before[:12]}: it was left as it is, and paused")
    locks = [store / ".git" / x for x in ("index.lock", "HEAD.lock", "refs/heads/main.lock")]
    for _ in range(20):                    # a git command that outlived a killed import may still finish; a dead one's lock stays
        if not any(x.exists() for x in locks):
            break
        time.sleep(0.5)
    for x in locks:
        x.unlink(missing_ok=True)
    run(store, "reset", "-q", "--hard", before); run(store, "clean", "-fdq")


def import_edition(a):
    croot, ed = Path(a.commissions_root), Path(a.edition_root)
    store, flag = croot / "repo", croot / "commissions-paused"
    # What the edition holds, said before anything else happens.
    er, eh = ed / "repo", _head(ed / "repo")
    names = run(er, "ls-tree", "-r", "--name-only", eh, "--", SRC, "declaration-reviews", "first-readings").stdout.splitlines()
    cids = sorted({n.split("/")[2] for n in names if n.endswith("/commission.yaml") and PHASE_C.fullmatch(n.split("/")[2])})
    opened = [c for c in cids if re.search(rb"(?m)^state: *open\b", _blob(er, eh, f"{SRC}/{c}/commission.yaml"))]
    print(f"the edition holds {', '.join(cids) or 'no commissions'}; open: {', '.join(opened) or 'none'}", flush=True)
    if a.check:
        return _compare(a, eh, names, cids)
    with open(croot / "edition-import.lock", "w") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise SystemExit("another import is running: nothing was done")
        left = flag.read_text() if flag.exists() else ""
        if left and not left.startswith(WHO + " "):
            raise SystemExit("commission writes are already paused by something else: nothing was done")
        if not left and run(store, "cat-file", "-e", f"HEAD:{FORMER}", check=False).returncode == 0:
            print("imported already: comparing", flush=True)
            return _compare(a, eh, names, cids)
        expect = sorted(filter(None, (a.expect or "").split(",")))
        if a.expect is not None and cids != expect:
            raise SystemExit(f"the edition was expected to hold {', '.join(expect)}, and holds {', '.join(cids) or 'none'}: "
                             "nothing was written" + ("; writes are still paused by an earlier import" if left else ""))
        if opened:
            raise SystemExit(f"still open in the edition: {', '.join(opened)}. Stop them first; nothing was written"
                             + ("; writes are still paused by an earlier import" if left else ""))

        def end(*_):
            signal.signal(signal.SIGTERM, signal.SIG_IGN)       # once: what follows puts the store back
            raise SystemExit("stopped by SIGTERM")
        signal.signal(signal.SIGTERM, end)

        def pause(on, at=None):
            r = ask(a.socket, "/commission/pause", {"principal": WHO, "on": on, "reason": f"edition import, head {at}" if at else "edition import"})
            if not r.get("ok"):
                raise SystemExit(f"commission writes could not be {'paused' if on else 'resumed'}: {r}")
        # The pause's own flag file records the head to go back to, so whoever takes over a killed import knows it.
        whole, before = False, (m := re.search(r" head ([0-9a-f]{40})", left)) and m[1]
        try:
            pause(True, before)
            if before:
                print(f"an import was cut short: back to {before[:12]}, then again", flush=True)
                _undo(croot, before)
            whole = True
            if run(store, "status", "--porcelain").stdout.strip():
                raise SystemExit("the commission store has uncommitted changes: nothing was imported")
            before = _head(store)
            pause(True, before)
            whole = False
            try:
                code = _import(a, eh, names, cids, before)
            except BaseException:
                _undo(croot, before)
                whole = True
                raise
            whole = True
            return code
        finally:
            if whole:                      # otherwise the store may hold half an import: it stays paused, and the next run takes over
                pause(False)


def _wanted(a, eh, names, cids):
    """What the store should hold: ({path: bytes}, {commission: its history}, a summary)."""
    root, ed = Path(a.research_root), Path(a.edition_root)
    card, store, er = root / "repo", Path(a.commissions_root) / "repo", ed / "repo"
    h0 = _head(card)
    pin = json.loads(_blob(store, "HEAD", "legacy/ARCHIVE.json"))["card_head"]
    for r in (root, ed):
        if not (r / "cards-frozen").exists():
            raise SystemExit(f"the cards in {r} are not frozen: nothing was imported")
    if h0 != pin:
        raise SystemExit(f"the card repository is at {h0[:12]} and the commissions left it at {pin[:12]}: its later "
                         "writes would be lost; nothing was imported")
    m = service(ed)
    want, meta = {}, {}
    for cid in cids:
        for n in names:
            if n.startswith(f"{SRC}/{cid}/"):
                want[DST + n[len(SRC):]] = _blob(er, eh, n)
            elif n.startswith(("declaration-reviews/", "first-readings/")) and re.search(rf"[/-]{cid}-", n):
                want[n] = _blob(er, eh, n)
        want[f"legacy/events/{cid}.json"] = (json.dumps(m._trailer_events(m.git, cid, eh, None), indent=1) + "\n").encode()
        meta[cid] = history(er, eh, cid)
    keys = json.loads(_blob(card, h0, m.KEYS_FILE)).get("keys") or {}
    cards = sorted(Path(n).stem for n in run(card, "ls-tree", "-r", "--name-only", h0, "--", m.RECS).stdout.splitlines()
                   if n.endswith(".md"))
    want[FORMER] = (json.dumps({"schema": m.KEYS_SCHEMA, "card_head": h0, "keys": keys, "cards": cards},
                               indent=1, sort_keys=True) + "\n").encode()
    return want, meta, {"edition_head": eh, "card_head": h0, "commissions": cids, "former_ids": len(keys),
                        "cards": len(cards), "files": len(want)}


def _against(a, at, cids, want, meta):
    """What the store's commit `at` lacks of it, what it holds differently, and the transcripts to copy."""
    croot, ed = Path(a.commissions_root), Path(a.edition_root)
    store = croot / "repo"
    have = set(run(store, "ls-tree", "-r", "--name-only", at).stdout.splitlines())
    held = json.loads(_blob(store, at, "legacy/commissions.json"))
    new = [n for n in want if n not in have]
    bad = [n for n in want if n in have and _blob(store, at, n) != want[n]]
    for cid in cids:
        mine = [n for n in have if n.startswith(f"{DST}/{cid}/")]
        bad += [n for n in mine if n not in want]
        if mine and any(n.startswith(f"{DST}/{cid}/") for n in new):
            bad.append(f"{DST}/{cid} (held in part)")
        if (cid in held and held[cid] != meta[cid]) or (mine and cid not in held):
            bad.append(f"legacy/commissions.json: {cid}")
    tnew = []
    for p in sorted(q for c in cids for q in (ed / "transcripts" / c).rglob("*") if q.is_file()):
        t = croot / p.relative_to(ed)
        if not t.exists():
            tnew.append((p, t))
        elif t.read_bytes() != p.read_bytes():
            bad.append(str(p.relative_to(ed)))
    return new, sorted(set(bad)), tnew, held


def _compare(a, eh, names, cids):
    """The committed store against the edition, file by file. It writes nothing and takes no pause; 3 on a difference."""
    want, meta, out = _wanted(a, eh, names, cids)
    new, bad, tnew, _ = _against(a, _head(Path(a.commissions_root) / "repo"), cids, want, meta)
    missing = sorted(new) + [str(t) for _, t in tnew]
    print(json.dumps({**out, "ok": not (bad or missing), "imported": 0, "mismatches": bad, "missing": missing[:20]}, indent=1))
    return 3 if bad or missing else 0


def _import(a, eh, names, cids, before):
    """Under the pause, from the clean head `before`: one commit, then both services are asked. Undoes itself on a difference."""
    croot = Path(a.commissions_root)
    store = croot / "repo"
    want, meta, out = _wanted(a, eh, names, cids)
    new, bad, tnew, held = _against(a, before, cids, want, meta)
    out.update(transcripts=len(tnew), mismatches=bad, imported=0)
    if bad:
        print(json.dumps({**out, "ok": False, "note": "nothing was written"}, indent=1))
        return 1
    done = False
    try:
        for p, t in tnew:                  # whole or not at all: a killed copy leaves only its .importing file
            t.parent.mkdir(parents=True, exist_ok=True)
            part = t.with_name(t.name + ".importing"); shutil.copy2(p, part); os.replace(part, t)
        for n in new:
            (store / n).parent.mkdir(parents=True, exist_ok=True); (store / n).write_bytes(want[n])
        (store / "legacy" / "commissions.json").write_text(json.dumps({**held, **meta}, indent=1, sort_keys=True) + "\n")
        run(store, "add", "-A")
        run(store, "commit", "-q", "-m", f"Import of {len(cids)} commissions and the former card ids from the edition at "
            f"{eh[:12]}\n\nCascade-Research-Op: edition_import\nCascade-Research-Principal: cutover")
        differ = []
        for cid in cids:
            for path, more in (("log", {}), ("preservation", {"full": True}), ("status", {"include_text": True})):
                x, y = (ask(k, f"/commission/{path}", {"commission": cid, **more}) for k in (a.edition_socket, a.socket))
                if not x.get("ok") or x != y:
                    differ.append(f"{cid} {path}")
        done = not differ
    finally:
        if not done:
            for _, t in tnew:
                t.unlink(missing_ok=True)
    if differ:
        _undo(croot, before)
        print(json.dumps({**out, "ok": False, "answers_differ": differ, "note": "nothing was kept"}, indent=1))
        return 1
    print(json.dumps({**out, "ok": True, "imported": len(new), "answers_equal": 3 * len(cids), "store_head": _head(store)}, indent=1))
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=("export", "verify", "reverse", "import-edition"))
    ap.add_argument("--research-root", required=True)
    ap.add_argument("--commissions-root", required=True)
    ap.add_argument("--force", action="store_true")
    ap.add_argument("--edition-root")
    ap.add_argument("--socket", default="/run/cascade-research/research.sock")
    ap.add_argument("--edition-socket")
    ap.add_argument("--expect", help="import-edition: the commissions the edition should hold, comma-separated; any other set stops it")
    ap.add_argument("--check", action="store_true", help="import-edition: compare only")
    a = ap.parse_args()
    if a.cmd == "import-edition" and not (a.edition_root and a.edition_socket):
        ap.error("import-edition needs --edition-root and --edition-socket")
    return {"export": export, "verify": verify, "reverse": reverse, "import-edition": import_edition}[a.cmd](a) or 0


if __name__ == "__main__":
    sys.exit(main())
