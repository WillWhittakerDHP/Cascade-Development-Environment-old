"""Preparation for removing the cards (CE-40.6, release 1), in throwaway roots.
    python3 CascadeServer/research/removal_test.py
A card store and a working edition with trial commissions, both frozen: the edition's commissions and the former card ids
are imported into the Commissions store (once, and not over a different copy); the atlas is kept as files that answer as
the service does; then the service starts and serves commissions with no card repository at all.
"""
import hashlib, importlib.util, json, os, shutil, signal, socket, subprocess, sys, tempfile, threading, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
T = Path(tempfile.mkdtemp(prefix="removal-"))
RROOT, CROOT, EROOT = T / "research", T / "commissions", T / "edition"
RROOT.mkdir()
vj = T / "VERSIONS.json"
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N-r2"}}}}))
passed = failed = 0


def ok(cond, what, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + what + (f"  [{str(extra)[:600]}]" if not cond and extra != "" else ""), flush=True)


def env(root, name, croot=None, edition=None):
    e = {k: v for k, v in os.environ.items() if not k.startswith("CASCADE_")}
    e.update(CASCADE_RESEARCH_ROOT=str(root), CASCADE_RESEARCH_SOCKET=str(T / f"{name}.sock"), CASCADE_RESEARCH_REMOTE="",
             CASCADE_VERSIONS_JSON=str(vj), CASCADE_RESEARCH_FORMAT=str(HERE / "FORMAT.md"), CASCADE_RESEARCH_ORGANIZATION="1")
    e.update({"CASCADE_COMMISSIONS_ROOT": str(croot)} if croot else {}, **({"CASCADE_RESEARCH_EDITION": edition} if edition else {}))
    return e


procs = []


def boot(root, name, croot=None, edition=None, init=False):
    """The real service as a process; returns a caller for it."""
    e = env(root, name, croot, edition)
    svc = str(HERE / "cascade_research_service.py")
    if init:
        subprocess.run([sys.executable, "-B", svc, "init"], env=e, check=True, capture_output=True)
    log = open(T / f"{name}.log", "w")
    p = subprocess.Popen([sys.executable, "-B", svc], env=e, stdout=log, stderr=log)
    procs.append(p)
    n = [0]

    def call(path, body, who="test"):
        n[0] += 1
        s = socket.socket(socket.AF_UNIX); s.settimeout(120)
        for _ in range(100):
            try:
                s.connect(str(T / f"{name}.sock")); break
            except OSError:
                if p.poll() is not None:
                    raise RuntimeError((T / f"{name}.log").read_text()[-1500:])
                threading.Event().wait(0.1)
        raw = json.dumps({"request_id": f"{name}-{p.pid}-{n[0]:06d}", **body, "principal": who}).encode()
        s.sendall(f"POST {path} HTTP/1.1\r\nHost: r\r\nContent-Length: {len(raw)}\r\nConnection: close\r\n\r\n".encode() + raw)
        d = b""
        while (c := s.recv(65536)):
            d += c
        return json.loads(d.split(b"\r\n\r\n", 1)[1])
    call("/commission/list", {})
    return call, p


def stop(p):
    p.terminate(); p.wait()


def tool(script, *a, e=None):
    p = subprocess.run([sys.executable, "-B", str(HERE / script), *map(str, a)], capture_output=True, text=True, env=e)
    try:
        return p.returncode, json.loads(p.stdout[p.stdout.index("{"):]), p.stderr + p.stdout
    except ValueError:
        return p.returncode, {}, p.stderr + p.stdout


def git(repo, *a):
    return subprocess.run(["git", "-C", str(repo), *a], capture_output=True, text=True, check=True).stdout.strip()


def trial(c, cid, **more):
    """A commission in the edition with a participant, a return, a commissioned card and a transcript."""
    r = c("/commission/open", {"commission": cid, "text": f"# {cid}\nBrief.", **more})
    assert r["ok"], r
    who = c("/commission/participant", {"commission": cid, "role": "critic", "purpose": "check"})["participant_id"]
    c("/create", {"kind": "note", "title": f"Finding of {cid}", "claim": "x", "commission": cid, "participant_id": "lead"})
    r = c("/commission/return", {"commission": cid, "participant_id": who, "report_request_id": f"{cid}-000001", "text": "R"})
    assert r["ok"], r
    c("/commission/transcript", {"commission": cid, "session_id": "s1", "transcript": "{}\n"})


try:
    # ------------------------------------------------------------------------------------ what there is before release 1
    c, p = boot(RROOT, "prod", init=True)
    assert c("/commission/open", {"commission": "CE-60", "text": "# CE-60"})["ok"]
    made = c("/create", {"kind": "note", "title": "A card", "claim": "x", "commission": "CE-60", "participant_id": "lead"})
    keys = RROOT / "repo/research/keys/former-ids.json"
    card = made["id"]
    if not keys.exists():
        keys.parent.mkdir(parents=True, exist_ok=True)
        keys.write_text(json.dumps({"schema": "cascade.card-keys/1", "keys": {"2026-12-01-old-name": card}}))
        git(RROOT / "repo", "add", "-A"); git(RROOT / "repo", "-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "-m", "keys")
    EROOT.mkdir(); subprocess.run(["git", "clone", "-q", str(RROOT / "repo"), str(EROOT / "repo")], check=True)
    git(EROOT / "repo", "config", "user.name", "t"); git(EROOT / "repo", "config", "user.email", "t@t")
    ce, pe = boot(EROOT, "ed", edition="c-trial-1")
    trial(ce, "CT-01"); trial(ce, "CT-02", continues="CT-01")
    assert ce("/commission/state", {"commission": "CT-01", "state": "stopped", "reason": "done"})["ok"]
    roots = ("--research-root", RROOT, "--commissions-root", CROOT)
    assert tool("commissions_migrate.py", "export", *roots)[0] == 0
    (CROOT / "ACTIVE").touch(); stop(p)
    c, p = boot(RROOT, "prod", CROOT)
    r = c("/cards/freeze", {"on": True, "reason": "test"}, who="cutover:test"); assert r["ok"], r

    # ------------------------------------------------------------------------------------------------------ the import
    imp = ("import-edition", *roots, "--edition-root", EROOT, "--socket", T / "prod.sock", "--edition-socket", T / "ed.sock")
    before = git(CROOT / "repo", "rev-parse", "HEAD")
    code, out, err = tool("commissions_migrate.py", *imp)
    ok(code and "still open in the edition: CT-02" in err and git(CROOT / "repo", "rev-parse", "HEAD") == before, "refused while a commission there is open", err)
    assert ce("/commission/state", {"commission": "CT-02", "state": "stopped", "reason": "done"})["ok"]
    code, out, err = tool("commissions_migrate.py", *imp)
    ok(code and "not frozen" in err and not (CROOT / "commissions-paused").exists(), "refused while the edition's cards are not frozen", err)
    assert ce("/cards/freeze", {"on": True, "reason": "test"}, who="cutover:test")["ok"]
    code, out, err = tool("commissions_migrate.py", *imp, "--expect", "CT-01")
    ok(code == 1 and "expected to hold CT-01, and holds CT-01, CT-02" in err and "open: none" in err, "refused, saying what it holds, when that is not what was expected", err)

    # Killed twice: once paused with nothing written, once between writing the files and committing them.
    shim = T / "bin"; shim.mkdir(); real = shutil.which("git"); src = (HERE / "commissions_migrate.py").read_text(); assert '"PATH": "/usr/bin:/bin"' in src
    (shim / "commissions_migrate.py").write_text(src.replace('"PATH": "/usr/bin:/bin"', f'"PATH": "{shim}:/usr/bin:/bin"'))
    for x in ("cascade_research_service.py", "FORMAT.md"):
        (shim / x).symlink_to(HERE / x)
    def killed(at, sig):
        """The import, with a git that stops at the command `at`; killed there with its children."""
        (shim / "git").write_text(f'#!/bin/bash\n[[ " $* " != *" {at} "* ]] || {{ touch {T}/at; sleep 60; }}\nexec {real} "$@"\n'); (shim / "git").chmod(0o755)
        (T / "at").unlink(missing_ok=True)
        q = subprocess.Popen([sys.executable, "-B", str(shim / "commissions_migrate.py"), *map(str, imp)], start_new_session=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        while not (T / "at").exists() and q.poll() is None:
            time.sleep(0.05)
        r = c("/commission/open", {"commission": "CE-70", "text": "# x"})
        assert q.poll() is None, q.stdout.read()
        os.killpg(q.pid, sig); q.wait()
        return r
    paused = lambda: (CROOT / "commissions-paused").exists()  # noqa: E731
    dirty = lambda: git(CROOT / "repo", "status", "--porcelain")  # noqa: E731
    r = killed("status --porcelain", signal.SIGKILL)
    ok(not r["ok"] and paused() and not dirty(), "killed just after its pause, an import leaves writes paused and the store as it was", (r, dirty()))
    r = killed("commit -q", signal.SIGKILL)
    ok(not r["ok"] and paused() and dirty(), "a later import takes that pause over; killed before its commit, it leaves the files and the pause", (r, dirty()))
    (CROOT / "repo/.git/index.lock").touch()
    r = killed("commit -q", signal.SIGTERM)
    ok(not r["ok"] and not paused() and not dirty() and git(CROOT / "repo", "rev-parse", "HEAD") == before,
       "stopped by SIGTERM there, it puts the store back and resumes writes itself", (r, paused(), dirty()))
    killed("commit -q", signal.SIGKILL)
    code, out, err = tool("commissions_migrate.py", *imp)
    ok(code == 0 and out.get("commissions") == ["CT-01", "CT-02"] and out.get("answers_equal") == 6,
       "both commissions are imported and answer as they do in the edition", (out, err))
    ok(not (CROOT / "commissions-paused").exists(), "commission writes go on afterwards")
    after = git(CROOT / "repo", "rev-parse", "HEAD")
    ok(any(e["op"] == "create" for e in c("/commission/log", {"commission": "CT-01"})["events"]), "with the cards written under them in their log")
    ok((CROOT / "transcripts/CT-01").is_dir(), "and their transcripts")
    code, out, err = tool("commissions_migrate.py", *imp)
    ok(code == 0 and out.get("imported") == 0 and "imported already" in err and git(CROOT / "repo", "rev-parse", "HEAD") == after, "a second run changes nothing", (out, err))

    # A comparison writes nothing, whatever it finds, while commission writes go on (it once reset the live store).
    r = c("/commission/open", {"commission": "CT-03", "continues": "CT-01", "text": "# CT-03", "corpus_revision": "a" * 40}); assert r["ok"], r
    resets = lambda: git(CROOT / "repo", "reflog").count("reset: moving")  # noqa: E731
    for what, sock, how in (("with a trial that continues an imported one", "ed.sock", ()), ("with the edition's service away", "none.sock", ()),
                            ("asked for with --check", "ed.sock", ("--check",))):
        acked, go = [], [True]
        def writer():
            while go[0]:
                x = f"CE-{100 + len(made_)}"; made_.append(x)
                if c("/commission/open", {"commission": x, "text": "# x"})["ok"]:
                    acked.append(x)
        made_ = globals().setdefault("made_", []); th = threading.Thread(target=writer); th.start(); time.sleep(0.2)
        h, n_ = git(CROOT / "repo", "rev-parse", "HEAD"), resets()
        code, out, err = tool("commissions_migrate.py", *imp[:-1], T / sock, *how)
        time.sleep(0.2); go[0] = False; th.join()
        lost = [x for x in acked if not (CROOT / "repo/commissions" / x / "commission.yaml").exists()]
        ok(acked and not lost and not dirty() and resets() == n_ and git(CROOT / "repo", "merge-base", h, "HEAD") == h,
           f"comparing {what}, nothing is reset and no acknowledged write is lost", (len(acked), lost, resets() - n_, err))
        ok(code == 0, "and it is equal, whatever the services answer", (code, err))
    f = CROOT / "repo/commissions/CT-01/COMMISSION.md"; now_ = git(CROOT / "repo", "rev-parse", "HEAD")
    f.write_text(f.read_text() + "changed\n"); git(CROOT / "repo", "commit", "-qam", "tamper")
    code, out, err = tool("commissions_migrate.py", *imp)
    ok(code == 3 and out.get("mismatches") == ["commissions/CT-01/COMMISSION.md"], "a copy that differs since is reported, with its own exit code", (out, err))
    git(CROOT / "repo", "rm", "-q", "legacy/former-ids.json"); git(CROOT / "repo", "commit", "-qm", "as if never imported"); h = git(CROOT / "repo", "rev-parse", "HEAD")
    code, out, err = tool("commissions_migrate.py", *imp)
    ok(code == 1 and out.get("mismatches") == ["commissions/CT-01/COMMISSION.md"] and git(CROOT / "repo", "rev-parse", "HEAD") == h and not paused(),
       "a different copy already in the store stops an import, with nothing written", (out, err))
    git(CROOT / "repo", "reset", "-q", "--hard", now_)

    # ------------------------------------------------------------------------------------------------- former card ids
    former = c("/keys/former", {"id": "2026-12-01-old-name"})
    ok(former["ok"] and former["id"] == card and "2026-12-01-old-name" in former["former_ids"], "a former id gives the card's id and all its former ones", former)
    ok(c("/keys/former", {"id": card}) == former, "so does its present id")
    unknown = c("/keys/former", {"id": "nothing"})
    ok(not unknown["ok"] and "no record" in unknown["error"], "an id no card ever had is refused", unknown)

    # --------------------------------------------------------------------------------------------- the atlas as files
    page = T / "page.html"; page.write_text("<html><head></head><body><h1>Atlas</h1></body></html>")
    A = T / "archive"; e = env(RROOT, "prod", CROOT)
    code, out, err = tool("atlas_archive.py", "build", A, "--page", page, "--page-commit", "0" * 40, "--also", git(RROOT / "repo", "rev-parse", "HEAD~1"), e=e)
    ok(code == 0 and out.get("editions") == 2, "the archive is built, with an edition nobody had opened", (out, err))
    cmp_ = ("atlas_archive.py", "compare", A, "--socket", T / "prod.sock")
    code, out, err = tool(*cmp_)
    ok(code == 0 and out.get("ok") and out["answers"] > 0 and out["read_in_full"] == len(list((A / "cards").iterdir())), "it holds what the service answers, for every edition and card", (out, err))
    one = next((A / "cards").iterdir()); kept = one.read_bytes()
    one.write_bytes(kept.replace(b'"title"', b'"titel"'))
    code, out, err = tool(*cmp_)
    ok(code == 1 and "checksum" in out["first"][0], "a changed file is found", (out, err))
    one.write_bytes(kept)
    ix = next(x for x in (A / "index").iterdir() if len(json.loads(x.read_text())) > 0); sums = (A / "SHA256SUMS").read_text(); was = ix.read_text()
    wrong = json.dumps({**json.loads(kept), "title": "Another"}, sort_keys=True).encode(); h = hashlib.sha256(wrong).hexdigest()
    (A / "cards" / f"{h}.json").write_bytes(wrong); ix.write_text(was.replace(one.stem, h))
    (A / "SHA256SUMS").write_text("".join(f"{hashlib.sha256(x.read_bytes()).hexdigest()}  {x.relative_to(A)}\n" for x in sorted(A.rglob("*")) if x.is_file() and x.name != "SHA256SUMS"))
    code, out, err = tool(*cmp_)
    ok(code == 1 and out["differences"] == 2 and "in full" in out["first"][1], "an answer the service does not give is found though every checksum agrees", (out, err))
    (A / "cards" / f"{h}.json").unlink(); ix.write_text(was); (A / "SHA256SUMS").write_text(sums)
    spec = importlib.util.spec_from_file_location("aa", HERE / "atlas_archive.py"); aa = importlib.util.module_from_spec(spec); spec.loader.exec_module(aa)
    try:
        aa.public(None, {**json.loads(kept), "author": "x"}); ok(False, "a field that is not public today may not enter")
    except SystemExit:
        ok(True, "a field that is not public today may not enter")

    # ------------------------------------------------------------------------------------------- no card repository
    held = {x: (c("/commission/status", {"commission": x, "include_text": True}), c("/commission/log", {"commission": x})) for x in ("CE-60", "CT-01", "CT-02", "CT-03")}
    stop(p)
    shutil.move(RROOT / "repo", T / "repo-away")
    c, p = boot(RROOT, "prod", CROOT)
    now = {x: (c("/commission/status", {"commission": x, "include_text": True}), c("/commission/log", {"commission": x})) for x in held}
    ok(now == held, "without the card repository every commission answers as before", [(x, now[x], held[x]) for x in held if now[x] != held[x]])
    ok(c("/keys/former", {"id": "2026-12-01-old-name"}) == former and c("/keys/former", {"id": card}) == former and
       c("/keys/former", {"id": "nothing"}) == unknown, "and former ids are looked up as before")
    r = c("/commission/open", {"commission": "CE-61", "text": "# CE-61"})
    who = c("/commission/participant", {"commission": "CE-61", "role": "critic", "purpose": "check"})
    rt = c("/commission/return", {"commission": "CE-61", "participant_id": who.get("participant_id"), "report_request_id": "ce61-000001", "text": f"See {card}."})
    h = c("/commission/handoff", {"commission": "CE-61", "participant_id": "lead", "text": "# H"})
    ok(r["ok"] and who["ok"] and rt["ok"] and h["ok"], "a commission opens, issues, files a return and a handoff", (r, who, rt, h))
    w = c("/create", {"kind": "note", "title": "No", "claim": "x", "commission": "CE-61", "participant_id": "lead"})
    ok(not w["ok"] and "no card store" in w["error"], "a card write is refused", w)
    st = c("/status", {})
    ok(st["ok"] and st.get("card_store") is False, "the status says there is no card store", st)
    ok(not (RROOT / "repo").exists(), "and nothing made one")
    stop(p)
    x = subprocess.run([sys.executable, "-B", str(HERE / "cascade_research_service.py")], env=env(RROOT, "x"), capture_output=True, text=True, timeout=60)
    ok(x.returncode and "no record repository" in x.stderr, "control: with embedded commissions the service still refuses to start without it", x.stderr)
finally:
    for q in procs:
        q.terminate()
print(f"\n{passed} passed, {failed} failed  ({T})")
sys.exit(1 if failed else 0)
