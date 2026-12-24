"""Renewing the commission registry (CE-40.6): deploy steps 65 and 77, registry_renew.py and apply.sh, in throwaway roots.
    sudo python3 CascadeServer/research/registry_test.py        (root for the owners and modes of what is set aside)

A store in the earlier format is made here, with one distinctive synthetic marker in each thing it held. The steps run as
written, with their absolute paths moved under a scratch root and `systemctl`, `sudo` and cascade-backup standing in; the
service they start is the real one. Checked: what stops a renewal, and that it then changed nothing; that no marker is
left in the registry, its history, its journal or any answer of the service, except the brief of an open commission; that
what was set aside is whole and root's alone; and the way back, with what was written since.
"""
import hashlib, json, os, re, shutil, socket, subprocess, sys, tempfile, time
from pathlib import Path

import yaml

HERE = Path(__file__).resolve().parent
SERVER = HERE.parent
T = Path(tempfile.mkdtemp(prefix="registry-"))
CM, R, ED, REC = T / "srv/cascade-commissions", T / "srv/cascade-research", T / "srv/cascade-research-editions/c-trial-1", T / "srv/cascade-recovery"
GW, SOCK = T / "srv/cascade/state/gateway", T / "run/cascade-research/research.sock"
passed = failed = 0


def ok(cond, what, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + what + (f"  [{str(extra)[:900]}]" if not cond and extra != "" else ""), flush=True)


if os.geteuid():
    sys.exit("run it as root (sudo): it checks owners and modes")


def mark(kind):
    return f"MARKER-{kind}-" + hashlib.sha256(kind.encode()).hexdigest()[:12]


def git(repo, *a):
    return subprocess.run(["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@t", *a], capture_output=True, text=True, check=True).stdout.strip()


def put(path, text):
    path.parent.mkdir(parents=True, exist_ok=True); path.write_text(text)


# ------------------------------------------------------------------------------------------ the store before the renewal
def commission(root, cid, state, brief, **more):
    c = {"id": cid, "phase": "E", "title": f"Title of {cid}", "state": state, "opened_by": "claude", "opened_at": "2026-12-01T00:00:00Z",
         "card_head": "0" * 40, f"{state}_reason": mark("reason"), "participants": [
             {"id": "lead", "role": "lead", "issued_at": "2026-12-01T00:00:00Z", "issued_by": "claude"},
             {"id": "critic-1", "role": "critic", "issued_at": "2026-12-01T00:00:00Z", "issued_by": "claude", "purpose": mark("purpose")}], **more}
    put(root / cid / "commission.yaml", yaml.safe_dump(c, sort_keys=False)); put(root / cid / "COMMISSION.md", f"# {cid}\n{brief}\n")
    put(root / cid / "HANDOFF.md", mark("handoff")); put(root / cid / "returns/001-critic-1.md", f"---\ntaken_up: false\n---\n{mark('return')}\n")


for repo in (CM / "repo", R / "repo", ED / "repo"):
    repo.mkdir(parents=True); git(repo, "init", "-q", "-b", "main")
put(R / "repo/research/records/card0001.md", mark("card")); git(R / "repo", "add", "-A"); git(R / "repo", "commit", "-qm", mark("card-commit"))
(R / "cards-frozen").write_text("{}")
(R / ".gitconfig").write_text("[safe]\n\tdirectory = *\n")          # here one user runs what belongs to another
commission(ED / "repo/research/commissions", "CT-01", "stopped", mark("edition-brief"), phase="C")
put(ED / "repo/declaration-reviews/00001-CT-01-critic-1.md", "---\n" + yaml.safe_dump({"declarations": [{"name": "Cascade.B", "statement": "c" * 64, "closure": "d" * 64, "gloss": None}],
    "verdict": "stands", "commission": "CT-01", "participant_id": "critic-1", "filed_at": "2026-12-01T00:00:00Z", "filed_by": "claude"}) + "---\n\n" + mark("review") + "\n")
git(ED / "repo", "add", "-A"); git(ED / "repo", "commit", "-qm", "edition")
C = CM / "repo/commissions"
commission(C, "CE-01", "stopped", mark("stopped-brief")); commission(C, "CE-02", "open", mark("open-brief"), continues="CE-01")
commission(C, "CE-03", "closed", mark("closed-brief"), closed_owner=True)
shutil.copytree(ED / "repo/research/commissions/CT-01", C / "CT-01")
shutil.copytree(ED / "repo/declaration-reviews", CM / "repo/declaration-reviews")
DIG = {"name": "Cascade.A", "statement": "a" * 64, "closure": "b" * 64, "gloss": None}
put(CM / "repo/declaration-reviews/00002-CE-01-critic-1.md", "---\n" + yaml.safe_dump({"declarations": [DIG], "verdict": "stands", "commission": "CE-01",
    "participant_id": "critic-1", "filed_at": "2026-12-02T00:00:00Z", "filed_by": "claude", "claim": mark("claim"), "claim_source": mark("claim-source"),
    "line": ["CE-01"], "first_readings": ["CE-01-critic-1-01"], "revision": "e" * 40}) + f"---\n\n{mark('review')}\n")
G = [{"kind": "declaration", "name": "Cascade.limit"}]
for i, (verdict, scope, grounds) in enumerate((("fails", None, None), ("narrowed", mark("scope") + " only", None), ("stands", mark("scope"), None), ("fails", None, G),
                                               ("narrowed", ["0 < n"], G), ("fails", None, [{"kind": "declaration", "name": "it is because of what " + mark("grounds")}])), 3):
    put(CM / f"repo/declaration-reviews/{i:05d}-CE-01-critic-1.md", "---\n" + yaml.safe_dump({"declarations": [DIG], "verdict": verdict, "scope": scope, "grounds": grounds,
        "commission": "CE-01", "participant_id": "critic-1", "filed_at": "2026-12-02T00:00:00Z", "answers": ["00002-CE-01-critic-1"]}) + f"---\n\n{mark('review')}\n")
put(CM / "repo/first-readings/CE-01-critic-1-01.md", "---\n" + yaml.safe_dump({"declaration": "Cascade.A", "digests": DIG, "commission": "CE-01",
    "participant_id": "critic-1", "opened_at": "2026-12-02T00:00:00Z", "recorded_at": "2026-12-02T00:00:00Z", "recorded_by": "claude", "opened_by": "lead",
    "claim": mark("claim"), "claim_source": mark("claim-source")}) + f"---\n\n{mark('account')}\n")
put(CM / "repo/first-readings/CE-02-critic-1-01.md", "---\n" + yaml.safe_dump({"declaration": "Cascade.A", "digests": DIG, "commission": "CE-02",
    "participant_id": "critic-1", "opened_at": "2026-12-02T00:00:00Z", "opened_by": "lead", "claim": mark("claim")}) + "---\n\n\n")
put(CM / "repo/legacy/events/CE-01.json", json.dumps([mark("event")]))
put(CM / "repo/legacy/commissions.json", json.dumps({"CE-01": mark("legacy")}))
put(CM / "repo/legacy/ARCHIVE.json", json.dumps({"card_head": git(R / "repo", "rev-parse", "HEAD")}, indent=1))
put(CM / "repo/legacy/former-ids.json", json.dumps({"schema": "x", "card_head": git(R / "repo", "rev-parse", "HEAD"),
    "keys": {"2026-12-01-old-name": "card0001"}, "cards": ["card0001"]}))
git(CM / "repo", "add", "-A"); git(CM / "repo", "commit", "-qm", mark("commit"))
put(CM / "transcripts/CE-01/s1.json", mark("transcript")); (CM / "ACTIVE").touch()
put(R / "requests/old-request.json", json.dumps({"request_id": "old-request", "stage": "complete", "params": {"text": mark("journal")}, "fingerprint": "x", "result": {"claim": mark("claim")}}))
put(T / "srv/cascade/shared/historical-archives/aa/source.zip", mark("archive"))
Q = GW / "questions/Q-0123456789abcdef.json"
put(Q, json.dumps({"key": "Q-0123456789abcdef", "state": "answered", "answers": [{"commission": "CE-01", "participant": "critic-1", "at": "t",
    "response": "premise disputed", "disposition": mark("disposition"), "remedy": mark("remedy"), "discovery": mark("discovery"), "return_id": "001-critic-1"}]}))
put(GW / "expindex/worklist.json", mark("index")); put(GW / "expindex/units/u.json", "{}")
for k in ("research", "atlas", "historical", "bank"):
    put(T / f"var/lib/cascade-backup/repo/{k}/x.age", "sealed")
MARKERS = {mark(k) for k in ("reason", "purpose", "handoff", "return", "card", "card-commit", "edition-brief", "stopped-brief", "closed-brief", "event",
                             "legacy", "commit", "transcript", "journal", "archive", "remedy", "discovery", "index", "claim", "claim-source", "review", "scope", "grounds", "account", "disposition")}

# ------------------------------------------------------------------------------------------------- the server, in small
D = T / "src/CascadeServer/deploy"
shutil.copytree(SERVER / "deploy", D); shutil.copytree(HERE, D.parent / "research", ignore=shutil.ignore_patterns("__pycache__"))
for f in [*D.glob("*.sh"), D.parent / "research/registry_renew.py"]:
    s = f.read_text()
    for a in ("/srv/", "/run/cascade-", "/var/lib/", "/etc/", "/opt/"):
        s = s.replace(a, f"{T}{a}")
    s = s.replace("/usr/local/sbin/cascade-backup", f"{T}/bin/cascade-backup").replace("cascade-research:cascade-research", "daemon:daemon") \
         .replace("-o cascade-research -g cascade-research", "-o daemon -g daemon").replace("id cascade-research", "id daemon")
    f.write_text(s)
for d in ("bin", "etc/cascade", "etc/systemd/system", "opt/cascade/src", "run/cascade-research"):
    (T / d).mkdir(parents=True, exist_ok=True)
put(T / "opt/cascade/src/VERSIONS.json", json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N"}}}}))
put(T / "bin/sudo", '#!/bin/bash\n[ "$1" != -u ] || shift 2\nexec "$@"\n')
put(T / "bin/systemctl", f'''#!/bin/bash
P={T}/service.pid
stop() {{ [ ! -f $P ] || {{ kill $(cat $P) 2>/dev/null; while kill -0 $(cat $P) 2>/dev/null; do sleep 0.05; done; rm -f $P; }}; rm -f {SOCK}; }}
start() {{ [ ! -f $P ] || return 0
  if [ -e {T}/fail-start ] && [ -f {CM}/repo/REGISTRY.json ]; then rm {T}/fail-start; return 1; fi
  env -i PATH=/usr/bin:/bin $(xargs < {T}/etc/cascade/research.env) python3 -B {T}/opt/cascade/research/cascade_research_service.py > {T}/service.log 2>&1 9>&- &
  echo $! > $P; for i in $(seq 100); do [ -S {SOCK} ] && return 0; sleep 0.1; done; return 1; }}
case "$*" in
  "stop cascade-research") stop;; "start cascade-research"|"enable --now cascade-research") start;; "restart cascade-research") stop; start;;
  list-unit-files*) echo "cascade-research-edition-c-trial-1.service enabled";; *) echo "$*" >> {T}/systemctl.log;; esac
''')
put(T / "bin/cascade-backup", f'''#!/bin/bash
echo "$* $([ -f {CM}/commissions-paused ] && echo paused) $(git -c safe.directory='*' -C {CM}/repo rev-parse HEAD)" >> {T}/backup.log
[ ! -e "{T}/fail-$1" ]
''')
for f in (T / "bin").iterdir():
    f.chmod(0o755)
ENV = {"PATH": f"{T}/bin:/usr/bin:/bin", "HOME": str(T)}


def step(n):
    p = subprocess.run(["bash", str(next(D.glob(f"{n}-*.sh")))], env=ENV, capture_output=True, text=True, timeout=300)
    return p.returncode, p.stdout + p.stderr


def ask(path, body=None, n=[0]):
    n[0] += 1
    s = socket.socket(socket.AF_UNIX); s.settimeout(60); s.connect(str(SOCK))
    raw = json.dumps({"request_id": f"test-{n[0]:06d}", "principal": "claude", **(body or {})}).encode()
    s.sendall(f"{'GET' if body is None else 'POST'} {path} HTTP/1.1\r\nHost: r\r\nContent-Length: {len(raw)}\r\nConnection: close\r\n\r\n".encode() + raw)
    d = b""
    while (c := s.recv(65536)):
        d += c
    return json.loads(d.split(b"\r\n\r\n", 1)[1])


def found(*roots, but=()):
    """Which markers can be read under these roots: files as they are, and every object a repository holds."""
    out = set()
    for root in roots:
        texts = [p.read_bytes() for p in Path(root).rglob("*") if p.is_file() and ".git" not in p.parts] if Path(root).is_dir() else [Path(root).read_bytes()]
        for g in ([Path(root)] if (Path(root) / ".git").exists() else []) + [p.parent for p in Path(root).rglob(".git")]:
            texts.append(subprocess.run(["git", "-c", "safe.directory=*", "-C", str(g), "cat-file", "--batch-all-objects", "--batch"], capture_output=True).stdout)
            texts += [p.read_bytes() for p in (g / ".git").rglob("*") if p.is_file() and "objects" not in p.parts]
        out |= {m for t in texts for m in re.findall(r"MARKER-[a-z-]+-[0-9a-f]{12}", t.decode("utf-8", "replace"))}
    return out - set(but)


def state():
    return (git(CM / "repo", "-c", "safe.directory=*", "rev-parse", "HEAD"), sorted(p.name for p in CM.iterdir()), sorted(p.name for p in (R / "requests").iterdir()), REC.exists() and len(list(REC.rglob("*"))))


try:
    os.environ["GIT_CONFIG_COUNT"] = "1"; os.environ["GIT_CONFIG_KEY_0"] = "safe.directory"; os.environ["GIT_CONFIG_VALUE_0"] = "*"
    put(T / "etc/systemd/system/cascade-research-edition-c-trial-1.service", "x"); put(T / "etc/cascade/research-edition-c-trial-1.env", "x")
    # ----------------------------------------------------------------------------------- step 65, over the store as it was
    code, out = step(65)
    ok(code == 0 and "commissions: 4" in out, "step 65 serves the store as it was, before it is renewed", out)
    ok(not (T / "etc/systemd/system/cascade-research-edition-c-trial-1.service").exists() and "disable --now cascade-research-edition-c-trial-1" in (T / "systemctl.log").read_text(),
       "and stops the working edition's instance", out)
    env = (T / "etc/cascade/research.env").read_text()
    ok(not re.search("REMOTE|BRANCH|FORMAT|ORGANIZATION", env) and not (R / "secrets").exists(), "it configures no remote and makes no key", env)
    r = ask("/commission/status", {"commission": "CE-02"})
    ok(r["ok"] and mark("open-brief") in r["brief"] and not MARKERS & set(re.findall(r"MARKER-[a-z-]+-[0-9a-f]{12}", json.dumps(r))),
       "of a store not yet renewed the service answers with the open brief and nothing else it holds", r)

    # ------------------------------------------------------------------------------------------- what stops a renewal
    was = state()
    for what, before, after, says in (
            ("`inherited` not on the backup repository", lambda: put(T / "fail-offsite-has", ""), lambda: (T / "fail-offsite-has").unlink(), "is not on the backup repository"),
            ("a commission of the edition missing here", lambda: put(ED / "repo/research/commissions/CT-01/returns/002-x.md", "late") or (git(ED / "repo", "add", "-A"), git(ED / "repo", "commit", "-qm", "late")),
             lambda: git(ED / "repo", "reset", "-q", "--hard", "HEAD^"), "commissions/CT-01/returns/002-x.md"),
            ("a map of former ids that is not of the card repository", lambda: git(R / "repo", "commit", "-q", "--allow-empty", "-m", "moved"), lambda: git(R / "repo", "reset", "-q", "--hard", "HEAD^"), "the card repository is at"),
            ("a store that could not be sealed off-server", lambda: put(T / "fail-seal-records", ""), lambda: (T / "fail-seal-records").unlink(), "")):
        before(); code, out = step(77); after()
        ok(code != 0 and says in out and state() == was and not ask("/status")["commissions"]["paused"], f"refused, nothing changed and writes going on: {what}", (code, out[-900:], state(), was))
    put(REC / "declarations.json", json.dumps({"nosuch01": ["Cascade.A@" + "a" * 64]})); was = state()
    code, out = step(77)
    ok(code != 0 and "does not know: nosuch01" in out and state() == was and not ask("/status")["commissions"]["paused"], "the same for a map of declarations naming an unknown claim", out)
    put(REC / "declarations.json", json.dumps({"card0001": ["Cascade.A@" + "a" * 64, "some text"]}))
    code, out = step(77)
    ok(code != 0 and state() == was, "and for one that holds anything but names and digests", out)
    (REC / "declarations.json").unlink(); put(D / "files/registry.state", "registry=renewed\ndeclarations=map-1\n"); was = state()
    code, out = step(77)
    ok(code != 0 and "holds no declarations.json" in out and state() == was and not ask("/status")["commissions"]["paused"], "a map promised in a workspace and absent there: refused, nothing changed", out)
    put(T / "srv/cascade/workspaces/map-1/declarations.json", json.dumps({"card0001": ["Cascade.A@" + "a" * 64]})); was = state()
    put(T / "fail-start", ""); code, out = step(77)
    now = state()
    ok(code != 0 and "the store was put back" in out and now[0] == was[0] and now[2] == was[2] and set(now[1]) - set(was[1]) == {"repo.failed"}
       and not ask("/status")["commissions"]["paused"], "a service that does not start on the new store: the old one is put back with its journal", (code, out[-900:], now, was))
    # Killed while the stores change places.
    old = REC / "records/20260101T000000Z"; old.mkdir(parents=True); ask("/commission/pause", {"principal": "cutover:registry", "on": True})
    subprocess.run([T / "bin/systemctl", "stop", "cascade-research"], env=ENV); (CM / "swapping").write_text(f"{old}\n")
    (CM / "repo").rename(old / "repo"); (R / "requests").rename(old / "requests")
    code, out = step(65)
    ok(code != 0 and "run step 77 first" in out and not (CM / "repo").exists(), "cut short between the two stores, step 65 starts no empty registry", out)

    # --------------------------------------------------------------------------------------------------- the renewal
    (T / "backup.log").unlink()
    code, out = step(77)
    ok(code == 0 and "undoing it" in out and "the registry is renewed" in out, "step 77 undoes that, and renews the registry", out)
    log = (T / "backup.log").read_text().splitlines()
    ok([x.split()[0] for x in log] == ["offsite-has", "seal-records", "run"] and " paused " in log[1] and was[0] in log[1] and was[0] not in log[2] and "paused" not in log[2],
       "the store was sealed while writes were paused, and a backup of the new one followed", log)
    s = ask("/status")
    ok(s["valid"] and s["commissions"]["by_state"] == {"stopped": 2, "open": 1, "closed": 1} and not s["commissions"]["paused"] and s["evidence"] == {"reviews": 8, "first_readings": 2}, "every commission, review and reading is there", s)
    left = found(CM, R / "requests", GW, T / "srv/cascade/shared")
    ok(left == {mark("open-brief")}, "no marker is left in the registry, its history, its journal or the gateway's state, but the open brief", left)
    ok(not list((R / "requests").iterdir()), "the registry starts with an empty journal")
    rows = {q["id"][:5]: q for q in ask("/decl/reviews", {"all": True})["reviews"]}
    ok(rows["00002"] == {"id": "00002-CE-01-critic-1", "declarations": [DIG], "verdict": "stands", "commission": "CE-01", "participant_id": "critic-1", "filed_at": "2026-12-02T00:00:00Z",
       "filed_by": "claude", "first_readings": ["CE-01-critic-1-01"], "revision": "e" * 40, "answered_by": [f"{i:05d}-CE-01-critic-1" for i in range(3, 9)]}, "a review is what was judged, by whom, when and how", rows["00002"])
    ok({k: (q.get("verdict"), q.get("needs_fresh_reading"), q.get("grounds"), q.get("scope")) for k, q in rows.items() if k > "00002"} == {
        "00003": (None, True, None, None), "00004": (None, True, None, None), "00005": (None, True, None, None), "00006": ("fails", None, G, None),
        "00007": ("narrowed", None, G, ["0 < n"]), "00008": (None, True, None, None)}, "one that says nothing without its prose needs a fresh reading, and shows no verdict", rows)
    ok(yaml.safe_load((CM / "repo/first-readings/CE-01-critic-1-01.md").read_text().split("---")[1]) == {"declaration": "Cascade.A", "digests": DIG, "commission": "CE-01", "participant_id": "critic-1",
       "opened_by": "lead", "opened_at": "2026-12-02T00:00:00Z", "recorded_at": "2026-12-02T00:00:00Z", "recorded_by": "claude"}, "a first reading is that it happened, by whom, on what and when")
    ok(ask("/decl/reading/state", {"commission": "CE-02", "participant_id": "critic-1"})["open"]["id"] == "CE-02-critic-1-01", "one still open is still open")
    # The comparison itself: a registry that says anything else, or anything more, is not accepted.
    sys.path.insert(0, str(HERE)); import registry_renew as RR
    aside = sorted((REC / "records").iterdir())[-1]
    for what, name, a, b in (("another verdict", "declaration-reviews/00006-CE-01-critic-1.md", "verdict: fails", "verdict: stands"), ("a verdict nothing supports", "declaration-reviews/00003-CE-01-critic-1.md", "needs_fresh_reading: true", "verdict: fails"),
                             ("a claim", "first-readings/CE-01-critic-1-01.md", "commission: CE-01", "commission: CE-01\nclaim: x"), ("another digest", "declaration-reviews/00002-CE-01-critic-1.md", "a" * 64, "f" * 64),
                             ("a body", "declaration-reviews/00002-CE-01-critic-1.md", "\n---\n", "\n---\ntext\n"), ("a reading not recorded", "first-readings/CE-01-critic-1-01.md", "recorded_by: claude\n", "")):
        bad = T / "bad"; shutil.rmtree(bad, ignore_errors=True); shutil.copytree(CM / "repo", bad); f = bad / name
        assert a in f.read_text(); f.write_text(f.read_text().replace(a, b)); git(bad, "commit", "-qam", "x")
        try:
            RR.compare_evidence(aside / "repo", bad); said = ""
        except SystemExit as e:
            said = str(e)
        ok(name in said, f"the comparison refuses {what}", said)
    ok(RR.compare_evidence(aside / "repo", CM / "repo") == {"evidence_files": 10, "needs_fresh_reading": 4}, "and passes what was built")
    ok(git(CM / "repo", "rev-list", "--count", "HEAD") == "1", "its history begins here")
    c = yaml.safe_load((C / "CE-03/commission.yaml").read_text())
    ok(set(c) == {"id", "phase", "title", "state", "opened_by", "opened_at", "closed_owner", "participants"} and c["participants"][1] == {
        "id": "critic-1", "role": "critic", "issued_at": "2026-12-01T00:00:00Z", "issued_by": "claude"}, "a record is its identity, state and participants", c)
    aside = sorted((REC / "records").iterdir())[-1]
    ok(found(aside) >= MARKERS - {mark("card"), mark("card-commit"), mark("index")} and git(aside / "repo", "rev-parse", "HEAD") == was[0], "what was set aside is whole", MARKERS - found(aside))
    ok(all(not p.lstat().st_mode & 0o077 and p.lstat().st_uid == 0 for p in [REC, aside, *aside.rglob("*")]), "and root's alone")
    ok(sorted(p.name for p in (T / "var/lib/cascade-backup/repo").iterdir()) == ["bank"] and (aside / "backups/atlas/x.age").exists(), "with the local archives of the kinds given up")
    ok(json.loads(Q.read_text())["answers"] == [{"commission": "CE-01", "participant": "critic-1", "at": "t", "response": "premise disputed"}] and (GW / "expindex/units/u.json").exists()
       and not (GW / "expindex/worklist.json").exists(), "an earlier answer to a question keeps who, when and labels of the fixed lists", Q.read_text())
    seen = json.dumps([ask("/commission/status", {"commission": x}) for x in ("CE-01", "CE-02", "CE-03", "CT-01")] + [ask("/commission/list", {}), s, ask("/keys/former", {"id": "2026-12-01-old-name"}),
        ask("/decl/reviews", {"all": True}), ask("/decl/reading/state", {"commission": "CE-02", "participant_id": "critic-1"}), ask("/decl/cites", {})])
    ok(set(re.findall(r"MARKER-[a-z-]+-[0-9a-f]{12}", seen)) == {mark("open-brief")}, "nor does the service answer with one", seen)
    r = ask("/keys/former", {"id": "2026-12-01-old-name"})
    ok(r == {"ok": True, "id": "card0001", "former_ids": ["2026-12-01-old-name"], "declarations": ["Cascade.A@" + "a" * 64]}, "a former id gives ids, a name and a digest", r)
    ok(ask("/commission/check", {"op": "bank_draw", "commission": "CE-02", "participant_id": "critic-1"})["line"] == ["CE-02", "CE-01"], "the line of work, for exposure, is unbroken")
    r = [ask(p, {}) for p in ("/commission/return", "/commission/handoff", "/commission/transcript", "/commission/preservation", "/commission/covers", "/commission/log", "/record", "/search", "/history", "/cards/freeze")]
    ok(all(x == {"ok": False, "error": "not found"} for x in r), "the routes that filed and served them are gone", r)
    n = len((T / "backup.log").read_text().splitlines()); was = state()
    code, out = step(77)
    ok(code == 0 and "as wanted" in out and state() == was and len((T / "backup.log").read_text().splitlines()) == n, "a second run changes nothing", out)
    code, out = step(65)
    ok(code == 0 and state() == was, "nor does step 65", out)

    # ------------------------------------------------------------------------------ what a commit must be able to read
    src = T / "applysrc"; subprocess.run(["git", "init", "-q", "-b", "main", str(src)], check=True)
    F = src / "CascadeServer/deploy/files"
    put(F / "commissions.state", "store=separate\n"); put(F / "cards.state", "cards=frozen\n"); put(F.parent / "74-card-freeze.sh", ""); git(src, "add", "-A"); git(src, "commit", "-qm", "before")
    for x in ("commissions.state", "cards.state", "registry.state"):
        shutil.copy(SERVER / "deploy/files" / x, F / x)
    (F.parent / "74-card-freeze.sh").unlink(); put(F.parent / "60-x.sh", "true\n"); git(src, "add", "-A"); git(src, "commit", "-qm", "now")
    git(src, "checkout", "-q", "-B", "back", "main"); git(src, "revert", "--no-edit", "HEAD"); git(src, "checkout", "-q", "-B", "main", "back"); put(F.parent / "60-x.sh", "true\n"); git(src, "add", "-A"); git(src, "commit", "-qm", "60")
    git(src, "remote", "add", "origin", str(src)); git(src, "fetch", "-q", "origin")

    def apply(ref):
        p = subprocess.run(["bash", str(SERVER / "deploy/apply.sh"), ref, "60"], capture_output=True, text=True, env={
            "PATH": "/usr/bin:/bin", "HOME": str(T), "CASCADE_DEPLOY_SRC": str(src), "CASCADE_DEPLOY_LOG": str(T / "deploy.log"), "CASCADE_DEPLOYED_FILE": str(T / "deployed"),
            "CASCADE_DEPLOY_LOCK": str(T / "lock"), "CASCADE_COMMISSIONS_ROOT": str(CM), "CASCADE_MEMORY_ROOT": str(R), "GIT_CONFIG_COUNT": "1", "GIT_CONFIG_KEY_0": "safe.directory", "GIT_CONFIG_VALUE_0": "*"})
        return p.returncode, p.stdout + p.stderr
    now, reverted = git(src, "rev-parse", "main~2"), git(src, "rev-parse", "main")
    code, out = apply(now); ok(code == 0, "apply.sh takes this commit over the renewed registry and the frozen cards", out)
    code, out = apply(reverted); ok(code != 0 and "put the earlier store back first" in out, "and refuses its revert until the earlier store is back", out)

    # ----------------------------------------------------------------------------------------------------- the way back
    r = ask("/commission/state", {"commission": "CE-01", "state": "open"})
    ok("not held" in str(r) and "text=" in str(r), "a commission stopped before the renewal has no brief to be opened again with, and the refusal says what to give", r)
    ok(ask("/commission/amend", {"commission": "CE-02", "participant_id": "lead", "text": "amended"})["ok"] and ask("/commission/open", {"commission": "CE-04", "text": "# CE-04\nnew"})["ok"]
       and ask("/commission/participant", {"commission": "CE-02", "role": "critic"})["participant_id"] == "critic-2" and ask("/commission/state", {"commission": "CE-01", "state": "open", "text": "# CE-01\nagain"})["ok"]
       and ask("/decl/review", {"commission": "CE-02", "participant_id": "critic-2", "verdict": "stands", "declarations": [DIG]})["ok"]
       and ask("/decl/reading/record", {"commission": "CE-02", "participant_id": "critic-1", "account_sha256": "9" * 64})["ok"], "work goes on in the renewed registry")
    put(D / "files/registry.state", "registry=inherited\n")
    code, out = step(77)
    ok(code == 0 and "the store is back" in out, "registry=inherited puts the earlier store back", out)
    c, c1 = (yaml.safe_load((C / x / "commission.yaml").read_text()) for x in ("CE-02", "CE-01"))
    ok((C / "CE-01/HANDOFF.md").read_text() == mark("handoff") and c1["state"] == "open" and c1["stopped_reason"] == mark("reason") and (C / "CE-02/COMMISSION.md").read_text() == "amended\n" and (C / "CE-01/COMMISSION.md").read_text().startswith("# CE-01\nagain")
       and [p["id"] for p in c["participants"]] == ["lead", "critic-1", "critic-2"] and c["participants"][1]["purpose"] == mark("purpose") and (C / "CE-04/commission.yaml").exists()
       and len(list((CM / "repo/declaration-reviews").iterdir())) == 9 and not (CM / "repo/REGISTRY.json").exists(), "with what it held and what was written since", (c, c1))
    t = {x: (CM / "repo" / x).read_text() for x in ("declaration-reviews/00003-CE-01-critic-1.md", "first-readings/CE-02-critic-1-01.md")}
    ok("verdict: fails" in t["declaration-reviews/00003-CE-01-critic-1.md"] and all(x in t["first-readings/CE-02-critic-1-01.md"] for x in (mark("claim"), "recorded_at", "9" * 64)),
       "its reviews are its own, and a reading opened there and recorded since is both", t)
    ok((R / "requests/old-request.json").exists() and len(list((R / "requests").iterdir())) > 3 and (CM / "transcripts/CE-01/s1.json").exists()
       and (T / "srv/cascade/shared/historical-archives/aa/source.zip").exists() and (T / "var/lib/cascade-backup/repo/research/x.age").exists(), "and both journals, the transcripts, the archives and their kinds")
    s = ask("/status"); ok(s["valid"] and s["commissions"]["count"] == 5 and not s["commissions"]["paused"], "the service serves it, writes going on", s)
    code, out = apply(reverted); ok(code == 0, "and the revert can be deployed", out)
    put(D / "files/registry.state", "registry=renewed\n"); time.sleep(1)
    code, out = step(77)
    ok(code == 0 and ask("/status")["commissions"]["count"] == 5 and not found(CM, R / "requests", GW), "and it can be renewed again", (out[-600:], found(CM, R / "requests", GW)))
finally:
    subprocess.run([T / "bin/systemctl", "stop", "cascade-research"], env=ENV)
    if not failed:
        shutil.rmtree(T)
print(f"\n{passed} passed, {failed} failed" + (f"  ({T})" if failed else ""))
sys.exit(1 if failed else 0)
