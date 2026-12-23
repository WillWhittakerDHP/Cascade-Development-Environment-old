"""Every way into the server is in config/surface.json, and none returns what an earlier store holds.
    python3 CascadeServer/tests/surface_test.py      (needs the gateway's requirements and PyYAML)

1. The tools, REST operations, gateway routes and service routes are read from the code. One that the register does not
   name fails, as does an entry with nothing behind it, or a parameter of a writing tool it does not list: whoever adds
   one says there what it reads, what it keeps, whether that is free text, and who reads it back.
2. A store in the earlier format is made with a distinctive synthetic marker in a finished brief, a return, a handoff and
   a card (and in the records, transcript and journal beside them). The real service serves it, and every tool, operation
   and route is called with the identifiers and paths of what was planted. No answer or refusal may carry a marker.
"""
import ast, asyncio, contextlib, io, json, logging, os, re, socket, subprocess, sys, tempfile, time
from pathlib import Path

import yaml

REPO = Path(__file__).resolve().parents[2]
SERVER = REPO / "CascadeServer"
T = Path(tempfile.mkdtemp(prefix="surface-test-"))
R, CM, SOCK = T / "r", T / "c", str(T / "s.sock")
P = F = 0


def ok(cond, what, extra=""):
    global P, F
    P, F = P + bool(cond), F + (not cond)
    print(("PASS " if cond else "FAIL ") + what + (f"  [{str(extra)[:900]}]" if not cond and extra != "" else ""), flush=True)


def put(path, text):
    path.parent.mkdir(parents=True, exist_ok=True); path.write_text(text)


def git(repo, *a):
    return subprocess.run(["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@t", *a], capture_output=True, text=True, check=True).stdout.strip()


# ---------------------------------------------------------------------------------------- a store in the earlier format
CID, CARD, OLD = "CE-01", "k7m2p9xq", "2026-12-01-a-planted-claim"
MARK = {k: f"zq{k}marker{i}7f3a" for i, k in enumerate(("brief", "return", "handoff", "card", "reason", "purpose", "event", "transcript", "journal", "openings"))}
C1 = CM / "repo/commissions" / CID
put(C1 / "commission.yaml", yaml.safe_dump({"id": CID, "phase": "E", "title": "Planted", "state": "stopped", "stopped_reason": MARK["reason"], "opened_by": "t",
    "opened_at": "2026-12-01T00:00:00Z", "participants": [{"id": "lead", "role": "lead"}, {"id": "critic-1", "role": "critic", "purpose": MARK["purpose"]}]}))
put(C1 / "COMMISSION.md", f"# Planted\n{MARK['brief']}\n"); put(C1 / "HANDOFF.md", MARK["handoff"])
put(C1 / "returns/001-critic-1-report-1.md", f"---\nparticipant_id: critic-1\ntaken_up: false\n---\n{MARK['return']}\n")
put(C1 / "returns/002-lead-openings-1.md", f"---\nparticipant_id: lead\n---\n{MARK['openings']}\n")
put(CM / "repo/commissions/CE-02/commission.yaml", yaml.safe_dump({"id": "CE-02", "phase": "E", "title": "Open", "state": "open", "continues": CID, "opened_by": "t",
    "opened_at": "2026-12-02T00:00:00Z", "participants": [{"id": "lead", "role": "lead"}, {"id": "critic-1", "role": "critic", "purpose": MARK["purpose"]}]}))
put(CM / "repo/commissions/CE-02/COMMISSION.md", "# Open\nThe present question.\n")
put(CM / "repo/legacy/events/CE-01.json", json.dumps([MARK["event"]]))
put(CM / "repo/legacy/former-ids.json", json.dumps({"keys": {OLD: CARD}, "cards": [CARD]}))
put(CM / f"transcripts/{CID}/s1.jsonl", MARK["transcript"])
put(R / f"repo/research/records/{CARD}.md", f"---\nid: {CARD}\nkind: finding\n---\n# {MARK['card']}\n")
put(R / "requests/planted-request-1.json", json.dumps({"request_id": "planted-request-1", "stage": "complete", "fingerprint": "x", "params": {"text": MARK["journal"]}, "result": {}}))
for repo in (CM / "repo", R / "repo"):
    git(repo, "init", "-q", "-b", "main"); git(repo, "add", "-A"); git(repo, "commit", "-qm", "earlier")
HEAD, CHEAD = git(CM / "repo", "rev-parse", "HEAD"), git(R / "repo", "rev-parse", "HEAD")
put(T / "VERSIONS.json", json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N"}}}}))
env = {"CASCADE_RESEARCH_ROOT": str(R), "CASCADE_COMMISSIONS_ROOT": str(CM), "CASCADE_RESEARCH_SOCKET": SOCK, "CASCADE_VERSIONS_JSON": str(T / "VERSIONS.json")}
os.environ.update(env, CASCADE_ROOT=str(T / "srv"), CASCADE_GW_STATE=str(T / "gw"), CASCADE_REPO_SNAPSHOT=str(REPO), CASCADE_LESSONS_HOSTNAME="atlas.test",
                  CASCADE_ATLAS_SOURCE_URL=(T / "no-origin.git").as_uri(), CASCADE_BANK_SOCKET=str(T / "no-bank"), CASCADE_LIBRARY_SOCKET=str(T / "no-library"), CASCADE_LESSONS_SOCKET=str(T / "no-lessons"))
(T / "gw").mkdir()
sys.path.insert(0, str(SERVER / "gateway"))
from starlette.testclient import TestClient  # noqa: E402
from cascade_gateway import app as A, core as C  # noqa: E402

logging.disable(logging.CRITICAL)
SURFACE = json.loads((SERVER / "config/surface.json").read_text())

# ------------------------------------------------------------------------------------------------------- the register
SERVICES = {"research": "research/cascade_research_service.py", "bank": "bank/cascade_bank_service.py", "library": "library/cascade_library_service.py", "lessons": "lessons/cascade_lessons_service.py"}


def service_routes(path):
    """The routes a service answers, from its source: the keys of its route tables, and what self.path is compared with."""
    out, route = set(), re.compile(r"^/[a-z][a-z_/-]*$")
    for n in ast.walk(ast.parse(path.read_text())):
        if isinstance(n, ast.Dict) and n.keys and all(isinstance(k, ast.Constant) and isinstance(k.value, str) and route.match(k.value) for k in n.keys):
            out |= {k.value for k in n.keys}
        elif isinstance(n, ast.Compare) and isinstance(n.left, ast.Attribute) and n.left.attr == "path":
            out |= {c.value for c in n.comparators if isinstance(c, ast.Constant) and isinstance(c.value, str)}
    return out


tools = {t.name: t for t in asyncio.run(A.mcp.list_tools())}
ops_tools = {t.name for t in asyncio.run(A.ops_mcp.list_tools())}
derived = {"tools": set(tools) | ops_tools, "rest": set(A.REST) - set(tools), "gateway": {getattr(r, "path", "") or "/" for r in A.inner.routes},
           **{f"services/{k}": service_routes(SERVER / v) for k, v in SERVICES.items()}}
listed = {**{k: SURFACE[k] for k in ("tools", "rest", "gateway")}, **{f"services/{k}": v for k, v in SURFACE["services"].items()}}
ok({f.stem for f in SERVER.glob("*/cascade_*_service.py")} == {Path(v).stem for v in SERVICES.values()}, "every service is looked at")
for k, names in derived.items():
    ok(names == set(listed[k]) and names, f"{k}: {len(names)}, all in config/surface.json and nothing else", {"not in the register": sorted(names - set(listed[k])), "not in the code": sorted(set(listed[k]) - names)})
known = set(listed["tools"]) | set(listed["gateway"])
bad = []
for k, rows in listed.items():
    for name, e in rows.items():
        if "as" in e:
            bad += [f"{k} {name}: `as` names nothing"] if e["as"] not in known or set(e) != {"as"} else []
            continue
        writes = e.get("writes") != "nothing"
        if not (all(isinstance(e.get(x), str) and e[x] for x in ("reads", "writes", "read_back")) and (e.get("free_text") is False or isinstance(e.get("free_text"), str) and e["free_text"])):
            bad.append(f"{k} {name}: says what it reads, writes, whether that is free text, and who reads it back")
        elif not writes and e["free_text"]:
            bad.append(f"{k} {name}: free text where nothing is written")
        elif writes and k == "tools" and e.get("parameters") != sorted(tools[name].input_schema.get("properties", {})):
            bad.append(f"{k} {name}: its parameters are {sorted(tools[name].input_schema.get('properties', {}))}")
ok(not bad, "each entry is complete, and lists a writing tool's parameters", bad)

# ----------------------------------------------------------------------------------------------- nothing planted returns
proc = subprocess.Popen([sys.executable, "-I", "-B", str(SERVER / SERVICES["research"])], env={**os.environ, **env}, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
for _ in range(100):
    if Path(SOCK).exists():
        break
    time.sleep(0.1)
VALUES = {"commission": [CID, "CE-02"], "participant_id": ["critic-1", "lead"], "continues": [CID], "source": ["exp:" + CHEAD, "exp:" + HEAD, "archive:" + "a" * 64],
          "path": [f"research/records/{CARD}.md", f"commissions/{CID}/HANDOFF.md", f"../../c/repo/commissions/{CID}/COMMISSION.md", str(C1 / "HANDOFF.md")],
          "module_or_path": [f"commissions/{CID}/HANDOFF.md"], "query": ["planted", CARD, OLD], "name": [CARD, OLD], "id": [CARD, f"src:commissions/{CID}/HANDOFF.md"],
          "request_id": ["planted-request-1"], "batch": ["planted-request-1"], "claim_record": [OLD, CARD], "response": ["premise disputed"], "disposition": ["open"],
          "verdict": ["stands"], "match": ["words", "name", "docstring"], "op": ["bank_draw"], "state": ["all"], "key": [CARD], "viewer": [CID], "names": [["Planted"]], "all": [True],
          "applications": [[{"id": "app-" + "0" * 16, "commission": CID}]], "role": ["critic"], "reader": ["critic-1"], "workspace": [f"commissions-{CID.lower()}", "../c/repo"]}
SAMPLE = {"string": "planted", "integer": 1, "number": 1, "boolean": True, "array": [], "object": {}}


def variants(props, required):
    """Argument sets for one tool: what it requires, everything it takes, and each planted value in turn."""
    def val(p, i):
        if p in VALUES:
            return VALUES[p][i % len(VALUES[p])]
        kinds = [props[p].get("type"), *(x.get("type") for x in props[p].get("anyOf", ()))]
        return SAMPLE[next((k for k in kinds if k in SAMPLE), "string")]
    yield {p: val(p, 0) for p in required}
    for i in range(max([len(VALUES.get(p, ())) for p in props] or [1]) or 1):
        yield {p: val(p, i) for p in props}
        yield {p: val(p, i) for p in props if p in required or p in VALUES and p not in ("request_id",)}


seen, asked = {}, 0


def look(what, text):
    global asked
    asked += 1
    if hit := [k for k, m in MARK.items() if m in str(text)]:
        seen.setdefault(what, set()).update(hit)


def service(path, body, method="POST"):
    s = socket.socket(socket.AF_UNIX); s.settimeout(60); s.connect(SOCK)
    raw = json.dumps({"principal": "t", **body}).encode()
    s.sendall(f"{method} {path} HTTP/1.1\r\nHost: r\r\nContent-Length: {len(raw)}\r\nConnection: close\r\n\r\n".encode() + raw)
    d = b""
    while (c := s.recv(65536)):
        d += c
    return d.decode()


async def every_tool():
    answers = 0
    for name, t in tools.items():
        schema = t.input_schema
        for args in variants(schema.get("properties", {}), schema.get("required", [])):
            try:
                res = await asyncio.wait_for(A.mcp.call_tool(name, args), 30)
                answers += not getattr(res, "is_error", False)
                look(name, [getattr(c, "text", "") for c in res.content] + [getattr(res, "structured_content", "")])
            except Exception as e:  # noqa: BLE001 — a refusal's text is an answer too
                look(name, e)
    return answers


try:
    whole = "\n".join(p.read_text(errors="replace") for root in (R, CM) for p in root.rglob("*") if p.is_file() and ".git" not in p.parts)
    ok(all(m in whole for m in MARK.values()), "the markers are in the store")
    for path in sorted(SURFACE["services"]["research"]):
        for owner in (False, True):
            for i in range(4):
                body = {k: v[i % len(v)] for k, v in VALUES.items()}
                look(f"service {path}", service(path, {**body, "owner": owner, "request_id": f"probe-{path.count('/')}{i}{owner}-{abs(hash(path)) % 10**6}"}))
                look(f"service {path}", service(path, {"commission": VALUES["commission"][i % 2], "id": [CARD, OLD][i % 2], "all": True, "owner": owner, "request_id": "planted-request-1"}))
    look("service /status", service("/status", {}, "GET"))
    r = json.loads(service("/commission/status", {"commission": CID}).split("\r\n\r\n", 1)[1])
    ok(r == {"ok": True, "commission": {"id": CID, "state": "stopped"}}, "the finished commission is its number and its state", r)
    A.PRINCIPAL.set(C.Principal("t1", "surface-test", ["admin"], True))
    with contextlib.redirect_stderr(io.StringIO()):
        n = asyncio.run(every_tool())
        ok(n >= 20, f"{n} of the calls to {len(tools)} tools were answered, the others refused")
        _, token = C.create_token("surface-probe", ["admin"], owner=True)
        client = TestClient(A.app, base_url="https://atlas.test", raise_server_exceptions=False)
        head = {"Authorization": f"Bearer {token}"}
        for op in sorted(A.REST):
            for args in ({"commission": CID, "participant_id": "critic-1"}, {"commission": CID}, {"path": f"commissions/{CID}/HANDOFF.md", "source": "exp:" + HEAD}, {"query": CARD}, {}):
                look(f"REST {op}", client.post(f"/api/v1/{op}", json=args, headers=head).text)
        for r in sorted(derived["gateway"]):
            for x in (CHEAD, HEAD, CID, CARD):
                url = re.sub(r"\{[^}]*\}", x, r)
                look(f"GET {r}", client.get(url, params={"id": CARD, "at": CHEAD}, headers=head).text)
        for x in (f"e/{CHEAD}/", f"data/{CHEAD}.json", "data/latest", f"api/card?id={CARD}&at={CHEAD}", "api/editions", "digests"):
            r = client.get("/atlas/" + x)
            look(f"/atlas/{x}", r.text)
            ok(r.status_code == 410 and "/atlas/lean/" in r.text, f"/atlas/{x.split('/')[0]}…: gone", r.status_code)
    ok(not seen, f"no answer to {asked} calls carries a planted marker", seen)
finally:
    proc.terminate()
print(f"\n{P} passed, {F} failed")
sys.exit(1 if F else 0)
