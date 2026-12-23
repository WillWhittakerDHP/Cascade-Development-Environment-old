"""Every way into the server is in config/surface.json, and none returns what an earlier store holds.
    python3 CascadeServer/tests/surface_test.py      (needs the gateway's requirements and PyYAML)

1. The tools, REST operations, gateway routes and service routes are read from the code, the services from the units
   that start them. One that the register does not name fails, as does an entry with nothing behind it, a parameter of a
   tool it does not list, a program that listens and is no registered service, or a service that uses the path of a
   request in a way this test cannot read: whoever adds one says there what it reads, what it keeps, whether that is
   free text, and who reads it back.
2. A store in the earlier format is made with a distinctive synthetic marker in a finished brief, a return, a handoff and
   a card (and in the records, transcript and journal beside them). The real service serves it, and every tool, operation
   and route is called with the identifiers and paths of what was planted. No answer or refusal may carry a marker.
3. Every tool and every route of the research service is called with a sentence of its own in each argument. No sentence
   may be in a file of any store afterwards unless the register says that this argument is kept (`keeps`), and a tool
   that writes nothing leaves no file made or changed but the record of the call.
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
    print(("PASS " if cond else "FAIL ") + what + (f"  [{str(extra)[:4000]}]" if not cond and extra != "" else ""), flush=True)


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
UNITS = {f.name: re.search(r"^ExecStart=(.*)$", f.read_text(), re.M)[1] for f in (SERVER / "deploy/files").glob("*.service")}
SERVICES = {m[1]: f"{m[1]}/{m[2]}" for x in UNITS.values() if (m := re.search(r"/opt/cascade/(\w+)/([\w.-]+\.py)", x))}
LISTENS = re.compile(r"serve_forever|HTTPServer|(?:TCP|Stream|UDP|Datagram)Server|start_(?:unix_)?server|\.listen\(|uvicorn\.run|^Listen\w+=|^Exec\w+=.*\b(?:uvicorn|socat)\b", re.M)


def routes_of(path):
    """(the routes a service answers, the uses of a request's path that are not a comparison with a route or a look-up in a
    table of them), from its source."""
    tree, out, unread = ast.parse(path.read_text()), set(), []
    up = {c: n for n in ast.walk(tree) for c in ast.iter_child_nodes(n)}
    tables = {t.id: n.value for n in ast.walk(tree) if isinstance(n, ast.Assign) for t in n.targets if isinstance(t, ast.Name) and isinstance(n.value, ast.Dict)}
    handlers = [n for n in ast.walk(tree) if isinstance(n, ast.ClassDef) and any("Handler" in ast.unparse(b) for b in n.bases)]
    for n in (x for h in handlers for x in ast.walk(h)):
        if isinstance(n, ast.Attribute) and n.attr in ("requestline", "raw_requestline") or isinstance(n, ast.Constant) and n.value == "path":
            unread.append(ast.unparse(up[n]))
        if not (isinstance(n, ast.Attribute) and n.attr == "path"):
            continue
        by, found = up[n], None
        if isinstance(by, ast.Compare) and by.left is n and len(by.ops) == 1:
            found = by.comparators[0] if isinstance(by.ops[0], (ast.Eq, ast.In)) else None
        elif isinstance(by, ast.Subscript) and by.slice is n:
            found = by.value
        elif isinstance(by, ast.Call) and by.args == [n] and isinstance(by.func, ast.Attribute) and by.func.attr == "get":
            found = by.func.value
        found = tables.get(found.id) if isinstance(found, ast.Name) else found
        names = found.keys if isinstance(found, ast.Dict) else [found]
        if all(isinstance(k, ast.Constant) and isinstance(k.value, str) for k in names):
            out |= {k.value for k in names}
        else:
            unread.append(ast.unparse(by))
    return out, unread


tools = {t.name: t for t in asyncio.run(A.mcp.list_tools())}
ops_tools = {t.name for t in asyncio.run(A.ops_mcp.list_tools())}
derived = {"tools": set(tools) | ops_tools, "rest": set(A.REST) - set(tools), "gateway": {getattr(r, "path", "") or "/" for r in A.inner.routes},
           **{f"services/{k}": routes_of(SERVER / v)[0] for k, v in SERVICES.items()}}
listed = {**{k: SURFACE[k] for k in ("tools", "rest", "gateway")}, **{f"services/{k}": v for k, v in SURFACE["services"].items()}}
ok(set(SERVICES) == set(SURFACE["services"]), "every service a unit starts is in the register", sorted(set(SERVICES) ^ set(SURFACE["services"])))
listening = {str(f.relative_to(SERVER)) for f in SERVER.rglob("*") if f.is_file() and not {"tests", "__pycache__", "node_modules"} & set(f.parts)
             and not f.name.endswith(("_test.py", ".md", ".txt")) and LISTENS.search(f.read_text(errors="replace"))}
ok(listening == {*SERVICES.values(), "deploy/files/cascade-gateway.service"}, "nothing else on the server listens", listening ^ {*SERVICES.values(), "deploy/files/cascade-gateway.service"})
unread = {k: u for k, v in SERVICES.items() if (u := routes_of(SERVER / v)[1])}
ok(not unread, "a service answers by comparing the path with its routes, and in no other way", unread)
for k, names in derived.items():
    ok(names == set(listed[k]) and names, f"{k}: {len(names)}, all in config/surface.json and nothing else", {"not in the register": sorted(names - set(listed[k])), "not in the code": sorted(set(listed[k]) - names)})
known = set(listed["tools"]) | set(listed["gateway"])
bad = []
for k, rows in listed.items():
    for name, e in rows.items():
        if "as" in e:
            bad += [f"{k} {name}: `as` names nothing"] if e["as"] not in known or not {"as"} <= set(e) <= {"as", "keeps"} else []
            continue
        writes = e.get("writes") != "nothing"
        if not (all(isinstance(e.get(x), str) and e[x] for x in ("reads", "writes", "read_back")) and (e.get("free_text") is False or isinstance(e.get("free_text"), str) and e["free_text"])):
            bad.append(f"{k} {name}: says what it reads, writes, whether that is free text, and who reads it back")
        elif not writes and e["free_text"]:
            bad.append(f"{k} {name}: free text where nothing is written")
        elif not e["free_text"] and e.get("keeps"):
            bad.append(f"{k} {name}: keeps an argument's words, and says it holds no free text")
        elif k == "tools" and e.get("parameters") != sorted(tools[name].input_schema.get("properties", {})):
            bad.append(f"{k} {name}: its parameters are {sorted(tools[name].input_schema.get('properties', {}))}")
ok(not bad, "each entry is complete, and lists a tool's parameters", bad)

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


def files():
    """Every file of the stores but the record of calls: what it is now."""
    return {f: (f.stat().st_mtime_ns, f.stat().st_size) for root in (R, CM, T / "gw", T / "srv") for f in root.rglob("*")
            if f.is_file() and ".git" not in f.parts and T / "srv/state/usage" not in f.parents}


said, kept, read = {}, {}, {}           # sentence -> (tool or route, argument); (tool or route, argument) -> the file with its sentence


def sentence(where, argument):
    said[text := f"zqsaid{len(said):05d}7f3a we first tried this"] = (where, argument)
    return text, [text], [{"kind": text, "name": text}], {"name": text, "note": text}


def changed():
    """The files made or changed since this was last asked, and what they hold noted in `kept`."""
    now = files()
    new = [f for f, x in now.items() if read.get(f) != x]
    read.update(now)
    for f in new:
        for text in re.findall(r"zqsaid\d{5}7f3a we first tried this", f.read_text(errors="replace")):
            kept.setdefault(said[text], str(f.relative_to(T)))
    return sorted(str(f.relative_to(T)) for f in new)


async def told_to_every_tool():
    made = {}
    for name, t in tools.items():
        props = t.input_schema.get("properties", {})
        base = next(variants(props, t.input_schema.get("required", [])))
        changed()
        for p in props:
            for value in sentence(name, p):
                for more in ({}, {"commission": "CE-02", "participant_id": "lead"}):
                    with contextlib.suppress(Exception):
                        await asyncio.wait_for(A.mcp.call_tool(name, {k: v for k, v in {**base, **more, p: value}.items() if k in props}), 30)
        if (new := changed()) and SURFACE["tools"][name].get("writes") == "nothing":
            made[name] = new
    return made


def body_keys():
    """{route of the research service: the keys of a request's body that its function, or one it hands the body to, reads}."""
    tree = ast.parse((SERVER / SERVICES["research"]).read_text())
    functions = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}

    def keys(name, seen):
        if name not in functions or name in seen:
            return set()
        seen.add(name)
        body, out = functions[name].args.args[0].arg if functions[name].args.args else None, set()
        is_body = lambda n: isinstance(n, ast.Name) and n.id in (body, "b")  # noqa: E731
        for n in ast.walk(functions[name]):
            if isinstance(n, ast.Subscript) and is_body(n.value):
                out |= {c.value for c in ast.walk(n.slice) if isinstance(c, ast.Constant)}
            elif isinstance(n, ast.Call) and (isinstance(n.func, ast.Attribute) and is_body(n.func.value) or any(is_body(x) for x in n.args)):
                out |= {x.value for x in n.args if isinstance(x, ast.Constant)}
                out |= keys(n.func.id, seen) if isinstance(n.func, ast.Name) else set()
        return {k for k in out if isinstance(k, str)}
    routes = next(n.value for n in tree.body if isinstance(n, ast.Assign) and getattr(n.targets[0], "id", "") == "ROUTES")
    return {k.value: set().union(*(keys(x.id, set()) for x in ast.walk(v) if isinstance(x, ast.Name))) for k, v in zip(routes.keys, routes.values)}


def told_to_the_service():
    digests = {"name": "X.t", "statement": "a" * 32, "closure": "c" * 32, "gloss": "e" * 32}
    base = {"participant_id": "lead", "issuer_participant": "lead", "role": "critic", "state": "stopped", "verdict": "stands", "declaration": digests,
            "declarations": [digests], "account_sha256": "a1" * 32, "op": "review_declaration", "owner": True, "commissioner": True}
    numbers = (f"{x}{i:03d}" for x in "AB" for i in range(100, 1000))
    n = 0
    for path, keys in sorted(body_keys().items()):
        for k in sorted(keys - {"commission", "principal", "request_id", "owner"} | {"an argument nobody reads"}):
            for value in sentence(path, k):
                n, cid = n + 1, next(numbers)
                body = {**base, "commission": cid, k: value, "request_id": f"said-{n}"}
                if path == "/commission/open":
                    body = {"text": "A question.", **{x: v for x, v in body.items() if x not in base or x == k}}
                else:
                    service("/commission/open", {"commission": cid, "text": "A question.", "request_id": f"open-{n}"})
                if path == "/decl/reading/record":
                    service("/decl/reading/open", {**base, "commission": cid, "request_id": f"read-{n}"})
                service(path, body)
                changed()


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
    told_to_the_service()
    with contextlib.redirect_stderr(io.StringIO()):
        made = asyncio.run(told_to_every_tool())
    for text in re.findall(r"zqsaid\d{5}7f3a we first tried this", git(CM / "repo", "log", "--all", "-p")):
        kept.setdefault(said[text], "the history of commissions")
    entries = {**SURFACE["services"]["research"], **SURFACE["tools"]}
    extra = {f"{w}: {a}": f for (w, a), f in kept.items() if a not in entries[w].get("keeps", SURFACE["tools"].get(entries[w].get("as"), {}).get("keeps", ()))}
    ok(("/commission/open", "text") in kept, "a sentence that is kept is found")
    ok(not extra, f"of {len(said)} sentences, each in an argument of its own, only those the register says are kept are in a store", extra)
    ok(not made, "a tool that writes nothing makes or changes no file", made)
    ok(not seen, f"no answer to {asked} calls carries a planted marker", seen)
finally:
    proc.terminate()
print(f"\n{P} passed, {F} failed")
sys.exit(1 if F else 0)
