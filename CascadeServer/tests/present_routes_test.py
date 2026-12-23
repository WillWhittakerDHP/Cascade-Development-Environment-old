"""Nothing one commission writes comes back to another as words (OWNER: no historical thinking), tried on every tool.

    python3 CascadeServer/tests/present_routes_test.py      (needs the gateway's requirements and PyYAML)

A synthetic bank, Library, commission store and gateway state. One commission calls every tool that keeps something,
with a planted sentence in each argument in turn, nested ones included and any argument added later too. Then another
commission calls every tool there is, on both transports, with every identifier the first one made. Where a sentence
may be kept is listed below (KEPT_FOR_ITS_OWNER, DESCRIBES); a tool that neither list of tools accounts for fails.
"""
import asyncio
import copy
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
root = Path(tempfile.mkdtemp(prefix="present-routes-"))
MARK = "PLANTED we suspect that the gauge lemma was never worth repairing"
subprocess.run([sys.executable, "-I", "-B", str(REPO / "CascadeLab/bin/cascadelab"), "bank", "init-synthetic", str(root / "bank/wd"),
                "--cases", "80"], check=True, stdout=subprocess.DEVNULL, env={**os.environ, "HOME": str(root)})
(root / "bank/requests").mkdir()
for d in ("code", "library", "memory", "gw/workspaces", "srv/state"):
    (root / d).mkdir(parents=True)
for f in ("bank/cascade_bank_service.py", "library/cascade_library_service.py"):
    shutil.copy(REPO / "CascadeServer" / f, root / "code")
shutil.copy(REPO / "CascadeMemory/consolidation/resolver.py", root / "code/cascade_resolver.py")
ROWS = {n: {"name": n, "digests": {k: (c + str(i)) * 16 for i, k in enumerate(("statement", "closure", "gloss"))}} for n, c in (("T.main", "a"), ("T.other", "b"))}
(root / "resolver.json").write_text(json.dumps({"schema": "CASCADE-RESOLVER-1", "source": {}, "reused": [], "old": {}, "present": {
    n: [["T", "T.lean", *(r["digests"][k] for k in ("statement", "closure", "gloss"))]] for n, r in ROWS.items()}}))
(root / "VERSIONS.json").write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N-r2"}}}}))
ENV = dict(CASCADE_BANK_ROOT=str(root / "bank"), CASCADE_BANK_SOCKET=str(root / "bank.sock"), CASCADE_BANK_LAB=str(REPO / "CascadeLab"),
           CASCADE_LIBRARY_ROOT=str(root / "library"), CASCADE_LIBRARY_SOCKET=str(root / "library.sock"), CASCADE_RESOLVER_TABLE=str(root / "resolver.json"),
           CASCADE_RESEARCH_ROOT=str(root / "memory"), CASCADE_COMMISSIONS_ROOT=str(root / "commissions"), CASCADE_RESEARCH_SOCKET=str(root / "research.sock"), CASCADE_RESEARCH_REMOTE="",
           CASCADE_VERSIONS_JSON=str(root / "VERSIONS.json"), CASCADE_REPO_SNAPSHOT=str(REPO),
           CASCADE_ROOT=str(root / "srv"), CASCADE_GW_STATE=str(root / "gw"), CASCADE_LESSONS_SOCKET=str(root / "none.sock"))
os.environ.update(ENV)
services = [subprocess.Popen([sys.executable, "-I", "-B", str(root / "code" / f)], stdout=subprocess.DEVNULL, stderr=subprocess.STDOUT)
            for f in ("cascade_bank_service.py", "cascade_library_service.py")]
spec = importlib.util.spec_from_file_location("rsvc", REPO / "CascadeServer/research/cascade_research_service.py")
RS = importlib.util.module_from_spec(spec)
spec.loader.exec_module(RS)
RS.init_commissions()
RS.log = lambda *a, **k: None
RS.Handler.log_message = lambda *a, **k: None
threading.Thread(target=RS.Server(RS.SOCK, RS.Handler).serve_forever, daemon=True).start()
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import app as A, candidates as CA, core as C, facts as F  # noqa: E402


class Facts:
    closures = property(lambda self: {r["digests"]["closure"]: [n] for n, r in ROWS.items()})
    get = staticmethod(lambda n: ROWS.get(n))


F.load = lambda *a: (Facts(), None)
SCOPES = ["bank", "experiment", "inspect", "lean", "library", "memory", "source"]          # an investigator's
ME = C.Principal("t1", "oauth:Claude", SCOPES)
A.PRINCIPAL.set(ME)
passed = failed = 0
N = iter(range(10 ** 6))


def ok(cond, name, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + name + (f"  [{str(extra)[:900]}]" if not cond else ""))


class Request:
    method = "POST"

    def __init__(self, op, body):
        self.path_params, self.body = {"op": op}, body

    async def json(self):
        return copy.deepcopy(self.body)


async def call(tool, args, rest=False):
    """(whether it was accepted, everything the caller is told)"""
    try:
        if rest:
            r = await asyncio.wait_for(A.rest(Request(tool, args)), 60)
            return r.status_code == 200, r.body.decode()
        r = await asyncio.wait_for(A.mcp.call_tool(tool, copy.deepcopy(args)), 60)
        return not getattr(r, "is_error", False), json.dumps(getattr(r, "structured_content", None), default=str) + "".join(getattr(c, "text", "") for c in r.content)
    except Exception as e:  # noqa: BLE001 — a refusal is an answer too, and is searched like one
        return False, f"{type(e).__name__}: {e}" + (f" ({e.__cause__!r})" if type(e).__name__ == "UnexpectedToolError" else "")


# ---- which tools there are. A new one has to be put in one of these
OTHERS_STORE = """commission_open commission_amend commission_close commission_stop commission_status participant_issue session_brief
 question_answer""".split()                    # the commissions' own store: commissions_test, commission_binding_test, surface_test
KEEPS = """bank_draw bank_add bank_open bank_note bank_flag bank_retire bank_apply bank_seal bank_answers bank_unseal bank_amend bank_close
 bank_casebook bank_survey library_register review_declaration first_reading sweep_mark""".split()
IN_A_WORKSPACE = """workspace_create ws_create workspace_retire ws_retire workspace_publish publish workspace_sync sync file_write file_edit
 lean_check lean_verify lean_snippet lab python_script python lake beam beam_tools migrate evaluate_expression inspect_proof_goals
 experiment_with_histories library_rebuild library_export atlas_accept inspect_experimental job_cancel""".split()     # its commission's: present_gate_test, workspace tests
READS = """lab_status status lab_usage workspace_list ws_list workspace_status file_read file_list search_theorems decl_lookup existing sweep_candidates
 bank_find bank_exposure bank_status bank_catalogue bank_applications get_active_foundation inspect_definition landscape development
 compare_unfolded trace_dependencies find_related_mathlib_results compare_versions source_list source_read search fetch retrieve_draw
 inspect_sampling_provenance provenance residual_questions opening_leads library_status library_search library_read library_query library_guide
 atlas_info lesson_feedback lesson_invite""".split()
OPS = ("ops_", "release_")
# HTTP addresses that are not tools, by prefix: what each serves
ROUTES = {"/healthz": "alive or not", "/status/": "alerts; the declarations records cite, by name", "/api/v1/": "the tools again", "/ops": "the ops tools",
          "/mcp": "the tools", "/atlas": "the public map: the served edition, a draft page of it, 410 for the rest (atlas_test)",
          "/_lesson/": "a visitor's own lesson", "/.well-known/": "OAuth", "/oauth/": "OAuth", "": "the tools' transport"}
# Every place under the gateway's state directory, and what it holds
STORES = {"workspaces": "records without purpose", "git": "private Git stores", "published": "receipts of a commission's publications", "locks": "", "tokens.json": "",
          "oauth.json": "", "secrets": "", "release-receipts": "engineering", "alerts.json": "", "jobs-active.json": "", "admission-hold.json": "",
          "atlas": "page files", "editions": "made from the corpus", "orientation": "made from the corpus", "opening-leads": "scope and independence",
          "point-of-use": "digests", "populations": "made from Lean", "questions": "generated, keys and states", "sweep": "states", "sync": "digests",
          "handed-on": "slots", "expindex": "removed by step 76"}

# Words that are kept, for the commission that wrote them alone: what an examination asks, claims and answers.
KEPT_FOR_ITS_OWNER = {("bank_draw", "claim"), ("bank_draw", "questions"), ("bank_seal", "claim"), ("bank_answers", "answers"),
                      ("bank_amend", "correction")}
# Words that describe a situation or an outside source, which is what the record is for; anyone may read them.
DESCRIBES = {("bank_add", "case"): {"original", "source_ref"}, ("bank_casebook", "title"): None, ("bank_casebook", "description"): None,
             ("bank_casebook", "sketches"): None,
             ("library_register", "record"): {"title", "authors", "venue", "statement", "authors_framing", "hypotheses", "text", "name",
                                              "locator", "item", "provenance", "license", "license_source", "traditions", "identifiers", "doi",
                                              "content", "note", "basis"}}


def leaves(v, at=()):
    if isinstance(v, dict):
        for k, x in v.items():
            yield from leaves(x, (*at, k))
        yield (*at, "remark"), None                 # a key the record does not have
    elif isinstance(v, list) and v:
        yield from leaves(v[0], (*at, 0))
    else:
        yield at, v


def put(args, at, value):
    out = copy.deepcopy(args)
    x = out
    for k in at[:-1]:
        x = x[k]
    x[at[-1]] = value
    return out


def planted(tool, args, params):
    """This call with the sentence in each argument in turn: those given, those left out, and inside each."""
    for k in params:
        if (tool, k) in KEPT_FOR_ITS_OWNER or DESCRIBES.get((tool, k), 0) is None or k in ("commission", "participant_id", "sealed_by"):
            continue
        yield (k,), {**args, k: MARK}
        yield (k,), {**args, k: [MARK]}
        for at, _ in leaves(args.get(k), (k,)):
            if len(at) > 1 and not any(x in (DESCRIBES.get((tool, k)) or ()) for x in at):
                yield at, put(args, at, MARK)


def strings(root_, *skip):
    return [str(p.relative_to(root_)) for p in root_.rglob("*") if p.is_file() and ".git" not in p.parts and not p.name.startswith(skip or ("\0",))
            and MARK in p.read_text(errors="ignore")]


def origin():
    """A development repository, its mirror, and a host that makes checkouts as plain directories."""
    src, host = root / "origin", root / "host.sh"
    src.mkdir()
    g = lambda *a: subprocess.run(["git", "-C", str(src), "-c", "user.name=F", "-c", "user.email=f@example.invalid", *a], check=True, capture_output=True)  # noqa: E731
    g("init", "-qb", "main")
    (src / "CascadeMemory").mkdir()
    (src / "CascadeMemory/A.lean").write_text("theorem a : True := trivial\n")
    g("add", "-A"); g("commit", "-qm", "one")
    C.MIRROR.parent.mkdir(parents=True)
    subprocess.run(["git", "clone", "-q", "--bare", str(src), str(C.MIRROR)], check=True)
    for d in (C.WS_ROOT, C.STATE / "git"):
        d.mkdir(parents=True, exist_ok=True)
    host.write_text(f'set -eu\ncase "$1" in\nws-create*) mkdir -p "{C.WS_ROOT}/$2/repo";;\nws-retire) mv "{C.WS_ROOT}/$2" "{C.WS_ROOT}/retired-$2";;\nesac\n')
    C.JOB_CMD, C.REPO_URL = ["sh", str(host)], str(src)
    C.ordinary_build_name = lambda *a: "ordinary"
    C.foundation_identity = lambda *a: {"status": "verified-build", "release": "1.0.0", "build_id": "local", "toolchain": {"elan": "local"}}

    def push(ws, branch, head="HEAD"):
        subprocess.run(["git", f"--git-dir={C.ws_gitdir(ws)}", "push", "-q", str(src), f"{head}:refs/heads/{branch}"], check=True)
        return {"pushed": True}
    C.push_branch = push


async def work_in_a_workspace(names, tools, draw):
    """What one commission writes with the file and publishing tools is its own while it is open, and engineering's after."""
    origin()
    one, two, rel = {"commission": "B9-A01", "participant_id": "lead"}, {"commission": "B9-A02", "participant_id": "lead"}, "COMMISSIONS/B9-A01/Own.lean"
    said, ws = "PLANTED we wrote this beside the Lean", "cascade-research"
    done, r = await call("workspace_create", {**one, "workspace": ws})
    ok(done, "a commission makes a workspace", r)
    done, r = await call("file_write", {**one, "workspace": ws, "path": rel, "content": f"/-- {said} -/\ntheorem own : True := trivial\n"})
    ok(done, "writes in it", r)
    done, r = await call("file_edit", {**one, "workspace": ws, "path": rel, "edits": [{"old_text": "trivial", "new_text": f"trivial -- {said}"}]})
    ok(done, "edits it", r)
    done, r = await call("workspace_publish", {**one, "workspace": ws})
    published = list((root / "gw/published").glob("*.json"))
    ok(done and len(published) == 1, "and publishes it", r)
    head = published[0].stem
    own = [("file_read", {"workspace": ws, "path": rel}), ("source_read", {"path": rel, "source": "exp:" + head}), ("retrieve_draw", {"request_id": draw}),
           ("inspect_sampling_provenance", {"batch_or_request_id": draw}), ("workspace_status", {"workspace": ws}), ("workspace_list", {})]
    for tool, args in own:
        done, r = await call(tool, {**args, **one})
        ok(done and (tool not in ("file_read", "source_read") or said in r), f"{tool}: it reads its own", r)
    values = {"workspace": [ws], "path": [rel, "", "../" + ws + "/repo/" + rel], "source": ["exp:" + head, "exp:" + head[:9]], "population": ["workspace:" + ws, "revision:" + head],
              "base": [head, "lab/b9-a01"], "name": ["own"], "query": ["own"], "a": ["own"], "b": ["own"], "files": [[rel]], "code": ["#check own"], "module_or_path": [rel], "id": ["src:" + rel],
              "content": ["x"], "edits": [[{"old_text": "theorem", "new_text": "lemma"}]], "branch": ["lab/b9-a01"], "op": ["hover"], "expression": ["own"], "script": ["x"], "declaration": ["own"], "line": [1], "column": [1]}
    leaked, touched, tried = [], [], 0
    before = C.read_file(ws, rel)
    for tool in sorted({*IN_A_WORKSPACE, *READS} & names - {"job_cancel"}):
        t = tools.get(tool)
        params = list(t.input_schema.get("properties", {})) if t else ["workspace", "path", "source", "population", "base", "name", "files"]
        for who in ({}, two, {"commission": "B9-A01"}, {"commission": "B9-A01", "participant_id": "critic-9"}, {"commission": "B9-A02", "participant_id": "critic-9"}):
            for i in range(3):
                args = {k: values[k][i % len(values[k])] for k in params if k in values}
                if not {"workspace", "source", "population", "base"} & set(args):
                    continue
                if tool in ("workspace_create", "ws_create"):
                    args["workspace"] = "cascade-research-2"
                for rest in {t is None, tool in A.REST}:
                    done, r = await call(tool, {**args, **who}, rest)
                    tried += 1
                    if said in r:
                        leaked.append((tool, args, who, r[:300]))
                    if "banker-1" in r:
                        leaked.append((tool, who, "names a participant", r[:300]))
    ok(tried > 200 and not leaked, f"no tool gave it to another commission, to none, or to an id that was not issued ({tried} calls)", leaked[:3])
    ok(C.read_file(ws, rel) == before, "nor changed it")
    for who in ({}, {"participant_id": "critic-9"}):
        done, r = await call("commission_status", {"commission": "B9-A01", **who})
        ok(done and "banker-1" not in r and "participants" not in r, "commission_status names no participant to a caller that gave none", r)
    done, r = await call("commission_status", one)
    ok(done and "banker-1" in r, "and does to one that did", r)
    done, r = await call("commission_stop", {**one, "reason": "done"}, rest=True)
    if not done:
        done, r = await call("commission_stop", one, rest=True)
    ok(done, "the commission is stopped", r)
    for tool, args in own + [("search_theorems", {"query": "own", "population": "workspace:" + ws}), ("workspace_create", {"workspace": "cascade-research-2", "base": head})]:
        for who in (one, two, {}):
            if (tool, who) in (("workspace_list", two), ("workspace_list", {})):
                continue
            done, r = await call(tool, {**args, **who})
            ok(not done and said not in r, f"{tool}: a stopped commission's is refused to {who.get('commission', 'a call that names none')}", r)
    token = A.PRINCIPAL.set(C.Principal("t2", "engineering", [*SCOPES, "ops"]))
    for tool, args in own[:1] + own[3:]:
        done, r = await call(tool, {**args, **one})
        ok(done, f"{tool}: engineering still reads it", r)
    A.PRINCIPAL.reset(token)


async def main():
    tools = {t.name: t for t in await A.mcp.list_tools()}
    names = {*tools, *A.REST}
    known = {*OTHERS_STORE, *KEEPS, *IN_A_WORKSPACE, *READS}
    ok(not (new := sorted(n for n in names if n not in known and not n.startswith(OPS))), "every tool is accounted for in this test", new)
    def paths(routes, at=""):
        for x in routes:
            here = at + getattr(x, "path", "")
            yield from paths(x.routes, here) if getattr(x, "routes", None) else [here]
    ok(not (new := sorted({p for p in paths(A.inner.routes) if not any(k and p.startswith(k) for k in ROUTES) and p not in ("", "/")})),
       "every HTTP address is accounted for", new)
    src = "\n".join(p.read_text() for p in (REPO / "CascadeServer/gateway/cascade_gateway").glob("*.py"))
    used = {x.split("/")[0] for x in re.findall(r'\bSTATE / "([^"]+)"', src)}
    ok(len(used) > 15 and not (used - set(STORES)), "and every store under the gateway's state", used - set(STORES))
    for cid in ("B9-A01", "B9-A02"):
        done, r = await call("commission_open", {"commission": cid, "text": "# Synthetic"}, rest=True)
        assert done, r
    critic = json.loads((await call("participant_issue", {"commission": "B9-A02", "role": "critic", "purpose": ""}, rest=True))[1])["result"]["participant_id"]
    CASES = json.loads(next(p for p in (root / "bank/wd").rglob("*.json") if '"cases"' in p.read_text()[:4000]).read_text())["cases"]
    dg = lambda n="T.main": {"name": n, **ROWS[n]["digests"]}  # noqa: E731
    mine = {"commission": "B9-A01", "participant_id": "lead"}
    drawn_ids = []

    def rid():
        return f"planted-{next(N):05d}"

    async def do(tool, **args):
        done, r = await call(tool, {**mine, **args}, rest=tool in A.REST)
        assert done, (tool, r)
        r = json.loads(r)
        return r.get("result", r)

    # ---- what the first commission legitimately keeps, words of its own among it
    blind = json.loads((await call("participant_issue", {"commission": "B9-A01", "role": "banker", "purpose": ""}, rest=True))[1])["result"]["participant_id"]
    d1, d2, seal_draw = rid(), rid(), rid()
    drawn = await do("bank_draw", families=2, request_id=d1, claim=MARK, questions=[MARK + "?"], kind="evaluation")
    await do("bank_close", batch=d1, outcome="completed")
    done, r = await call("bank_seal", {"commission": "B9-A01", "sealed_by": "lead", "claim": MARK, "request_id": rid()}, rest=True)
    assert done, r
    seal = json.loads(r)["result"]["seal_id"]
    await do("bank_draw", families=1, request_id=seal_draw, seal_id=seal, participant_id=blind)
    await do("bank_answers", request_id=seal_draw, answers={"q1": MARK}, participant_id=blind)
    await do("bank_amend", request_id=seal_draw, correction={"question": "q1", "answer": MARK}, participant_id=blind)
    await do("bank_unseal", seal_id=seal, request_id=seal_draw)
    await do("bank_close", batch=seal_draw, outcome="completed", participant_id=blind)
    drawn_ids += [d1, seal_draw]
    used = {f for x in (drawn,) for f in x["provenance"]["families"]}
    free = iter([c for c in CASES if c["family"] not in used][::-1])
    case = next(free)
    await do("bank_open", case_id=case["id"], reason="examination", request_id=rid())
    words = case["original"].split(".")[0][:120]
    src = await do("library_register", record_type="source", record={"kind": "paper", "title": "T", "authors": ["A"],
                   "access": {"provenance": "p", "license": "CC-BY"}})
    (root / "gw/sweep").mkdir()
    CA.LEDGER.write_text(json.dumps({"fp1": {"state": "new", "kind": "duplicate", "first_seen": "r", "marks": []}}))

    # ---- every tool that keeps something, the sentence in each argument in turn
    valid = {
        "bank_draw": lambda: dict(mine, families=1, request_id=rid()),
        "bank_add": lambda: dict(mine, request_id=rid(), case={"original": "A meter reads five. What does that settle?", "domains": ["metrology"], "source_ref": "none (constructed)"}),
        "bank_open": lambda: dict(mine, case_id=case["id"], reason="examination", request_id=rid()),
        "bank_note": lambda: dict(mine, case_id=case["id"], use="application", reference="T.main", request_id=rid()),
        "bank_flag": lambda: dict(mine, case_id=case["id"], problem="wording", field="original", reference="T.main", request_id=rid()),
        "bank_retire": lambda: dict(mine, case_id="no-such-case", reason="duplicate", request_id=rid()),
        "bank_apply": lambda: dict(mine, case_id=case["id"], request_id=rid(), concludes=True, evidence=[d1], relation="application",
                                   declarations=[{"declaration": "T.main", "premises": [{"premise": "oneSource g", "evidence": words}]}], outstanding=["calibrated g"]),
        "bank_seal": lambda: {"commission": "B9-A01", "sealed_by": "lead", "claim": "c", "request_id": rid()},
        "bank_answers": lambda: dict(mine, request_id=d1, answers={"q1": "a"}),
        "bank_unseal": lambda: dict(mine, seal_id=seal, request_id=seal_draw),
        "bank_amend": lambda: dict(mine, request_id=seal_draw, correction={"question": "q1", "answer": "b"}),
        "bank_close": lambda: dict(mine, batch=d1, outcome="completed"),
        "bank_casebook": lambda: dict(mine, action="define", casebook=f"cb-{next(N)}", title="Gauges", description="Readings of gauges.", request_id=rid()),
        "bank_survey": lambda: dict(mine, action="start", survey=f"sv-{next(N)}"),
        "review_declaration": lambda: dict(mine, declarations=[dg()], verdict="narrowed", scope=["readOnce g"], grounds=[{"kind": "declaration", "name": "T.other"}], request_id=rid()),
        "first_reading": lambda: dict(mine, declaration="T.main", account="An account."),
        "sweep_mark": lambda: dict(mine, fingerprint="fp1", state="rejected"),
        "library_register": lambda: dict(mine, record_type="source", record={"kind": "paper", "title": "T2", "authors": ["A"], "access": {"provenance": "p", "license": "CC-BY"}}),
    }
    ok(set(valid) == set(KEEPS), "each of them has a valid call here", set(valid) ^ set(KEEPS))
    records = {
        "card": {"source": src["id"], "locator": {"page": 1}, "item": "definition", "name": "D", "statement": "S.", "hypotheses": []},
        "bridge": {"kind": "correspondence", "endpoints": [{"ref": "cascade:T.main", "revision": "1.0.0"}, {"ref": "cascade:T.other", "revision": "1.0.0"}],
                   "declarations": ["T.main"]},
        "formalization": {"renders": [], "declarations": ["T.main"], "fidelity": {"deviations": ["C = Type"], "conventions": []}},
        "review": {"formalization": "FRM-0001", "revision": "x", "scope": [], "verdict": "unfaithful", "declarations_compared": ["T.main"], "differs": ["C = Type"]},
        "assessment": {"bridge": "BRG-0001", "endpoint_revisions": {}, "claim_revision": "x", "judgment": "narrowed", "evidence_lean": ["a.lean:x"], "scope_change": ["n = 0"]},
    }
    calls = [(t, f) for t, f in valid.items()] + [("library_register", lambda k=k, v=v: dict(mine, record_type=k, record=copy.deepcopy(v))) for k, v in records.items()]
    good, tried = [], 0
    for tool, fresh in calls:
        params = list((tools[tool].input_schema if hasattr(tools[tool], "input_schema") else tools[tool].inputSchema)["properties"])
        done, r = await call(tool, fresh())
        if done:
            good.append(tool)
        for at, _ in list(planted(tool, fresh(), params)):
            for rest in (False, True):
                args = dict(next(a for p, a in planted(tool, fresh(), params) if p == at))
                tried += 1
                await call(tool, args, rest)
    ok(tried > 250, "each argument was tried on both transports", tried)
    ok({"bank_open", "bank_note", "bank_flag", "bank_apply", "review_declaration", "library_register", "bank_casebook", "bank_add"} <= set(good),
       "and the same calls without the sentence are accepted", sorted(set(valid) - set(good)))
    # what earlier versions kept, put straight into the stores
    (root / "gw/workspaces/theirs.json").write_text(json.dumps({"ws": "theirs", "kind": "research", "commission": "B9-A01", "branch": "lab/" + MARK, "purpose": MARK}))
    led = json.loads(CA.LEDGER.read_text()); led["fp1"]["marks"].append({"state": "examined", "by": "x", "at": "t", "note": MARK}); CA.LEDGER.write_text(json.dumps(led))
    LB = root / "library/records"
    (LB / "question").mkdir(exist_ok=True)
    (LB / "question/OQ-0001.json").write_text(json.dumps({"id": "OQ-0001", "type": "question", "question": MARK, "status": "open", "concerns": []}))
    doc = json.loads((LB / f"source/{src['id']}.json").read_text()); (LB / f"source/{src['id']}.json").write_text(json.dumps(dict(doc, notes=MARK, stance=MARK)))
    ok(any(MARK in p.read_text(errors="ignore") for p in (root / "bank/wd").rglob("*") if p.is_file()), "control: the bank does hold the first commission's claim, questions and answers")

    # ---- another commission, every tool, everything it can name
    theirs = [None, "B9-A02"]
    LBIDS = [p.stem for p in LB.rglob("*.json")]
    ids = {"case_id": [case["id"]], "ids": [[case["id"], case["family"]], LBIDS, ["OQ-0001"]], "request_id": drawn_ids, "batch_or_request_id": drawn_ids, "batch": drawn_ids,
           "declaration": ["T.main"], "name": ["T.main"], "a": ["T.main"], "b": ["T.other"], "query": ["PLANTED", "gauge"], "topic": ["PLANTED gauge"],
           "workspace": ["theirs"], "path": ["", "RESEARCH", "COMMISSIONS/B9-A01/RETURN.md"], "source": ["exp:" + "1" * 40, src["id"]], "id": ["decl:T.main", "src:RESEARCH/README.md"],
           "module_or_path": ["T"], "key": ["Q-" + "0" * 16], "population": ["workspace:theirs", "revision:" + "1" * 40], "state": ["all"], "record_type": ["source", "question", "bridge"],
           "view": ["full"], "full": [True], "read": [True], "report": [True], "survey": ["sv-0"], "purpose": [""], "sources": [["exp:" + "1" * 40]], "files": [["A.lean"]],
           "pattern": ["PLANTED"], "seed": ["T.main"], "lesson": ["l"], "days": [30]}
    told, leaked, reached = 0, [], set()
    for tool in sorted(n for n in names if n in READS):
        t = tools.get(tool)
        if t is not None:
            schema = getattr(t, "input_schema", None) or t.inputSchema
            params, required = list(schema.get("properties", {})), set(schema.get("required", ()))
        else:
            ps = A.pyinspect.signature(A.REST[tool][0]).parameters.values()
            params, required = [p.name for p in ps if p.kind != p.VAR_KEYWORD], {p.name for p in ps if p.default is p.empty and p.kind != p.VAR_KEYWORD}
        for com in theirs:
            who = {k: v for k, v in (("commission", com), ("participant_id", "lead" if com else None)) if v and (k in params or t is None)}
            base = {k: ids[k][0] for k in required - {"commission", "participant_id"} if k in ids}
            if missing := required - set(base) - {"commission", "participant_id"}:
                ok(False, f"{tool}: this test has a value for each argument it needs", missing)
                break
            for args in [base, *({**base, k: v} for k in params if k in ids for v in ids[k])]:
                for rest in {t is None, tool in A.REST}:
                    done, r = await call(tool, {**args, **who}, rest)
                    told += 1
                    if done:
                        reached.add(tool)
                    if "PLANTED we" in r.replace(json.dumps(args.get("query", "")), ""):
                        leaked.append((tool, args, com, r[max(0, r.index("PLANTED we") - 200):][:260]))
    ok(told > 150, "another commission called every reading tool", told)
    ok(not leaked, "and none returned a sentence of the first one", leaked[:3])
    must = {"bank_exposure", "bank_catalogue", "bank_find", "bank_applications", "inspect_sampling_provenance", "library_query", "library_search", "lab_usage",
            "sweep_candidates", "workspace_list"}
    ok(must <= reached, "the stores it reads did answer it", must - reached)
    done, r = await call("retrieve_draw", {"request_id": d1, "commission": "B9-A02", "participant_id": "lead"})
    ok(not done, "another commission's packet is refused", r)
    done, r = await call("retrieve_draw", {"request_id": d1, "commission": "B9-A01", "participant_id": "lead"})
    ok(done and drawn["provenance"]["families"][0] in r, "the drawing commission still reads its own", r)
    done, r = await call("inspect_sampling_provenance", {"batch_or_request_id": seal_draw, "commission": "B9-A02", "participant_id": "lead"})
    ok(done and '"select"' in r and "answers" in r, "and anyone sees that and how a draw was made", r)

    # ---- where the sentence lies on disk: the places that keep it for its owner, and what was put there as old data
    held = [f for f in strings(root) if not f.startswith(("bank/wd/", "bank/requests/", "bank/packets/"))]
    planted_here = {"gw/workspaces/theirs.json", "gw/sweep/ledger.json", "library/records/question/OQ-0001.json", f"library/records/source/{src['id']}.json"}
    ok(not (stray := [f for f in held if f not in planted_here and "/requests/" not in f]), "no other store, log or cache holds it", stray)
    ok(critic, "setup")
    await work_in_a_workspace(names, tools, d1)


try:
    for _ in range(100):
        if (root / "bank.sock").exists() and (root / "library.sock").exists():
            break
        time.sleep(0.1)
    asyncio.run(main())
finally:
    for p in services:
        p.terminate()
    if not failed:
        shutil.rmtree(root, ignore_errors=True)
print(f"\n{passed} passed, {failed} failed")
sys.exit(bool(failed))
