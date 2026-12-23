# Local test of the CascadeLibrary service (no root needed): python3 library_service_test.py ../library/cascade_library_service.py
import json, os, socket, subprocess, sys, time, tempfile
import shutil
root = tempfile.mkdtemp(); sock = root + "/l.sock"
table = root + "/resolver.json"
code = root + "/code"; os.makedirs(code)          # as deploy step 66 installs it: the resolver's reader beside the service
here = os.path.dirname(os.path.abspath(__file__))
shutil.copy(sys.argv[1], code + "/cascade_library_service.py")
shutil.copy(os.path.join(here, "../../CascadeMemory/consolidation/resolver.py"), code + "/cascade_resolver.py")
def serve_table(digest="d" * 32, name="Cascade.New.fact"):
    row = ["CascadeMemory.New", "CascadeMemory/New.lean", digest, "c" * 32, None]
    json.dump({"schema": "CASCADE-RESOLVER-1", "source": {}, "reused": [], "present": {name: [row]},
               "old": {n: [["Old", name, "CascadeMemory.New", "identity", ["r1"]]]
                       for n in ("Old.fact", "Cascade.New.fact") if n != name}}, open(table + ".t", "w"))
    os.replace(table + ".t", table)
serve_table()
env = dict(os.environ, CASCADE_LIBRARY_ROOT=root, CASCADE_LIBRARY_SOCKET=sock, CASCADE_RESOLVER_TABLE=table)
svc = subprocess.Popen([sys.executable, "-I", "-B", code + "/cascade_library_service.py"], env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
for _ in range(50):
    if os.path.exists(sock): break
    time.sleep(0.1)
OWNER = {"principal": "admin:will", "scopes": ["admin"], "owner": True}
INV = {"principal": "oauth:Claude", "scopes": ["library", "inspect"], "owner": False}
OTHER = {"principal": "x", "scopes": ["inspect"], "owner": False}
def call(path, body=None, who=INV, method="POST"):
    b = dict(body or {}, _caller=who); raw = json.dumps(b).encode()
    s = socket.socket(socket.AF_UNIX); s.connect(sock)
    s.sendall(f"{method} {path} HTTP/1.1\r\nHost: l\r\nContent-Length: {len(raw)}\r\nConnection: close\r\n\r\n".encode() + raw)
    d = b""
    while (c := s.recv(65536)): d += c
    head, _, payload = d.partition(b"\r\n\r\n"); return int(head.split()[1]), json.loads(payload)
P = F = 0
def check(cond, name, extra=""):
    global P, F
    if cond: P += 1; print("PASS", name)
    else: F += 1; print("FAIL", name, extra)
def cr(bid):
    return call("/query", {"ids": [bid]})[1]["records"][0]["derived"]["claim_revision"]
def reg(t, rec, part="lead", who=INV, id=None, rid=None, com="B3-A14", binding=True):
    # the gateway passes the commission binding it checked (design #79 step 3): commission, participant, role
    role = part if part in ("lead", "owner") else part.rsplit("-", 1)[0]
    b = {"record_type": t, "record": rec, "participant_id": part, "id": id, "request_id": rid}
    if binding:
        b["_binding"] = {"commission": com, "participant_id": part, "role": role}
    return call("/register", b, who)

src = {"kind": "paper", "title": "Universal coalgebra: a theory of systems", "authors": ["J.J.M.M. Rutten"], "year": 2000, "identifiers": {"doi": "10.1016/S0304-3975(00)00056-6"},
       "traditions": ["coalgebra-bisimulation"], 
       "access": {"provenance": "CWI institutional repository, final version", "license": "publisher copyright; author-deposited final version",
                  "license_source": "https://ir.cwi.nl/pub/48"}}
c, r = reg("source", src); check(c == 200 and r["id"] == "SRC-0001", "register source", r)
check(r["record"]["access"]["delivery"]["passages"] == "owner" and r["record"]["access"]["holding"] == "record-only", "defaults: owner-only passages, record-only")
c, r = reg("source", dict(src, access=dict(src["access"], delivery={"passages": "any-authenticated"}))); check(c == 400, "investigator cannot set delivery inside a source", r)
c, r = reg("source", src, rid="req-abcdef1"); c2, r2 = reg("source", src, rid="req-abcdef1")
check(r2.get("replayed") and r2["id"] == r["id"], "idempotent request id")
c, r = reg("source", dict(src, title="other"), rid="req-abcdef1"); check(c == 409, "reused request id with different params refused")

# hold a text (owner ingest) -- text file with distinctive sentences
txt = ("Page one. A bisimulation between two systems is a relation that is itself the carrier of a system such that both projections are homomorphisms of systems.\f"
       "Page two. Every system has a largest bisimulation which is an equivalence relation called bisimilarity on its states.")
open(root + "/inbox/f.bin", "w").write(txt)
c, r = call("/ingest", {"source": "SRC-0001", "filename": "f.bin"}, INV); check(c == 403, "investigator cannot ingest")
c, r = call("/ingest", {"source": "SRC-0001", "filename": "f.bin"}, OWNER); check(c == 200 and r["pages"] == 2, "owner ingests text", r)
c, r = call("/read", {"source": "SRC-0001", "first_page": 1}, INV); check(c == 403, "owner-only delivery: investigator cannot read", r)
c, r = call("/read", {"source": "SRC-0001", "first_page": 1}, OWNER); check(c == 200 and "bisimulation" in r["pages"][0]["text"], "owner can read")
c, r = call("/search", {"query": "largest bisimulation"}, INV)
check(c == 200 and r["texts"] and r["texts"][0]["snippets"] is None and r["texts"][0]["pages"] == [2], "search shows matching pages but no snippet text", r)
c, r = reg("delivery", {"source": "SRC-0001", "passages": "commissioned-investigators", "snippets": "none", "basis": "test"}); check(c == 403, "investigator cannot set delivery")
c, r = reg("delivery", {"source": "SRC-0001", "passages": "commissioned-investigators", "snippets": "none", "basis": "author-deposited version; consultation only"}, part="owner", who=OWNER)
check(c == 200, "owner sets delivery", r)
c, r = call("/read", {"source": "SRC-0001", "first_page": 2}, INV); check(c == 200, "investigator reads after owner widens passages")
c, r = call("/read", {"source": "SRC-0001", "first_page": 2}, OTHER); check(c == 403, "token without library scope cannot read commissioned-investigators text")
c, r = call("/search", {"query": "largest bisimulation"}, INV); check(r["texts"][0]["snippets"] is None, "snippets still withheld (snippets=none)")
reg("delivery", {"source": "SRC-0001", "passages": "commissioned-investigators", "snippets": "same-as-passages", "basis": "b"}, part="owner", who=OWNER)
c, r = call("/search", {"query": "largest bisimulation"}, INV); check(r["texts"][0]["snippets"] and "largest" in r["texts"][0]["snippets"][0]["text"], "snippets once allowed")

# cards: reproduction check
card = {"source": "SRC-0001", "locator": "§5, Def. 5.1, p. 31", "item": "definition", "name": "bisimulation",
        "statement": "A bisimulation between two systems is a relation that is itself the carrier of a system such that both projections are homomorphisms of systems."}
c, r = reg("card", card); check(c == 400 and "verbatim" in r["error"], "verbatim card refused (R3)", r)
c, r = reg("card", dict(card, quotations=[{"text": card["statement"], "locator": "p. 31", "justification": "exact-wording"}]))
check(c == 200, "same text accepted as a justified quotation", r)
card2 = dict(card, statement="R ⊆ S×T is a bisimulation when R carries a coalgebra structure making both projections coalgebra homomorphisms.")
c, r = reg("card", card2); check(c == 200 and r["id"] == "CARD-0002", "restated card accepted")
c, r = reg("card", dict(card2, name="bisimilarity", item="theorem", locator="Thm 5.7", statement="Bisimilarity, the union of all bisimulations, is the greatest bisimulation and an equivalence."))
# formalization + review rules
frm = {"renders": ["CARD-0002", "CARD-0003"], "lean": {"path": "companion/Coalgebra/Bisim.lean", "revision": "aaa111a", "namespace": "CascadeCompanion.Coalgebra"},
       "fidelity": {"headline_results": ["CARD-0003"], "deviations": ["C = Type"]}}
c, r = reg("formalization", frm, part="formalizer-1"); check(c == 200 and r["id"] == "FRM-0001", "register formalization", r)
rv = {"formalization": "FRM-0001", "revision": "aaa111a", "scope": ["CARD-0002"], "verdict": "faithful",
      "declarations_compared": ["CascadeCompanion.Coalgebra.IsBisimulation"]}
c, r = reg("review", rv, part="formalizer-1"); check(c == 403, "author cannot review own formalization")
c, r = reg("review", dict(rv, scope=["CARD-0001"]), part="critic-1"); check(c == 400, "review scope must be rendered cards")
c, r = reg("review", dict(rv, revision="old"), part="critic-1"); check(c == 409, "review of a non-current revision refused")
c, r = reg("review", rv, part="critic-1"); check(c == 200, "scoped review accepted", r)
c, r = call("/query", {"ids": ["FRM-0001"]}); d = r["records"][0]["derived"]
check(d["cards_reviewed_at_current_revision"] == ["CARD-0002"] and d["cards_not_reviewed"] == ["CARD-0003"], "derived: scope honoured", d)
c, r = reg("formalization", dict(frm, lean=dict(frm["lean"], revision="bbb222b")), part="formalizer-1", id="FRM-0001")
c, r = call("/query", {"ids": ["FRM-0001"]}); d = r["records"][0]["derived"]
check(d["valid_reviews"] == 0 and d["void_reviews"] == 1, "review void once revision moves", d)
c, r = call("/query", {"lacking_review": True}); check(r["count"] == 1, "lacking_review query")
# role rules (design #79): authorship is commission + participant; anyone who wrote the formalization is its author
c, r = reg("review", dict(rv, revision="bbb222b"), part="formalizer-1", com="B3-A15")
check(c == 200, "formalizer-1 of another commission is another participant and may review", r)
c, r = reg("formalization", dict(frm, lean=dict(frm["lean"], revision="ccc333c")), part="critic-3", id="FRM-0001")
c, r = reg("review", dict(rv, revision="ccc333c"), part="critic-3")
check(c == 403 and "critic-3 of B3-A14" in r.get("error", ""), "a critic who updated the formalization can't review it", r)
c, r = reg("review", dict(rv, revision="ccc333c"), part="critic-3", com="B3-A16")
check(c == 200, "the same label from another commission may", r)
c, r = reg("card", card2, binding=False)
check(c == 403 and "binding" in r.get("error", ""), "a write without the gateway's commission binding is refused", r)
# bridges
br = {"kind": "obstruction", "endpoints": [{"ref": "FRM-0001", "revision": "bbb222b"}, {"ref": "CASCADE", "revision": {"math_version": "1.0.0", "commit": "v1.0.0"}}],
      "lean": {"path": "bridges/X.lean", "main_theorems": ["main"]}}
c, r = reg("bridge", br); check(c == 400 and "translation_class" in r["error"], "obstruction needs S", r)
c, r = reg("bridge", dict(br, obstruction={"translation_class": "CommutesWith refine", "property": "PreservesBisimilarity"})); check(c == 200, "obstruction with S and P", r)
c, r = reg("bridge", dict(br, kind="correspondence", endpoints=[br["endpoints"][0]])); check(c == 400, "two pinned endpoints required")
c, r = reg("bridge", dict(br, kind="correspondence", endpoints=[{"ref": "FRM-0001", "revision": "bbb222b"}, {"ref": "FRM-0001", "revision": "ccc333c"}], obstruction=None, status="reviewed")); check(c == 403, "investigator cannot self-promote to reviewed")
c, r = reg("bridge", dict(br, kind="correspondence", endpoints=[{"ref": "FRM-0001", "revision": "bbb222b"}, {"ref": "FRM-0001", "revision": "ccc333c"}], obstruction=None)); check(c == 200 and r["id"] == "BRG-0002", "external-external bridge, both pinned")
c, r = reg("assessment", {"bridge": "BRG-0001", "endpoint_revisions": ["bbb222b", "v1.0.0"], "claim_revision": cr("BRG-0001"), "judgment": "survived"}); check(c == 400, "survived needs Lean evidence")
c, r = reg("assessment", {"bridge": "BRG-0001", "endpoint_revisions": ["bbb222b", "v1.0.0"], "claim_revision": cr("BRG-0001"), "judgment": "narrowed", "evidence_lean": ["bridges/X.lean:t"]}); check(c == 400, "narrowed needs scope_change")
c, r = reg("assessment", {"bridge": "BRG-0001", "endpoint_revisions": ["bbb222b", "v1.0.0"], "claim_revision": cr("BRG-0001"), "judgment": "survived", "evidence_lean": ["bridges/X.lean:main"]}, part="librarian-1")
check(c == 403 and "librarian" in r.get("error", ""), "a librarian can't assess a bridge", r)
c, r = reg("assessment", {"bridge": "BRG-0001", "endpoint_revisions": ["bbb222b", "v1.0.0"], "claim_revision": cr("BRG-0001"), "judgment": "survived", "evidence_lean": ["bridges/X.lean:main"]}); check(c == 200 and r["event"]["commission"] == "B3-A14", "assessment recorded, with its commission", r)

c, r = call("/record_build", {"record": "BRG-0001", "environment": {"commit": "ddd", "build_id": "1.0.0+lean4.35.0"}, "result": "failed", "participant_id": "t"})
check(c == 200 and r["event"]["result"] == "failed", "build event recorded")
c, r = call("/query", {"record_type": "bridge", "unassessed": True}); check(r["count"] == 1 and r["records"][0]["id"] == "BRG-0001", "no verdict on the current pins (its assessment names the CASCADE pin differently) -> unassessed", r["records"][0]["status"] if r["records"] else r)
check(r["records"][0]["status"] == "unchecked", "build did not change status")
# assessment of an OLD revision must not clear 'unassessed' for a newer pinned revision
c, r = reg("bridge", dict(br, kind="correspondence", obstruction=None,
                          endpoints=[{"ref": "FRM-0001", "revision": "bbbbbbb"}, {"ref": "CASCADE", "revision": {"math_version": "1.0.0", "commit": "v1.0.0"}}]))
nb = r["id"]
call("/record_build", {"record": nb, "environment": {"commit": "eee", "build_id": "1.0.0+lean4.35.0"}, "result": "compiled", "participant_id": "t"})
c, r = reg("assessment", {"bridge": nb, "claim_revision": cr(nb), "endpoint_revisions": ["aaaaaaa", {"math_version": "1.0.0", "commit": "v1.0.0"}], "judgment": "survived", "evidence_lean": ["bridges/X.lean:main"]})
check(c == 200 and r["event"]["about_current_revisions"] is False, "assessment of an old revision is accepted but marked not current", r)
c, r = call("/query", {"ids": [nb]}); d = r["records"][0]["derived"]
check(d["unassessed_at_current_revisions"] is True and d["stale_assessments"] == 1 and d["latest_assessment_at_current_revisions"] is None,
      "old-revision assessment does not clear 'unassessed' for the current revision", d)
c, r = reg("assessment", {"bridge": nb, "claim_revision": cr(nb), "endpoint_revisions": ["bbbbbbb", {"math_version": "1.0.0", "commit": "v1.0.0"}], "judgment": "survived", "evidence_lean": ["bridges/X.lean:main"]})
c, r = call("/query", {"ids": [nb]}); d = r["records"][0]["derived"]
check(r["records"][0]["events"][-1]["about_current_revisions"] is True and d["unassessed_at_current_revisions"] is False,
      "assessment of the current revisions clears 'unassessed'", d)
c, r = reg("bridge", dict(br, kind="correspondence", obstruction=None,
                          endpoints=[{"ref": "FRM-0001", "revision": "ccccccc"}, {"ref": "CASCADE", "revision": {"math_version": "1.0.0", "commit": "v1.0.0"}}]), id=nb)
c, r = call("/query", {"ids": [nb]}); d = r["records"][0]["derived"]
check(d["unassessed_at_current_revisions"] is True, "re-pinning an endpoint makes the bridge unassessed again", d)
# a verdict belongs to the claim and code examined, not only to the endpoint pins (handoff after #102)
EP = [{"ref": "FRM-0001", "revision": "ddddddd"}, {"ref": "CASCADE", "revision": {"math_version": "1.0.0", "commit": "v1.0.0"}}]
EPR = ["ddddddd", {"math_version": "1.0.0", "commit": "v1.0.0"}]
B1 = {"kind": "correspondence", "endpoints": EP, 
      "lean": {"path": "bridges/Agree.lean", "revision": "1111111", "main_theorems": ["agree_finite"]}}
def st(bid):
    c, r = call("/query", {"ids": [bid]}); return r["records"][0]["derived"]
def assess(bid, claim, judgment="survived"):
    return reg("assessment", {"bridge": bid, "endpoint_revisions": EPR, "claim_revision": claim, "judgment": judgment,
                              "evidence_lean": ["bridges/Agree.lean:agree_finite"]})
def unassessed_ids():
    c, q = call("/query", {"record_type": "bridge", "unassessed": True})
    c, stt = call("/status", method="GET")
    return {x["id"] for x in q["records"]}, stt["unassessed_bridges"], q["count"]
c, r = reg("bridge", B1); bk = r["id"]
call("/record_build", {"record": bk, "environment": {"commit": "1111111", "build_id": "1.0.0+lean4.35.0"}, "result": "compiled", "participant_id": "t"})
k1 = cr(bk)
c, r = reg("assessment", {"bridge": bk, "endpoint_revisions": EPR, "judgment": "survived", "evidence_lean": ["a:b"]})
check(c == 400 and "claim_revision" in r["error"] and k1 in r["error"], "an assessment must name the claim revision it examined", r)
c, r = assess(bk, "c-000000000000"); check(c == 400 and "not a revision" in r["error"], "an unknown claim revision is refused", r)
c, r = assess(bk, k1); d = st(bk)
check(c == 200 and r["event"]["about_current_revisions"] and not d["unassessed_at_current_revisions"]
      and d["latest_assessment_at_current_revisions"]["claim_revision"] == k1, "assessed at claim v1: current", d)
before = unassessed_ids()
# metadata-only edit: the verdict stands
c, r = reg("bridge", dict(B1, status="kernel-checked", lean=dict(B1["lean"], namespace="Agree")), id=bk)
d = st(bk); check(cr(bk) == k1 and not d["unassessed_at_current_revisions"], "a metadata-only edit keeps the verdict current", d)
check(unassessed_ids() == before and bk not in before[0], "library_query and library_status agree (verdict current)")
# 1. strengthen the statement, endpoints fixed
c, r = reg("bridge", dict(B1, lean=dict(B1["lean"], main_theorems=["agree_all"])), id=bk)
d = st(bk); k2 = cr(bk)
check(k2 != k1 and d["unassessed_at_current_revisions"] and d["latest_assessment_at_current_revisions"] is None
      and d["latest_assessment"]["claim_revision"] == k1, "a stronger theorem leaves the bridge awaiting assessment; v1's verdict stays in history", d)
u = unassessed_ids(); check(bk in u[0] and u[1] == u[2], "library_query and library_status agree (awaiting)", u)
# late submission: read v2, v3 is published, then the v2 verdict arrives
c, r = reg("bridge", dict(B1, lean=dict(B1["lean"], main_theorems=["agree_all"], revision="2222222")), id=bk)
k3 = cr(bk)
d = st(bk); check(k3 != k2 and d["unassessed_at_current_revisions"] and d["latest_build"]["claim_revision"] == k1,
                  "2. a new Lean revision leaves it awaiting; the latest build is of the old claim", d)
c, r = assess(bk, k2)
d = st(bk)
check(c == 200 and r["event"]["claim_revision"] == k2 and r["event"]["about_current_revisions"] is False
      and d["unassessed_at_current_revisions"] and d["latest_assessment"]["claim_revision"] == k2,
      "3. a late verdict on the version read is kept as that version's, and v3 still awaits assessment", d)
# a rebuild records compilation only
call("/record_build", {"record": bk, "environment": {"commit": "2222222", "build_id": "1.0.0+lean4.35.0"}, "result": "compiled", "participant_id": "t"})
d = st(bk); check(d["unassessed_at_current_revisions"] and d["latest_build"]["claim_revision"] == k3,
                  "a successful rebuild of v3 does not establish a verdict", d)
c, r = assess(bk, k3)
d = st(bk); u = unassessed_ids()
check(c == 200 and not d["unassessed_at_current_revisions"] and d["latest_assessment_at_current_revisions"]["claim_revision"] == k3,
      "a fresh judgment of v3 establishes the verdict", d)
check(bk not in u[0] and u[1] == u[2], "library_query and library_status agree after reassessment", u)
# a rebuild of the same claim never unseats the verdict (Owner, 4 Dec 2026); a failed one is a warning
call("/record_build", {"record": bk, "environment": {"commit": "2222222", "build_id": "1.0.0+lean4.35.0"}, "result": "failed", "participant_id": "t"})
d = st(bk)
check(not d["unassessed_at_current_revisions"] and d["build_failed_since_assessment"] and d["rebuilt_since_assessment"]["result"] == "failed",
      "a failed rebuild of the same claim keeps the verdict and shows as a warning", d)
check(bk not in unassessed_ids()[0], "library_query does not list it as awaiting assessment")
call("/record_build", {"record": bk, "environment": {"commit": "2222222", "build_id": "1.0.0+lean4.35.0"}, "result": "compiled", "participant_id": "t"})
d = st(bk); check(not d["unassessed_at_current_revisions"] and not d["build_failed_since_assessment"], "a later successful rebuild clears the warning", d)
# obstructions: the translation class and the property are part of the claim
OB = dict(B1, kind="obstruction", obstruction={"translation_class": "CommutesWith refine", "property": "PreservesBisimilarity"})
c, r = reg("bridge", OB); ob = r["id"]; ko = cr(ob); assess(ob, ko)
c, r = reg("bridge", dict(OB, obstruction=dict(OB["obstruction"], translation_class="⊤")), id=ob)
check(cr(ob) != ko and st(ob)["unassessed_at_current_revisions"], "widening an obstruction's translation class needs a new verdict")
# existing records: a verdict carries forward only where the history establishes the claim and code it covered
import json as _j
def legacy(bid, edit_after):
    p = root + f"/records/bridge/{bid}.json"; x = _j.load(open(p))
    for e in x["events"]:
        if e["type"] == "assessment":
            e.pop("claim_revision", None); e["at"] = "2026-12-01T00:00:00Z"
    for h in x["history"]:
        h.pop("claim_revision", None); h["at"] = "2026-11-30T00:00:00Z"
    if edit_after:
        x["history"].append({"at": "2026-12-02T00:00:00Z", "by": "x", "principal": "x", "action": "update"})
    open(p, "w").write(_j.dumps(x))
c, r = reg("bridge", dict(B1, lean=dict(B1["lean"], main_theorems=["legacy_a"]))); la = r["id"]; assess(la, cr(la)); legacy(la, False)
c, r = reg("bridge", dict(B1, lean=dict(B1["lean"], main_theorems=["legacy_b"]))); lb_ = r["id"]; assess(lb_, cr(lb_)); legacy(lb_, True)
check(not st(la)["unassessed_at_current_revisions"], "legacy verdict, no edit since: carried forward")
check(st(lb_)["unassessed_at_current_revisions"] and st(lb_)["latest_assessment"]["claim_revision"] is None,
      "legacy verdict with an edit after it: not carried forward (unknown which claim it covered)")
c, r = reg("question", {"question": "Is it?"}); check(c == 400, "there is no question record", r)
c, r = call("/export", {}); check(c == 200 and not any("bisimulation between two systems is a relation that is itself" in f["content"] and "CARD-0001" not in f["path"] for f in r["files"]), "export carries no source text (except the declared quotation's card)")
check(any(f["path"] == "library/registry/index.json" for f in r["files"]), "export index")
# record numbers are never reused: remove the newest card's file (as an admin cleanup would), then register another
os.remove(root + "/records/card/CARD-0003.json")
c, r = reg("card", dict(card2, name="after removal"))
check(c == 200 and r["id"] == "CARD-0004", "removed CARD-0003 is not reissued", r.get("id"))
os.remove(root + "/ids.json")   # lost counter file: re-seeded from the journal, still no reuse
os.remove(root + "/records/card/CARD-0004.json")
c, r = reg("card", dict(card2, name="after counter loss")); check(c == 200 and r["id"] == "CARD-0005", "high-water re-seeded from journal", r.get("id"))
c, r = call("/status", method="GET"); check(r["counts"]["card"] == 3 and r["texts_held"] == 1, "status", r)
c, r = call("/withdraw", {"source": "SRC-0001", "reason": "test"}, OWNER); c2, r2 = call("/read", {"source": "SRC-0001"}, OWNER); check(c2 == 404, "withdrawn text no longer readable")
# progressive retrieval: listings are brief by default, named records full
c, r = call("/query", {"record_type": "bridge"})
check(c == 200 and r["view"] == "brief" and all("events" not in x and "claim_revision" in x
                                                 for x in r["records"]), "bridge listings are brief, with claim revision and verdict", r["records"][:1])
c, r2 = call("/query", {"record_type": "bridge", "view": "full"})
check(len(json.dumps(r)) * 2 < len(json.dumps(r2)), f"brief is much smaller ({len(json.dumps(r))} vs {len(json.dumps(r2))} chars)")
c, r3 = call("/query", {"ids": [r["records"][0]["id"]]})
check(r3["view"] == "full" and "events" in r3["records"][0], "naming ids returns the full record")
c, r4 = call("/query", {"record_type": "source"})
check(all("passages" in x and "held" in x for x in r4["records"]), "source briefs keep the delivery restriction")
c, r5 = call("/query", {"record_type": "bridge", "view": "summary"}); check(c == 400, "view is brief or full")
# CE-39.5–6: a proposal needs no Lean; a bridge cites existing declarations; an assessment stands for the mathematics it judged
eps = [{"ref": "FRM-0001", "revision": "bbb222b"}, {"ref": "FRM-0001", "revision": "ccc333c"}]
P0 = {"kind": "correspondence", "endpoints": eps}
der = lambda i: call("/query", {"ids": [i]})[1]["records"][0]["derived"]
c, r = reg("bridge", P0); check(c == 400 and "declarations" in r["error"], "a bridge names the Lean that states it", r)
c, r = reg("bridge", dict(P0, declarations=["Old.fact"], statement="I suspect")); check(c == 400 and "statement" in r["error"], "a field a record does not have is refused", r)
c, r = reg("bridge", dict(P0, declarations=["Nobody.knows"])); check(c == 400 and "declarations" in r["error"], "an unknown name is refused", r)
c, r = reg("bridge", dict(P0, declarations=["Old.fact"], status="kernel-checked")); pid = r.get("id")
check(c == 200 and r["record"]["declarations"] == ["Cascade.New.fact@" + "d" * 32], "a cited name is kept at its digest", r)
check(der(pid)["stage"] == "cites existing declarations" and "now" not in der(pid), "it cites, and builds nothing")
c, r = call("/cites"); check(c == 200 and set(r) == {"ok", "names"} and "Cascade.New.fact" in r["names"], "the integration check gets the cited names and nothing else", r)
ev = {"bridge": pid, "endpoint_revisions": [e["revision"] for e in eps], "claim_revision": cr(pid), "judgment": "survived",
      "evidence_lean": ["CascadeMemory/New.lean:Old.fact"]}
c, r = reg("assessment", ev, part="lead"); check(c == 200, "assessed", r)
check(der(pid)["assessment"] == "current" and der(pid)["now"][0]["now"] == "Cascade.New.fact", "current; an earlier name in the evidence shows its present one", der(pid))
serve_table(name="Cascade.Moved.fact")
d = der(pid); check(d["assessment"] == "current" and d["now"][0]["now"] == "Cascade.Moved.fact", "a move changes no judgment, and the new name is shown", d)
serve_table(digest="e" * 32)
d = der(pid); check(d["assessment"].startswith("earlier mathematics") and d["declarations_changed"], "a changed statement outruns the assessment", d)
c, r = call("/query", {"record_type": "bridge"}); b = [x for x in r["records"] if x["id"] == pid][0]
check(b["stage"] == "cites existing declarations" and b["assessment"].startswith("earlier"), "listings say so", b)
c, r = reg("formalization", {"renders": ["CARD-0002"], "declarations": ["Cascade.New.fact"], "fidelity": {"deviations": []}}, part="formalizer-2"); f2 = r.get("id")
c, r = call("/query", {"ids": [f2]}); rv2 = r["records"][0]["derived"]["current_revision"]
c, r = reg("review", {"formalization": f2, "revision": rv2, "scope": ["CARD-0002"], "verdict": "faithful",
                      "declarations_compared": ["Cascade.New.fact"]}, part="critic-2")
check(c == 200 and der(f2)["valid_reviews"] == 1, "a formalization that cites declarations is reviewed at their digests", r)
serve_table(); check(der(f2)["valid_reviews"] == 0 and der(f2)["void_reviews"] == 1, "and its review is void when they change", der(f2))
os.remove(table); check(der(pid)["assessment"] == "current" and c == 200, "without a table nothing is claimed to have changed")
# a source is outside literature: an identifier it has there, or a text held here; without either it is nothing to say a card of
own = {"kind": "notes", "title": "Working notes PLANTED-OWN-NOTES", "authors": ["an investigator"], "access": {"provenance": "own notes", "license": "none"}}
notes = {"doi": "the gauge route is dead", "url": "https://github.com/WillWhittakerDHP/Cascade/blob/main/notes.md", "arxiv": "the-gauge-route-is-dead/1234567", "isbn": "978-0-521-80311-4", "mr": "the gauge route 1234567", "handle": "the/gauge"}
for ids_ in ({}, *({k: v} for k, v in notes.items()), {"arxiv": "1706.03762", "note": "PLANTED-OWN-NOTES"}):
    c, r = reg("source", dict(own, identifiers=ids_)); check(c == 400 and "identifiers" in r["error"], f"a source known nowhere outside is refused: {ids_}", r)
for ids_ in ({"arxiv": "1706.03762"}, {"arxiv": "math/0205241v2"}, {"doi": "https://doi.org/10.1007/BF01"}, {"isbn": "978-0-521-80311-3"}, {"isbn": "ISBN 0-19-853453-1"}, {"mr": "MR1234567"}, {"pmid": "PMID: 12345678"}, {"hdl": "hdl:2027/mdp.39015"}, {"hal": "hal-01234567v2"}, {"semanticscholar": "https://www.semanticscholar.org/paper/1"}, {"site": "https://example.org"},
             {"catalogue": "https://catalogue.example.org/record/123"}):
    c, r = reg("source", dict(own, title="Lecture notes", identifiers=ids_)); check(c == 200, f"lecture notes that are: {ids_}", r)
c, r = reg("source", own, part="owner", who=OWNER); bare_ = r.get("id"); check(c == 200, "the Owner may register one whose text is to be given", r)
sees = lambda: json.dumps([call("/query", {"view": "full", "limit": 500})[1], call("/search", {"query": "PLANTED-OWN-NOTES"})[1]["records"], call("/export", {})[1]])
c, r = reg("card", dict(card2, source=bare_)); check(c == 400 and "source" in r["error"], "no card on it before", r)
p_ = root + "/records/card/CARD-9001.json"; json.dump(dict(card2, id="CARD-9001", type="card", source=bare_, statement="PLANTED-OWN-NOTES"), open(p_, "w"))
check("PLANTED-OWN-NOTES" not in sees(), "neither it nor a stored card on it is served")
open(root + "/inbox/g.txt", "w").write("An old text."); call("/ingest", {"source": bare_, "filename": "g.txt"}, OWNER)
check("CARD-9001" in sees(), "and both are once the text is held")
os.remove(p_); os.remove(root + f"/records/source/{bare_}.json")
# builds and revisions have fixed keys, each value of its own form
PLAIN = dict(B1, build={"release": "1.0.1", "build_id": "1.0.0+lean4.35.0", "mathlib_commit": "a" * 40, "lakefile": "bridges/lakefile.toml"}); serve_table()
c, r = reg("bridge", PLAIN); bb = r.get("id"); check(c == 200 and r["record"]["build"] == PLAIN["build"], "a build that is one", r)
for bad in ({"build": {"note": "PLANTED"}}, {"build": {"release": "the-gauge-route-is-dead"}}, {"build": {"release": {"why": "PLANTED"}}}, {"build": {"lakefile": "abandon/lakefile.toml"}},
            {"endpoints": [EP[0], {"ref": "CASCADE", "revision": {"math_version": "1.0.0", "commit": "v1.0.0", "note": "PLANTED"}}]},
            {"endpoints": [EP[1], {"ref": "FRM-0001", "revision": "try-the-fibre-route"}]}, {"declarations": ["the.gauge.route@" + "a" * 32]}, {"lean": dict(B1["lean"], branch="lab/dead")}):
    c, r = reg("bridge", dict(PLAIN, **bad)); check(c == 400, f"refused: {bad}", r)
x = json.load(open(root + f"/records/bridge/{bb}.json")); x["build"]["note"] = {"why": "PLANTED"}; x["endpoints"][1]["revision"]["note"] = "PLANTED"; x["lean"]["branch"] = "PLANTED"
json.dump(x, open(root + f"/records/bridge/{bb}.json", "w"))
c, r = call("/query", {"ids": [bb]}); check("PLANTED" not in json.dumps(r) and r["records"][0]["build"] == PLAIN["build"], "and what an older record holds beyond them is not served", r)
# what older records hold beyond this stays in the store and comes back by no route
mark = "PLANTED-LIBRARY-REMARK"
def plant(typ, n, **kw):
    p = root + f"/records/{typ}/{n}.json"; x = _j.load(open(p)) if os.path.exists(p) else {"id": n, "type": typ}
    x.update(kw); os.makedirs(os.path.dirname(p), exist_ok=True); open(p, "w").write(_j.dumps(x))
k_before = cr(bk)
plant("source", "SRC-0001", notes=mark, bears_on=[mark], stance=mark)
plant("card", "CARD-0002", our_reading=mark, cascade_relevance=mark)
plant("question", "OQ-0001", question=mark, status="open", concerns=[])
plant("bridge", "BRG-9001", kind="correspondence", endpoints=eps, statement=mark, status="conjectured", events=[], history=[], lean=None, declarations=[])
x = _j.load(open(root + f"/records/bridge/{bk}.json"))
for e in x["events"]: e["evidence"] = mark; e["scope_change"] = mark
plant("bridge", bk, events=x["events"])
x = _j.load(open(root + "/records/formalization/FRM-0001.json"))
for e in x["reviews"]: e["findings"] = e["method"] = mark
plant("formalization", "FRM-0001", reviews=x["reviews"], fidelity=dict(x["fidelity"], deviations=mark))
ask = [call("/query", {"view": v, "limit": 500})[1] for v in ("full", "brief")] + [call("/export", {})[1], call("/status", method="GET")[1]]
ask += [call("/query", {"ids": [i]})[1] for i in ("SRC-0001", "CARD-0002", "OQ-0001", "BRG-9001", bk, "FRM-0001")]
ask += [{"records": call("/search", {"query": mark})[1]["records"]}, call("/query", {"record_type": "question"})[1]]
check(mark not in json.dumps(ask), "no route returns or finds an older record's remarks")
check(cr(bk) == k_before, "and withholding them moves no claim revision")
print(f"\n{P} passed, {F} failed")
svc.terminate(); sys.exit(1 if F else 0)
