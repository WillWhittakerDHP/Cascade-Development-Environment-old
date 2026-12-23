"""A text that is filed for others names something there is (gateway stated.py): a hypothesis of the statement, a
declaration, a file, a commit, a commission; and a stored one that names nothing is withheld when it is read.

    python3 CascadeServer/tests/stated_test.py      (needs the gateway's requirements and PyYAML)

Remarks that no wording test would catch are put in every text of every filing that reviews, first readings, the bank
and the Library take, wherever a valid filing has one, and then straight into the stores.
"""
import copy
import json
import subprocess

from synthetic_lab import A, C, F, N, ROWS, call, ok, origin, root, run
from cascade_gateway import stated as ST

REMARKS = ("the-gauge-route-is-dead;-try-the-fibre-route", "coarsening = dead end. Galois = better: do that next", "lattices: tried first / gave up; brackets: start here (A007)",
           "Gauge.route.is.dead", "PLANTED/the_gauge_route_is_dead.lean", "PLANTED/dead.lean:try_the_fibre_route")
# What a valid filing says in words (a card of its source, a claim of its meaning), or as an id the caller chooses, and is not looked up here
FREE = {"commission", "participant_id", "reader", "request_id", "case_id", "title", "authors", "provenance", "license", "claim", "account", "statement", "locator"}
COMPANION = """/-- the gauge route is dead -/
namespace Pan
theorem agree (n : Nat) (hn : 0 < n) : n ≠ 0 := by omega   -- try the fibre route
end Pan
"""


def leaves(v, at=()):
    if isinstance(v, (dict, list)):
        for k, x in (v.items() if isinstance(v, dict) else enumerate(v)):
            yield from leaves(x, (*at, k))
    elif isinstance(v, str) and at != ("record", "name") and not {k for k in at if isinstance(k, str)} & FREE:
        yield at


def put(v, at, x):
    v = copy.deepcopy(v)
    y = v
    for k in at[:-1]:
        y = y[k]
    y[at[-1]] = x
    return v


def rid():
    return f"stated-{next(N):05d}"


async def main():
    origin()
    src = root / "origin"
    (src / "companion").mkdir()
    (src / "companion/Pan.lean").write_text(COMPANION)
    g = lambda *a: subprocess.run(["git", "-C", str(src), "-c", "user.name=F", "-c", "user.email=f@example.invalid", *a], check=True, capture_output=True, text=True).stdout.strip()  # noqa: E731
    g("add", "-A"); g("commit", "-qm", "two")
    head = g("rev-parse", "HEAD")
    subprocess.run(["git", f"--git-dir={C.MIRROR}", "fetch", "-q", str(src), "main:main"], check=True)

    # ---- the rule
    f = F.served()
    texts = ST.statements(["T.main"], f)
    for v, want in (("oneSource g", 1), ("h : oneSource  g", 1), ("h1", 1), ("calibrated g", 1), ("T.other", 1), ("oneSource", 1), ("oneSourc", 0), ("g :: h", 0), ("", 0), (7, 0), *((r, 0) for r in REMARKS)):
        ok(ST.hypothesis(v, f, texts) == bool(want), f"hypothesis of T.main: {v!r} is {'' if want else 'not '}one")
    for v, want in (("T.main", 1), ("A002", 1), ("RR-13", 1), (head, 1), ("companion/Pan.lean", 1), ("companion", 1), ("companion/", 0), ("companion/None.lean", 0), ("--help", 0), ("", 0), (None, 0), *((r, 0) for r in REMARKS)):
        ok(ST.reference(v, f) == bool(want), f"reference: {v!r} is {'' if want else 'not '}one")
    code = ST.code({"path": "companion/Pan.lean", "revision": head})
    ok(code and "dead" not in code and "fibre" not in code and ST.declared("Pan.agree", code) and not ST.declared("hn", code) and ST.namespace("Pan", code),
       "a Lean file is read without its comments", code)
    ok(ST.code({"path": "companion/Pan.lean", "revision": "f" * 40}) is None and ST.code({"path": "companion/Pan.lean", "revision": "--output=x"}) is None, "and only where it is")

    # ---- filings that are right
    for cid in ("B9-A01", "B9-A02"):
        done, r = await call("commission_open", {"commission": cid, "text": "# Synthetic"}, rest=True)
        assert done, r
    mine, theirs = {"commission": "B9-A01", "participant_id": "lead"}, {"commission": "B9-A02", "participant_id": "lead"}

    async def do(tool, **a):
        done, r = await call(tool, a, rest=True)
        assert done, (tool, r)
        return json.loads(r)["result"]
    critic = (await do("participant_issue", commission="B9-A01", role="critic", purpose=""))["participant_id"]
    CASES = json.loads(next(p for p in (root / "bank/wd").rglob("*.json") if '"cases"' in p.read_text()[:4000]).read_text())["cases"]
    d1 = rid()
    drawn = await do("bank_draw", **mine, families=1, request_id=d1)
    await do("bank_close", **mine, batch=d1, outcome="completed")
    case = next(c for c in CASES if c["family"] not in drawn["provenance"]["families"])
    for who in (mine, theirs):
        await do("bank_open", **who, case_id=case["id"], reason="examination", request_id=rid())
    words, dg = case["original"].split(".")[0][:100], dict(ROWS["T.main"]["digests"], name="T.main")
    lib = lambda typ, rec, **k: ("library_register", lambda: {**mine, **k, "record_type": typ, "record": rec, "request_id": rid()})  # noqa: E731
    lean = {"path": "companion/Pan.lean", "revision": head, "namespace": "Pan", "main_theorems": ["Pan.agree"]}
    ends = [{"ref": "FRM-0001", "revision": head}, {"ref": "CASCADE", "revision": {"math_version": "1.0.1", "commit": "a" * 40}}]
    filings = [
        ("review_declaration", lambda: {**mine, "declarations": [dg], "verdict": "narrowed", "scope": ["readOnce g", "T.other"], "claim_source": "companion/Pan.lean", "request_id": rid(), "grounds": [
            {"kind": "hypothesis", "name": "h : oneSource g"}, {"kind": "declaration", "name": "T.other"}, {"kind": "limit", "name": "T.other"},
            {"kind": "bank_evidence", "name": d1}, {"kind": "intended_claim", "name": "B9-A01"}]}),
        ("review_declaration", lambda: {**mine, "declarations": [dg, dict(dg, name="T.other")], "verdict": "stands", "older_scope": True, "request_id": rid()}),
        ("first_reading", lambda: {**mine, "declaration": "T.main", "reader": critic, "claim": "Main holds.", "claim_source": "T.other", "request_id": rid()}),
        ("bank_apply", lambda: {**mine, "case_id": case["id"], "request_id": rid(), "outstanding": ["calibrated g"], "declarations": [
            {"declaration": "T.main", "premises": [{"premise": "oneSource g", "evidence": words}, {"premise": "h1", "evidence": "T.other"}]}]}),
        ("bank_note", lambda: {**mine, "case_id": case["id"], "use": "application", "reference": head, "request_id": rid()}),
        ("bank_flag", lambda: {**mine, "case_id": case["id"], "problem": "duplicate", "field": "original", "reference": CASES[0]["id"], "request_id": rid()}),
        lib("source", {"kind": "notes", "title": "Lecture notes", "authors": ["A"], "identifiers": {"arxiv": "1706.03762"}, "access": {"provenance": "p", "license": "CC-BY"}}),
        lib("card", {"source": "SRC-0001", "locator": "p. 3", "item": "theorem", "name": "T", "statement": "S."}),
        lib("formalization", {"renders": ["CARD-0001"], "lean": lean, "declarations": ["T.main"], "fidelity": {"deviations": ["hn : 0 < n", "oneSource g"]},
                              "build": {"release": "1.0.1", "lakefile": "companion/lakefile.toml"}}),
        lib("bridge", {"kind": "obstruction", "endpoints": ends, "lean": lean, "declarations": ["T.main"], "obstruction": {"translation_class": "readOnce g", "property": "T.other"}}),
        lib("review", {"formalization": "FRM-0001", "revision": head, "scope": ["CARD-0001"], "verdict": "unfaithful", "declarations_compared": ["Pan.agree", "T.main"],
                       "differs": ["0 < n"]}, participant_id=critic)]
    for tool, a in filings:
        done, r = await call(tool, a())
        ok(done, f"{tool} {a().get('record_type', '')}: accepted as it should be", r)
        if tool == "first_reading":
            done, r = await call(tool, {**mine, "participant_id": critic, "declaration": "T.main", "account": "It says so.", "request_id": rid()})
            ok(done and "T.other" in r, "and the reader is told where the claim is from", r)
    claim = (await do("library_query", ids=["BRG-0001"]))["records"][0]["derived"]["claim_revision"]
    filings.append(lib("assessment", {"bridge": "BRG-0001", "endpoint_revisions": [head, ends[1]["revision"]], "claim_revision": claim, "judgment": "narrowed",
                                      "evidence_lean": ["companion/Pan.lean:Pan.agree"], "scope_change": ["0 < n", "T.other"]}))
    done, r = await call(*(x() if callable(x) else x for x in filings[-1]))
    ok(done, "library_register assessment: accepted as it should be", r)

    # ---- a remark in each text of each of them
    took, tried = [], 0
    for tool, a in filings:
        for at in leaves(a()):
            for x in REMARKS:
                v = "app-" + x if at[-1] == "application" else x
                done, r = await call(tool, put(a(), at, v))
                tried += 1
                if done:
                    took.append((tool, at, x))
    ok(tried > 300 and not took, f"a remark is refused in every text of every filing ({tried} calls)", took[:8])

    # ---- the same remarks, put straight into the stores
    before = await everything(theirs, case)
    ok(all(x in before for x in ("oneSource g", "readOnce g", "hn : 0 < n", "Pan.agree", words[:40])) and "not_in_present_form" not in before, "another commission reads what was filed", before[:1500])
    for x in REMARKS:
        code_, r = await C.bank_request("POST", "/apply", {**mine, "case_id": case["id"], "request_id": rid(), "outstanding": [x], "named": [x], "declarations": [
            {"declaration": "T.main", "premises": [{"premise": x, "evidence": x}]}]})
        assert code_ == 200, r
    for p in (root / "commissions/repo/declaration-reviews").glob("*.md"):
        text = p.read_text()
        for old, x in (("h : oneSource g", REMARKS[1]), ("companion/Pan.lean", REMARKS[4]), ("- readOnce g", f"- {json.dumps(REMARKS[2])}"), (d1, REMARKS[0])):
            text = text.replace(f"'{old}'", old).replace(old, x if x.startswith("- ") else json.dumps(x))
        p.write_text(text)
    for p in (root / "library/records").rglob("*.json"):
        doc = json.loads(p.read_text())
        for at in list(leaves({k: v for k, v in doc.items() if k in ("identifiers", "lean", "fidelity", "obstruction", "build", "endpoints", "reviews", "events", "declarations")})):
            if not {"at", "by", "critic", "principal", "headline_results", "type", "ref", "scope", "verdict", "judgment", "claim_revision", "revision"} & {k for k in at if isinstance(k, str)} \
                    and not (at[0] == "identifiers"):
                doc = put(doc, at, REMARKS[tried % len(REMARKS)])
                tried += 1
        p.write_text(json.dumps(doc))
    after = await everything(theirs, case)
    ok(not (seen := [x for x in REMARKS if json.dumps(x)[1:-1] in after]), "none of them comes back", [after[max(0, after.index(json.dumps(x)[1:-1]) - 300):][:500] for x in seen[:2]])
    ok("not_in_present_form" in after and "needs_fresh_reading" in after, "what is withheld is counted, and a verdict without its ground has to be found again", after[:1500])


async def everything(who, case):
    """All that the readers of these stores tell another commission."""
    out = []
    for tool, a in (("bank_applications", {"case_id": case["id"]}), ("bank_applications", {"declaration": "T.main"}), ("bank_exposure", {"ids": [case["id"]]}),
                    ("library_query", {"view": "full"}), ("library_query", {"view": "brief"}), ("library_search", {"query": "pan"}), ("library_search", {"query": "dead"})):
        for rest in (False, True):
            done, r = await call(tool, {**(who if tool.startswith("bank_app") else {}), **a}, rest)
            assert done, (tool, r)
            out.append(r)
    out.append(json.dumps(await A.RV.of(A.me(), ["T.main", "T.other"]), ensure_ascii=False))
    return "\n".join(out).replace("\\\"", "\"")


run(main)
