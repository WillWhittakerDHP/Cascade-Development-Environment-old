"""Mathematical orientation and the review of declarations through the gateway (DESIGN §4, §9; CE-39.5, CE-39.9).
    python3 CascadeServer/tests/orientation_test.py
Without a server: views and facts are built from a few rows by CascadeMemory/consolidation/views.py, the memory is a
throwaway instance of the real research service, and calls go through the gateway's own dispatch, so what a reader with
an open first reading is refused is what the server refuses.
"""
import asyncio
import hashlib
import importlib.util
import json
import os
import sys
import tempfile
import threading
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
T = Path(tempfile.mkdtemp(prefix="orientation-test-"))
vj = T / "VERSIONS.json"
vj.write_text(json.dumps({"cascade": {"active_release": "1.0.0", "releases": {"1.0.0": {"source": "N-r2"}}}}))
os.environ.update(CASCADE_ROOT=str(T), CASCADE_GW_STATE=str(T / "state/gateway"), CASCADE_REPO_SNAPSHOT=str(REPO),
                  CASCADE_CORPUS_DIR=str(T / "corpus"), CASCADE_RESEARCH_ROOT=str(T / "memory"),
                  CASCADE_RESEARCH_SOCKET=str(T / "s.sock"), CASCADE_RESEARCH_REMOTE="", CASCADE_VERSIONS_JSON=str(vj),
                  CASCADE_RESEARCH_FORMAT=str(REPO / "CascadeServer/research/FORMAT.md"),
                  CASCADE_RESEARCH_EDITIONS_RUN=str(T / "edition"), CASCADE_SHAPE_LEADS="0")
(T / "state/gateway").mkdir(parents=True)
sys.path[:0] = [str(HERE.parent / "gateway"), str(REPO / "CascadeMemory/consolidation")]
from cascade_gateway import app as A, core as C, edition as ED, facts as F, inspect as I, orientation as OR, reviews as RV  # noqa: E402
import views  # noqa: E402

passed = failed = 0


def ok(cond, what, extra=""):
    global passed, failed
    passed, failed = passed + bool(cond), failed + (not cond)
    print(("PASS " if cond else "FAIL ") + what + (f"  [{str(extra)[:600]}]" if not cond and extra != "" else ""))


def row(name, kind="theorem", refs=(), proof=(), closure="a", gloss="b", **kw):
    area = name.split(".")[1]
    return {"name": name, "kind": kind, "module": f"CascadeMemory.{area}.Basic", "file": f"CascadeMemory/{area}/Basic.lean",
            "line": 1, "tier": "research", "refs": {"statement": list(refs), "proof": list(proof)}, "size": [3, 9],
            "established": "proved" if kind == "theorem" else "-", "sig": f"{name} : Stated", "binders": [], "outside": [],
            "digests": {"statement": hashlib.md5(name.encode()).hexdigest(), "closure": closure * 32, "gloss": gloss * 32}, **kw}


def lead(kind, text, names, key, score=1.0, area="Pan"):
    return {"kind": kind, "names": names, "files": [f"CascadeMemory/{area}/Basic.lean"], "text": text, "score": score, "key": key}


LEADS = [lead("import", "Pan imports Stove", [], "i1"), lead("family", "pot = kettle", ["Cascade.Pan.Pot"], "f1"),
         lead("names", "pot, kettle", ["Cascade.Pan.Pot"], "n1"), lead("family", "heats = warms", ["Cascade.Stove.heats"], "f2", area="Stove")]


def serve(key, rows, wanted=None, leads=LEADS):
    """Publish an edition of these rows and point `current` at it, as the refresh does."""
    d = T / "corpus/editions" / key
    (d / "facts").mkdir(parents=True)
    raw = {"facts.jsonl": "".join(json.dumps(r) + "\n" for r in rows), "wanted.json": json.dumps(wanted or {})}
    for n, t in raw.items():
        (d / "facts" / n).write_text(t)
    (d / "facts/FACTS.json").write_text(json.dumps(
        {"schema": F.SCHEMA, "files": {n: hashlib.sha256(t.encode()).hexdigest() for n, t in raw.items()}}))
    views.build(d / "facts", d / "views", log=lambda *_: None)
    (d / "leads").mkdir()
    (d / "leads/leads.json").write_text(json.dumps({"leads": leads}))
    (d / "EDITION.json").write_text(json.dumps({"schema": ED.SCHEMA, "revision": f"rev-{key}", "foundation_build": "B",
                                                "built_at": "2026-12-22T00:00:00Z"}))
    (T / "corpus/wanted.json").write_text(json.dumps({"key": key}))
    tmp = T / "corpus/next"
    tmp.symlink_to(d)
    os.replace(tmp, T / "corpus/current")


def base(**heats):
    return [row("Cascade.Pan.Pot", "structure", doc="SECRETGLOSS the pot.", parts=["w : Nat"], closure="1"),
            row("Cascade.Pan.full", "definition", ["Cascade.Pan.Pot"], value="3 < p.w", closure="2"),
            row("Cascade.Pan.holds", refs=["Cascade.Pan.full"], doc="SECRETDOC", closure="3"),
            row("Cascade.Pan.not_all_full", refs=["Cascade.Pan.full"], roles=["limit"], closure="4"),
            row("Cascade.Stove.heats", refs=["Cascade.Pan.Pot"], proof=["Cascade.Pan.holds"], closure="5", **heats)]


async def call(tool, **args):
    """Through the gateway's own dispatch; returns the answer or the refusal's text."""
    try:
        res = await A.mcp.call_tool(tool, args)
    except Exception as e:  # noqa: BLE001
        return f"REFUSED {e}"
    out = getattr(res, "structured_content", None)
    if out is None:                     # a tool without an output schema answers with its JSON as text
        texts = [getattr(c, "text", "") for c in res.content]
        try:
            out = json.loads(texts[0])
            for t in texts[1:]:             # opening leads come as a block of their own
                out.update(json.loads(t))
        except ValueError:
            out = "".join(texts)
    return f"REFUSED {out}" if getattr(res, "is_error", False) else out


async def absent(name, build=None, release=None):
    raise C.NotFound(f"{name} is not a declaration of the active build")


async def main():
    spec = importlib.util.spec_from_file_location("svc", REPO / "CascadeServer/research/cascade_research_service.py")
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    m.log = lambda *a, **k: None
    m.Handler.log_message = lambda *a, **k: None
    m.init_repo(); m.ensure_skeleton()
    threading.Thread(target=m.Server(m.SOCK, m.Handler).serve_forever, daemon=True).start()
    A.PRINCIPAL.set(C.Principal("t1", "oauth:Claude", ["inspect", "memory", "lean"]))
    I.inspect_definition = absent

    ok("no generated views" in str(await call("landscape")), "without an edition the landscape says none is served")
    serve("one", base())
    r = await call("landscape")
    ok("**Pan**" in r["landscape"] and r["from"]["revision"] == "rev-one" and r["from"]["current"], "the landscape and its stamp", r)
    ok(len((await call("landscape", detail="extended"))["landscape"]) > len(r["landscape"]), "the extended level")
    r = await call("development", name="pan")
    ok("Cascade.Pan.full" in r["view"] and r["development"] == "Pan", "a development, whatever the case of its name", r)
    r = await call("development", name="Pan", group="full")
    ok("Cascade.Pan.holds" in r["view"] and "Cascade.Pan.Pot :" not in r["view"], "the statements about one construction", r)
    ok("there are: Pan, Stove" in str(await call("development", name="../facts")), "an unknown name lists the developments")

    # ranked words: the words of names, docstrings and constants, whatever their form
    r = await call("search_theorems", query="is every pot holding heat", match="words")
    ok([x["name"] for x in r["results"]][0] in ("Cascade.Pan.holds", "Cascade.Stove.heats") and r["population"]["current"],
       "word search finds declarations by the words of a question", r)
    r = await call("search_theorems", query="zeppelins", match="words")
    ok(r["results"] == [] and r["words_nothing_has"] == ["zeppelins"], "and names the words nothing has", r)
    ok("REFUSED" in str(await call("search_theorems", query="pot", match="words", population="adopted")), "it reads one population")

    # existing: the script's own answer (over the committed index here; no edition index in this fixture)
    ix = json.loads((REPO / "CascadeMemory/consolidation/index/survivors.json").read_text())[0]
    r = await call("existing", name=ix["old"])
    ok(any(d["survivor"] == ix["survivor"] for d in r.get("deleted", [])) and "index" in r, "existing: a deleted name gives its survivor", r)
    r = await call("existing", residuals=True, limit=2)
    ok(len(r["families"]) == 2 and r["next_offset"] == 2, "existing: what is unsettled, a page at a time", r)
    ok("not in the index" in (await call("existing", name="--help"))["note"], "a name is never read as an option")
    ok("REFUSED" in str(await call("existing", name="x", coverage=True)), "one question at a time")

    # delivery: once to the lead, afterwards only what changed
    r = await call("commission_open", commission="B1-A93", text="# Pots")
    ok("**Stove**" in r["orientation"]["landscape"], "opening a commission gives its lead the landscape", r)
    ok("orientation" not in await call("commission_status", commission="B1-A93", participant_id="lead"), "not twice")
    serve("two", base(roles=["limit"]))
    ok("orientation" not in await call("commission_status", commission="B1-A93"), "a call that is not the lead's gets none")
    r = await call("commission_status", commission="B1-A93", participant_id="lead")
    r = r["orientation"]
    ok("**Stove**" in r["changed_since_last_delivery"] and "**Pan**" not in r["changed_since_last_delivery"], "later only what changed", r)

    # a declaration outside the adopted build
    v = (await call("inspect_definition", name="Cascade.Pan.full"))["corpus"]
    ok(v["value"] == "3 < p.w" and v["stated_with"] == ["Cascade.Pan.Pot"] and v["limits_involving_it"] == ["Cascade.Pan.not_all_full"]
       and v["home"] == "CascadeMemory/Pan/Basic.lean:1", "a research declaration has its view", v)
    ok("REFUSED" in str(await call("inspect_definition", name="Cascade.Pan.nothing")), "an unknown one is still refused")

    # first reading
    who = dict(commission="B1-A93")
    critic = (await call("participant_issue", role="critic", purpose="reads it", **who))["participant_id"]
    r = await call("first_reading", declaration="Cascade.Pan.holds", participant_id="lead", reader=critic,
                   claim="SECRETCLAIM", claim_source="brief", **who)
    ok(r["reader"] == critic and "SECRET" not in str(r), "the lead opens it for the reader", r)
    r = await call("inspect_definition", name="Cascade.Pan.Pot", participant_id=critic, **who)
    ok("first reading of Cascade.Pan.holds open" in str(r) and "SECRET" not in str(r), "other tools are refused to the reader", r)
    for tool, a in (("research_on", {"concept": "pots"}), ("search_theorems", {"query": "pot", "match": "words"}),
                    ("search_history", {"query": "pot"}), ("commission_status", {}), ("landscape", {})):
        ok("REFUSED" in str(await call(tool, participant_id=critic, **{**who, **a})), f"{tool} too")
    ok("corpus" in await call("inspect_definition", name="Cascade.Pan.Pot", participant_id="lead", **who), "not to anyone else")
    r = await call("first_reading", declaration="Cascade.Pan.holds", participant_id=critic, **who)
    ok("Cascade.Pan.holds : Stated" in r["statement"] and any("3 < p.w" in x for x in r["stated_with"]) and len(r["stated_with"]) == 2
       and "SECRET" not in str(r), "the reader sees the statement and its definitions, without a word about them", r)
    RV._OPEN.clear()                                        # a gateway restart forgets nothing the memory holds
    ok("REFUSED" in str(await call("landscape", participant_id=critic, **who)), "still refused after a restart")
    r = await call("first_reading", declaration="Cascade.Pan.holds", participant_id=critic, account="Every pot is full.", **who)
    ok(r["intended_claim"] == "SECRETCLAIM" and "SECRETDOC" in str(r["glosses"]) and "SECRETGLOSS" in str(r["glosses"]),
       "recording it discloses the claim and the glosses", r)
    dig = r["declaration"]
    ok("corpus" in await call("inspect_definition", name="Cascade.Pan.Pot", participant_id=critic, **who), "and opens the rest")

    # reviews
    rev = dict(verdict="fails", text="An empty pot.", participant_id=critic, **who)
    ok("changed since: gloss" in str(await call("review_declaration", declarations=[dict(dig, gloss="f" * 32)], **rev)),
       "a judgment of another version is refused")
    r = await call("review_declaration", declarations=[dig], **rev)
    ok("review_id" in r, "a review is filed", r)
    v = (await call("inspect_definition", name="Cascade.Pan.holds"))["corpus"]["reviews"]
    ok(len(v) == 1 and v[0]["state"] == "current" and v[0]["unanswered_objection"], "shown with the declaration, unanswered", v)
    moved = base()
    moved[2] = dict(moved[2], name="Cascade.Pan.holds_always")
    serve("three", moved)
    v = (await call("inspect_definition", name="Cascade.Pan.holds_always"))["corpus"]["reviews"]
    ok(v[0]["state"] == "current" and v[0]["declarations"][0]["read_as"] == "Cascade.Pan.holds", "it follows a rename", v)
    changed = base()
    changed[2]["digests"]["closure"] = "9" * 32
    serve("four", changed)
    v = (await call("inspect_definition", name="Cascade.Pan.holds"))["corpus"]["reviews"]
    ok(v[0]["state"] == "outrun" and "unanswered_objection" not in v[0], "a changed statement outruns it", v)
    ok("REFUSED" in str(await call("review_declaration", declarations=[dig], **rev)), "the older version is not judged unawares")
    r = await call("review_declaration", declarations=[dig], older_scope=True, **rev)
    ok("review_id" in r, "but can be, when the reviewer says so", r)

    # opening leads: beside a specialist's first answer, whatever it calls, and afterwards only what is new
    async def issue(role, **kw):
        return (await call("participant_issue", role=role, **{**who, **kw}))["participant_id"]
    arch = await issue("architect", purpose="how Cascade.Pan.Basic is built")
    r = await call("lab_status", participant_id=arch, **who)
    g = r.get("opening_leads") or {}
    ok(g.get("leads") == ["pot = kettle", "Pan imports Stove"] and g["from"]["revision"] == "rev-four" and g["scope"] == ["Cascade.Pan.Basic"],
       "an architect starts with its leads, in the scope its purpose names, stamped", r)
    ok("opening_leads" not in await call("landscape", participant_id=arch, **who), "once")
    ok("unchanged" in await call("opening_leads", participant_id=arch, **who), "asked again, the same scope has nothing new")
    r = await call("opening_leads", participant_id=arch, scope=["Pan", "Stove", "Cascade.Nowhere"], **who)
    ok(r["leads"] == ["heats = warms"] and r["not_in_the_corpus"] == ["Cascade.Nowhere"], "a wider scope gives what it adds", r)
    serve("five", changed, leads=LEADS + [lead("not_compiled", "Pan does not compile", [], "c1")])
    r = await call("opening_leads", participant_id=arch, **who)
    ok(r["leads"] == ["Pan does not compile"], "a new revision, what changed", r)
    r = await call("opening_leads", participant_id=arch, kind="family", scope=[], **who)
    ok(r["family"] == ["heats = warms", "pot = kettle"], "one kind in full, told or not", r)
    lex = await issue("lexicographer")
    r = await call("search_theorems", query="pot", match="words", participant_id=lex, **who)
    ok(r["opening_leads"]["leads"] == ["pot, kettle"] and r["opening_leads"]["scope"] == "the whole corpus" and r["results"],
       "a lexicographer gets its own kinds, with any call", r)
    for kw in ({"purpose": "JUDGE the proposed replacement"}, {"purpose": "look at Pan", "independent": True}):
        j = await issue("architect", **kw)
        r = [await call("landscape", participant_id=j, **who), await call("opening_leads", participant_id=j, **who)]
        ok("opening_leads" not in r[0] and list(r[1]) == ["withheld"], "a juror gets none, nor how many there are", r)
    ok("opening_leads" not in await call("landscape", participant_id=critic, **who), "other specialists get none")
    j = await issue("architect", purpose="reads a statement")
    await call("first_reading", declaration="Cascade.Pan.holds", participant_id=j, **who)
    ok("opening_leads" not in await call("lab_status", participant_id=j, **who), "nor does anyone during a first reading")
    ok("REFUSED" in str(await call("opening_leads", participant_id="architect-99", **who)), "an id nobody issued is refused")


asyncio.run(main())
print(f"\n{passed} passed, {failed} failed")
sys.exit(bool(failed))
