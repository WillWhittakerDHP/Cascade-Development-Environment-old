"""A review that compares a declaration with a publication the Library has: where it is filed, whose it is, and how it
stands when the statement, the text, the foundation or the declaration's name changes.

    python3 CascadeServer/tests/publication_review_test.py      (needs the gateway's requirements and PyYAML)
"""
import asyncio
import copy
import json
import subprocess

from synthetic_lab import A, C, N, ROWS, call, ok, origin, root, run
from cascade_gateway import cited as CI, library as L, reviews as RV, stated as ST

PLACE = "SRC-0001, Theorem 1, p. 3"
OWNER = {"principal": "admin:o", "scopes": ["admin"], "owner": True}


async def main():
    origin()
    src = root / "origin"
    g = lambda *a: subprocess.run(["git", "-C", str(src), "-c", "user.name=F", "-c", "user.email=f@example.invalid", *a], check=True, capture_output=True)  # noqa: E731

    def write(file, text, message):
        (src / f"CascadeMemory/{file}.lean").write_text(text)
        g("add", "-A"); g("commit", "-qm", message)
        subprocess.run(["git", f"--git-dir={C.MIRROR}", "fetch", "-q", str(src), "main:main"], check=True)
    write("T", "namespace T\ntheorem main : True := trivial\ntheorem other : True := trivial\nend T\n", "Two theorems\n\nCascade-Lab-Commission: B9-A01")

    ROWS["T.main"].update(file="CascadeMemory/T.lean", line=2, end=2)
    ROWS["T.other"].update(file="CascadeMemory/T.lean", line=3, end=3)

    async def do(tool, **a):
        done, r = await call(tool, a, rest=True)
        assert done, (tool, r)
        return json.loads(r)["result"]
    for cid, more in (("B9-A01", {}), ("B9-A02", {}), ("B9-A03", {"continues": "B9-A01"}), ("B9-A04", {"continues": "B9-A02"})):
        await do("commission_open", commission=cid, text="# Synthetic", **more)
    await do("library_register", record_type="source", record={"kind": "paper", "title": "A theorem", "authors": ["A"], "identifiers": {"arxiv": "1706.03762"},
                                                               "access": {"provenance": "p", "license": "CC-BY"}})

    async def hold(text):
        (root / "library/inbox/t.txt").write_text(text)
        code, r = await L.request("POST", "/ingest", {"source": "SRC-0001", "filename": "t.txt", "_caller": OWNER})
        assert code == 200, r
    dg = lambda n="T.main": dict(ROWS[n]["digests"], name=n)  # noqa: E731
    narrowed = {"verdict": "narrowed", "scope": ["readOnce g"], "grounds": [{"kind": "intended_claim", "name": PLACE}]}

    def review(cid="B9-A02", names=("T.main",), **k):
        return call("review_declaration", {"commission": cid, "participant_id": "lead", "declarations": [dg(n) for n in names], "verdict": "stands", "claim_source": PLACE,
                                           "request_id": f"pub-{next(N):05d}", **k}, rest=True)

    async def filed(**k):
        done, r = await review(**k)
        assert done, r
        return json.loads(r)["result"]["review_id"]

    async def seen(i, name="T.main"):
        return next((x for x in await RV.of(A.me(), [name]) if x["id"] == i), None)

    # ---- filing
    for v, why in (("SRC-0002, Theorem 1", "no source SRC-0002"), ("SRC-0001", "claim_source: where"), ("SRC-0001, the gauge route is dead", "claim_source: where"),
                   ("SRC-0001, Theorem 1 is false", "claim_source: where"), ("SRC-0001, Theorem 1 (False), p. 3", "claim_source: where")):
        done, r = await review(claim_source=v)
        ok(not done and why in r, f"refused: {v}", r)
    done, r = await review(**dict(narrowed, grounds=[{"kind": "intended_claim", "name": "SRC-0002, Theorem 1"}]))
    ok(not done and "the one `claim_source` names" in r, "a ground names the publication the review compares with, and no other", r)
    for v in ("Main Theorem", "Scholium 2", "Notation 2.1", "Hypothesis 3, p. 4", "Principle 1", "entry 5", "Book I, Proposition 47", "Theorem A.1(ii), p. 45"):
        ok(RV.publication(f"SRC-0001, {v}") == "SRC-0001", f"a place: {v}")
    answers, L.SOCK = L.SOCK, str(root / "nobody.sock")
    done, r = await review()
    ok(not done and "did not answer; nothing" not in r and "nothing was filed" in r, "nothing is filed while the Library does not answer", r)
    L.SOCK = answers
    bare = await filed()
    v = await seen(bare)
    ok(v["claim_source"] == PLACE and v["state"] == "current" and v["comparison"] == {"independent": True}, "a review from another line of work is independent, and names its place", v)
    await hold("Theorem 1. So it is.")
    ok((await seen(bare))["state"] == "current", "one made without a text held here is not outrun when one comes")
    a, b, n = await filed(), await filed(), await filed(**narrowed)
    v = await seen(n)
    ok(v["verdict"] == "narrowed" and v["scope"] == ["readOnce g"] and v["grounds"] == narrowed["grounds"], "a narrowed one says the case and the publication", v)

    # ---- whose it is
    n_ = iter(range(100))

    async def judged(cid, *names, want, why):
        got = [(await seen(await filed(cid=cid, names=names), x))["comparison"]["independent"] for x in names]
        ok(got == [want] * len(names), f"{cid} of {', '.join(names)}, {why}: {want}", got)

    def row(name, file, line, end):
        k = next(n_)
        ROWS[name] = dict(copy.deepcopy(ROWS["T.main"]), name=name, file=f"CascadeMemory/{file}.lean", line=line, end=end, digests={x: f"{k:02d}{c}" * 11 for x, c in zip(("statement", "closure", "gloss"), "cde")})
    by = lambda cid: f"A change\n\nCascade-Lab-Commission: {cid}"  # noqa: E731
    for cid, want in (("B9-A01", False), ("B9-A03", False), ("B9-A02", True), ("B9-A04", True)):
        await judged(cid, "T.main", want=want, why="which B9-A01 wrote")

    write("P", "namespace P\n\ntheorem inplace : True := trivial\n\ntheorem kept.{u} : True := trivial\n\nend P\n", by("B9-A01"))
    write("P", "namespace P\n\ntheorem inplace\n    (n : Nat) (h : n > 0) :\n    n = n + 0 := rfl\n\ntheorem kept.{u} : True := trivial\n\nend P\n", by("B9-A02"))
    row("P.inplace", "P", 3, 5); row("P.kept", "P", 7, 7)
    await judged("B9-A02", "P.inplace", want=False, why="whose statement it rewrote where it stood")
    await judged("B9-A02", "P.kept", want=True, why="which it left alone in the same file")
    await judged("B9-A02", "P.kept", "P.inplace", want=False, why="one of which it wrote")
    (src / "CascadeMemory/P.lean").write_text("namespace P\n\ntheorem kept.{u} : True := trivial\n\nend P\n")
    write("Q", "/-- See theorem P.inplace. -/\ntheorem P.inplace (n : Nat) (h : n > 0) :\n    n = n + 0 := rfl\n", by("B9-A03"))
    row("P.inplace", "Q", 1, 3)
    await judged("B9-A02", "P.inplace", want=False, why="which another commission moved to another file afterwards")

    write("R", "variable (n : Nat)\n\ntheorem R.bound : n = n := rfl\n", by("B9-A01"))
    write("R", "variable (n : Nat) (h : n > 0)\n\ntheorem R.bound : n = n := rfl\n", by("B9-A02"))
    row("R.bound", "R", 3, 3)
    await judged("B9-A02", "R.bound", want=False, why="whose variables it changed")

    write("S", "structure S where\n  /-- as theorem field has it -/\n  field : True\n\ninstance : Inhabited Nat := ⟨0⟩\n\ninstance (priority := 100) S.low : Inhabited Nat := ⟨0⟩\n", by("B9-A02"))
    write("S2", "theorem X.field : True := trivial\n\ntheorem X.instInhabitedNat : True := trivial\n", by("B9-A01"))
    row("S.field", "S", 2, 3); row("S.instInhabitedNat", "S", 5, 5); row("S.low", "S", 7, 7)
    for x in ("S.field", "S.instInhabitedNat"):
        await judged("B9-A02", x, want="not established", why="which no name in a file shows, beside another of its last name")
        await judged("B9-A02", x, "T.main", want="not established", why="one of which is not found")
    await judged("B9-A02", "S.low", want=False, why="an instance with a priority, which it wrote")
    await judged("B9-A01", "S.low", want=True, why="the same")
    row("S.astray", "S", 5, 5)
    await judged("B9-A02", "S.astray", want="not established", why="which is not where the edition has it")

    write("V", "theorem V.limit : True := trivial\n", "Answer the objection of B9-A01 to the limit theorem")
    row("V.limit", "V", 1, 1)
    await judged("B9-A02", "V.limit", want="not established", why="whose commit names a commission in its subject alone")
    write("V2", "theorem V.other_limit : True := trivial\n", by("B9-A01").replace("A change", "What B9-A02 asked for"))
    row("V.other_limit", "V2", 1, 1)
    await judged("B9-A02", "V.other_limit", want=False, why="whose commit names it in the subject beside another's line")
    write("P", "namespace P\n\ntheorem kept.{u} : 1 = 1 := rfl\n\nend P\n", "Something that says no commission")
    row("P.kept", "P", 3, 3)
    await judged("B9-A02", "P.kept", want="not established", why="rewritten by a change that says no commission")
    write("U", "theorem U.other : True := trivial\n", "Something that says no commission")
    await judged("B9-A02", "T.other", want="not established", why="whose last name such a change wrote elsewhere")

    await do("commission_open", commission="CE-42", text="# Synthetic")
    write("W", "theorem W.moved : True := trivial\n\ntheorem W.unregistered : True := trivial\n", by("CE-42"))
    row("W.moved", "W", 1, 1)
    await judged("B9-A02", "W.moved", want="not established", why="which an engineering commission put there")
    await judged("CE-42", "W.moved", want=False, why="which it put there")
    write("W2", "theorem W.elsewhere : True := trivial\n", by("CE-41"))
    row("W.elsewhere", "W2", 1, 1)
    await judged("B9-A02", "W.elsewhere", want="not established", why="of a commission that is not in the registry")

    # a merge that rewrites it is a change of its own; one that only brings a branch in is not
    write("M", "theorem M.merged : True := trivial\n", by("B9-A01"))
    row("M.merged", "M", 1, 1)
    g("checkout", "-qb", "side"); (src / "CascadeMemory/M3.lean").write_text("-- side\n"); g("add", "-A"); g("commit", "-qm", "side"); g("checkout", "-q", "main")
    write("M2", "-- main\n", "main")
    g("merge", "-q", "--no-ff", "-m", "a merge", "side")
    write("M4", "-- main\n", "after")
    await judged("B9-A02", "M.merged", want=True, why="beside a merge that did not touch it")
    g("checkout", "-qb", "side2", "HEAD~1"); (src / "CascadeMemory/M.lean").write_text("theorem M.merged : 1 = 1 := rfl\n"); g("commit", "-qam", by("B9-A01")); g("checkout", "-q", "main")
    (src / "CascadeMemory/M.lean").write_text("theorem M.merged : 2 = 2 := rfl\n"); g("commit", "-qam", by("B9-A01"))
    subprocess.run(["git", "-C", str(src), "-c", "user.name=F", "-c", "user.email=f@example.invalid", "merge", "-q", "side2"], capture_output=True)
    write("M", "theorem M.merged : 3 = 3 := rfl\n", by("B9-A02"))
    await judged("B9-A02", "M.merged", want=False, why="which it rewrote in a merge")

    mirror, C.MIRROR = C.MIRROR, root / "no-mirror"
    await judged("B9-A02", "T.main", want="not established", why="without the repository")
    C.MIRROR = mirror
    ok((await seen(a))["comparison"]["independent"] is True, "and what was known at filing stays")

    # ---- the source's record
    async def record(**k):
        await do("library_register", record_type="source", id="SRC-0001", record={"kind": "paper", "title": "A theorem", "authors": ["A"], "identifiers": {"arxiv": "1706.03762"},
                                                                                  "access": {"provenance": "p", "license": "CC-BY"}, **k})
    for k in ({"title": "A different work"}, {"authors": ["Z"]}, {"identifiers": {"arxiv": "1706.03762v2"}}, {"year": 1999}):
        await record(**k)
        v, w = await seen(a), await seen(bare)
        ok(v["state"] == w["state"] == "outrun" and "another work or edition" in v["comparison"]["source"] and "text" not in v["comparison"] and v["verdict"] == "stands",
           f"a source that now says {k} outruns a review that compared with it, its text held or not", (v, w))
    await record(access={"provenance": "elsewhere", "license": "CC0"}, traditions=["x"])
    ok((await seen(a))["state"] == "current", "where our copy came from, its terms and its traditions are not the work's identity")

    # ---- the text
    L.SOCK = str(root / "nobody.sock")
    v = await seen(a)
    ok(v["state"] == "current" and "did not answer" in v["comparison"]["text"], "while the Library does not answer the review stands and says that its text was not checked", v)
    mute = await asyncio.start_unix_server(lambda r, w: w.close(), path=str(root / "mute.sock"))
    L.SOCK = str(root / "mute.sock")
    ok(await L.texts({"SRC-0001"}) is None and (await seen(a))["state"] == "current", "nor does a Library that closes without a reply fail an inspection")
    done, r = await call("library_status", {}, rest=True)
    ok(not done and "did not finish its answer" in r, "which a caller of the Library is told", r)
    mute.close()
    L.SOCK = answers
    await hold("Theorem 1. So it is, for n > 0.")
    v, w = await seen(a), await seen(bare)
    ok(v["state"] == "outrun" and v["comparison"]["text"] == "changed" and v["verdict"] == "stands" and w["state"] == "current", "a changed text outruns a review that read it, which stays visible", v)
    await hold("Theorem 1. So it is.")
    ok((await seen(a))["state"] == "current", "and the same text again does not")

    # ---- the foundation
    stamp = A.RV.ED.stamp
    A.RV.ED.stamp = lambda *x: dict(stamp(*x), foundation_build="old-build")
    f = await filed()
    ok("read_on_foundation" not in await seen(f), "a review on today's foundation says nothing of it")
    A.RV.ED.stamp = stamp
    ok((await seen(f))["read_on_foundation"] == "old-build", "one made on another foundation build says which")

    # ---- the name and the statement
    keep, old, early = copy.deepcopy(ROWS), ST.old, CI.earlier
    ST.old = lambda: {"T.main": [["T", "T.now", "T"]]}
    CI.earlier = lambda: {"T.now": ["T.main"]}
    ROWS["T.now"] = dict(ROWS.pop("T.main"), name="T.now")
    v = await seen(a, "T.now")
    ok(v["state"] == "current" and v["declarations"] == [{"name": "T.now", "state": "current", "read_as": "T.main"}] and v["comparison"]["independent"] is True, "a rename leaves the review standing, at the new name", v)
    ROWS["T.now"] = dict(ROWS["T.now"], digests={k: "f" * 32 for k in ("statement", "closure", "gloss")})
    v = await seen(b, "T.now")
    ok(v and v["state"] == "outrun" and v["declarations"][0]["name"] == "T.now" and v["declarations"][0]["read_as"] == "T.main" and v["claim_source"] == PLACE, "renamed and changed, the review is shown there as outrun", v)
    ROWS["T.main"] = copy.deepcopy(keep["T.main"])
    ok(await seen(b, "T.now") is None and (await seen(b))["state"] == "current", "unless its own name still has the statement it judged")
    ROWS.clear(); ROWS.update(keep)
    ST.old, CI.earlier = old, early
    ROWS["T.main"]["digests"] = {k: "f" * 32 for k in ("statement", "closure", "gloss")}
    ok((await seen(a))["state"] == "outrun", "a changed statement under the same name outruns it too")
    ROWS.update(keep)


run(main)
