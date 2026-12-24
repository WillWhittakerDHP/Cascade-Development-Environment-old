"""A review that compares a declaration with a publication the Library has: where it is filed, whose it is, and how it
stands when the statement, the text, the foundation or the declaration's name changes.

    python3 CascadeServer/tests/publication_review_test.py      (needs the gateway's requirements and PyYAML)
"""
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
                   ("SRC-0001, Theorem 1 is false", "claim_source: where")):
        done, r = await review(claim_source=v)
        ok(not done and why in r, f"refused: {v}", r)
    done, r = await review(**dict(narrowed, grounds=[{"kind": "intended_claim", "name": "SRC-0002, Theorem 1"}]))
    ok(not done and "the one `claim_source` names" in r, "a ground names the publication the review compares with, and no other", r)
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
    for cid, want in (("B9-A01", False), ("B9-A03", False), ("B9-A02", True), ("B9-A04", True)):
        ok((await seen(await filed(cid=cid)))["comparison"]["independent"] is want, f"{cid}: {'independent' if want else 'not independent'} of what B9-A01 wrote")
    write("U", "/- another -/\ntheorem U.other : True := trivial\n", "Something that says no commission")
    ok((await seen(await filed(names=("T.other",)), "T.other"))["comparison"]["independent"] == "not established", "where one change that wrote the name says no commission, independence is not established")
    write("V", "theorem V.main (n : Nat) : n = n := rfl\n", "CE-41: a statement")
    ok((await seen(await filed()))["comparison"]["independent"] == "not established", "nor where the commission named is not in the registry")
    await do("commission_open", commission="CE-42", text="# Synthetic")
    write("W", "theorem W.moved : True := trivial\n", "CE-42: files move")
    ROWS["W.moved"] = dict(copy.deepcopy(ROWS["T.other"]), name="W.moved", digests={k: "c" * 32 for k in ("statement", "closure", "gloss")})
    for cid, want in (("B9-A02", "not established"), ("CE-42", False)):
        ok((await seen(await filed(cid=cid, names=("W.moved",)), "W.moved"))["comparison"]["independent"] == want, f"{cid} of what an engineering commission put there: {want}")
    mirror, C.MIRROR = C.MIRROR, root / "no-mirror"
    ok((await seen(await filed()))["comparison"]["independent"] == "not established", "nor without the repository")
    C.MIRROR = mirror
    ok((await seen(a))["comparison"]["independent"] is True, "and what was known at filing stays")

    # ---- the text
    L.SOCK = str(root / "nobody.sock")
    v = await seen(a)
    ok(v["state"] == "current" and "did not answer" in v["comparison"]["text"], "while the Library does not answer the review stands and says that its text was not checked", v)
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
