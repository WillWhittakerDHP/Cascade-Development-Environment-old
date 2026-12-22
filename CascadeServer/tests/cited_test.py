#!/usr/bin/env python3
"""POST /status/cited (CE-39.10): which declarations the server's records cite, for a pull request's check.
Stores and edition are stand-ins. python3 -B CascadeServer/tests/cited_test.py"""
import asyncio
import json
import os
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "gateway"))
tmp = Path(tempfile.mkdtemp())
for k in ("CASCADE_ROOT", "CASCADE_STATE", "CASCADE_GATEWAY_STATE"):
    os.environ.setdefault(k, str(tmp))
from starlette.applications import Starlette  # noqa: E402
from starlette.routing import Route  # noqa: E402
from starlette.testclient import TestClient  # noqa: E402
from cascade_gateway import app as APP, cited as CI  # noqa: E402

P = F = 0


def check(cond, name, extra=""):
    global P, F
    P, F = P + bool(cond), F + (not cond)
    print("PASS" if cond else "FAIL", name, "" if cond else extra)


edition = tmp / "ed"
(edition / "resolver").mkdir(parents=True)
(edition / "resolver/resolver.json").write_text(json.dumps({"old": {
    "Old.fact": [["Old", "New.fact", "New", "identity", ["r1"]]], "Gone.x": [["G", None, None, "unresolved", [], "removed"]]}}))
CI.ED.served = lambda: (edition, {})
stores = {"reviews": ["Reviewed.r"], "library": ["Old.fact"], "bank": ["Applied.a"]}
asked = []


def store(what):
    async def ask(method, path, body=None, timeout=0):
        asked.append((what, path))
        return (200, {"ok": True, "names": stores[what]}) if stores[what] is not None else (500, {"ok": False, "error": "case 12 of commission X"})
    return ask


CI.R._request, CI.LIB.request, CI.C.bank_request = store("reviews"), store("library"), store("bank")
# A machine up for less than KEEP seconds (a fresh CI runner) must still read the stores the first time
_real_monotonic = CI.time.monotonic
CI.time.monotonic = lambda: 30.0
api = TestClient(APP.Auth(Starlette(routes=[Route("/status/cited", CI.route, methods=["POST"]), Route("/status/citedx", CI.route, methods=["POST"])])))
r = api.post("/status/cited", json={"names": ["Reviewed.r", "Applied.a", "New.fact", "Nobody.n"]})
check(r.status_code == 200 and r.json() == {"ok": True, "cited": ["Applied.a", "New.fact", "Reviewed.r"]},
      "each store's citations are found, one of them under an earlier name, and nothing says what cites them", r.text)
check(asked == [("reviews", "/decl/cites"), ("library", "/cites"), ("bank", "/cites")], "each store is asked its own route", asked)
api.post("/status/cited", json={"names": ["A.b"]})
check(len(asked) == 3, "the stores are read at most once a minute")
CI.time.monotonic = _real_monotonic
check(api.post("/status/citedx", json={"names": ["A.b"]}).status_code == 401, "no other path is open without a token")
for bad in ({}, {"names": []}, {"names": [1]}, {"names": ["x"] * 501}, ["x"]):
    check(api.post("/status/cited", json=bad).status_code == 400, f"refused: {str(bad)[:30]}")
CI._CITES.clear()
stores["bank"] = None
r = api.post("/status/cited", json={"names": ["Nobody.n"]})
check(r.status_code == 503 and "case" not in r.text, "a store that cannot be read is no answer, and says nothing of it", r.text)
print(f"{P} passed, {F} failed")
sys.exit(bool(F))
