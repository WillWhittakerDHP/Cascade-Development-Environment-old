"""Which declarations the server's records cite, for the integration check (DESIGN §14; CE-39.10).

A pull request that makes a declaration vanish has to know whether a review, a Library record or an application of
the bank stands on it.  `POST /status/cited {"names": […]}` answers for at most 500 names with those that are cited,
and with nothing about what cites them: not the store, the record, a case or how many.  It needs no token, because a
pull request's check has none.  A sealed claim is not reported at all, even here.

A record may cite the declaration under an earlier name, so each name is asked for with every name the served
edition's resolver has it come from.  When a store cannot be read there is no answer (503): the check then says that
it does not know, and never that nothing is cited.
"""
from __future__ import annotations

import asyncio
import json
import time

from starlette.requests import Request
from starlette.responses import JSONResponse

from . import core as C, edition as ED, library as LIB, research as R

MOST, KEEP = 500, 60
BODY = 400_000
_CITES: dict = {}
_EARLIER: dict = {}
_LOCK = asyncio.Lock()


async def _stores():
    """Every name the three stores cite, read at most once a minute."""
    async with _LOCK:
        if "at" in _CITES and _CITES["at"] > time.monotonic() - KEEP:     # never "fresh" before a first read
            return _CITES["names"]
        out = set()
        for what, ask in (("reviews", R._request), ("library", LIB.request), ("bank", C.bank_request)):
            code, res = await ask("POST", "/decl/cites" if what == "reviews" else "/cites", {})
            if code != 200 or not isinstance(res.get("names"), list):
                raise C.GatewayError(f"the {what} store did not answer")
            out.update(res["names"])
        _CITES.update(at=time.monotonic(), names=out)
        return out


def earlier():
    """{present name: the earlier names recorded for it}, from the served edition's resolver."""
    d, _ = ED.served()
    if d is None:
        return {}
    if _EARLIER.get("edition") != d.name:
        table = json.loads((d / "resolver/resolver.json").read_text(encoding="utf-8"))
        out: dict = {}
        for name, rows in table["old"].items():
            for r in rows:
                if r[1] and r[1] != name:
                    out.setdefault(r[1], []).append(name)
        _EARLIER.update(edition=d.name, names=out)
    return _EARLIER["names"]


async def among(names):
    """Those of `names` that a record cites, under this name or an earlier one."""
    cites, before = await _stores(), await asyncio.to_thread(earlier)
    return sorted(n for n in set(names) if n in cites or any(o in cites for o in before.get(n, ())))


async def route(request: Request):
    size = request.headers.get("content-length") or ""          # a body of unstated size is not read
    raw = await request.body() if size.isdigit() and int(size) <= BODY else b""
    try:
        names = json.loads(raw)["names"]
        if not isinstance(names, list) or not 1 <= len(names) <= MOST or not all(isinstance(n, str) for n in names):
            raise ValueError
    except (ValueError, KeyError, TypeError):
        return JSONResponse({"ok": False, "error": f'{{"names": […]}}: 1 to {MOST} declaration names'}, 400)
    try:
        return JSONResponse({"ok": True, "cited": await among(names)})
    except Exception as e:  # noqa: BLE001 — not knowing is an answer of its own, and never "none"
        return JSONResponse({"ok": False, "error": f"not known now ({type(e).__name__})"}, 503)
