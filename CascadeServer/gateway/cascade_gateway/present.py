"""What a call may read: the adopted foundation, the current corpus, and the work of the commission it names.

`gate` runs before every tool on both transports (app.py) and looks at the arguments, not the tool, so a tool added
later is held to the same rule. An investigator's call reaches

    workspaces    of the commission it names (or, naming none, those that belong to none)
    revisions     the current one; and a revision its commission is bound to: named in its brief, published from its
                  own workspaces, or the corpus revision it was opened on. Of such a revision, Lean and evidence files
    foundations   the adopted release and its ordinary build

A connection with `ops` or `release` also reads every registered release and may rerun a declaration at the commit its
receipt names (inspect_experimental: Lean's answer, not the old files).

The commission a call names is its own statement: every session of one connection shares that connection's permissions.
"""
from __future__ import annotations

import json
import re

from . import core as C

HEX = re.compile(r"[0-9a-f]{40}")
SHORT = re.compile(r"[0-9a-f]{7,40}")
# (tool -> parameters) whose value is a place in Git rather than a Library or bank `source`
OTHER_SOURCES = re.compile(r"^library_")
ENGINEERING_ONLY = {"compare_versions": "it compares releases of the foundation"}


class NotHere(C.Forbidden):
    pass


def _brief(doc):
    """The brief in a commission_status answer, wherever the service puts it."""
    if isinstance(doc, dict):
        for k, v in doc.items():
            if k == "brief" and isinstance(v, str):
                return v
        for k in ("commission",):
            if got := _brief(doc.get(k)):
                return got
    return ""


async def revisions(principal, cid):
    """What names a revision for this commission: (full commits, text of its brief)."""
    from . import research as R, trials as TR
    full = set()
    if rev := TR.store_of(R._registry().get(cid)):
        full.add(rev)
    for f in (C.STATE / "published").glob("*.json") if (C.STATE / "published").is_dir() else ():
        try:
            if json.loads(f.read_text()).get("commission") == cid:
                full.add(f.stem)
        except (OSError, ValueError):
            continue
    try:
        code, doc = await R._request("POST", "/commission/status", {"commission": cid, "principal": principal.name},
                                     sock=await R.commission_sock(cid))
        text = _brief(doc) if code == 200 else ""
    except Exception:  # noqa: BLE001 — without the brief only what the server itself recorded counts
        text = ""
    return full, text


async def own_revision(principal, cid, commit):
    if not cid or not SHORT.fullmatch(commit):
        return False
    full, text = await revisions(principal, cid)
    return any(x.startswith(commit) for x in full) or any(
        commit.startswith(x) or x.startswith(commit) for x in re.findall(r"(?<![0-9a-zA-Z])[0-9a-f]{7,40}(?![0-9a-zA-Z])", text))


def _workspace(ws, cid, principal):
    from .atlas import BRANCH
    try:
        m = json.loads(C.ws_meta_path(ws).read_text()) if C.WS_RE.fullmatch(ws) else None
    except (OSError, ValueError):
        m = None
    if m is None or m.get("system") or m.get("base") == BRANCH and not m.get("commission"):
        return                                          # not there (the tool says so), or a draft of the public page
    if ws in C.TEST_SLOTS and principal.name == "e2e-test":
        return
    if (m.get("commission") or None) != cid:
        raise NotHere(f"{ws} is not a workspace of " + (cid or "a call that names no commission") +
                      (": pass the commission it belongs to" if not cid else "; workspace_list(commission=…) shows yours"))


async def _source(value, a, cid, principal):
    from . import archives as A, inspect as I
    if not value or value == I._source_for():
        return
    if value.startswith("exp:"):
        if await own_revision(principal, cid, value[4:]):
            return
        raise NotHere("this reads the adopted foundation, or a revision your own commission is bound to; the current corpus is "
                      "read with development, inspect_definition and search_theorems")
    if value.startswith(A.PREFIX) or value in I.sources_registry()[0]:
        raise NotHere(f"the adopted foundation is {I._source_for()}; leave `source` out")


async def gate(name, args, principal):
    """Refuse a call that would read outside what the module's docstring says. Sets core.ENGINEERING for this call."""
    wide = C.engineering(principal)
    C.ENGINEERING.set(wide)
    a = args if isinstance(args, dict) else {}
    if principal is None:
        return
    s = {k: v for k, v in a.items() if isinstance(v, str) and v}
    source = None if OTHER_SOURCES.match(name) else s.get("source")
    if wide:
        if source and source.startswith(("exp:", "archive:")) and name in ("source_read", "source_list"):
            raise NotHere("a commit's result is rerun with inspect_experimental; its old files are not served")
        return
    if name in ENGINEERING_ONLY:
        raise NotHere(f"{name} needs the ops or release permission: {ENGINEERING_ONLY[name]}")
    from . import inspect as I, named as NP, research as R
    cid = s.get("commission")
    cid = R.canonical(cid) if cid and R.is_commission_number(cid) else None
    if s.get("workspace") and name not in ("workspace_create", "ws_create", "release_workspace_create"):
        _workspace(s["workspace"], cid, principal)
    kind, what = NP.parse(s.get("population"))
    if kind == "workspace":
        _workspace(what, cid, principal)
    elif kind == "revision" and not await own_revision(principal, cid, what):
        raise NotHere("population: the current corpus, the adopted build, or a workspace or revision of your own commission")
    if not name.startswith(("library_", "bank_", "release_", "ops_")):
        await _source(source, a, cid, principal)
        if s.get("release") and s["release"] != (active := C.versions()["cascade"]["active_release"]):
            raise NotHere(f"the adopted release is {active}; leave `release` out")
        if s.get("build") and s["build"] not in (C.ordinary_build_name(), C.foundation_identity(C.ordinary_build_name()).get("build_id")):
            raise NotHere(f"the ordinary build is {C.ordinary_build_name()}; leave `build` out")
    base = (s.get("base") or "").removeprefix("exp:")
    if name in ("workspace_create", "ws_create") and HEX.fullmatch(base) and not await own_revision(principal, cid, base):
        raise NotHere("base: main, or a revision your commission's brief names or its own workspaces published")
