"""CascadeLibrary in the gateway: the `library` permission's MCP tools and REST operations.

The library service (cascade-library) owns all library data and is reached only over its Unix socket; this module
authenticates nothing itself — it passes the already-authenticated caller (principal, scopes, owner) to the service,
which enforces delivery decisions on every path that returns source text. The one operation that runs Lean,
`library_rebuild`, uses the ordinary sandboxed job path and records only what compiled against exactly what.
"""
from __future__ import annotations

import asyncio, json, os, re, subprocess

from . import core as C, facts as F, research as R, stated as ST

SOCK = os.environ.get("CASCADE_LIBRARY_SOCKET", "/run/cascade-library/library.sock")
# Principals treated as the Owner for delivery decisions, besides any admin-scoped token (comma list of token names).
OWNERS = {x.strip() for x in os.environ.get("CASCADE_LIBRARY_OWNERS", "").split(",") if x.strip()}


def caller(p: C.Principal):
    return {"principal": p.name, "scopes": list(p.scopes), "owner": p.is_owner or p.name in OWNERS}


async def request(method, path, body=None, timeout=900):
    try:
        reader, writer = await asyncio.wait_for(asyncio.open_unix_connection(SOCK), 10)
    except (OSError, asyncio.TimeoutError):
        raise C.GatewayError("the library service is not available")
    raw = json.dumps(body or {}).encode()
    writer.write(f"{method} {path} HTTP/1.1\r\nHost: library\r\nContent-Type: application/json\r\n"
                 f"Content-Length: {len(raw)}\r\nConnection: close\r\n\r\n".encode() + raw)
    await writer.drain()
    data = await asyncio.wait_for(reader.read(), timeout)
    writer.close()
    head, _, payload = data.partition(b"\r\n\r\n")
    return int(head.split()[1]), json.loads(payload or b"{}")


async def call(p: C.Principal, path, body=None, method="POST"):
    C.require(p, "library")
    code, res = await request(method, path, dict(body or {}, _caller=caller(p)))
    if code != 200:
        e = C.GatewayError(f"library refused ({code}): {res.get('error')}")
        e.status = code if code in (400, 403, 404, 409, 413) else 502
        raise e
    res.pop("ok", None)
    return res


# ------------------------------------------------------------------------------------------- operations

async def op_status(p):
    res = await call(p, "/status", method="GET")
    if (res.get("counts") or {}).get("bridge"):
        res["counts"]["bridge"] = (await op_query(p, record_type="bridge", limit=1))["count"]
    return res


async def op_search(p, query: str, record_type: str | None = None, include_texts: bool = True, limit: int = 20):
    return await call(p, "/search", {"query": query, "record_type": record_type, "include_texts": include_texts,
                                     "limit": limit})


async def op_read(p, source: str, first_page: int = 1, last_page: int | None = None):
    return await call(p, "/read", {"source": source, "first_page": first_page, "last_page": last_page or first_page})


def _lean(rec, f):
    """What a hypothesis of this record may be a piece of, and the code of the record's own Lean file, if it is there."""
    code = ST.code(rec["lean"]) if rec.get("lean") else None
    return ST.statements([str(x).split("@")[0] for x in rec.get("declarations") or []], f) + ([code] if code else []), code


def _evidence(x, lean, f, code):
    """PATH:THEOREM, where the file is there and the theorem is declared in it or in the corpus."""
    file, _, name = str(x).rpartition(":")
    if code and file == lean["path"]:
        return ST.declared(name, code) or ST.declaration(name, f)
    return ST.path(file) and (ST.declaration(name, f) or ST.declared(name, ST.code({"path": file})))


_NAMES: dict = {}                                        # (build, name) -> whether that build has it


def in_mathlib(names):
    """Those of these names that the active build's Mathlib, or a package under it, declares."""
    from . import inspect as I
    build = I.resolve_build()[1]["build_id"]
    new = {n for n in names if isinstance(n, str) and (build, n) not in _NAMES}
    rows = I.index_rows(new, build)
    _NAMES.update({(build, n): n in rows and not str(rows[n].get("package")).startswith("cascade") for n in new})
    return {n for n in names if isinstance(n, str) and _NAMES[build, n]}


def _held(rec, f):
    """A record as the service gives it, without what names nothing now; that is counted."""
    rec, held = dict(rec), 0
    texts, code = _lean(rec, f)

    def only(rows, ok):
        nonlocal held
        kept = [x for x in rows or [] if ok(x)]
        held += len(rows or []) - len(kept)
        return kept
    said = lambda x: ST.hypothesis(x, f, texts) or ST.declared(x, code)  # noqa: E731
    lean = rec.get("lean")
    if lean and code is None:
        rec["lean"], held = None, held + 1
    elif lean:
        rec["lean"] = dict(lean, main_theorems=only(lean.get("main_theorems"), lambda x: ST.declared(x, code)),
                           namespace=next(iter(only([lean["namespace"]] if lean.get("namespace") else [], lambda x: ST.namespace(x, code))), None))
    if "declarations" in rec:
        rec["declarations"] = only(rec["declarations"], lambda x: ST.citation(x, f))
    if rec.get("mathlib"):
        try:
            there = in_mathlib(rec["mathlib"])
        except (C.GatewayError, OSError):
            there = ()
        rec["mathlib"] = only(rec["mathlib"], lambda x: x in there)
    if rec.get("fidelity"):
        rec["fidelity"] = dict(rec["fidelity"], deviations=only(rec["fidelity"].get("deviations"), said))
    if rec.get("reviews"):
        rec["reviews"] = [dict(x, differs=only(x.get("differs"), said), declarations_compared=only(
            x.get("declarations_compared"), lambda n: ST.declaration(n, f) or ST.declared(n, code))) for x in rec["reviews"]]
    if rec.get("events"):
        rec["events"] = [dict(x, evidence_lean=only(x.get("evidence_lean"), lambda e: _evidence(e, lean, f, code)),
                              scope_change=only(x.get("scope_change"), said)) if x.get("type") == "assessment" else x for x in rec["events"]]
    if rec.get("obstruction") and not all(map(said, rec["obstruction"].values())):
        rec["obstruction"], held = None, held + 1
    return {**rec, **({"not_in_present_form": held} if held else {})}


def _check(record_type, r, judged, f):
    """Refuse a record that names what is not there. `judged`: the formalization or bridge that a review or an
    assessment is about. What else is wrong with a record, the service says: it knows the fields."""
    rows = lambda x, k: x[k] if isinstance(x, dict) and isinstance(x.get(k), list) else []  # noqa: E731
    rec, lean = judged or r, (judged or r).get("lean")
    if lean and not (isinstance(lean, dict) and isinstance(lean.get("path"), str)):
        raise C.GatewayError("lean: {path, revision, namespace, main_theorems}")
    texts, code = _lean({"lean": lean, "declarations": rows(rec, "declarations")}, f)
    if lean and not judged:
        if code is None:
            raise C.GatewayError("lean.path: a file of the repository, at lean.revision or on main; publish it, then register it")
        if not all(ST.declared(x, code) for x in rows(lean, "main_theorems")):
            raise C.GatewayError(f"lean.main_theorems: each is declared in {lean['path']}")
        if lean.get("namespace") and not ST.namespace(lean["namespace"], code):
            raise C.GatewayError(f"lean.namespace: one that {lean['path']} opens")
    obstruction = r.get("obstruction")
    for k, said in {"fidelity.deviations": rows(r.get("fidelity"), "deviations"), "differs": rows(r, "differs"), "scope_change": rows(r, "scope_change"),
                    "obstruction": list(obstruction.values()) if isinstance(obstruction, dict) else []}.items():
        if not all(ST.hypothesis(x, f, texts) or ST.declared(x, code) for x in said):
            raise C.GatewayError(f"{k}: each is a hypothesis as the Lean of this {record_type} writes it, or a declaration that states it")
    if not all(ST.declaration(x, f) or ST.declared(x, code) for x in rows(r, "declarations_compared")):
        raise C.GatewayError("declarations_compared: declarations of the corpus, or of the formalization's own file")
    if not all(_evidence(x, lean, f, code) for x in rows(r, "evidence_lean")):
        raise C.GatewayError("evidence_lean: each is PATH:THEOREM, a file of the repository and a theorem it declares")


JUDGES = {"review": "formalization", "assessment": "bridge"}


def _says_nothing(r):
    """A bridge whose Lean is not there and that cites no declaration: nothing of it can be read or checked."""
    return r["type"] == "bridge" and not r.get("lean") and not r.get("declarations")


async def op_query(p, limit=50, **filters):
    # all of them, and then `limit`: which bridges say nothing is known here, not by the service
    res, f = await call(p, "/query", {**{k: v for k, v in filters.items() if v not in (None, False, [], "")}, "limit": 500}), F.served()
    given, limit = len(res["records"]), min(max(int(limit or 50), 1), 500)
    if res["view"] == "full":
        records = [await asyncio.to_thread(_held, r, f) if r["type"] == "bridge" else r for r in res["records"]]
    else:
        # the service's listing leaves out the Lean a record has of its own and what an obstruction says: they are looked up first
        records, ids = [], [r["id"] for r in res["records"] if r["type"] in JUDGES.values()]
        full = {r["id"]: r for r in (await op_query(p, limit=500, ids=ids))["records"]} if ids else {}
        for r in res["records"]:
            if r["type"] in JUDGES.values():
                if (whole := full.get(r["id"])) is None:
                    continue
                lean = whole.get("lean") or {}
                r = dict(r, lean=lean.get("path"), main_theorems=lean.get("main_theorems") or [], declarations=whole.get("declarations") or [],
                         **({"obstruction": whole["obstruction"]} if whole.get("obstruction") else {}))
            records.append(r)
    records = [r for r in records if not _says_nothing(r)]
    shown = records[:limit]
    if res["view"] == "full":
        shown = [r if r["type"] == "bridge" else await asyncio.to_thread(_held, r, f) for r in shown]
    return dict(res, records=shown, count=res["count"] - given + len(records))


async def bound(p, commission, participant_id, op):
    C.require(p, "library")         # scope first, then the commission (design #79 step 3)
    return await R.bind(p, commission, participant_id, op)


async def op_register(p, record_type: str, record: dict, commission: str | None = None, participant_id: str | None = None, id: str | None = None,
                      request_id: str | None = None):
    b = await bound(p, commission, participant_id, f"library_register:{record_type}")
    if not b["commission"]:            # informal: sources and cards, written under the connection
        b = dict(b, participant_id=re.sub(r"[^A-Za-z0-9 ._:/-]+", "-", p.name).strip("-")[:80] or "client")
    if isinstance(record, dict) and record_type in (*JUDGES, *JUDGES.values()):
        judged = None
        if about := JUDGES.get(record_type):
            judged = next(iter((await call(p, "/query", {"ids": [str(record.get(about))]}))["records"]), None)
            if judged is None:
                raise C.NotFound(f"{about}: there is no such record")
        await asyncio.to_thread(_check, record_type, record, judged, F.served())
    if isinstance(record, dict) and record_type == "card" and isinstance(there := record.get("mathlib"), list) and there:
        if len(await asyncio.to_thread(in_mathlib, there)) != len(there):
            raise C.GatewayError("mathlib: each is a declaration of the pinned Mathlib by its full name, once (find_related_mathlib_results finds them)")
    return await call(p, "/register", {"record_type": record_type, "record": record,
                                       "participant_id": b["participant_id"], "commission": b["commission"],
                                       "_binding": b, "id": id, "request_id": request_id})


_TAG_COMMITS: dict = {}


def _release_commit(release: str):
    """(repository, tag, commit) of a Cascade release, the tag resolved once with git ls-remote."""
    rel = C.versions()["cascade"]["releases"].get(release)
    if not rel or not rel.get("repository") or not rel.get("tag"):
        raise C.GatewayError(f"release {release} has no repository/tag in VERSIONS.json")
    key = (rel["repository"], rel["tag"])
    if key not in _TAG_COMMITS:
        r = subprocess.run(["git", "ls-remote", f"https://github.com/{rel['repository']}",
                            f"refs/tags/{rel['tag']}^{{}}", f"refs/tags/{rel['tag']}"],
                           capture_output=True, text=True, timeout=30)
        lines = [ln.split() for ln in r.stdout.splitlines() if ln.strip()]
        peeled = [c for c, ref in lines if ref.endswith("^{}")]
        plain = [c for c, ref in lines if not ref.endswith("^{}")]
        commit = (peeled or plain or [None])[0]
        if r.returncode != 0 or not commit:
            raise C.GatewayError(f"cannot resolve {rel['repository']} tag {rel['tag']}: {r.stderr.strip()[:300]}")
        _TAG_COMMITS[key] = commit
    return rel["repository"], rel["tag"], _TAG_COMMITS[key]


def _find_lakefile(workspace: str, rec: dict, lakefile: str | None):
    """The package directory to build: the given lakefile, else the record's build.lakefile, else the nearest
    lakefile.toml above the record's Lean file."""
    cand = lakefile or (rec.get("build") or {}).get("lakefile")
    if cand:
        cand = cand.strip().removesuffix("/lakefile.toml").removesuffix("lakefile.toml").rstrip("/")
        C.read_file(workspace, f"{cand}/lakefile.toml" if cand else "lakefile.toml")
        return cand
    parts = rec["lean"]["path"].split("/")[:-1]
    while parts:
        d = "/".join(parts)
        try:
            C.read_file(workspace, f"{d}/lakefile.toml")
            return d
        except Exception:  # noqa: BLE001 - not here; keep climbing
            parts.pop()
    raise C.GatewayError("no lakefile.toml above the record's Lean file; pass lakefile=")


def _closure(workspace: str, pkg: str):
    """The package and every package it requires by relative path, as workspace-relative directories."""
    import tomllib
    seen, todo, out = set(), [pkg], []
    while todo:
        d = os.path.normpath(todo.pop())
        if d in seen:
            continue
        if d.startswith("..") or os.path.isabs(d):
            raise C.GatewayError(f"a path requirement leaves the workspace: {d}")
        seen.add(d)
        req = tomllib.loads(C.read_file(workspace, f"{d}/lakefile.toml")).get("require", []) or []
        out.append((d, req))
        todo += [f"{d}/{r['path']}" for r in req if "path" in r]
    return out


def _check_cascade_pin(closure, release: str):
    """Every `cascade` git requirement must name the release's repository at its tag's commit (or the tag itself):
    the sandbox serves it from the workspace foundation, so a different pin is refused, never substituted."""
    found = []
    for d, req in closure:
        for r in req:
            if "path" in r or r.get("name") != "cascade":
                continue
            repo, tag, commit = _release_commit(release)
            url = (r.get("git") or "").removesuffix(".git").rstrip("/")
            if url.lower() != f"https://github.com/{repo}".lower():
                raise C.GatewayError(f"{d}: cascade requirement points at {url}, not the release repository {repo}")
            if r.get("rev") not in (commit, tag, f"refs/tags/{tag}"):
                raise C.GatewayError(f"{d}: cascade is pinned to {r.get('rev')}, but release {release} is "
                                     f"{repo}@{tag} = {commit}; rebuild in a workspace pinned to that release")
            found.append({"package": d, "rev": r.get("rev"), "release": release, "tag": tag, "commit": commit})
    return found


async def op_rebuild(p, record: str, workspace: str, commission: str, participant_id: str, mode: str = "elab",
                     lakefile: str | None = None):
    """Compile a bridge's or formalization's Lean in a workspace and record a build event: the result and the
    exact revisions involved. mode="elab" (default) elaborates the record's file against the workspace foundation;
    mode="lakefile" runs `lake build` of the record's own Lake package, offline, with its pins checked against the
    workspace's release and build. Never writes an assessment or changes a status."""
    C.require(p, "lean")
    b = await bound(p, commission, participant_id, "library_rebuild")
    participant_id = b["participant_id"]
    if mode not in ("elab", "lakefile"):
        raise C.GatewayError("mode: elab or lakefile")
    got = await call(p, "/query", {"ids": [record]})
    if not got["records"]:
        raise C.NotFound(f"no record {record}")
    rec = got["records"][0]
    if rec["type"] not in JUDGES.values():
        raise C.GatewayError("rebuild applies to bridges and formalizations")
    if not rec.get("lean"):
        raise C.GatewayError(f"{record} has no Lean of its own to compile: " + (
            "it cites declarations of the corpus, which is built and checked on its own" if rec.get("declarations")
            else "it names none"))
    path = rec["lean"]["path"]
    meta = C.get_ws(workspace, p)
    commit = C.git(workspace, "rev-parse", "HEAD").strip()
    dirty = bool(C.git(workspace, "status", "--porcelain", "--untracked-files=no").strip())
    file_dirty = bool(C.git(workspace, "status", "--porcelain", "--", path).strip())
    extra, diag = {}, []
    if mode == "lakefile":
        pkg = _find_lakefile(workspace, rec, lakefile)
        closure = _closure(workspace, pkg)
        dirs = [d for d, _ in closure]
        if not any(path.startswith(d + "/") for d in dirs):
            raise C.GatewayError(f"the record's Lean file {path} is in none of {dirs} (package {pkg} and what it requires)")
        cascade_pins = _check_cascade_pin(closure, meta.get("release"))
        pkg_dirty = bool(C.git(workspace, "status", "--porcelain", "--", *dirs).strip())
        job, out, err = await C.run_job(workspace, "elab", ["lakebuild", pkg])
        report = C.parse_json_tail(out) or {}
        ok = bool(report.get("ok")) and not report.get("sorry_warnings") and not report.get("fetched_anything")
        diag = list(report.get("errors") or [])
        if report.get("sorry_warnings"):
            diag.append(f"{report['sorry_warnings']} declaration(s) use sorry")
        if report.get("error"):
            diag.append(str(report["error"])[:2000])
        extra = {"mode": "lakefile", "lakefile": f"{pkg}/lakefile.toml", "lake_jobs": report.get("jobs"),
                 "cascade_pins": cascade_pins, "pins_matched": report.get("pins_matched"),
                 "package_dirty": pkg_dirty, "fetched_anything": report.get("fetched_anything"),
                 "resolution": "offline: cascade served from the workspace foundation, other packages from its "
                               "checkouts at the same revisions"}
        file_dirty = file_dirty or pkg_dirty
        extra["packages"] = dirs
    else:
        job, out, err = await C.run_job(workspace, "elab", ["check", path])
        report = C.parse_json_tail(out) or {}
        ok = bool(report.get("ok"))
        for m in report.get("modules", []) or []:
            for row in m.get("rows", []) or []:
                for e in (row.get("errors") or [])[:5]:
                    diag.append(str(e)[:400])
        extra = {"mode": "elab"}
    env = {"workspace": workspace, "branch": meta.get("branch"), "commit": commit, "tree_dirty": dirty,
           "file_dirty": file_dirty, "release": meta.get("release"), "build_id": meta.get("build_id"),
           "pinned_revision": rec["lean"].get("revision"),
           "matches_pinned_revision": (rec["lean"].get("revision") in (None, commit)) and not file_dirty, **extra}
    res = await call(p, "/record_build", {"record": record, "participant_id": participant_id,
                                          "commission": b["commission"], "environment": env,
                                          "result": "compiled" if ok else "failed", "job": job.get("job") if isinstance(job, dict) else None,
                                          "diagnostics": "\n".join(diag) or (err[-2000:] if not ok else "")})
    res["note"] = ("A build event records compilation only. Whether the relationship survived, narrowed, "
                   "strengthened or failed is an assessment an investigator registers, citing proof or counterexample.")
    return res


async def op_export(p, workspace: str, commission: str, participant_id: str):
    """Write the public-tier registry (never source text) into a workspace as JSON under library/; publish it
    with workspace_publish."""
    C.require(p, "lean")
    await bound(p, commission, participant_id, "library_export")
    files, f = (await call(p, "/export", {}))["files"], F.served()
    for x in files:
        if "type" in (rec := json.loads(x["content"])):
            x["content"] = json.dumps(await asyncio.to_thread(_held, rec, f), indent=1, ensure_ascii=False) + "\n"
    written = [C.write_file(workspace, f["path"], f["content"])["path"] for f in files]
    return {"workspace": workspace, "written": len(written), "paths": written[:200],
            "next": "workspace_publish to commit and push these files"}


# ------------------------------------------------------------------------------------------- MCP + REST

def register(mcp, me, RO):
    """Add the library tools to the gateway's MCP server; returns the REST operations."""

    @mcp.tool(annotations=RO)
    async def library_status() -> dict:
        """CascadeLibrary: record counts, texts held, bridges unassessed at current revisions, formalizations with
        unreviewed cards."""
        return await op_status(me())

    @mcp.tool(annotations=RO)
    async def library_search(query: str, record_type: str | None = None, include_texts: bool = True,
                             limit: int = 20) -> dict:
        """Search the library's records (sources, cards, formalizations, bridges) and the texts it holds.
        Text snippets appear only where the source's delivery setting allows them to you; otherwise you see which
        pages match, never their text."""
        return await op_search(me(), query, record_type, include_texts, limit)

    @mcp.tool(annotations=RO)
    async def library_read(source: str, first_page: int = 1, last_page: int | None = None) -> dict:
        """Read up to 15 pages of a held source (SRC-…), if its delivery setting allows passages to you. Restate
        what you use in extraction cards in your own words; quotation is the justified exception."""
        return await op_read(me(), source, first_page, last_page)

    @mcp.tool(annotations=RO)
    async def library_query(record_type: str | None = None, ids: list[str] | None = None,
                            tradition: str | None = None, touches: str | None = None, kind: str | None = None, source: str | None = None,
                            status: str | None = None, unassessed: bool = False, lacking_review: bool = False,
                            limit: int = 50,
                            view: str | None = None) -> dict:
        """Structured queries over the registry, with derived state: e.g. record_type="card", source="SRC-0003";
        record_type="bridge", unassessed=true (no verdict on the current claim and pins; a rebuild alone never unseats one);
        lacking_review=true (formalizations whose current revision has unreviewed cards); touches="FRM-0002".
        view="brief" (the default for listings): a few lines per record, with its revision, review and assessment
        state and delivery restriction; view="full" (the default when you name ids): complete records."""
        return await op_query(me(), record_type=record_type, ids=ids, tradition=tradition, touches=touches, kind=kind, source=source, status=status,
                              unassessed=unassessed, lacking_review=lacking_review, limit=limit, view=view)

    @mcp.tool()
    async def library_register(record_type: str, record: dict, commission: str | None = None, participant_id: str | None = None,
                               id: str | None = None, request_id: str | None = None) -> dict:
        """Create (no id) or update (id) a library record. record_type: source | card | formalization | bridge,
        or an event: review (scoped fidelity review of a formalization, by a critic other than its author,
        comparing cited definitions with named Lean declarations; refused from anyone who created or updated the
        formalization, identified by commission and participant) | assessment (an investigator's judgment of a
        bridge — survived/narrowed/strengthened/failed — citing the Lean proof or counterexample and naming the
        claim_revision you examined, from library_query; refused from a librarian)
        | delivery (owner only).
        Call library_guide for each record's fields. participant_id names who is writing."""
        return await op_register(me(), record_type, record, commission, participant_id, id, request_id)

    @mcp.tool(annotations=RO)
    def library_guide() -> dict:
        """The registry's record fields and rules."""
        C.require(me(), "library")
        return GUIDE

    @mcp.tool()
    async def library_rebuild(record: str, workspace: str, commission: str, participant_id: str,
                              mode: str = "elab", lakefile: str | None = None) -> dict:
        """Compile a bridge's or formalization's Lean in a workspace (sandboxed) and record a build event:
        compiled/failed plus the exact commit, build and release. It makes no mathematical judgment.
        mode="elab" (default): elaborate the record's file against the workspace foundation. mode="lakefile": run
        `lake build` of the record's own Lake package (lakefile= its directory, else the record's build.lakefile,
        else the nearest lakefile.toml), offline: cascade must be pinned to the workspace release's tag commit and
        Mathlib to the build's revision; a companion that imports Cascade fails here, as it should."""
        return await op_rebuild(me(), record, workspace, commission, participant_id, mode, lakefile)

    @mcp.tool()
    async def library_export(workspace: str, commission: str, participant_id: str) -> dict:
        """Write the public-tier registry as JSON under library/ in a workspace (never source text), for
        workspace_publish."""
        return await op_export(me(), workspace, commission, participant_id)

    return {
        "library_status": (lambda: op_status(me()), True),
        "library_search": (lambda **k: op_search(me(), **k), True),
        "library_read": (lambda **k: op_read(me(), **k), True),
        "library_query": (lambda **k: op_query(me(), **k), True),
        "library_register": (lambda **k: op_register(me(), **k), True),
        "library_rebuild": (lambda **k: op_rebuild(me(), **k), True),
        "library_export": (lambda **k: op_export(me(), **k), True),
        "library_guide": (lambda: (C.require(me(), "library"), GUIDE)[1], False),
    }


DECLARATIONS = ("cite declarations the corpus already has: `declarations` [Name, or Name@statement digest], kept at the "
                "digest they had; `existing` finds them. Give `lean` only for mathematics no declaration states. The "
                "record is never rewritten when a name moves: derived.now shows what each is now")

GUIDE = {
    "about": "A record describes an external source, cites Lean that states or checks something, or gives a verdict on "
             "such a citation with what it rests on. A list of hypotheses or declarations holds pieces of the statements "
             "concerned, as Lean writes them, or names of declarations; each is looked up, when written and when read. "
             "Whether a source's identifier is that of the work described, and whether a card says what the source says, "
             "nothing here checks: compare them with the source.",
    "records": {
        "source": {"required": ["kind", "title", "authors", "access.provenance", "access.license",
                                "identifiers {doi | arxiv | isbn | url | a catalogue's name: the number, handle or address there}"],
                   "optional": ["year", "venue", "traditions",
                                "access.license_source", "access.verified_on"],
                   "enums": {"kind": ["paper", "book", "chapter", "thesis", "report", "notes", "encyclopedia-entry"]},
                   "rules": ["a source is outside literature: it has an identifier there, or the Owner has given its text; "
                             "an older work has its address in a library's or an archive's catalogue. With neither it is not "
                             "served, nor are cards on it",
                             "provenance = where our copy came from; license = the actual reuse terms (R4)",
                             "holding/file_ref are set when the owner ingests a text; delivery only by the owner",
                             "new sources default to delivery passages=owner, snippets=none"]},
        "card": {"required": ["source", "locator", "item", "name", "statement"],
                 "optional": ["hypotheses", "authors_framing", "mathlib [declarations of the pinned Mathlib, by full name]",
                              "quotations [{text, locator, justification}]"],
                 "enums": {"item": ["definition", "theorem", "construction", "example", "counterexample",
                                    "assumption", "remark"],
                           "quotations.justification": ["exact-wording", "definition", "attribution"]},
                 "rules": ["restate in your own words and notation, with the page/number locator (R3)",
                           "a 12-word verbatim run from a held text is refused unless declared as a quotation "
                           "with its justification", "say what the source says; what it bears on here is shown by "
                           "the Lean that renders it"]},
        "formalization": {"required": ["renders [CARD…]", "declarations, or lean.path and lean.revision (commit)"],
                          "optional": ["lean.namespace", "lean.main_theorems", "build {release, build_id, mathlib_commit, lakefile}",
                                       "fidelity.headline_results", "fidelity.examples_reproduced",
                                       "fidelity.counterexamples_reproduced",
                                       "fidelity.deviations [hypotheses or declarations that differ]", "status (draft|kernel-checked)"],
                          "rules": [DECLARATIONS, "companion code never imports canonical Cascade",
                                    "reviews are registered separately (record_type=review)"]},
        "review": {"required": ["formalization", "revision", "scope [CARD… rendered by it]", "verdict",
                                "declarations_compared [Lean names]",
                                "differs [hypotheses or declarations] (required unless faithful)"],
                   "enums": {"verdict": ["faithful", "faithful-with-noted-deviations", "unfaithful"]},
                   "rules": ["the critic must not be the formalization's author: anyone who created or updated it, "
                             "identified by commission and participant_id (critic-1 of B3-A14 is not critic-1 of B3-A15)",
                             "compare each cited definition and hypothesis with the Lean declaration directly; the "
                             "author's deviations list is input, not the object of review",
                             "a review covers only its scope at its revision; it is void once the revision moves"]},
        "bridge": {"required": ["kind", "endpoints [{ref, revision} ×2]", "declarations, or lean.path and lean.main_theorems"],
                   "optional": ["lean.revision", "build {release, build_id, mathlib_commit, lakefile}", "status"],
                   "enums": {"kind": ["representation", "correspondence", "common-generalization", "obstruction"],
                             "status": ["unchecked", "kernel-checked", "reviewed (owner sets)"]},
                   "rules": [DECLARATIONS, "what a bridge claims is what its declarations state; "
                             "derived.assessment says whether its verdict is of the present mathematics",
                             "when `existing` shows that a bridge's own Lean restates a corpus declaration, cite that "
                             "declaration and drop the Lean the next time the record is edited",
                             "a CASCADE endpoint's revision is {math_version, commit}; other endpoints a commit",
                             "an obstruction must give obstruction.translation_class (S) and obstruction.property (P), each a declaration or a piece of the bridge's Lean",
                             "build events come only from library_rebuild and carry no judgment", "mode=lakefile builds the record's own Lake package offline (design 6.2); prefer it for companions and bridges"]},
        "assessment": {"required": ["bridge", "endpoint_revisions [2]",
                                    "claim_revision (the bridge's derived.claim_revision when you read it)",
                                    "judgment", "evidence_lean [path:theorem…]: the proof or the counterexample"],
                       "optional": ["scope_change [hypotheses or declarations] (required for narrowed/strengthened)"],
                       "enums": {"judgment": ["survived", "narrowed", "strengthened", "failed"]},
                       "rules": ["an investigator's judgment: refused from a librarian",
                                 "a verdict belongs to the claim and code you examined: claim_revision identifies the "
                                 "bridge's kind, obstruction (translation class, property) and Lean path, "
                                 "revision and main theorems, or the declarations cited; editing any of them leaves the bridge awaiting a new "
                                 "assessment, while status, build or namespace edits don't",
                                 "a rebuild records compilation only; a fresh judgment establishes the verdict on a "
                                 "revised claim"]},
        "delivery": {"owner only": True, "required": ["source", "passages", "snippets", "basis"],
                     "enums": {"passages": ["none", "owner", "commissioned-investigators", "any-authenticated"],
                               "snippets": ["none", "same-as-passages"]}},
    },
}
