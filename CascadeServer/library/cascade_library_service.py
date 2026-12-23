#!/usr/bin/env python3
"""CascadeLibrary registry service.

Runs as cascade-library, the only identity that can read the library's data: the public-tier registry (sources,
extraction cards, formalizations, bridges) and the restricted store of full texts. Listens on a
Unix socket that only the gateway's group (cascade-libraryclient) can open; no TCP listener, no network namespace.

Principles enforced here, not just documented:
  * Holding a text and delivering it are separate permissions. Every path that returns source text (read, search
    snippets) checks the source's `delivery` against the caller (R2, R6). Only the owner sets delivery.
  * Provenance (where our copy came from) and license (actual terms) are separate fields (R4).
  * Extraction cards restate; they do not reproduce. A card whose text shares a long verbatim run with a held
    source is refused unless that passage is declared as a justified quotation (R3).
  * Compilation is not judgment. Build events are written only by the gateway's rebuild operation and carry the
    exact revisions involved; whether a relationship survived, narrowed, strengthened or failed is an investigator's
    `assessment`, which must cite its evidence.
  * Fidelity reviews are scoped (named cards at a named revision), by a critic other than the author, and are
    reported void once the formalization's revision moves.
  * A source is outside literature: it carries an identifier somebody else gave it (DOI, arXiv, ISBN, a catalogue's
    number, a publisher's or archive's address), or its text is held here. One with neither is not served, nor are cards
    on it. Whether the identifier is that of the work described, and whether a card says what its source says, no rule
    here can tell: a reader compares them.
  * Whether a hypothesis, a declaration or a Lean file that a record names is there, the gateway looks up in the
    mathematics (stated.py), when the record is written and when it is read.
  * A bridge or formalization cites existing declarations wherever they establish it (`declarations`, kept as
    Name@statement digest), and names Lean of its own only for mathematics nothing else states. Citations are never
    rewritten: what each is now comes from the corpus's shared resolver, read from the served edition (CE-39.6).

The gateway passes the authenticated caller as `_caller` = {principal, scopes, owner}; the socket's group
permission is what makes that trustworthy. Endpoints (JSON over HTTP/1.1): GET /status; POST /register, /search,
/read, /query, /export, /record_build, /ingest, /withdraw.
"""
import hashlib, json, os, re, shutil, socketserver, subprocess, sys, threading, time, traceback
from http.server import BaseHTTPRequestHandler
from pathlib import Path

ROOT = Path(os.environ.get("CASCADE_LIBRARY_ROOT", "/srv/cascade-library"))
SOCK = os.environ.get("CASCADE_LIBRARY_SOCKET", "/run/cascade-library/library.sock")
REC, RESTRICTED, INBOX, REQ = ROOT / "records", ROOT / "restricted", ROOT / "inbox", ROOT / "requests"
JOURNAL = ROOT / "journal.jsonl"
IDS = ROOT / "ids.json"            # per-type high-water mark: record numbers are never reused
LOCK = threading.Lock()
sys.path.append(str(Path(__file__).resolve().parent))      # cascade_resolver.py, installed beside this file (-I)
try:
    from cascade_resolver import CITED, Served
    SERVED = Served(os.environ.get("CASCADE_RESOLVER_TABLE", "/srv/cascade/shared/corpus/current/resolver/resolver.json"),
                    lambda m: print(f"library: {m}", file=sys.stderr))
except ImportError:
    CITED = SERVED = None

TYPES = {"source": "SRC", "card": "CARD", "formalization": "FRM", "bridge": "BRG", "question": "OQ"}
SERVED_TYPES = ("source", "card", "formalization", "bridge")     # `question` records are kept, not served or written
PREFIX_TYPE = {v: k for k, v in TYPES.items()}
ID_RE = re.compile(r"^(SRC|CARD|FRM|BRG|OQ)-\d{4,6}$")
RID_RE = re.compile(r"^[A-Za-z][A-Za-z0-9._-]{5,63}$")
PART_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9 ._:/-]{0,79}$")
DELIVERY = ("none", "owner", "commissioned-investigators", "any-authenticated")
SNIPPETS = ("none", "same-as-passages")
DEFAULT_DELIVERY = {"passages": "owner", "snippets": "none", "basis": "default until the owner decides",
                    "decided_by": "default"}
SHINGLE = 12          # words: a verbatim run this long from a held text is treated as reproduction (R3)
MAX_READ_PAGES = 15


def now():
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


def canon(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def atomic(path: Path, obj):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(f".{path.name}.tmp")
    with open(tmp, "w") as f:
        json.dump(obj, f, indent=1, ensure_ascii=False)
        f.flush(); os.fsync(f.fileno())
    os.replace(tmp, path)


def journal(entry):
    with open(JOURNAL, "a") as f:
        f.write(canon(dict(entry, at=now())) + "\n"); f.flush(); os.fsync(f.fileno())


class Bad(Exception):
    code = 400


class Forbidden(Bad):
    code = 403


class Missing(Bad):
    code = 404


class Conflict(Bad):
    code = 409


# ------------------------------------------------------------------------------------------- storage

def rpath(rid):
    return REC / PREFIX_TYPE[rid.split("-")[0]] / f"{rid}.json"


def load(rid, want=None):
    if not isinstance(rid, str) or not ID_RE.match(rid):
        raise Bad(f"not a record id: {rid!r}")
    if want and not rid.startswith(TYPES[want] + "-"):
        raise Bad(f"{rid} is not a {want}")
    p = rpath(rid)
    if not p.exists():
        raise Missing(f"no record {rid}")
    return json.loads(p.read_text())


def exists(rid):
    return isinstance(rid, str) and bool(ID_RE.match(rid)) and rpath(rid).exists()


def all_records(typ=None):
    for t in ([typ] if typ else TYPES):
        d = REC / t
        if d.exists():
            for p in sorted(d.glob("*.json")):
                yield json.loads(p.read_text())


# What a work is known by outside this repository: each key has its own form, and any other key takes a catalogue's.
DOI = r"(?:https?://(?:dx\.)?doi\.org/|doi:\s*)?10\.\d{4,9}/\S{1,200}"
ARCHIVE = ("acc-phys|adap-org|alg-geom|ao-sci|astro-ph|atom-ph|bayes-an|chao-dyn|chem-ph|cmp-lg|comp-gas|cond-mat|cs|dg-ga|econ|eess|funct-an|gr-qc|"
           "hep-ex|hep-lat|hep-ph|hep-th|math|math-ph|mtrl-th|nlin|nucl-ex|nucl-th|patt-sol|physics|plasm-ph|q-alg|q-bio|q-fin|quant-ph|solv-int|stat|supr-con")
ARXIV = (rf"(?:arXiv:\s*|https?://arxiv\.org/(?:abs|pdf)/)?(?:\d{{4}}\.\d{{4,5}}|(?:{ARCHIVE})(?:\.[A-Z]{{2}})?/\d{{7}})(?:v\d+)?"
         rf"(?: \[(?:{ARCHIVE})(?:\.(?:[A-Z]{{2}}|[a-z]{{2,5}}-[a-z]{{2,4}}))?\])?")
ADDRESS = r"https?://[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+(?::\d+)?(?:/\S{0,400})?"
HANDLE = r"hdl:\s*\d{1,9}(?:\.\d+)*/\S{1,200}"
NUMBER = r"(?:[A-Za-z]{1,12}(?:[-/]|:? ?))?\d[\dXx ./:-]{3,40}(?:v\d+)?|[0-9a-f]{40}"
FORMS = {"doi": re.compile(DOI, re.I), "arxiv": re.compile(ARXIV), "url": re.compile(ADDRESS)}
CATALOGUE = re.compile("|".join((DOI, ARXIV, ADDRESS, HANDLE, NUMBER)))
OWN = re.compile(r"willwhittakerdhp|cascade-development-environment|cascadelab\.dev|claude\.ai(?:/|$)", re.I)


def is_isbn(v):
    d = re.sub(r"^ISBN(?:-1[03])?:?\s*|[ -]", "", v, flags=re.I).upper()
    if re.fullmatch(r"\d{9}[\dX]", d):
        return sum((10 - i) * (10 if x == "X" else int(x)) for i, x in enumerate(d)) % 11 == 0
    return bool(re.fullmatch(r"97[89]\d{10}", d)) and sum((3 if i % 2 else 1) * int(x) for i, x in enumerate(d)) % 10 == 0


def is_external(k, v):
    if not isinstance(v, str) or not KEY.fullmatch(k) or OWN.search(v):
        return False
    return is_isbn(v) if k.lower() == "isbn" else bool(FORMS.get(k.lower(), CATALOGUE).fullmatch(v))


def established(src):
    return (src.get("access") or {}).get("holding") == "stored" or any(is_external(k, v) for k, v in (src.get("identifiers") or {}).items())


def served(typ=None):
    """The records there are for a reader: sources, what they say, and citations of Lean that establish something."""
    known = {r["id"]: established(r) for r in all_records("source")}
    for r in all_records(typ):
        if not known.get(r["id"] if r["type"] == "source" else r.get("source") if r["type"] == "card" else None, r["type"] not in ("source", "card")):
            continue
        if r["type"] in SERVED_TYPES and not (r["type"] == "bridge" and not r.get("lean") and not r.get("declarations")):
            yield r


def _num(rid, prefix):
    if isinstance(rid, str) and ID_RE.match(rid) and rid.startswith(prefix + "-"):
        return int(rid.split("-")[1])
    return 0


def _high_water():
    """Per-type highest number ever issued. Seeded (once) from the journal and the records on disk, so a number
    stays spent after its record file is removed; afterwards ids.json is authoritative and only grows."""
    try:
        hw = json.loads(IDS.read_text())
    except (FileNotFoundError, ValueError):
        hw = {}
        if JOURNAL.exists():
            for line in JOURNAL.read_text().splitlines():
                try:
                    e = json.loads(line)
                except ValueError:
                    continue
                for t, pre in TYPES.items():
                    hw[t] = max(hw.get(t, 0), _num(e.get("id"), pre))
    return hw


def next_id(typ):
    """Never reuses a number: max(high-water mark, highest record on disk) + 1, persisted before it is used.
    Callers hold LOCK (all writes do)."""
    d = REC / typ
    d.mkdir(parents=True, exist_ok=True)
    hw = _high_water()
    n = max([hw.get(typ, 0)] + [_num(p.stem, TYPES[typ]) for p in d.glob("*.json")]) + 1
    hw[typ] = n
    atomic(IDS, hw)
    return f"{TYPES[typ]}-{n:04d}"


# ------------------------------------------------------------------------------------------- callers

def caller(b):
    c = b.get("_caller") or {}
    if not isinstance(c, dict) or not c.get("principal"):
        raise Forbidden("no caller (requests come through the gateway)")
    return {"principal": str(c["principal"]), "scopes": list(c.get("scopes") or []), "owner": bool(c.get("owner"))}


def may(level, c):
    if level == "owner":
        return c["owner"]
    if level == "commissioned-investigators":
        return c["owner"] or "library" in c["scopes"]
    if level == "any-authenticated":
        return True
    return False


def delivery_of(src):
    return dict(DEFAULT_DELIVERY, **(src.get("access", {}).get("delivery") or {}))


def may_passages(src, c):
    return src.get("access", {}).get("holding") == "stored" and may(delivery_of(src)["passages"], c)


def may_snippets(src, c):
    return delivery_of(src)["snippets"] == "same-as-passages" and may_passages(src, c)


# ------------------------------------------------------------------------------------------- validation

def s(b, k, n=4000, required=True):
    v = b.get(k)
    if v is None and not required:
        return None
    if not isinstance(v, str) or not v.strip() or len(v) > n:
        raise Bad(f"{k} is required (text up to {n} characters)")
    return v.strip()


def strs(b, k, n=50, m=300, required=False):
    v = b.get(k)
    if v is None and not required:
        return []
    if not (isinstance(v, list) and len(v) <= n and all(isinstance(x, str) and 0 < len(x) <= m for x in v)):
        raise Bad(f"{k} must be a list of up to {n} strings")
    if required and not v:
        raise Bad(f"{k} must not be empty")
    return v


def enum(b, k, opts, default=None):
    v = b.get(k, default)
    if v not in opts:
        raise Bad(f"{k} must be one of {list(opts)}")
    return v


def ids(b, k, typ=None, required=False):
    v = strs(b, k, 200, 20, required)
    for x in v:
        if not exists(x) or (typ and not x.startswith(TYPES[typ] + "-")):
            raise Bad(f"{k}: {x} is not an existing {typ or 'record'}")
    return v


def participant(b, k="participant_id"):
    v = b.get(k)
    if not isinstance(v, str) or not PART_RE.match(v):
        raise Bad(f"{k} is required (1-80 plain characters): who is writing this, e.g. a commission role")
    return v


def fields(r, *known):
    """Refuse a field a record does not have, so that nothing is written where nobody will read it."""
    if extra := sorted(set(r) - set(known)):
        raise Bad(f"no field {', '.join(extra)}; the record has {', '.join(known)}")


KEY = re.compile(r"[A-Za-z]{2,16}")
REVISION = re.compile(r"(?:d-)?[0-9a-f]{6,64}|v?\d+(?:\.\d+){1,3}")        # a commit, cited declarations, or a release
VERSION = r"\d+(?:\.\d+){1,3}(?:-?rc\d+)?"
BUILD = {"release": re.compile(VERSION), "build_id": re.compile(rf"{VERSION}(?:\+lean{VERSION})?"), "mathlib_commit": re.compile(r"[0-9a-f]{40}")}


def build_of(b, lean):
    """The keys of `build` that say what they are for; `lakefile` is one above the record's own Lean file."""
    out = {k: b[k] for k, p in BUILD.items() if isinstance(b.get(k), str) and p.fullmatch(b[k])}
    file = b.get("lakefile")
    if isinstance(file, str) and re.fullmatch(r"([^/]+/)*lakefile\.toml", file) and str((lean or {}).get("path")).startswith(file.removesuffix("lakefile.toml")):
        out["lakefile"] = file
    return out


def v_build(r, lean):
    b = r.get("build") or {}
    if not isinstance(b, dict) or build_of(b, lean) != b:
        raise Bad("build: {release, build_id, mathlib_commit, lakefile}, each optional: a version, a build's id, a full "
                  "commit, and a lakefile.toml above the record's own Lean file")
    return b


def revision(e):
    """An endpoint's revision, if it is one: a commit, or for CASCADE {math_version, commit}; else None."""
    e = {k: e.get(k) for k in ("math_version", "commit")} if isinstance(e, dict) else e
    return e if all(isinstance(v, str) and REVISION.fullmatch(v) for v in (e.values() if isinstance(e, dict) else [e])) else None


def v_source(r, c, old):
    fields(r, "kind", "title", "authors", "year", "venue", "identifiers", "traditions", "access")
    out = {"kind": enum(r, "kind", ("paper", "book", "chapter", "thesis", "report", "notes", "encyclopedia-entry")),
           "title": s(r, "title", 500), "authors": strs(r, "authors", 40, 200, True),
           "year": r.get("year"), "venue": s(r, "venue", 500, False), "identifiers": r.get("identifiers") or {},
           "traditions": strs(r, "traditions", 20, 80)}
    if out["year"] is not None and not (isinstance(out["year"], int) and 1000 <= out["year"] <= 2100):
        raise Bad("year must be an integer or null")
    if not isinstance(out["identifiers"], dict) or not all(is_external(k, v) for k, v in out["identifiers"].items()):
        raise Bad("identifiers: {doi, arxiv, isbn, url or a catalogue's name: the number, handle or address there}, each one that the work has outside "
                  "this repository")
    a = r.get("access") or {}
    if not isinstance(a, dict):
        raise Bad("access must be an object")
    if "delivery" in a or "holding" in a or "file_ref" in a:
        raise Bad("access.holding/file_ref are set by ingestion and access.delivery by the owner (register a "
                  "'delivery' record); leave them out")
    prev = (old or {}).get("access", {})
    out["access"] = {"provenance": s(a, "provenance", 500), "license": s(a, "license", 300),
                     "license_source": s(a, "license_source", 1000, False),
                     "verified_on": s(a, "verified_on", 40, False),
                     "holding": prev.get("holding", "record-only"), "file_ref": prev.get("file_ref"),
                     "delivery": prev.get("delivery") or dict(DEFAULT_DELIVERY, set_at=now())}
    if not established(out) and not c["owner"]:
        raise Bad("identifiers: a source is outside literature, so it names what it is known by there: a DOI, an arXiv or "
                  "ISBN number, a catalogue's number, or its address at a publisher, library or archive")
    return out


QUOTED_FOR = ("exact-wording", "definition", "attribution")


def v_card(r, c, old):
    fields(r, "source", "locator", "item", "name", "statement", "hypotheses", "authors_framing", "mathlib", "quotations")
    src = s(r, "source", 20)
    if not established(load(src, "source")):
        raise Bad(f"source: {src} has no outside identifier and its text is not held, so nothing can be said to be in it")
    out = {"source": src, "locator": s(r, "locator", 300),
           "item": enum(r, "item", ("definition", "theorem", "construction", "example", "counterexample",
                                    "assumption", "remark")),
           "name": s(r, "name", 300), "statement": s(r, "statement", 8000),
           "hypotheses": strs(r, "hypotheses", 40, 2000), "authors_framing": s(r, "authors_framing", 4000, False),
           "mathlib": strs(r, "mathlib", 40, 300), "quotations": []}
    q = r.get("quotations") or []
    if not isinstance(q, list) or len(q) > 10:
        raise Bad("quotations must be a list (at most 10)")
    for x in q:
        if not isinstance(x, dict):
            raise Bad("each quotation is {text, locator, justification}")
        out["quotations"].append({"text": s(x, "text", 1500), "locator": s(x, "locator", 300),
                                  "justification": enum(x, "justification", QUOTED_FOR)})
    reproduction_check(out)
    return out


def words(t):
    return re.findall(r"[a-z0-9]+", t.lower())


def shingles(ws, n=SHINGLE):
    return {" ".join(ws[i:i + n]) for i in range(max(0, len(ws) - n + 1))}


def reproduction_check(card):
    """R3: refuse a card that reproduces a held text verbatim outside its declared quotations."""
    pf = RESTRICTED / card["source"] / "pages.json"
    if not pf.exists():
        return
    quoted = set().union(*[shingles(words(q["text"])) for q in card["quotations"]] or [set()])
    mine = set()
    for k in ("statement", "authors_framing"):
        if card.get(k):
            mine |= shingles(words(card[k]))
    for h in card["hypotheses"]:
        mine |= shingles(words(h))
    mine -= quoted
    if not mine:
        return
    for i, page in enumerate(json.loads(pf.read_text())["pages"], 1):
        hit = mine & shingles(words(page))
        if hit:
            raise Bad(f"card text repeats a {SHINGLE}-word run of the source verbatim (page {i}). Restate it in your "
                      f"own words and notation, or declare it under `quotations` with a justification (R3).")


def table():
    return SERVED.get() if SERVED else None


def cited(r, k="declarations"):
    """Existing declarations a record cites, as Name@statement digest. A bare name gets the digest it has now."""
    out = []
    for x in strs(r, k, 60, 340):
        m = CITED.match(x) if CITED else None
        if not m:
            raise Bad(f"{k}: each is a Lean declaration, as Name or Name@statement digest (got {x!r:.100})")
        t = table()
        try:
            if t is None:
                raise ValueError("the library has no resolver table")
            if m["digest"]:
                t.known(m["name"])
            else:
                x = t.cite(x)
        except ValueError as e:
            raise Bad(f"{k}: {x} does not name one declaration of the served corpus ({e}); give Name@digest of one it has or had") from None
        if x not in out:
            out.append(x)
    return out


def cites(_=None):
    """The names of every declaration a record cites: names alone, for the integration check."""
    return {"names": sorted({str(x).split("@")[0] for r in all_records(None) for x in r.get("declarations") or ()})}


def standing_of(refs):
    """What each cited declaration is now. `statement`: whether it is still the one cited."""
    t, out = table(), []
    for x in refs:
        m = CITED.match(x) if CITED and isinstance(x, str) else None
        if not m:
            continue
        got = t.resolve(m["name"], digests=m["digest"]) if t else {"status": "unresolved", "why": "no resolver table"}
        here = got.get("now") or {}
        out.append({"cited": x, "status": got["status"],
                    **({"now": here["name"], "file": here.get("file"), "statement": here["statement"]} if here else
                       {"why": got.get("why"), **({"candidates": got["candidates"]} if got.get("candidates") else {})})})
    return out


def outrun(rec):
    """Cited declarations that no longer state what they did, so a judgment made on them is of earlier mathematics."""
    return [x["cited"] for x in standing_of(rec.get("declarations") or [])
            if x["status"] == "correspondence" or x.get("statement") == "changed"]


def form_revision(f):
    """What a fidelity review was of: the Lean file's commit, or the cited declarations at their digests."""
    at = (f.get("lean") or {}).get("revision")
    return revision(at) if at else \
        "d-" + hashlib.sha256(canon(sorted(f.get("declarations") or [])).encode()).hexdigest()[:12]


def lean_ref(r, k="lean", need_revision=True):
    if r.get(k) is None and r.get("declarations"):
        return None                                        # the declarations cited are the Lean
    l = r.get(k) or {}
    if not isinstance(l, dict):
        raise Bad(f"{k} must be an object")
    path = s(l, "path", 400)
    if path.startswith("/") or ".." in path.split("/") or not path.endswith(".lean"):
        raise Bad(f"{k}.path must be a repository-relative .lean path")
    fields(l, "path", "namespace", "main_theorems", "revision")
    out = {"path": path, "namespace": s(l, "namespace", 200, False),
           "main_theorems": strs(l, "main_theorems", 60, 300)}
    out["revision"] = s(l, "revision", 80, need_revision)
    if out["revision"] and not re.fullmatch(r"[0-9a-f]{7,40}", out["revision"]):
        raise Bad(f"{k}.revision: the commit the file is read at")
    return out


FIDELITY = ("headline_results", "examples_reproduced", "counterexamples_reproduced", "deviations")


def v_formalization(r, c, old):
    fields(r, "renders", "lean", "declarations", "build", "fidelity", "status")
    renders = ids(r, "renders", "card", True)
    f = r.get("fidelity") or {}
    if not isinstance(f, dict):
        raise Bad("fidelity must be an object")
    fields(f, *FIDELITY)
    lean = lean_ref(r)
    out = {"renders": renders, "lean": lean, "declarations": cited(r), "build": v_build(r, lean),
           "fidelity": {"headline_results": ids(f, "headline_results", "card"),
                        "examples_reproduced": ids(f, "examples_reproduced", "card"),
                        "counterexamples_reproduced": ids(f, "counterexamples_reproduced", "card"),
                        "deviations": strs(f, "deviations", 40)},
           "status": enum(r, "status", ("draft", "kernel-checked"), "draft"),
           "reviews": (old or {}).get("reviews", []), "build_events": (old or {}).get("build_events", [])}
    return out


def endpoint(e):
    if not isinstance(e, dict):
        raise Bad("each endpoint is {ref, revision}")
    ref = s(e, "ref", 20)
    if ref != "CASCADE" and not (ref.startswith(("FRM-", "SRC-")) and exists(ref)):
        raise Bad(f"endpoint ref {ref} must be CASCADE or an existing formalization/source")
    fields(e, "ref", "revision")
    rev = revision(e.get("revision"))
    if rev is None or rev != e["revision"] or isinstance(rev, dict) != (ref == "CASCADE"):
        raise Bad("a CASCADE endpoint's revision is {math_version, commit}" if ref == "CASCADE" else f"endpoint {ref} needs its exact revision (a commit)")
    return {"ref": ref, "revision": rev}


UNCHECKED = ("unchecked", "conjectured")            # the second is how older records say it


def v_bridge(r, c, old):
    fields(r, "kind", "endpoints", "lean", "declarations", "build", "status", "obstruction")
    eps = r.get("endpoints")
    if not (isinstance(eps, list) and len(eps) == 2):
        raise Bad("endpoints must list exactly two {ref, revision}, each pinned exactly")
    lean = lean_ref(r, need_revision=False) if r.get("lean") else None
    out = {"kind": enum(r, "kind", ("representation", "correspondence", "common-generalization", "obstruction")),
           "endpoints": [endpoint(e) for e in eps],
           "lean": lean, "declarations": cited(r), "build": v_build(r, lean),
           "status": enum(r, "status", ("unchecked", "kernel-checked", "reviewed"), "unchecked"),
           "events": (old or {}).get("events", [])}
    if not out["declarations"] and not (out["lean"] or {}).get("main_theorems"):
        raise Bad("declarations: a bridge names the Lean that states it: `declarations` already in the corpus, or `lean` with "
                  "its main_theorems where none exists")
    if out["kind"] == "obstruction":
        o = r.get("obstruction") or {}
        out["obstruction"] = {k: s(o, k, 300) for k in ("translation_class", "property")}
    elif r.get("obstruction"):
        raise Bad("only an obstruction carries translation_class/property")
    if out["status"] == "reviewed" and (old or {}).get("status") != "reviewed" and not c["owner"]:
        raise Forbidden("promotion to `reviewed` is recorded by the critic's assessment; ask the owner to set it")
    return out


VALIDATE = {"source": v_source, "card": v_card, "formalization": v_formalization, "bridge": v_bridge}


# ------------------------------------------------------------------------------------------- writes

def idempotent(rid, params, fn):
    if rid is None:
        return fn()
    if not RID_RE.match(rid):
        raise Bad("request_id must be 6-64 characters of [A-Za-z0-9._-], starting with a letter")
    fp = hashlib.sha256(canon(params).encode()).hexdigest()
    REQ.mkdir(exist_ok=True)
    rf = REQ / f"{rid}.json"
    if rf.exists():
        rec = json.loads(rf.read_text())
        if rec["fingerprint"] != fp:
            raise Conflict("request_id already used with different parameters")
        if rec.get("result") is not None:
            return dict(rec["result"], replayed=True)
    atomic(rf, {"fingerprint": fp, "accepted_at": now()})
    res = fn()
    atomic(rf, {"fingerprint": fp, "accepted_at": now(), "result": res})
    return res


def binding(b, part):
    """The commission binding the gateway checked (design #79 step 3): {commission, participant_id, role}. A writer is
    identified by commission AND participant: critic-1 of B3-A14 and critic-1 of B3-A15 are different people."""
    x = b.get("_binding")
    if isinstance(x, dict) and x.get("role") == "informal" and not x.get("commission"):
        return {"commission": None, "participant_id": part, "role": "informal"}      # sources, cards, questions
    if not isinstance(x, dict) or not x.get("commission") or x.get("participant_id") != part or not x.get("role"):
        raise Forbidden("no commission binding (writes come through the gateway, under an open commission)")
    return {"commission": str(x["commission"]), "participant_id": part, "role": str(x["role"])}


def register(b):
    c = caller(b)
    typ = b.get("record_type")
    part = participant(b)
    bnd = binding(b, part)
    rec = b.get("record")
    if not isinstance(rec, dict):
        raise Bad("record must be a JSON object")
    params = {"record_type": typ, "record": rec, "participant_id": part, "commission": bnd["commission"],
              "id": b.get("id")}
    return idempotent(b.get("request_id"), params, lambda: _register(typ, rec, part, b.get("id"), c, bnd))


INFORMAL_TYPES = ("source", "card")     # what a conversation may register without a commission


def _register(typ, rec, part, rid, c, bnd):
    if bnd["role"] == "informal" and typ not in INFORMAL_TYPES:
        raise Forbidden(f"a {typ} belongs to a commission: formalizations, bridges, reviews, assessments and delivery "
                        "decisions are commissioned work (sources and cards aren't)")
    if typ in VALIDATE:
        old = None
        if rid:
            old = load(rid, typ)
        clean = VALIDATE[typ](rec, c, old)
        rid = rid or next_id(typ)
        entry = {"at": now(), "by": part, "principal": c["principal"], "commission": bnd["commission"],
                 "action": "update" if old else "create"}
        if typ == "bridge":
            entry["claim_revision"] = claim_revision(clean)
        out = dict(clean, id=rid, type=typ, added_by=(old or {}).get("added_by", part),
                   added_by_commission=(old or {}).get("added_by_commission", None if old else bnd["commission"]),
                   added_principal=(old or {}).get("added_principal", c["principal"]),
                   created_at=(old or {}).get("created_at", now()), updated_at=now(),
                   history=((old or {}).get("history", []) + [entry])[-50:])
        atomic(rpath(rid), out)
        journal({"op": "register", "type": typ, "id": rid, "by": part, "principal": c["principal"],
                 "action": "update" if old else "create"})
        return {"id": rid, "type": typ, "action": "updated" if old else "created", "record": view(out)}
    if typ == "review":
        return review(rec, part, c, bnd)
    if typ == "assessment":
        return assessment(rec, part, c, bnd)
    if typ == "delivery":
        return set_delivery(rec, part, c)
    raise Bad(f"record_type must be one of {list(VALIDATE) + ['review', 'assessment', 'delivery']}")


def authors(rec):
    """Everyone who wrote a record: its creator and every later updater, as (commission, participant). Records made
    before commission binding have no commission; their participant names are compared as they are."""
    out = {(rec.get("added_by_commission"), rec.get("added_by"))}
    out |= {(h.get("commission"), h.get("by")) for h in rec.get("history") or [] if h.get("by")}
    return out


def is_author(rec, bnd):
    for com, by in authors(rec):
        if by == bnd["participant_id"] and com in (None, bnd["commission"]):
            return f"{by} of {com}" if com else by
    return None


def review(r, part, c, bnd):
    fields(r, "formalization", "revision", "scope", "verdict", "declarations_compared", "differs")
    fid = s(r, "formalization", 20)
    f = load(fid, "formalization")
    who = is_author(f, bnd)
    if who:
        raise Forbidden(f"a fidelity review must come from a critic other than the formalization's author: {who} "
                        "created or updated it")
    rev = s(r, "revision", 80)
    scope = ids(r, "scope", "card", True)
    outside = [x for x in scope if x not in f["renders"]]
    if outside:
        raise Bad(f"scope cards {outside} are not rendered by {fid}")
    decls = strs(r, "declarations_compared", 200, 300, True)
    rv = {"critic": part, "commission": bnd["commission"], "principal": c["principal"], "at": now(), "revision": rev,
          "scope": scope,
          "verdict": enum(r, "verdict", ("faithful", "faithful-with-noted-deviations", "unfaithful")),
          "declarations_compared": decls, "differs": strs(r, "differs", 40, 300, r.get("verdict") not in (None, "faithful"))}
    if rev != form_revision(f):
        raise Conflict(f"review is of revision {rev}, but {fid} is now at {form_revision(f)}; review the "
                       f"current revision (or update the formalization record first)")
    f["reviews"].append(rv)
    f["updated_at"] = now()
    atomic(rpath(fid), f)
    journal({"op": "review", "id": fid, "by": part, "principal": c["principal"], "verdict": rv["verdict"],
             "scope": scope, "revision": rev})
    return {"formalization": fid, "review": rv}


ASSESSORS_NOT = ("librarian",)     # the librarian finds and restates; judging a bridge is an investigator's


def assessment(r, part, c, bnd):
    fields(r, "bridge", "endpoint_revisions", "claim_revision", "judgment", "evidence_lean", "scope_change")
    if bnd["role"] in ASSESSORS_NOT:
        raise Forbidden(f"{part} is a librarian: librarians register sources, cards and bridges, but an "
                        "assessment (survived/narrowed/strengthened/failed) is an investigator's judgment")
    bid = s(r, "bridge", 20)
    br = load(bid, "bridge")
    revs = r.get("endpoint_revisions")
    if not (isinstance(revs, list) and len(revs) == 2 and all(revision(x) == x for x in revs)):
        raise Bad("endpoint_revisions: the exact revisions of both endpoints this judgment is about")
    cur_claim = claim_revision(br)
    examined = r.get("claim_revision")
    if not isinstance(examined, str) or not examined:
        raise Bad(f"claim_revision: the bridge claim and implementation you examined, as library_query shows it "
                  f"(derived.claim_revision; {bid} is now at {cur_claim}). A verdict belongs to the version you read")
    if examined not in known_claim_revisions(br):
        raise Bad(f"claim_revision: {examined!r} is not a revision {bid} has had (now {cur_claim})")
    ev = {"type": "assessment", "at": now(), "by": part, "commission": bnd["commission"], "principal": c["principal"],
          "endpoint_revisions": revs, "claim_revision": examined,
          "judgment": enum(r, "judgment", ("survived", "narrowed", "strengthened", "failed")),
          "evidence_lean": strs(r, "evidence_lean", 40, 400),
          "scope_change": strs(r, "scope_change", 40, 300, r.get("judgment") in ("narrowed", "strengthened"))}
    ev["about_current_claim"] = examined == cur_claim
    ev["about_current_revisions"] = [rev_key(x) for x in revs] == current_keys(br) and ev["about_current_claim"]
    if not ev["evidence_lean"]:
        raise Bad("cite the proof or the counterexample: evidence_lean lists the Lean path and theorem(s) the judgment rests on")
    br["events"].append(ev)
    br["updated_at"] = now()
    atomic(rpath(bid), br)
    journal({"op": "assessment", "id": bid, "by": part, "principal": c["principal"], "judgment": ev["judgment"]})
    return {"bridge": bid, "event": ev}


def set_delivery(r, part, c):
    if not c["owner"]:
        raise Forbidden("only the owner decides who may receive passages from a source")
    sid = s(r, "source", 20)
    src = load(sid, "source")
    d = {"passages": enum(r, "passages", DELIVERY), "snippets": enum(r, "snippets", SNIPPETS),
         "basis": s(r, "basis", 1000), "decided_by": part, "set_at": now()}
    src["access"]["delivery"] = d
    src["updated_at"] = now()
    atomic(rpath(sid), src)
    journal({"op": "delivery", "id": sid, "by": part, "principal": c["principal"], **{k: d[k] for k in ("passages", "snippets")}})
    return {"source": sid, "delivery": d}


def record_build(b):
    """Written only by the gateway's rebuild operation: what compiled, against exactly what. No judgment."""
    c = caller(b)
    rid = s(b, "record", 20)
    rec = load(rid)
    if rec["type"] not in ("bridge", "formalization"):
        raise Bad("builds are recorded for bridges and formalizations")
    if not rec.get("lean"):
        raise Bad(f"{rid} has no Lean of its own to build: "
                  + ("it cites declarations of the corpus" if rec.get("declarations") else "it names none"))
    env = b.get("environment")
    if not isinstance(env, dict) or not env.get("commit") or not env.get("build_id"):
        raise Bad("environment must give the exact commit and build")
    ev = {"type": "build", "at": now(), "principal": c["principal"], "requested_by": b.get("participant_id"),
          "commission": b.get("commission"),
          "claim_revision": claim_revision(rec) if rec["type"] == "bridge" else None,
          "result": enum(b, "result", ("compiled", "failed")), "environment": env,
          "pinned_endpoints": rec.get("endpoints"), "path": rec["lean"]["path"], "job": b.get("job")}
    key = "events" if rec["type"] == "bridge" else "build_events"
    rec[key] = (rec.get(key) or []) + [ev]
    rec["updated_at"] = now()
    atomic(rpath(rid), rec)
    journal({"op": "build", "id": rid, "result": ev["result"], "commit": env["commit"], "build_id": env["build_id"]})
    return {"record": rid, "event": dict(ev, diagnostics=(b.get("diagnostics") or "")[:4000])}      # for whoever built it; not kept


# ------------------------------------------------------------------------------------------- derived state

def rev_key(r):
    """Identity of an endpoint revision for comparison: a commit string, or for a CASCADE endpoint
    (math_version, commit). Extra descriptive keys (tag, foundation) do not change identity."""
    if isinstance(r, dict):
        return ("cascade", str(r.get("math_version")), str(r.get("commit")))
    return ("commit", str(r))


def current_keys(br):
    return [rev_key(e.get("revision")) for e in br.get("endpoints", [])]


CLAIM_FIELDS = ("kind", "statement", "obstruction")              # what the bridge claims
IMPLEMENTATION_FIELDS = ("path", "revision", "main_theorems")     # the Lean that claims to establish it


def claim_revision(br):
    """Identity of what an assessment judges: the bridge's claim (kind, statement and, for an obstruction, the
    translation class and property) and its implementation (Lean path, revision, main theorems). Endpoints are
    pinned separately. Routine metadata (status, build, namespace) is outside it."""
    lean = br.get("lean") or {}
    x = {"claim": {k: br.get(k) for k in CLAIM_FIELDS}, "lean": {k: lean.get(k) for k in IMPLEMENTATION_FIELDS},
         **({"declarations": sorted(br["declarations"])} if br.get("declarations") else {})}
    return "c-" + hashlib.sha256(canon(x).encode()).hexdigest()[:12]


def known_claim_revisions(br):
    return {h["claim_revision"] for h in br.get("history", []) if h.get("claim_revision")} | {claim_revision(br)}


def assessed_claim(br, e):
    """The claim revision an assessment judged. Assessments made before claim revisions were recorded are carried
    forward only where the history establishes it: no edit to the bridge at or after the assessment, so the claim
    and code then are the claim and code now. Otherwise unknown (None), and the assessment doesn't count as current."""
    if e.get("claim_revision"):
        return e["claim_revision"]
    if any(h.get("at", "") >= e.get("at", "") for h in br.get("history", []) if h.get("action") == "update"):
        return None
    return claim_revision(br)


def bridge_state(br):
    """An assessment counts for the bridge's current state only if it is about exactly the current pinned
    endpoint revisions; a build counts only if it was made with those pins. Event order alone is not enough:
    an assessment of revision A must not clear the 'unassessed' flag for a later build at revision B."""
    ev = br.get("events", [])   # append-only: list order is event order
    cur = current_keys(br)
    claim = claim_revision(br)
    is_cur_build = lambda e: e["type"] == "build" and (
        e.get("pinned_endpoints") is None or [rev_key(x.get("revision")) for x in e["pinned_endpoints"]] == cur) and (
        e.get("claim_revision") in (None, claim))
    is_cur_assess = lambda e: e["type"] == "assessment" and [rev_key(x) for x in e.get("endpoint_revisions", [])] == cur \
        and assessed_claim(br, e) == claim
    ib = max([i for i, e in enumerate(ev) if e["type"] == "build"], default=None)
    icb = max([i for i, e in enumerate(ev) if is_cur_build(e)], default=None)
    ia = max([i for i, e in enumerate(ev) if e["type"] == "assessment"], default=None)
    ica = max([i for i, e in enumerate(ev) if is_cur_assess(e)], default=None)
    lb, la, lca = (ev[ib] if ib is not None else None), (ev[ia] if ia is not None else None), \
        (ev[ica] if ica is not None else None)
    pick = lambda e: e and dict({k: e[k] for k in ("at", "judgment", "by")}, endpoint_revisions=[revision(x) for x in e["endpoint_revisions"]],
                                claim_revision=assessed_claim(br, e))
    # awaiting assessment: built (at any revision) or assessed before, but nothing judges the current claim and pins.
    # A verdict on the current claim and pins stands until the claim or the pins change (Owner, 4 Dec 2026): a later
    # build of that same claim never unseats it. A rebuild records compilation only; a failed one is a warning here.
    unassessed = (bool(lb) or ia is not None) and ica is None
    after = [e for e in ev[(ica + 1 if ica is not None else 0):] if is_cur_build(e)] if ica is not None else []
    lab = after[-1] if after else None
    moved = outrun(br)
    return {"claim_revision": claim,
            "stage": "names no Lean" if not br.get("lean") and not br.get("declarations") else
                     "cites existing declarations" if br.get("declarations") else
                     "built" if any(e["type"] == "build" and e.get("result") == "compiled" for e in ev)
                     or br.get("status") not in UNCHECKED else "Lean not yet built",
            "assessment": ("none" if ia is None else "earlier claim or endpoints" if ica is None else
                           "earlier mathematics: a cited declaration has changed" if moved else "current"),
            **({"declarations_changed": moved} if moved else {}),
            "latest_build": lb and {k: lb.get(k) for k in ("at", "result", "environment", "claim_revision")},
            "latest_assessment": pick(la),
            "latest_assessment_at_current_revisions": pick(lca),
            "stale_assessments": sum(1 for e in ev if e["type"] == "assessment" and not is_cur_assess(e)),
            "unassessed_at_current_revisions": unassessed,
            "rebuilt_since_assessment": lab and {k: lab.get(k) for k in ("at", "result")},
            "build_failed_since_assessment": bool(lab and lab.get("result") == "failed")}


def review_state(f):
    cur, moved = form_revision(f), outrun(f)
    valid = [] if moved else [r for r in f.get("reviews", []) if r["revision"] == cur]
    covered = [x for x in f["renders"] if any(x in r["scope"] for r in valid)]
    return {"current_revision": cur, "valid_reviews": len(valid),
            **({"declarations_changed": moved} if moved else {}),
            "void_reviews": len(f.get("reviews", [])) - len(valid),
            "cards_reviewed_at_current_revision": covered,
            "cards_not_reviewed": [x for x in f["renders"] if x not in covered],
            "verdicts": sorted({r["verdict"] for r in valid})}


KEPT = {        # what a reader is shown of each record, whatever else an older one holds
    "source": ("kind", "title", "authors", "year", "venue", "identifiers", "traditions", "access"),
    "card": ("source", "locator", "item", "name", "statement", "hypotheses", "authors_framing", "mathlib", "quotations"),
    "formalization": ("renders", "lean", "declarations", "build", "fidelity", "status", "reviews", "build_events"),
    "bridge": ("kind", "endpoints", "lean", "declarations", "build", "status", "obstruction", "events"),
}
COMMON = ("id", "type", "added_by", "added_by_commission", "created_at", "updated_at", "derived")
REVIEW = ("critic", "commission", "at", "revision", "scope", "verdict", "declarations_compared", "differs")
EVENT = ("type", "at", "by", "commission", "endpoint_revisions", "claim_revision", "judgment", "evidence_lean", "scope_change",
         "about_current_claim", "about_current_revisions", "requested_by", "result", "environment", "path",
         "job")


def view(r):
    """A record as it is served: the source it describes or the Lean it cites, its builds, and verdicts with what
    they rest on. An older record's remarks stay in the store."""
    out = {k: r[k] for k in (*COMMON, *KEPT.get(r["type"], ())) if k in r}
    if r["type"] == "card":
        out["quotations"] = [dict({k: q.get(k) for k in ("text", "locator")},
                                  **({"justification": q["justification"]} if q.get("justification") in QUOTED_FOR else {}))
                             for q in r.get("quotations") or []]
    if "build" in out:
        out["build"] = build_of(out["build"] or {}, r.get("lean"))
    if isinstance(r.get("lean"), dict):
        out["lean"] = dict({k: r["lean"].get(k) for k in ("path", "namespace", "main_theorems")}, revision=revision(r["lean"].get("revision")))
    if r["type"] == "source":
        out["identifiers"] = {k: v for k, v in (r.get("identifiers") or {}).items() if is_external(k, v)}
    if r["type"] == "source" and isinstance(out.get("access"), dict):
        d = out["access"].get("delivery")
        if isinstance(d, dict):
            out["access"] = dict(out["access"], delivery={k: v for k, v in d.items() if k != "basis"})
    if r["type"] == "formalization":
        cards = lambda v: [x for x in v or [] if isinstance(x, str) and ID_RE.match(x)]  # noqa: E731
        out["fidelity"] = {k: v if k == "deviations" else cards(v) for k, v in (r.get("fidelity") or {}).items() if k in FIDELITY and isinstance(v, list)}
        out["reviews"] = [dict({k: x[k] for k in REVIEW if k in x}, revision=revision(x.get("revision")), scope=cards(x.get("scope"))) for x in r.get("reviews") or []]
        out["build_events"] = [{k: e[k] for k in EVENT if k in e} for e in r.get("build_events") or []]
    if r["type"] == "bridge":
        out["events"] = [{k: e[k] for k in EVENT if k in e and (k != "scope_change" or isinstance(e[k], list))}
                         for e in r.get("events") or []]
        if out.get("status") in UNCHECKED:
            out["status"] = "unchecked"
        for e in out["events"]:
            if "endpoint_revisions" in e:
                e["endpoint_revisions"] = [revision(x) for x in e["endpoint_revisions"]]
        out["endpoints"] = [{"ref": e.get("ref"), "revision": revision(e.get("revision"))} for e in r.get("endpoints") or []]
    return out


def decorate(r):
    r = dict(r)
    if r["type"] == "bridge":
        r["derived"] = bridge_state(r)
    elif r["type"] == "formalization":
        r["derived"] = review_state(r)
    # every declaration the record names, as it is now; one that is still what was cited needs no line of its own
    lean = r.get("lean") or {}
    names = list(dict.fromkeys(
        list(r.get("declarations") or [])
        + [n if "." in n or not lean.get("namespace") else f"{lean['namespace']}.{n}" for n in lean.get("main_theorems") or []]
        + [n for x in r.get("reviews", []) for n in x.get("declarations_compared", [])]
        + [n.rsplit(":", 1)[-1] for x in r.get("events", []) for n in x.get("evidence_lean") or []]))
    now_ = [x for x in standing_of(names) if x.get("now")
            and not (x["now"] == x["cited"].split("@")[0] and x["statement"] != "changed")]
    if now_:
        r["derived"]["now"] = now_
    return r


# ------------------------------------------------------------------------------------------- reads

def pages_of(sid):
    pf = RESTRICTED / sid / "pages.json"
    return json.loads(pf.read_text())["pages"] if pf.exists() else None


def title_of(r):
    if r.get("title") or r.get("name"):
        return r.get("title") or r.get("name")
    named = [str(x["cited"]).split("@")[0] for x in standing_of(r.get("declarations") or ()) if x.get("now")]
    return f"{r.get('kind') or r['type']}: {', '.join(named[:2]) or r['id']}"


def search(b):
    c = caller(b)
    q = s(b, "query", 300)
    terms = [t for t in words(q) if len(t) > 1]
    if not terms:
        raise Bad("query needs at least one word")
    limit = min(max(int(b.get("limit", 20)), 1), 100)
    hits = []
    for r in served(b.get("record_type") if b.get("record_type") in TYPES else None):
        blob = canon({k: v for k, v in view(r).items() if k not in ("history", "events", "reviews", "build_events")}).lower()
        score = sum(blob.count(t) for t in terms)
        if score and all(t in blob for t in terms):
            hits.append({"id": r["id"], "type": r["type"], "title": title_of(r), "score": score})
    hits.sort(key=lambda h: -h["score"])
    texts = []
    if b.get("include_texts", True):
        for src in all_records("source"):
            pages = pages_of(src["id"])
            if not pages:
                continue
            found = [i for i, p in enumerate(pages, 1) if all(t in p.lower() for t in terms)]
            if not found:
                continue
            entry = {"source": src["id"], "title": src["title"], "pages": found[:50],
                     "license": src["access"]["license"]}
            if may_snippets(src, c):
                entry["snippets"] = [{"page": i, "text": snippet(pages[i - 1], terms)} for i in found[:5]]
            else:
                entry["snippets"] = None
                entry["note"] = "text matches exist; this source's delivery setting does not allow snippets to you"
            texts.append(entry)
    return {"query": q, "records": hits[:limit], "texts": texts[:limit]}


def snippet(page, terms, width=240):
    low = page.lower()
    i = min([low.find(t) for t in terms if low.find(t) >= 0] or [0])
    a = max(0, i - width // 2)
    return re.sub(r"\s+", " ", page[a:a + width]).strip()


def read(b):
    c = caller(b)
    sid = s(b, "source", 20)
    src = load(sid, "source")
    if src["access"].get("holding") != "stored":
        raise Missing(f"{sid} is record-only: the library does not hold its text")
    if not may_passages(src, c):
        d = delivery_of(src)
        raise Forbidden(f"{sid}'s delivery setting ({d['passages']}) does not allow passages to you. Its record and "
                        f"extraction cards remain available through library_query.")
    pages = pages_of(sid) or []
    a, z = int(b.get("first_page", 1)), int(b.get("last_page", b.get("first_page", 1)))
    if not (1 <= a <= z <= len(pages)):
        raise Bad(f"pages must be within 1..{len(pages)}")
    if z - a + 1 > MAX_READ_PAGES:
        raise Bad(f"read at most {MAX_READ_PAGES} pages at a time")
    journal({"op": "read", "id": sid, "pages": [a, z], "principal": c["principal"]})
    return {"source": sid, "title": src["title"], "license": src["access"]["license"],
            "provenance": src["access"]["provenance"], "delivery": delivery_of(src)["passages"],
            "page_count": len(pages), "pages": [{"page": i, "text": pages[i - 1]} for i in range(a, z + 1)],
            "notice": "For consultation. Cards restate in our own words; quotation is the justified exception (R3)."}


def query(b):
    caller(b)
    want = b.get("record_type")
    if want is not None and want not in SERVED_TYPES:
        raise Bad(f"record_type must be one of {list(SERVED_TYPES)}")
    f = {k: b.get(k) for k in ("ids", "tradition", "touches", "kind", "source", "status")}
    flags = {k: bool(b.get(k)) for k in ("unassessed", "lacking_review")}
    out = []
    for r in served(want):
        if f["ids"] and r["id"] not in f["ids"]:
            continue
        if f["tradition"] and f["tradition"] not in r.get("traditions", []):
            continue
        if f["touches"] and f["touches"] not in canon(r.get("endpoints") or r.get("renders") or []):
            continue
        if f["kind"] and r.get("kind") != f["kind"]:
            continue
        if f["source"] and r.get("source") != f["source"]:
            continue
        if f["status"] and view(r).get("status") != f["status"]:
            continue
        d = decorate(r)
        if flags["unassessed"] and not (r["type"] == "bridge" and d["derived"]["unassessed_at_current_revisions"]):
            continue
        if flags["lacking_review"] and not (r["type"] == "formalization" and d["derived"]["cards_not_reviewed"]):
            continue
        out.append(view(d))
    limit = min(max(int(b.get("limit", 50)), 1), 500)
    shape = b.get("view") or ("full" if f["ids"] else "brief")
    if shape not in ("brief", "full"):
        raise Bad("view: brief (one compact entry per record) or full")
    if shape == "brief":
        return {"count": len(out), "view": "brief", "records": [brief(r) for r in out[:limit]],
                "detail": "library_query(ids=[…]) returns the full records (or view='full')"}
    return {"count": len(out), "view": "full", "records": out[:limit]}


def short(x, n=220):
    x = " ".join(str(x or "").split())
    return x if len(x) <= n else x[:n].rsplit(" ", 1)[0] + "…"


def brief(r):
    """A record in a few lines: what it is, what it says, and the qualifications that matter (revision, review and
    assessment state, delivery restriction). Never source text. The gateway adds the Lean of its own that it names."""
    t = r["type"]
    e = {"id": r["id"], "type": t, "title": short(title_of(r), 140)}
    if t == "source":
        d = delivery_of(r)
        e.update(kind=r.get("kind"), authors=(r.get("authors") or [])[:3], year=r.get("year"),
                 held=(r.get("access") or {}).get("holding") == "stored", passages=d.get("passages"))
    elif t == "card":
        e.update(source=r.get("source"), locator=r.get("locator"), item=r.get("item"),
                 statement=short(r.get("statement")))
    elif t == "formalization":
        d = r.get("derived") or {}
        e.update(renders=r.get("renders"), declarations=r.get("declarations") or [],
                 revision=d.get("current_revision"), status=r.get("status"),
                 reviewed_cards=d.get("cards_reviewed_at_current_revision"), unreviewed_cards=d.get("cards_not_reviewed"))
    elif t == "bridge":
        d = r.get("derived") or {}
        la = d.get("latest_assessment_at_current_revisions") or {}
        e.update(kind=r.get("kind"), endpoints=[x.get("ref") for x in r.get("endpoints") or []],
                 declarations=r.get("declarations") or [], status=r.get("status"), claim_revision=d.get("claim_revision"),
                 stage=d.get("stage"), assessment=d.get("assessment"),
                 verdict=la.get("judgment"), awaiting_assessment=d.get("unassessed_at_current_revisions"))
    return e


def export(b):
    """Public-tier records as JSON files (for publishing through a workspace). Never includes source text."""
    caller(b)
    files = [{"path": f"library/{r['type']}s/{r['id']}.json",
              "content": json.dumps(view(decorate(r)), indent=1, ensure_ascii=False) + "\n"} for r in served()]
    idx = {"generated_at": now(), "counts": {t: sum(1 for _ in served(t)) for t in SERVED_TYPES},
           "records": [{"id": r["id"], "type": r["type"], "title": title_of(r)} for r in served()]}
    files.append({"path": "library/registry/index.json", "content": json.dumps(idx, indent=1, ensure_ascii=False) + "\n"})
    return {"files": files}


# ------------------------------------------------------------------------------------------- restricted store

def ingest(b):
    """Owner/admin only (the root CLI): move a file from the inbox into the restricted store and extract pages."""
    c = caller(b)
    if not c["owner"]:
        raise Forbidden("only the owner adds texts to the restricted store")
    sid = s(b, "source", 20)
    src = load(sid, "source")
    name = s(b, "filename", 200)
    if "/" in name or name.startswith("."):
        raise Bad("filename is a plain name in the inbox")
    f = INBOX / name
    st = os.lstat(f) if os.path.lexists(f) else None
    if not st or not os.path.isfile(f) or os.path.islink(f):
        raise Missing(f"no regular file {name} in the inbox")
    if st.st_size > 300_000_000:
        raise Bad("file larger than 300 MB")
    raw = f.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    dest = RESTRICTED / sid
    if dest.exists():
        shutil.move(str(dest), str(RESTRICTED / f".replaced-{sid}-{int(time.time())}"))
    dest.mkdir(parents=True)
    if raw[:5] == b"%PDF-":
        orig = dest / "original.pdf"
        orig.write_bytes(raw)
        try:
            p = subprocess.run(["pdftotext", "-enc", "UTF-8", "-layout", str(orig), "-"], capture_output=True,
                               timeout=600)
        except (OSError, subprocess.TimeoutExpired) as e:
            raise Bad(f"text extraction failed: {type(e).__name__}")
        if p.returncode:
            raise Bad(f"text extraction failed: {p.stderr.decode(errors='replace')[-300:]}")
        pages = p.stdout.decode("utf-8", errors="replace").split("\f")
        if pages and not pages[-1].strip():
            pages = pages[:-1]
        kind = "pdf"
    else:
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError:
            raise Bad("only PDF or UTF-8 text files are accepted")
        (dest / "original.txt").write_text(text)
        pages, kind = text.split("\f"), "text"
    atomic(dest / "pages.json", {"source": sid, "sha256": digest, "kind": kind, "pages": pages})
    f.unlink()
    empty = sum(1 for p in pages if not p.strip())
    src["access"].update(holding="stored", file_ref=f"R:{sid}/original.{ 'pdf' if kind == 'pdf' else 'txt'}",
                         sha256=digest, page_count=len(pages), ingested_at=now())
    src["updated_at"] = now()
    atomic(rpath(sid), src)
    journal({"op": "ingest", "id": sid, "sha256": digest, "pages": len(pages), "principal": c["principal"]})
    return {"source": sid, "sha256": digest, "pages": len(pages), "pages_without_text": empty,
            "note": "pages without text usually mean a scanned PDF (no OCR is done)" if empty else None}


def withdraw(b):
    c = caller(b)
    if not c["owner"]:
        raise Forbidden("only the owner withdraws texts")
    sid = s(b, "source", 20)
    src = load(sid, "source")
    dest = RESTRICTED / sid
    if dest.exists():
        shutil.move(str(dest), str(RESTRICTED / f".withdrawn-{sid}-{int(time.time())}"))
    src["access"].update(holding="record-only", file_ref=None)
    src["updated_at"] = now()
    atomic(rpath(sid), src)
    journal({"op": "withdraw", "id": sid, "principal": c["principal"]})
    return {"source": sid, "holding": "record-only"}


def status():
    counts = {t: sum(1 for _ in served(t)) for t in SERVED_TYPES}
    held = sum(1 for r in all_records("source") if r["access"].get("holding") == "stored")
    return {"service": "cascade-library", "counts": counts, "texts_held": held,
            "unassessed_bridges": sum(1 for r in served("bridge") if bridge_state(r)["unassessed_at_current_revisions"]),
            "formalizations_with_unreviewed_cards": sum(1 for r in all_records("formalization")
                                                        if review_state(r)["cards_not_reviewed"])}


# ------------------------------------------------------------------------------------------- HTTP over the socket

class Handler(BaseHTTPRequestHandler):
    server_version = "cascade-library/1"

    def log_message(self, fmt, *a):
        sys.stderr.write("library %s\n" % (fmt % a))

    def reply(self, code, obj):
        raw = json.dumps(obj, ensure_ascii=False, default=str).encode()
        self.send_response(code); self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(raw))); self.end_headers(); self.wfile.write(raw)

    def handle_one(self, fn, write=False):
        try:
            if write:
                with LOCK:
                    res = fn()
            else:
                res = fn()
            self.reply(200, {"ok": True, **res})
        except Bad as e:
            self.reply(e.code, {"ok": False, "error": str(e)})
        except (ValueError, TypeError) as e:
            self.reply(400, {"ok": False, "error": f"bad request: {e}"})
        except Exception as e:  # noqa: BLE001
            traceback.print_exc()
            self.reply(500, {"ok": False, "error": f"internal error: {type(e).__name__}"})

    def do_GET(self):
        if self.path == "/status":
            return self.handle_one(status)
        self.reply(404, {"ok": False, "error": "not found"})

    def do_POST(self):
        try:
            n = int(self.headers.get("Content-Length") or 0)
            if n > 256_000:
                return self.reply(413, {"ok": False, "error": "request too large"})
            b = json.loads(self.rfile.read(n) or b"{}")
            if not isinstance(b, dict):
                raise ValueError("body must be an object")
        except ValueError as e:
            return self.reply(400, {"ok": False, "error": str(e)})
        writes = {"/register": register, "/record_build": record_build, "/ingest": ingest, "/withdraw": withdraw}
        reads = {"/search": search, "/read": read, "/query": query, "/export": export, "/cites": cites}
        if self.path in writes:
            return self.handle_one(lambda: writes[self.path](b), write=True)
        if self.path in reads:
            return self.handle_one(lambda: reads[self.path](b))
        self.reply(404, {"ok": False, "error": "not found"})


class Server(socketserver.ThreadingMixIn, socketserver.UnixStreamServer):
    daemon_threads = True


def main():
    for d in (REC, RESTRICTED, INBOX, REQ):
        d.mkdir(parents=True, exist_ok=True)
    if os.path.exists(SOCK):
        os.unlink(SOCK)
    srv = Server(SOCK, Handler)
    os.chmod(SOCK, 0o660)   # group = cascade-libraryclient (the unit's Group=)
    print(f"cascade-library listening on {SOCK}; {status()['counts']}", flush=True)
    srv.serve_forever()


if __name__ == "__main__":
    main()
