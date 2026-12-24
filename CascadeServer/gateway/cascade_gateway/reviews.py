"""Reviews of declarations, and first readings of their statements.

The commission registry keeps them (`declaration-reviews/`, `first-readings/` beside the commissions). This module says
what they mean today, by comparing the digests each was read at with the facts of the served edition:

    current   the closure and the gloss of every declaration it judged are what they were
    outrun    one of them changed; the review is kept and shown as outrun, with its verdict, never carried forward, at
              the declaration that now bears a later name of it
    gone      no declaration here has that name or that closure

A review follows a rename by itself: the closure digest does not contain names, so a statement whose definitions only
moved or were renamed is found again and still judged. Filing is atomic against the digests the reviewer read: if the
statement changed since, the review is refused, or kept for exactly the older version when the reviewer says so.
Its hypotheses are looked up in the version it judged, once, when it is filed (stated.mark).

A review may compare with a publication: `claim_source` is then a source of the Library and a place in it. It keeps the
digest of the source's record (which work and edition it is) and of the text the Library held, and is outrun as well when
either changes. Such a comparison is independent when it comes from another line of work than every commission whose
published changes wrote the declarations; the mirror of the repository is asked once, when the review is filed, and where
it does not say so of each declaration, or names an engineering commission, which also moves the mathematics of others,
independence is not established.

A first reading is an account of a statement given before anything but the statement is seen. While one is open for a
participant, every other tool that could show a comment, gloss, claim, lead or earlier judgment is refused to calls
that name that participant; recording it discloses the rest.
"""
from __future__ import annotations

import asyncio
import hashlib
import re

from . import cited as CI, core as C, edition as ED, facts as F, library as L, research as R, stated as ST

VERDICTS = ("stands", "narrowed", "fails")
DURING_READING = {"first_reading", "lab_status"}         # what a participant may call with a first reading open
CLOSURE_SHOWN = 60
GROUNDS = ("hypothesis", "declaration", "limit", "bank_evidence", "intended_claim")
SOURCE = "where the claim is from: a declaration, a path of the repository, a full commit or a commission's number"
# A place in a publication, in the words places are given in, so that nothing else is said there.
LABEL = r"\(?(?:[A-Z]{0,3}[.-]?\d[\w.:'′*-]{0,11}|[ivxlcIVXLC]{1,7}|[A-Za-z]|\*{1,3})'?\)?(?:\s?\((?:\d{1,3}|[ivxlc]{1,5}|[A-Za-z]|\*{1,3})'?\))?"
PART = (r"(?:§§?|(?:main theorem|theorem|thm|lemma|lem|proposition|prop|corollary|cor|definition|def|example|ex|counterexample|remark|rem|conjecture|claim|fact|axiom|postulate|"
        r"property|condition|assumption|hypothesis|principle|scholium|notation|question|result|entry|construction|algorithm|equation|eq|figure|fig|table|exercise|problem|item|case|step|section|sect|sec|chapter|ch|appendix|"
        r"part|book|volume|vol|page|pp?|line|column|footnote|note|observation|proof|abstract|introduction)s?\b\.?)"
        rf"(?:\s?{LABEL}(?:\s?[-–]\s?{LABEL}|(?:,| and) {LABEL}(?![\w.]))*)?")
PLACE = re.compile(rf"(SRC-\d{{4,6}}), (?=.{{1,120}}$)({PART}(?:(?:, | of | and |; ){PART})*)", re.I)
COMMISSION = re.compile(r"(?<![\w-])(?:B\d{1,2}-[AB]-?\d{2,3}|(?:CE|CT|RR)-?\d{2,3}|[ABC]\d{3})(?![\w-])")
APPLICATION = re.compile(r"app-[0-9a-f]{16}")
_HAS: set = set()                                        # the draws and applications the bank has said it has
DIGESTS = ("statement", "closure", "gloss")
_OPEN: dict = {}                                         # (commission, participant) -> the open reading or None


def digests(name, f=None):
    f = f or F.served()
    r = f.get(name)
    if r is None:
        raise C.NotFound(f"{name} is not a declaration somebody wrote in the served edition (search_theorems finds names)")
    return {"name": name, **{k: r["digests"].get(k) for k in DIGESTS}}


def as_read(d, f):
    """The facts, served or of an earlier edition still kept, in which this declaration has the digests given; or None."""
    have = {k: d.get(k) for k in DIGESTS}
    has = lambda g: (g.get(d["name"]) or {}).get("digests") == have if g else False  # noqa: E731
    if has(f):
        return f
    for p in (ED.home() / "editions").glob("*/facts") if isinstance(d.get("closure"), str) else ():
        try:
            if d["closure"].encode() in (p / "facts.jsonl").read_bytes() and has(g := F.load(p)[0]):
                return g
        except (OSError, ValueError):
            continue
    return None


def recorded(which):
    """`which`, the later names (ST.old) or the earlier ones (CI.earlier), or none where the edition's record cannot be read."""
    try:
        return which()
    except OSError:
        return {}


def standing(review, f):
    """How a review stands against the facts now: its state, and each declaration's own."""
    rows, state = [], "current"
    for d in review["declarations"]:
        now = f.get(d["name"])
        if now is None or now["digests"]["closure"] != d["closure"]:
            same = [n for n in f.closures.get(d["closure"], ()) if n != d["name"]]
        else:
            same = []
        if now and now["digests"]["closure"] == d["closure"]:
            here, name = now, d["name"]
        elif same:
            here, name = f.get(sorted(same)[0]), sorted(same)[0]
        else:
            later = {x[1] for x in recorded(ST.old).get(d["name"], ())} if now is None else set()
            to = later.pop() if len(later) == 1 else None      # the one declaration that bears a later name of it
            here = now or f.get(to)
            rows.append({**({"name": to, "read_as": d["name"]} if here and not now else {"name": d["name"]} if ST.declaration(d["name"], f) else {}),
                         "state": "outrun" if here else "gone", **({"changed": ["statement or a definition under it"]} if here else {})})
            state = "outrun"
            continue
        if here["digests"].get("gloss") != d.get("gloss"):
            rows.append({"name": name, "state": "outrun", "changed": ["gloss"]})
            state = "outrun"
        else:
            rows.append({"name": name, "state": "current", **({"read_as": d["name"]} if name != d["name"] else {})})
    return {"state": state, "declarations": rows}


def publication(v):
    """The source a claim is compared with, when it is a place in a publication; else None."""
    m = PLACE.fullmatch(v) if isinstance(v, str) else None
    return m and m[1]


KEYWORD = "(theorem|lemma|def|abbrev|structure|class|inductive|instance|opaque|axiom)"
COMMAND = re.compile(r"^(?=@\[|/--|/-!|#|(?:private|protected|noncomputable|nonrec|partial|unsafe|public|meta|theorem|lemma|def|abbrev|structure|class|inductive|coinductive|"
                     r"instance|opaque|axiom|example|mutual|namespace|section|end|variable|universe|open|export|include|omit|set_option|attribute|local|scoped|notation|"
                     r"infix[lr]?|prefix|postfix|macro|macro_rules|syntax|elab|elab_rules|initialize|deriving|import)\b)", re.M)
CONTEXT = re.compile(r"(?:variable|universe|open|include|omit|set_option|local|scoped|notation|infix[lr]?|prefix|postfix)\b")
COMMENT = re.compile(r"/-.*?-/|--[^\n]*", re.S)
MOST_FILES = 40


def _log(*args):
    """[(commit, the commissions it names or None, [(path, blob, its parents' blobs)])], from the mirror's history."""
    out = _mirror("log", "--no-renames", "--no-abbrev", "--raw", "--format=%x1e%H%x1f%s%x1f%B%x1f", *args)
    rows = []
    for row in out.split("\x1e")[1:]:
        commit, subject, body, raw = row.split("\x1f", 3)
        said = COMMISSION.findall(" ".join(re.findall(r"^\s*Cascade-Lab-Commission:(.*)$", body, re.M)))
        files = [(m[2], m[1].split()[-1], m[1].split()[:-1]) for m in re.finditer(r"^:+(?:\d{6} )+((?:[0-9a-f]{40} ?)+) [A-Z]+\t(.*)$", raw, re.M)]
        rows.append((commit, {*said, *COMMISSION.findall(subject)} if said else None, files))
    return rows


def _mirror(*args, **k):
    return C.git("mirror", "-c", f"safe.directory={C.MIRROR}", "-c", "core.quotePath=false", *args, bare_dir=C.MIRROR, **k)


def _header(names, space, other, word):
    """An expression for where a declaration of one of these last names starts, in git's syntax or in Python's."""
    last = "|".join(sorted({re.escape(n.rsplit(".", 1)[-1]) for n in names}))
    return rf"{KEYWORD}({space}*\(priority[^)]*\))?{space}+({other}*\.)?({last})($|\.\{{|[^{word}'.!?])"


def _as_written(text, header):
    """The declarations of these last names in a file, each with the lines before it that say what its variables and
    notation are."""
    context, out = "", set()
    for part in COMMAND.split(text):
        if CONTEXT.match(part):
            context += " " + " ".join(part.split())
        elif header.search(part):
            out.add((context, " ".join(part.split())))
    return out


def _writers(name, f, revision):
    """The commissions of every change that wrote or moved this one declaration, or None."""
    row = f.get(name) or {}
    if row.get("tier") == "foundation" or not (row.get("file") and row.get("line") and row.get("end")):
        return None
    names = (name, *recorded(CI.earlier).get(name, ()))
    lines = _mirror("show", f"{revision}:{row['file']}").split("\n")[row["line"] - 1:row["end"]]
    if not re.search(_header((name,), r"\s", r"\S", r"\w"), COMMENT.sub(" ", "\n".join(lines))):
        return None                                      # a field, or an instance without a name: its history is not found by name
    hits = _log(revision, "--pickaxe-regex", "-S" + _header(names, "[[:space:]]", "[^[:space:]]", "[:alnum:]_"), "--", "*.lean")
    found = {c: who for c, who, _ in hits}
    if not all(found.values()):
        return None
    header, moved = re.compile(_header(names, r"\s", r"\S", r"\w")), {c: files for c, _, files in hits}
    todo, seen = [row["file"]], set()
    while todo:
        path = todo.pop()
        if path in seen:
            continue
        seen.add(path)
        if len(seen) > MOST_FILES:
            return None
        history = [(c, who, new, old) for c, who, files in _log("-c", revision, "--", f":(literal){path}") for p, new, old in files if p == path]
        want = sorted({b for _, _, new, old in history for b in (new, *old) if b.strip("0")})
        parts = re.split(r"^([0-9a-f]{40}) blob \d+\n", _mirror("cat-file", "--batch", input="".join(b + "\n" for b in want)), flags=re.M)
        said = {b: _as_written(x, header) for b, x in zip(parts[1::2], parts[2::2])}
        if set(want) - set(said):
            return None
        wrote = False
        for c, who, new, old in history:
            now, before = said.get(new), [said.get(b) for b in old]
            if now and all(now != b for b in before):
                if not who:
                    return None
                wrote, found[c] = True, who
                if not any(before):                      # it came to this file here: from the files that lost it, if any did
                    if c not in moved:                   # a merge wrote it here: where it was before is not looked for
                        return None
                    todo += [p for p, _, _ in moved[c]]
        if not wrote:
            return None
    return set().union(*found.values())


def writers(names, f):
    """The commissions whose changes to main wrote these declarations as they stand: every change that added one, moved
    it, or changed its text or the variables and notation declared before it in its file, under any name recorded for it.
    None, not known, unless that is known of each of them: where one is the foundation's, which is written elsewhere, is
    not found where the edition has it with its name, or was so changed by a commit without a `Cascade-Lab-Commission:`
    line. A commission in a commit's subject may be there for another reason, so it is counted beside that line and never
    in its place; and so is every change that added or removed a declaration of the same last name. Both only make a
    comparison less independent. Definitions a statement is made of have writers of their own, who are not looked for."""
    try:
        if not C.MIRROR.is_dir():
            return None
        revision, out = ED.stamp().get("revision") or "refs/heads/main", set()
        for name in names:
            if not (found := _writers(name, f, revision)):
                return None
            out |= found
    except (C.GatewayError, OSError, ValueError):
        return None
    return sorted(out) if len(out) <= 40 else None


def ground(kind, v, f, texts, bank):
    """Whether a ground of this kind names what it says it does (stated.py), against the statements judged; None when
    only the bank could say and it did not answer. `bank`: what `ask_bank` heard."""
    if not isinstance(v, str):
        return False
    return {"hypothesis": lambda: ST.hypothesis(v, f, texts), "bank_evidence": lambda: bank.get(v, False),
            "intended_claim": lambda: ST.reference(v, f) or bool(publication(v))}.get(kind, lambda: ST.declaration(v, f))()


async def ask_bank(grounds):
    """{id: whether the bank has it, or None when it could not be asked}, for each draw or application these grounds name."""
    out = {}
    for v in {g["name"] for g in grounds or () if isinstance(g, dict) and g.get("kind") == "bank_evidence" and isinstance(g.get("name"), str)}:
        if v in _HAS or not R.REQ_RE.match(v):
            out[v] = v in _HAS
            continue
        app = bool(APPLICATION.fullmatch(v))
        try:
            code, res = await C.bank_request("POST", *(("/cites", {}) if app else ("/provenance", {"batch": v, "viewer": "engineering"})))
        except (C.GatewayError, OSError):
            code, res = None, {}
        out[v] = (v in res["applications"] if app else True) if code == 200 else False if code == 400 else None
        if out[v]:
            _HAS.add(v)
    return out


def check_grounds(rows, f, texts, bank):
    out = []
    if rows is not None and not isinstance(rows, list) or len(rows or []) > 10:
        raise C.GatewayError('grounds: up to 10 of {"kind", "name"}')
    for g in rows or []:
        if not isinstance(g, dict) or set(g) != {"kind", "name"} or g["kind"] not in GROUNDS:
            raise C.GatewayError(f'grounds: each {{"kind", "name"}}, kind one of {", ".join(GROUNDS)}')
        kind, v = g["kind"], g["name"]
        found = ground(kind, v, f, texts, bank)
        if found is None:
            raise C.GatewayError("grounds: the case bank did not answer, so its evidence could not be looked up; nothing was filed, try again")
        if not found:
            raise C.GatewayError(f"grounds: {kind} names " + {
                "hypothesis": "a hypothesis as the statement judged writes it, its name, or a declaration that states it",
                "declaration": "a declaration of the corpus", "limit": "the declaration that states the limit",
                "bank_evidence": "the id of a draw or an application the bank has", "intended_claim": SOURCE}[kind])
        out.append({"kind": kind, "name": v})
    return out


def _mark(r):
    return ST.mark([[d.get(k) for k in ("name", *DIGESTS)] for d in r["declarations"]], r.get("grounds") or [], r.get("scope") or [])


async def texts_of(reviews):
    """What the Library has now of the publications these reviews compared with; None when it does not answer."""
    ids = {x for r in reviews if (x := publication(r.get("claim_source")))}
    return await L.texts(ids) if ids else {}


def comparison(r, held):
    """What a comparison with a publication says of itself now, and whether the source or the text it read has changed."""
    if not (source := publication(r.get("claim_source"))):
        return None, False
    now, was = (held or {}).get(source), r.get("source_text")
    other = bool(now) and now["record"] != r.get("source_record")
    text = bool(now) and was is not None and now["sha256"] != was
    changed = held is not None and (now is None or other or text)
    return {"independent": "not established" if r.get("independent") is None else r["independent"],
            **({"text": "the Library did not answer, so whether the source or its text changed is not known"} if held is None else
               {"source": "the Library does not serve this source now"} if not now else
               {**({"source": "its record in the Library says another work or edition, or says it otherwise"} if other else {}), **({"text": "changed"} if text else {})})}, changed


async def _shown(r, f, named=True, library=None):
    """`named`: whether the caller may be given participant ids; otherwise the reviewer is shown by role. `library`: texts_of."""
    st = standing(r, f)
    compared, changed = comparison(r, library)
    if changed:
        st["state"] = "outrun"
    build = ED.stamp().get("foundation_build")
    other = {"read_on_foundation": r["foundation_build"]} if r.get("foundation_build") and r["foundation_build"] != build else {}
    grounds, scope = r.get("grounds") or [], r.get("scope") or []
    given = len(grounds) + (len(scope) if isinstance(scope, list) else 1)
    if r.get("checked") != _mark(r):
        texts, bank = ST.statements([d["name"] for d in st["declarations"] if "name" in d], f), await ask_bank(grounds)
        found = [(g, ground(g["kind"], g["name"], f, texts, bank)) for g in grounds]
        grounds = [g if ok else {"kind": g["kind"], "not_checked": "the case bank did not answer"} for g, ok in found if ok is not False]
        scope = [x for x in scope if ST.hypothesis(x, f, texts)] if isinstance(scope, list) else []
    held = given - len(grounds) - len(scope)
    by = f"{r['participant_id'] if named else r['participant_id'].rsplit('-', 1)[0]} of {r['commission']}"
    if r.get("needs_fresh_reading") or st["state"] == "current" and (
            r["verdict"] != "stands" and not grounds or r["verdict"] == "narrowed" and len(scope) != len(r.get("scope") or [])):
        # one was made; what it found has to be found again: a verdict against a statement names what it rests on, and
        # a narrowed one all that it stands at
        return {"id": r["id"], "needs_fresh_reading": True, "by": by,
                "filed_at": str(r.get("filed_at")), "state": st["state"], "declarations": st["declarations"], **other,
                **({"answered_by": r["answered_by"]} if r.get("answered_by") else {})}
    open_ = r["verdict"] != "stands" and not r.get("answered_by") and st["state"] == "current"
    return {k: v for k, v in {
        "id": r["id"], "verdict": r["verdict"], "scope": scope, "grounds": grounds, "not_in_present_form": held or None, "by": by,
        "filed_at": str(r.get("filed_at")), "state": st["state"], "declarations": st["declarations"],
        "unanswered_objection": open_ or None, "answers": r.get("answers"), "answered_by": r.get("answered_by"),
        "claim_source": r["claim_source"] if compared or ST.reference(r.get("claim_source"), f) else None, "comparison": compared, **other, "first_readings": r.get("first_readings"),
        "revision": r.get("revision")}.items() if v not in (None, [], "")}


async def of(principal, names):
    """Reviews bearing on these declarations, objections nobody answered first; None when the caller may not read
    them or the store cannot be reached (a note never fails an inspection)."""
    f, _ = F.load()
    if f is None or not C.has(principal, R.SCOPE):
        return None
    rows = [r for r in (f.get(n) for n in names) if r]
    before = {o for n in names for o in recorded(CI.earlier).get(n, ())} - set(names)
    try:
        res = await R.call(principal, "/decl/reviews", {
            "names": [*names, *sorted(before)], "closures": [r["digests"]["closure"] for r in rows],
            "viewer": (C.CALL.get() or (None, None, None))[2]})
    except Exception:  # noqa: BLE001
        return None
    closures = {r["digests"]["closure"] for r in rows}
    # another declaration may bear an earlier name of these now: a review that stands there is of that one
    reviews = [r for r in res["reviews"] if any(d["name"] in names or d["closure"] in closures
               or d["name"] in before and d["name"] not in f.closures.get(d["closure"], ()) for d in r["declarations"])]
    named, held = await R.known(principal), await texts_of(reviews)
    out = [await _shown(r, f, named, held) for r in reviews]
    out.sort(key=lambda r: (not r.get("unanswered_objection"), r["state"] != "current", r["id"]))
    return out


async def file(principal, declarations, verdict, grounds, commission, participant_id, scope=None,
               claim_source=None, answers=None, older_scope=False, request_id=None, application=None, cited=None):
    """`declarations`: names, or {name, statement, closure, gloss} as read. Names alone are refused: a review says
    which version it judged. `cited`: what the bank says the `application` under review cites; the review names all of
    it, at the present digests."""
    f = F.served()
    if application:
        if older_scope:
            raise C.GatewayError("older_scope: a review of an application is made at the declarations' present digests")
        given = {d.get("name") for d in declarations if isinstance(d, dict)} if isinstance(declarations, list) else set()
        need = {((d.get("now") or {}).get("now") or {}).get("name") or d["declaration"].rsplit("@", 1)[0] for d in cited}
        if need - given:
            raise C.GatewayError(f"declarations: a review of {application} names every declaration it cites; missing "
                                 + ", ".join(sorted(need - given)))
    want, texts, unread = [], [], []
    for d in declarations if isinstance(declarations, list) else []:
        if not isinstance(d, dict) or not d.get("name"):
            raise C.GatewayError("declarations: each {name, statement, closure, gloss}, the digests inspect_definition or "
                                 "first_reading showed you")
        if not ST.declaration(d["name"], f):
            raise C.GatewayError("declarations: name is one the corpus has, or had")
        r = f.get(d["name"])
        now = r["digests"] if r else None
        have = {k: d.get(k) for k in DIGESTS}
        if now != have and not older_scope:
            what = "it is no longer in the served edition" if now is None else \
                "changed since: " + ", ".join(k for k in have if now.get(k) != have[k])
            raise C.GatewayError(f"{d['name']}: {what}. Nothing was filed. Read it again, or pass older_scope=true to "
                                 "keep your judgment for exactly the version you read")
        read = await asyncio.to_thread(as_read, d, f)
        texts += ST.statements([d["name"]], read) if read else []
        unread += [] if read else [d["name"]]
        want.append({"name": d["name"], **have})
    why = f" (the version of {', '.join(unread)} you read is no longer kept here: name declarations)" if unread else ""
    try:
        grounds = check_grounds(grounds, f, texts, await ask_bank(grounds if isinstance(grounds, list) else []))
    except C.GatewayError as e:
        raise C.GatewayError(f"{e}{why}") from None
    if verdict in VERDICTS and verdict != "stands" and not grounds:
        raise C.GatewayError(f"grounds: a {verdict} verdict names what it rests on, [{{kind, name}}], kind one of {', '.join(GROUNDS)}")
    if scope is not None and not (isinstance(scope, list) and len(scope) <= 20 and all(ST.hypothesis(x, f, texts) for x in scope)):
        raise C.GatewayError("scope: a list of hypotheses as the statement writes them, or declarations; a condition the "
                             f"statement does not have is stated by a declaration of its own{why}")
    if any(g["kind"] == "intended_claim" and publication(g["name"]) and g["name"] != claim_source for g in grounds or ()):
        raise C.GatewayError("grounds: a publication as the intended claim is the one `claim_source` names")
    held, made = {}, None
    if source := publication(claim_source):
        if (held := await L.texts({source})) is None:
            raise C.GatewayError("claim_source: the Library did not answer, so the source could not be looked up; nothing was filed, try again")
        if source not in held:
            raise C.GatewayError(f"claim_source: the Library has no source {source} (library_search finds sources)")
        made = await asyncio.to_thread(writers, [d["name"] for d in want], f)
    elif claim_source is not None and not ST.reference(claim_source, f):
        raise C.GatewayError(f"claim_source: {SOURCE}; or a publication in the Library and the place in it, \"SRC-0176, Theorem 1, p. 10\"")
    stamp = ED.stamp()
    res = await R.call(principal, "/decl/review", {
        "declarations": want, "verdict": verdict, "grounds": grounds or None, "scope": scope,
        "checked": _mark({"declarations": want, "grounds": grounds, "scope": scope}),
        "claim_source": claim_source, "answers": answers, "older_scope": older_scope or None,
        "source_text": held[source]["sha256"] if source and held[source]["held"] else None,
        "source_record": held[source]["record"] if source else None, "introduced_by": made,
        "revision": stamp.get("revision"), "foundation_build": stamp.get("foundation_build"), "application": application,
        "commission": commission, "participant_id": participant_id, "request_id": request_id}, write=True)
    return res


# ---------------------------------------------------------------- applications and what is concluded from them

RECORD = re.compile(r"SRC-\d{4,6}")


def _premise(d, f, name=None):
    return ST.statements([name or str(d.get("declaration")).rsplit("@", 1)[0]], f)


def _supplies(v, f):
    """What satisfies a premise in place of the case's own words: something there is, or a source in the Library."""
    return ST.reference(v, f) or isinstance(v, str) and bool(RECORD.fullmatch(v))


def check_application(declarations, outstanding):
    """Refuse a premise that is no hypothesis of its declaration. Returns the evidence that names something (what is left,
    the bank compares with the case) and the mark of the premises."""
    f, every, named, premises = F.served(), [], [], []
    for d in declarations if isinstance(declarations, list) else []:
        if not isinstance(d, dict):
            continue                                     # the bank says what a declaration row is
        texts = _premise(d, f)
        every += texts
        premises.append([])
        for p in d.get("premises") if isinstance(d.get("premises"), list) else []:
            if not isinstance(p, dict) or not ST.hypothesis(p.get("premise"), f, texts):
                raise C.GatewayError("premises: each is {premise, evidence}, and premise is a hypothesis as its declaration "
                                     "writes it, its name, or a declaration that states it")
            premises[-1].append(p["premise"])
            if _supplies(p.get("evidence"), f):
                named.append(p["evidence"])
    if outstanding and not (isinstance(outstanding, list) and all(ST.hypothesis(x, f, every) for x in outstanding)):
        raise C.GatewayError("outstanding: hypotheses as these declarations write them, or declarations")
    return {"named": named, "checked": ST.mark(premises, outstanding or [])}


def show_application(a):
    """An application as the bank gives it, without what names nothing now; that is counted."""
    f, every, held = F.served(), [], 0
    checked = a.pop("checked", None) == ST.mark([[p.get("premise") for p in d["premises"]] for d in a["declarations"]], a.get("outstanding") or [])
    for d in a["declarations"]:
        if not ST.citation(d["declaration"], f):
            d.update(declaration="(withheld)", now={})
            held += 1
        texts = _premise(d, f, ((d.get("now") or {}).get("now") or {}).get("name"))
        every += texts
        for p in d["premises"]:
            if not checked and not ST.hypothesis(p.get("premise"), f, texts):
                p.pop("premise", None)
                held += 1
            v = p.pop("supplied_by", None)
            if _supplies(v, f):
                p["evidence"] = v
            else:
                held += v is not None
    open_ = [x for x in a.get("outstanding") or [] if checked or ST.hypothesis(x, f, every)]
    held += len(a.get("outstanding") or []) - len(open_)
    a.update(outstanding=open_, **({"not_in_present_form": held} if held else {}))


async def of_applications(principal, apps):
    """Per application id: the applying commission's line of work and the reviews of it, each with how it stands now.
    None when they cannot be read here, so nothing is taken to be reviewed."""
    f, _ = F.load()
    if f is None or not apps or not C.has(principal, R.SCOPE):
        return None
    try:
        res = await R.call(principal, "/decl/application-reviews", {
            "applications": [{"id": a["application_id"], "commission": a["commission"]} for a in apps],
            "viewer": (C.CALL.get() or (None, None, None))[2]})
    except Exception:  # noqa: BLE001
        return None
    named, held = await R.known(principal), await texts_of([r for v in res["applications"].values() for r in v["reviews"]])
    return {k: {"line": v["line"], "reviews": [dict(await _shown(r, f, named, held), independent=r["independent"]) for r in v["reviews"]]}
            for k, v in res["applications"].items()}


def conclusion(app, evidence, judged):
    """How a conclusion about the world stands: `concluded` only while a draw of its own line of
    work counts for it, a review from another line stands at the present digests and none fails; else `provisional`,
    with what is missing. Computed whenever it is shown and never stored, so whatever changes withdraws it."""
    missing, counted, left_out = [], [], []
    names = {n for d in app.get("declarations") or [] for n in (d["declaration"].rsplit("@", 1)[0],
             ((d.get("now") or {}).get("now") or {}).get("name")) if n}
    moved = [d["declaration"].rsplit("@", 1)[0] for d in app.get("declarations") or [] if d.get("standing", "current") != "current"]
    if moved:
        missing.append(f"current declarations: {', '.join(moved)} changed since or cannot be identified; assess the case "
                       "again and record it with `replaces`")
    own = {e["request_id"]: e["holds_applied_family"] for e in app.get("evidence") or []}
    line = (judged or {}).get("line")
    for e in evidence:
        com = str(e.get("commission"))
        why = ("no completed draw or concluded sealed examination in the bank's ledger" if e.get("rejected") else
               "it holds the applied case's own family" if own.get(e["request_id"], True) else
               "its commission's line of work could not be read" if line is None else
               f"it was drawn under {com}, outside {app['commission']} and what that continues" if com not in line else
               "a recovery draw counts only for the claim it named" if com.startswith("RR-")
               and str(e.get("claim_record")).rsplit("@", 1)[0] not in names else None)
        (left_out if why else counted).append({"request_id": e["request_id"], **({"why": why} if why else {"kind": e["kind"]})})
    if not counted:
        missing.append("evidence: no named draw counts; a completed draw or concluded sealed examination under "
                       f"{app['commission']} or a commission it continues, without the applied case's family")
    now = [r for r in (judged or {}).get("reviews") or [] if r["state"] == "current"]
    good = [r for r in now if r["independent"] and r.get("verdict") in ("stands", "narrowed")]
    fails = [r["id"] for r in now if r.get("verdict") == "fails"]
    again = {r["id"] for r in now if r.get("needs_fresh_reading")} - {x for r in now if r["independent"] and r.get("verdict") for x in r.get("answers") or ()}
    if again:        # it settles nothing, so it neither fails the conclusion nor lets it pass
        missing.append(f"reviews: {', '.join(sorted(again))} needs a fresh reading, by another line of work, in a review whose `answers` names it")
    if fails:
        missing.append(f"reviews: {', '.join(fails)} found that it fails; answer what was found in a new application that "
                       "`replaces` this one")
    if judged is None:
        missing.append("review: the reviews could not be read here, so none is counted")
    elif not good:
        missing.append("review: none from another line of work stands at the declarations' present digests "
                       "(review_declaration with application=" + app["application_id"] + ")")
    return {k: v for k, v in {
        "standing": "provisional" if missing else "concluded", "missing": missing, "evidence": counted,
        "evidence_not_counted": left_out, "reviews": [r["id"] for r in good],
        "narrowed_to": [r["scope"] for r in good if r["verdict"] == "narrowed" and r.get("scope")]}.items() if v}


# ---------------------------------------------------------------- first readings

def bare(name, f):
    """The statement and everything it is stated with, as Lean prints them and nothing else: no docstring, comment,
    role, digest-keyed judgment or lead."""
    r = f.get(name)
    order = f.stated_with(name)
    shown = order[:CLOSURE_SHOWN]
    long = [n for n in [name, *shown] if f.get(n)["kind"] in ("definition", "abbrev") and not f.get(n).get("value")]
    return {"statement": ST.printed(r), "stated_with": [ST.printed(f.get(n)) for n in shown],
            **({"not_shown": len(order) - len(shown)} if len(order) > len(shown) else {}),
            **({"bodies_too_long_to_print": long} if long else {})}


async def state(commission, participant):
    """The participant's open first reading, or None. Readings are opened and recorded only through this process, so
    what it last heard stands; after a restart the service is asked again."""
    key = (R.canonical(commission), participant)
    if key not in _OPEN:
        code, res = await R._request("POST", "/decl/reading/state", {"commission": commission, "participant_id": participant},
                                     sock=await R.commission_sock(commission))
        if code != 200:
            return None                  # not a commission or participant of this lab: the tool itself says so
        if len(_OPEN) > 5000:
            _OPEN.clear()
        _OPEN[key] = res.get("open")
    return _OPEN[key]


async def reading_open(args):
    """Whether the caller of these arguments has a first reading open (unknown counts as open)."""
    try:
        return R.is_commission_number(args.get("commission")) and bool(await state(args["commission"], args["participant_id"]))
    except (R.Unrouted, R.Unavailable):
        return True


async def gate(tool, args):
    """Refuse a call that could show a reader more than the statement while their first reading is open."""
    a = args if isinstance(args, dict) else {}
    com, part = a.get("commission"), a.get("participant_id")
    if tool in DURING_READING or not R.is_commission_number(com) or not isinstance(part, str):
        return
    try:
        r = await state(com, part)
    except (R.Unrouted, R.Unavailable):
        return          # nothing opens while the registry is down; an outage of it does not stop the rest of the laboratory
    if r:
        raise C.Forbidden(f"{part} has a first reading of {r['declaration']} open: until it is recorded, only the statement "
                          "is shown. Call first_reading(declaration=…) for the statement, then first_reading(declaration=…, "
                          "account=\"what it says, in your words\") to record it; everything else opens then")


async def first_reading(principal, declaration, commission, participant_id, reader=None, account=None, claim=None,
                        claim_source=None, request_id=None):
    f = F.served()
    if claim_source is not None and not ST.reference(claim_source, f):
        raise C.GatewayError(f"claim_source: {SOURCE}")
    who = reader or participant_id
    key = (R.canonical(commission) if R.is_commission_number(commission) else commission, who)
    if account is None:
        have = await state(commission, who) if R.is_commission_number(commission) else None
        if have is None:
            d = digests(declaration, f)
            stamp = ED.stamp()
            res = await R.call(principal, "/decl/reading/open", {
                "declaration": d, "reader": reader, "claim": claim, "claim_source": claim_source,
                "revision": stamp.get("revision"), "foundation_build": stamp.get("foundation_build"),
                "commission": commission, "participant_id": participant_id, "request_id": request_id}, write=True)
            _OPEN[key] = have = {"id": res["reading"], "declaration": declaration}
        elif have["declaration"] != declaration:
            raise C.GatewayError(f"{who} has a first reading of {have['declaration']} open; record that one first")
        if reader and reader != participant_id:
            return {"reading": have["id"], "reader": reader, "declaration": declaration,
                    "next": f"dispatch {reader} with the declaration's name and nothing about what it is meant to say; "
                            "until the reading is recorded, calls naming that participant show the statement alone"}
        return {"reading": have["id"], "declaration": declaration, **bare(declaration, f),
                "next": "say what it claims, for whom and under what conditions, from this alone, and record it with "
                        "account=…; comments, glosses, the intended claim and earlier reviews are shown after that"}
    if reader and reader != participant_id:
        raise C.GatewayError("a reader records their own account")
    have = await state(commission, participant_id)
    if have and have["declaration"] != declaration:
        raise C.GatewayError(f"the open first reading is of {have['declaration']}")
    if not isinstance(account, str) or not account.strip() or len(account) > 20000:
        raise C.GatewayError("account: what the statement says, in your words (up to 20000 characters)")
    res = await R.call(principal, "/decl/reading/record", {
        "account_sha256": hashlib.sha256(account.encode()).hexdigest(), "commission": commission,
                                                           "participant_id": participant_id, "request_id": request_id}, write=True)
    _OPEN[(R.canonical(commission), participant_id)] = None
    r = f.get(declaration)
    glosses = {n: f.get(n)["doc"] for n in [declaration, *f.stated_with(declaration)] if f.get(n) and f.get(n).get("doc")}
    changed = r is None or r["digests"] != {k: v for k, v in res["digests"].items() if k != "name"}
    return {"recorded": res["reading"], "declaration": res["digests"], "account": account,
            **({"changed_since": "the statement, a definition or a gloss changed after you opened it; your account is of "
                                 "the version named"} if changed else {}),
            "intended_claim": res.get("claim"), "claim_source": res["claim_source"] if ST.reference(res.get("claim_source"), f) else None, "glosses": glosses,
            "reviews": await of(principal, [declaration]) or [],
            "next": "compare your account with the claim and the glosses; review_declaration files a judgment, with the "
                    "digests in `declaration`"}
