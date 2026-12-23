"""Whether a text names something there is: the one rule for a hypothesis, a name or a reference that somebody files
and somebody else reads (reviews, first readings, the case bank, the Library).

    declaration   a declaration of the served corpus, under its present name or one recorded for it earlier
    reference     a declaration, a commission number, a full commit, or a path of the repository's main branch
    hypothesis    a declaration, or text that stands in a statement being judged: a binder's name, its type, or any
                  other whole piece of the statement as Lean prints it, or of the definitions it is stated with

Each is looked up in the mathematics, never judged by its wording. The rule is asked when a text is written and again
when it is read, so a stored text that names nothing now is withheld; a hypothesis is of the statement judged, so one
that was looked up when it was filed keeps the `mark` of that. What a card says of its source, a case of its
situation or a claim of its meaning is not of these kinds: whether such a text is faithful is a reader's judgment.
"""
from __future__ import annotations

import functools
import hashlib
import json
import re

from . import core as C, edition as ED, research as R

COMMIT, REVISION = re.compile(r"[0-9a-f]{40}"), re.compile(r"[0-9a-f]{7,40}")
WORD = r"[\w.'!?✝]"                                       # what a Lean name is made of
PART = r"[\w'!?✝]+"
NAME = rf"{PART}(?:\.{PART})*"
STEP = re.compile(rf"(?<!{WORD})(?:(?P<open>namespace|section)(?:[ \t]+(?P<scope>{NAME}))?|(?P<mutual>mutual)|(?P<end>end)(?:[ \t]+(?P<closed>{NAME}))?"
                  rf"|(?<!deriving )(?:class\s+(?:inductive|abbrev)|theorem|lemma|def|abbrev|structure|class|inductive|instance(?:\s*\(priority[^)]*\))?|opaque|axiom)"
                  rf"\s+(?P<name>{NAME}))(?!{PART})")
NOT_CODE = re.compile(r'"(?:\\.|[^"\\])*"|--[^\n]*|/-|-/', re.S)
_OLD: dict = {}


def old():
    """The served edition's record of earlier names: {name: [[module, present name, …], …]}."""
    d, _ = ED.served()
    if d is None:
        return {}
    if _OLD.get("edition") != d.name:
        _OLD.update(edition=d.name, names=json.loads((d / "resolver/resolver.json").read_text(encoding="utf-8"))["old"])
    return _OLD["names"]


def declaration(v, f):
    try:
        return isinstance(v, str) and (f.get(v) is not None or v in old())
    except OSError:                                        # an edition whose record of earlier names cannot be read
        return False


def citation(v, f):
    """A declaration, or Name@statement digest."""
    name, at, digest = v.partition("@") if isinstance(v, str) else ("", "", "")
    return declaration(name, f) and (not at or bool(re.fullmatch(r"[0-9a-f]{32}", digest)))


def mark(*filed):
    """Kept with texts that were looked up in the statements judged: they are what they were then, whatever has been
    renamed or restated since."""
    return hashlib.sha256(json.dumps(filed, ensure_ascii=False, sort_keys=True).encode()).hexdigest()


def _mirror(*args):
    try:
        return C.git("mirror", "-c", f"safe.directory={C.MIRROR}", *args, bare_dir=C.MIRROR, check=False) if C.MIRROR.is_dir() else ""
    except (ValueError, OSError):                          # what no command can be given names nothing
        return ""


def path(v):
    return isinstance(v, str) and _mirror("ls-tree", "-z", "--name-only", "refs/heads/main", "--", v).rstrip("\0") == v != ""


def reference(v, f):
    return isinstance(v, str) and (declaration(v, f) or R.is_commission_number(v) or bool(COMMIT.fullmatch(v)) or path(v))


def printed(row):
    """A declaration as Lean prints it: its signature, a short definition's body, and its fields or constructors."""
    out = row.get("sig") or row["name"]
    if row.get("value"):
        out += " :=\n  " + row["value"].replace("\n", "\n  ")
    return out + "".join("\n  | " + p.replace("\n", "\n    ") for p in row.get("parts") or ())


def statements(names, f):
    """These declarations and what each is stated with, as Lean prints them."""
    return [printed(f.get(x)) for n in names if f.get(n) for x in (n, *f.stated_with(n)) if f.get(x)]


def hypothesis(v, f, texts):
    if declaration(v, f):
        return True
    v = " ".join(v.split()) if isinstance(v, str) else ""
    if not v:
        return False
    piece = re.compile((rf"(?<!{WORD})" if re.match(WORD, v[0]) else "") + re.escape(v) + (rf"(?!{WORD})" if re.match(WORD, v[-1]) else ""))
    return any(piece.search(" ".join(t.split())) for t in texts)


def bare(source):
    """Lean without its comments and strings."""
    out, depth, at = [], 0, 0
    while m := NOT_CODE.search(source, at):
        if not depth:
            out.append(source[at:m.start()] + " ")
        if m[0] in ("/-", "-/"):
            depth, at = max(0, depth + (1 if m[0] == "/-" else -1)), m.end()
        else:
            at = m.start() + 1 if depth else m.end()      # inside a comment a quote or a dash opens nothing
    return "".join(out) + ("" if depth else source[at:])


@functools.lru_cache(maxsize=256)
def _code(file, commit):
    text = _mirror("show", f"{commit}:{file}")
    if not text:
        raise LookupError(file)                           # not kept: a commit may still be pushed
    return bare(text)


def code(lean):
    """The Lean file a record gives as its own, {path, revision}, at that commit or on main; None when it is not there."""
    at = str(lean.get("revision") or "") or _mirror("rev-parse", "refs/heads/main").strip()
    try:
        return _code(lean["path"], at) if REVISION.fullmatch(at) else None
    except (LookupError, C.GatewayError):
        return None


@functools.lru_cache(maxsize=256)
def _names(text):
    """The full names this Lean text declares, and the namespaces it opens."""
    scopes, names, spaces = [], set(), set()
    for m in STEP.finditer(text):
        if m["name"]:
            here = [] if m["name"].startswith("_root_.") else [x for x in scopes if x]
            names.add(".".join([*here, m["name"].removeprefix("_root_.")]))
        elif m["end"]:
            del scopes[max(0, len(scopes) - len((m["closed"] or "-").split("."))):]
        else:
            for part in (m["scope"] or "-").split("."):
                scopes.append(part if m["open"] == "namespace" and m["scope"] else None)
                spaces.add(".".join(x for x in scopes if x))
    return names, spaces


def _among(name, full):
    return isinstance(name, str) and name != "" and any(n == name or n.endswith("." + name) for n in full)


def declared(name, text):
    """Does this Lean text declare the name, given whole or from one of its components on?"""
    return bool(text) and _among(name, _names(text)[0])


def namespace(name, text):
    """Does this Lean text open the namespace?"""
    return bool(text) and _among(name, _names(text)[1])
