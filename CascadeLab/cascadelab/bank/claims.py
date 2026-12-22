"""What a claim is about (CascadeLab 1.20.0; CE-39.6): comparing the `claim_record`s of draws, cases and applications.

A `claim_record` is a research card's id, or a Lean declaration at the statement digest it had when cited, written
`Cascade.Some.name@<32 hex digits>`. It is never rewritten: names move, so two references are compared when they are
read, through a resolver the caller installs with `use` (the bank service installs the corpus's shared resolver).

`may_be_same` is what exposure and eligibility ask. It is False only when the two are settled to be different
mathematics. A reused or ambiguous name, a declaration the resolver cannot follow, a missing resolver, and a card
beside a declaration are all unsettled, and an unsettled match never makes an exposed family independent.
"""
import re

DECLARATION = re.compile(r"^(?P<name>[^\s@{},*]{1,300})@(?P<digest>[0-9a-f]{32})$")
MAX = 340
_resolver = None
_cards = {}


def use(resolver):
    """Install the resolver: an object with `same(a, b)` -> True, False or None, and `resolve(name, digests=...)`.
    None removes it."""
    global _resolver
    _resolver = resolver


def cards(ids):
    """`ids` are ids one research card has had (a dated id before its key): compare them as one."""
    ids = [i for i in ids if isinstance(i, str)]
    for i in ids:
        _cards.setdefault(i, set()).update(ids)


def parse(ref):
    """The cited declaration, or None for a research card's id."""
    m = DECLARATION.match(ref) if isinstance(ref, str) else None
    return {"name": m["name"], "digests": [m["digest"]]} if m else None


def may_be_same(a, b):
    if not a or not b:
        return False                       # no claim named: nothing to compare (the draw says so)
    if a == b or b in _cards.get(a, ()):
        return True
    x, y = parse(a), parse(b)
    if x is None and y is None:
        return False                       # two cards
    if x is None or y is None or _resolver is None:
        return True
    return _resolver.same(x, y) is not False


def now(ref):
    """What a cited declaration is now, for display; None for a card."""
    x = parse(ref)
    if x is None:
        return None
    if _resolver is None:
        return {"status": "unresolved", "why": "no resolver is installed"}
    r = _resolver.resolve(x["name"], digests=x["digests"])
    return {k: v for k, v in r.items() if k != "asked"}
