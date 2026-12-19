"""The one current population for structural search (CASCADE-POPULATION-1; DESIGN §4, CE-38 step 4).

`CascadeMemory/consolidation/population.py build` turns the consolidation dump's units (the adopted foundation's own
modules, every compiling module of the research tree, the maintained subjects) into one directory:

    POPULATION.json     population name, tree root, revision, foundation build, the dump and extractor it was made
                        from, generation time, coverage (units by tier, every unit left out with its reason), cost
    structure.jsonl     one row per declaration: CASCADE-STREE-1 statement tree, kind, module, unit, file, tier

This module serves that directory to `search_theorems` `pattern` and `related`. It is pure (no gateway state): the
gateway passes the directory and the active build, and the local comparison script uses it unchanged. A population
traced without its foundation tier (`--no-foundation`, the server's form) is completed with the adopted build's own
structural records, which the caller passes in.

Interface (for CE-39, which adds named workspaces and revisions and the other modes):

    population=None       the current population when it is served, else the adopted build and the experimental
                          index, with `population.state` saying why the current one was not used
    population="current"  the current population, or a refusal saying why it is not served
    population="adopted"  the adopted build and the experimental index (the behaviour before CE-38)
    anything else         refused: named workspaces and revisions are CE-39's

Every answer carries `population`: its name, what it holds, revision, tree root, foundation build, dump digest,
generation time, `current` (whether it is the one current population for the active build), and coverage limits
(units by tier, the count of units left out and each with its reason). Experimental (per-commit) Lean is not part of
the current population: its declarations live at their home in the tree.
"""
from __future__ import annotations

import hashlib
import json
import os
import time
from pathlib import Path

from . import structure as ST
from .sweep import own

SCHEMA = "CASCADE-POPULATION-1"
NAMES = ("current", "adopted")
LEFT_OUT_SHOWN = 60
_CACHE: dict = {}


def default_dir(state_root: Path) -> Path:
    """Where the server reads the current population: $CASCADE_POPULATION_DIR, else STATE/population/current
    (written by the refresh job, CE-39)."""
    return Path(os.environ.get("CASCADE_POPULATION_DIR") or (state_root / "population" / "current"))


def check_name(population):
    if population is not None and population not in NAMES:
        raise ValueError(f"population is \"current\" or \"adopted\" (or omitted); {population!r} is not served. "
                         "Named workspaces and revisions are not populations of these modes yet")
    return population


class Population:
    def __init__(self, path: Path, meta: dict, recs: list):
        self.path, self.meta, self.recs = path, meta, recs
        self.tiers = set((meta.get("structure") or {}).get("by_tier") or {})
        self._index = None

    def has_foundation(self):
        return "foundation" in self.tiers

    def index(self, extra=()):
        """StructIndex over the population's records plus `extra` (the adopted foundation's records when this
        population was traced without its foundation tier). Built once per (population, extra) pair."""
        key = id(extra) if extra else None
        if self._index is None or self._index[0] != key:
            t0 = time.time()
            si = ST.StructIndex(list(extra) + self.recs)
            si.secs = round(time.time() - t0, 2)
            self._index = (key, si)
        return self._index[1]

    def label(self, current=True, why=None):
        m, cov = self.meta, self.meta.get("coverage") or {}
        left = cov.get("left_out") or []
        return {"name": "current", "state": "served", "current": current, **({"why": why} if why else {}),
                "describes": m.get("describes"), "tree_root": m.get("tree_root"), "revision": m.get("revision"),
                "foundation": m.get("foundation"), "generated_at": m.get("generated_at"),
                "dump": (m.get("dump") or {}).get("index_sha256"),
                "structure": {k: (m.get("structure") or {}).get(k) for k in ("records", "by_tier", "sha256")},
                "coverage": {"units": cov.get("units"), "by_tier": cov.get("by_tier"),
                             "left_out_count": cov.get("left_out_count", len(left)),
                             "left_out": [{k: r.get(k) for k in ("file", "state", "why", "first_error", "blocked_by")
                                           if r.get(k) is not None} for r in left[:LEFT_OUT_SHOWN]],
                             "note": "a unit left out (did not compile, blocked by one that did not, a negative "
                                     "control or declared history) contributes nothing; an empty answer says only "
                                     "what the population holds"}}


def load(path: Path):
    """(Population | None, why). Cached on POPULATION.json's identity; the structure file is checked against its
    recorded digest before use."""
    path = Path(path)
    try:
        st = (path / "POPULATION.json").stat()
    except OSError:
        return None, f"no current population is served (nothing at {path}; the refresh job writes it)"
    key = (str(path), st.st_mtime_ns, st.st_size)
    hit = _CACHE.get(str(path))
    if hit and hit[0] == key:
        return hit[1], None
    try:
        meta = json.loads((path / "POPULATION.json").read_text(encoding="utf-8"))
        if meta.get("schema") != SCHEMA:
            return None, f"the population at {path} has schema {meta.get('schema')!r}, not {SCHEMA}"
        raw = (path / meta["structure"]["file"]).read_bytes()
    except (OSError, ValueError, KeyError) as e:
        return None, f"the population at {path} cannot be read: {e}"
    if hashlib.sha256(raw).hexdigest() != meta["structure"].get("sha256"):
        return None, "the population's structure.jsonl does not match POPULATION.json (a partial refresh?)"
    rev = (meta.get("revision") or "")[:12]
    recs = []
    for line in raw.decode("utf-8").splitlines():
        r = json.loads(line)
        if not own(r["name"]) or r.get("kind") not in ("theorem", "def", "opaque", "axiom"):
            continue
        r["population"] = True
        corpus = f"foundation:{meta.get('foundation')}" if r.get("tier") == "foundation" else f"{r.get('tier')}:{rev}"
        recs.append(((corpus, r["name"]), r["stree"], r))
    pop = Population(path, meta, recs)
    _CACHE[str(path)] = (key, pop)
    return pop, None


def state(path: Path, build_id: str | None):
    """(Population | None, label). The population is current for `build_id` when it was traced against that
    foundation build; a population of another build is not served (None) and the label says so."""
    pop, why = load(path)
    if pop is None:
        return None, {"name": "current", "state": "absent", "why": why}
    if build_id and pop.meta.get("foundation") != build_id:
        return None, {"name": "current", "state": "stale",
                      "why": f"the served population was traced against foundation build {pop.meta.get('foundation')}, "
                             f"not the active {build_id}; the refresh job rebuilds it",
                      "revision": pop.meta.get("revision"), "generated_at": pop.meta.get("generated_at")}
    return pop, pop.label()


def resolver(si):
    """A constant written in a pattern: its full name, or a unique dotted suffix of a constant the index's
    statements mention."""
    names = set(si.by_const)

    def resolve(tok):
        if tok in names:
            return tok
        hits = sorted(n for n in names if n.endswith("." + tok))
        if len(hits) == 1:
            return hits[0]
        if not hits:
            raise ValueError(f"{tok!r} is not a constant mentioned by any statement in this index (write the full "
                             "name; a constant no statement mentions cannot match)")
        raise ValueError(f"{tok!r} is ambiguous: " + ", ".join(hits[:8]) + (" …" if len(hits) > 8 else ""))
    return resolve


def row(key, meta, **extra):
    """A population declaration as a search row."""
    corpus, name = key
    return {"name": name, "kind": meta.get("kind"), "module": meta.get("module"), "file": meta.get("file"),
            "line": meta.get("line"), "statement": (meta.get("type") or "")[:400], "corpus": corpus, **extra}


def constants_only(query):
    """A query that is one constant or a comma-separated list of constants (Loogle's form "Finset.card, Set.Finite"):
    the names, else None."""
    names = []
    for part in query.split(","):
        try:
            toks = ST._tokens(part.strip())
        except ValueError:
            return None
        if len(toks) != 1 or toks[0][0] != "id":
            return None
        names.append(toks[0][1])
    return names or None


def pattern(si, query, limit):
    """(shown pattern, [(key, where)]) of statements matching a pattern; raises ValueError on a pattern that does
    not parse. A query of constants alone ("Cascade.Observation.Resolves" or "Finset.card, Set.Finite") finds every
    statement that mentions all of them, applied or not, as Loogle does; any other pattern is matched structurally
    (structure.StructIndex.pattern)."""
    names = constants_only(query)
    if names:
        res = resolver(si)
        full = [res(n) for n in names]
        keys = sorted(si.candidates(set(full)))
        return ", ".join(full), [(k, "mentions") for k in keys[:limit + 1]]
    pat, nv = ST.parse_pattern(query, resolver(si))
    hits = si.pattern(pat, nv, limit=limit + 1)
    return ST.show(pat), hits


def related(si, key):
    """Generalizations, specializations, equivalent and identical statements of one statement."""
    st = si.stmts[key]
    gens = si.generalizations(st, limit=200)
    specs = si.specializations(st, limit=200)
    spec_names = {k for k, _ in specs}
    equivalent = sorted(k for k, _ in gens if k in spec_names)
    eqs = set(equivalent)
    same = sorted(k for k in si.by_key.get(st.key, []) if k != key)
    return {"same": same, "equivalent": equivalent,
            "generalizations": [(k, r) for k, r in gens if k not in eqs and k not in same],
            "specializations": [(k, r) for k, r in specs if k not in eqs and k not in same]}


def find(si, name):
    """The key of a declaration by name, preferring its home in the population (one declaration, one home)."""
    keys = sorted(k for k in si.stmts if k[1] == name)
    return keys[0] if keys else None
