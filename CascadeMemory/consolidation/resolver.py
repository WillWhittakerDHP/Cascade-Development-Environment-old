#!/usr/bin/env python3
"""The shared resolver (DESIGN §12, Recovering a reference; CE-39.6): what a declaration cited earlier is now.

    resolver.py build [--facts DIR] [--out FILE]    the generated table, from the migration evidence and the facts
    resolver.py ask NAME [--module M | --file F] [--digest D] [--table FILE]

A citation names a declaration, and where it was recorded also its module or file and a digest of its statement. It
is followed through every verified move, rename and merge in ledger order (CE-36's ledgers and `mapping.json`, then
`ledger/relocations.jsonl`) and answered with one of:

    identity         the same mathematics under its present name: never moved, moved or renamed by a verified
                     relocation, or merged with a declaration of the same canonical digest
    correspondence   a recorded merge into a declaration that is not the same statement (a generalization, one half
                     of an iff, a reordered form): the survivor says where to read, and establishes nothing at the
                     original scope
    unresolved       everything else, with the reason: several declarations bore the name and the citation does not
                     say which, the name was reused, it was removed or set apart, or the record gives a list or a
                     pattern where a successor should be

`statement` compares a cited digest with the present one (`same`, `changed`, `unknown`). A review, examination or
conclusion stands at the digest it examined: `identity` with `changed` never carries it over.

`same(a, b)` is the question exposure and eligibility ask: True or False when both are settled, None when either
is not. A caller that protects independence treats None as True.

The table is generated and belongs to a corpus edition; the ledgers are the evidence, so losing it loses nothing.
`Resolver` reads it with the standard library alone: the bank, the Library and the research service each run a copy
of this file. `build` also needs `compare.py`.
"""
import argparse
import json
import pathlib
import re
import sys

SCHEMA = "CASCADE-RESOLVER-1"
IDENT = re.compile(r"^[A-Za-z_][A-Za-z0-9_'!?]*$")
RANK = {"identity": 0, "correspondence": 1, "unresolved": 2}
HERE = pathlib.Path(__file__).resolve().parent

KIND = re.compile(r"[a-z-]+(: [^\s,]+(, [^\s,]+)*)?")      # why a declaration went, as assess.py records it: a kind, and names


def module_of(file):
    """The module a cited file is recorded under: earlier roots of the tree are dropped, as the ledgers drop them."""
    if not file:
        return None
    f = str(file).split(":", 1)[-1] if str(file).startswith("Cascade:") else str(file)
    for prefix in ("CascadeMemory/Successor/", "NATIVE/LEAN/"):
        if f.startswith(prefix):
            f = f[len(prefix):]
            break
    f = f[:-5] if f.endswith(".lean") else f
    return ".".join(c if IDENT.match(c) else f"«{c}»" for c in f.split("/"))


class Resolver:
    """The table, read once. `table`: a path or the parsed document."""

    def __init__(self, table):
        doc = table if isinstance(table, dict) else json.loads(pathlib.Path(table).read_text(encoding="utf-8"))
        if doc.get("schema") != SCHEMA:
            raise ValueError(f"not a resolver table ({doc.get('schema')})")
        self.present, self.old, self.reused, self.source = doc["present"], doc["old"], set(doc["reused"]), doc["source"]

    def _here(self, name, digests):
        """The present declaration(s) of a name, and how a cited digest compares."""
        rows = self.present.get(name) or []
        row = rows[0] if rows else None
        out = {"name": name}
        if len(rows) == 1:
            out.update(module=row[0], file=row[1], digests={"statement": row[2], "closure": row[3], "gloss": row[4]})
        elif rows:
            out["modules"] = [r[0] for r in rows]
        known = {d for r in rows for d in (r[2], r[3]) if d}
        given = {d for d in (digests or ()) if d}
        out["statement"] = "unknown" if not given or not known else "same" if given & known else "changed"
        return out

    def resolve(self, name, module=None, file=None, digests=None):
        """What the cited declaration is now. `digests`: any of its statement or closure digests as cited."""
        digests = [digests] if isinstance(digests, str) else list(digests or ())
        asked = {"name": name, **({"module": module} if module else {}), **({"file": file} if file else {})}
        if not isinstance(name, str) or not name or re.search(r"[\s*{},]", name):
            return {"asked": asked, "status": "unresolved", "why": "a list or a pattern names no one declaration"}
        module = module or module_of(file)
        rows = self.old.get(name) or []
        exact = [r for r in rows if module and r[0] == module]
        here = self._here(name, digests) if name in self.present else None
        if here and (module in [r[0] for r in self.present[name]] or here["statement"] == "same"):
            return {"asked": asked, "status": "identity", "now": here, "via": []}      # cited where it stands
        rows = exact or rows
        ends = {}
        for r in rows:
            ends.setdefault((r[1], r[3]) if r[1] else (None, r[3], json.dumps(r[5:])), r)
        if len({k[0] for k in ends}) > 1 or (here and rows and any(r[1] != name for r in rows)):
            candidates = sorted({r[1] for r in ends.values() if r[1]} | ({name} if here else set()))
            if digests:
                fit = [c for c in candidates if self._here(c, digests)["statement"] == "same"]
                if len(fit) == 1:
                    rel = max((r[3] for r in ends.values() if r[1] == fit[0]), key=RANK.get, default="identity")
                    return {"asked": asked, "status": rel, "now": self._here(fit[0], digests),
                            "via": sorted({v for r in ends.values() if r[1] == fit[0] for v in r[4]}),
                            "by": "the cited digest"}
            if not exact:
                return {"asked": asked, "status": "unresolved", "candidates": candidates[:12],
                        "why": ("this name was reused for other mathematics, " if name in self.reused else
                                "several declarations have had this name, ")
                               + "and the citation gives no module, file or digest that decides"}
        if ends:
            r = max(ends.values(), key=lambda r: RANK[r[3]])
            if r[3] == "unresolved":
                return {"asked": asked, "status": "unresolved", "why": r[5],
                        **({"candidates": r[6]} if len(r) > 6 and r[6] else {}), "via": r[4]}
            return {"asked": asked, "status": r[3], "now": self._here(r[1], digests), "via": r[4]}
        if here and name in self.reused and not digests and not module:
            return {"asked": asked, "status": "unresolved", "candidates": [name],
                    "why": "this name was reused for other mathematics, and the citation gives no digest that decides"}
        if here:
            return {"asked": asked, "status": "identity", "now": here, "via": []}
        return {"asked": asked, "status": "unresolved",
                "why": "no declaration of this name is in the served corpus and no migration records one: it may be "
                       "Mathlib's, unpublished, uncompiled, or newer than this edition"}

    def known(self, name):
        """ValueError where no declaration has, or is recorded to have had, this name."""
        if name not in self.present and name not in self.old:
            raise ValueError("no declaration has or had this name")

    def cite(self, name):
        """`Name@statement digest`: how a store keeps a citation so that it stays readable through later changes.
        ValueError where the name is not one declaration of the served corpus."""
        got = self.resolve(name)
        digest = ((got.get("now") or {}).get("digests") or {}).get("statement")
        if got["status"] != "identity" or not digest:
            raise ValueError(got.get("why") or f"{name} was merged into {got['now']['name']}, which is not the same "
                                               "statement")
        return f"{got['now']['name']}@{digest}"

    def same(self, a, b):
        """Do two citations name one piece of mathematics, for provenance and exposure? Each is a name or a dict of
        `resolve` arguments. None when that is not settled."""
        a, b = ({"name": x} if isinstance(x, str) else {k: x[k] for k in ("name", "module", "file", "digests") if x.get(k)}
                for x in (a, b))
        ra, rb = self.resolve(**a), self.resolve(**b)
        if "now" in ra and "now" in rb:
            return ra["now"]["name"] == rb["now"]["name"]
        return True if a == b else None


class Served:
    """The table a service reads, reopened when a new edition replaces it. `get()` is None while there is none, and
    the caller then treats every comparison as unsettled."""

    def __init__(self, path, log=None):
        self.path, self.log, self.stamp, self.table, self.error = pathlib.Path(path), log or (lambda m: None), None, None, None

    def get(self):
        try:
            st = self.path.stat()
            stamp = (st.st_dev, st.st_ino, st.st_mtime_ns, st.st_size)
            if stamp != self.stamp:
                self.table = None
                self.table, self.stamp, self.error = Resolver(self.path), stamp, None
        except (OSError, ValueError, KeyError) as e:
            self.table = self.stamp = None
            if str(e) != self.error:
                self.error = str(e)
                self.log(f"no resolver table ({type(e).__name__}): citations are unsettled")
        return self.table


CITED = re.compile(r"^(?P<name>[^\s@{},*]{1,300})(@(?P<digest>[0-9a-f]{32}))?$")


# -- the generated table

def build(facts, out):
    sys.path.insert(0, str(HERE))
    import compare
    relocations = HERE / "ledger" / "relocations.jsonl"
    entries = compare.read_legacy(HERE)
    for e in entries:
        known = {(d["old"], d["old_module"]) for d in e["mapping"]["declarations"]}
        e["unresolved_correspondences"] = [u for u in e["unresolved_correspondences"] if (u["old"], None) not in known]
    entries += [json.loads(x) for x in relocations.read_text(encoding="utf-8").splitlines() if x.strip()]
    sigma = compare.Sigma(entries)

    present, generated = {}, set()
    with open(pathlib.Path(facts) / "facts.jsonl", encoding="utf-8") as stream:
        for line in stream:
            d = json.loads(line)
            g = d.get("digests") or {}
            present.setdefault(d["name"], []).append([d["module"], d["file"], g.get("statement"), g.get("closure"), g.get("gloss")])
    relation = {}                                       # (step, old module, old name) -> what the merge establishes
    starts, patterns, set_apart = {}, {}, {}
    for s, e in zip(sigma.steps, sigma.entries):
        for d in (e.get("mapping") or {}).get("declarations") or ():
            if isinstance(d, dict):
                relation[(s.id, d.get("old_module"), d["old"])] = d.get("relation", "identity")
                starts.setdefault((d["old"], d.get("old_module")), None)
        for (module, name) in s.removed_qual:
            starts.setdefault((name, module), None)
        for name in s.removed:
            starts.setdefault((name, None), None)
        for u in e.get("unresolved_correspondences") or ():
            if isinstance(u.get("old"), str):
                patterns.setdefault(u["old"], []).append((s.id, u.get("survivor")))
        for r in e.get("set_aside") or ():
            if r.get("old_module"):
                set_apart[r["old_module"]] = r.get("to")

    def walk(name, module):
        """[module, now, now's module, relation, via, why, candidates]"""
        cur, mods, rel, via = name, [module], "identity", []
        for s in sigma.steps:
            new, mods2, how, extra = s.apply(cur, mods)
            if how in ("removed", "replaced"):
                return [module, None, None, "unresolved", via + [s.id],
                        "removed" + (f" ({extra})" if KIND.fullmatch(extra or "") else "") if how == "removed" else "replaced by an expression, not a declaration",
                        [str(extra)] if how == "replaced" else []]
            if how == "explicit":
                hit = [relation.get((s.id, m, cur)) for m in [*mods, None]]
                rel = max([rel, next((h for h in hit if h), "identity")], key=RANK.get)
                if s.proposed:
                    rel = "unresolved"
            if (new, how) != (cur, "identity") and new != cur:
                via.append(s.id)
            cur, mods = new, mods2
        if cur not in present:
            apart = next((set_apart[m] for m in [module, *mods] if m in set_apart), None)
            return [module, None, None, "unresolved", via,
                    f"set apart from the maintained tree, at {apart}" if apart else
                    "the record's successor is not a declaration of the served corpus", [cur] if cur != name else []]
        return [module, cur, mods[0], rel, via]

    # generated children (constructors, projections, equation lemmas) are followed with their parents
    parents, old = set(present) | {n for n, _ in starts}, {}
    for name, module in starts:
        row = walk(name, module)
        if row[1] is None and row[5].startswith("the record's") and name.rsplit(".", 1)[0] in parents:
            generated.add(name)
            continue
        if row[1] == name and not row[4]:
            continue
        if row not in old.setdefault(name, []):
            old[name].append(row)
    for name, hits in patterns.items():
        if name not in old and name not in present:
            cands = [str(x) for _, sv in hits for x in (sv if isinstance(sv, list) else [sv]) if x]
            old[name] = [[None, None, None, "unresolved", [i for i, _ in hits],
                          "the merge record gives a description or several survivors, not one declaration", cands[:12]]]
    old = {n: r for n, r in old.items() if r}
    counts = {}
    for rows in old.values():
        for r in rows:
            counts[r[3]] = counts.get(r[3], 0) + 1
    doc = {"schema": SCHEMA, "source": {"facts": compare.file_sha(pathlib.Path(facts) / "facts.jsonl"),
                                       "evidence": sigma.digest(), "entries": len(entries)},
           "counts": {"present": len(present), "earlier_names": len(old), **counts, "generated_children": len(generated)},
           "reused": sorted(set(sigma.reused) & set(present)), "present": present, "old": old}
    out = pathlib.Path(out)
    out.parent.mkdir(parents=True, exist_ok=True)
    tmp = out.with_suffix(".tmp")
    tmp.write_text(json.dumps(doc, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n", encoding="utf-8")
    tmp.replace(out)
    print(json.dumps({"resolver": str(out), "bytes": out.stat().st_size, **doc["counts"]}))
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    b = sub.add_parser("build"); b.add_argument("--facts"); b.add_argument("--out")
    q = sub.add_parser("ask"); q.add_argument("name"); q.add_argument("--module"); q.add_argument("--file")
    q.add_argument("--digest"); q.add_argument("--table")
    a = ap.parse_args(argv)
    if a.cmd == "ask" and a.table:
        table = a.table
    else:
        sys.path.insert(0, str(HERE))
        import tree
        table = tree.DATA / "resolver" / "resolver.json"
        if a.cmd == "build":
            return build(a.facts or tree.DATA / "facts", a.out or table)
    print(json.dumps(Resolver(table).resolve(a.name, a.module, a.file, a.digest), indent=1, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
