#!/usr/bin/env python3
"""The shared resolver: which declaration of the corpus a citation names now.

    resolver.py build [--facts DIR] [--out FILE]    the generated table, from the facts
    resolver.py ask NAME [--digest D] [--table FILE]

A citation is a declaration's name, and where it was recorded also a digest of its statement or of its definition
closure. It is answered from the corpus as it is:

    identity      the declaration of that name; or, where there is none, the one declaration that has the cited digest
    unresolved    everything else, with the reason

`statement` compares a cited digest with the present one (`same`, `changed`, `unknown`). A review, examination or
conclusion stands at the digest it examined: `identity` with `changed` never carries it over.

`same(a, b)` is the question exposure and eligibility ask: True or False when both are settled, None when either is
not. A name whose cited digest is not its present one may have been given to other mathematics, so it never settles
that two citations differ. A caller that protects independence treats None as True.

The table is generated and belongs to a corpus edition. `Resolver` reads it with the standard library alone: the bank
runs a copy of this file.
"""
import argparse
import json
import pathlib
import re
import sys

SCHEMA = "CASCADE-RESOLVER-2"
HERE = pathlib.Path(__file__).resolve().parent


class Resolver:
    """The table, read once. `table`: a path or the parsed document."""

    def __init__(self, table):
        doc = table if isinstance(table, dict) else json.loads(pathlib.Path(table).read_text(encoding="utf-8"))
        if doc.get("schema") != SCHEMA:
            raise ValueError(f"not a resolver table ({doc.get('schema')})")
        self.present, self.having = doc["present"], {}
        for name, rows in self.present.items():
            for r in rows:
                for d in {r[2], r[3]} - {None}:
                    self.having.setdefault(d, set()).add(name)

    def _here(self, name, given):
        """The present declaration(s) of a name, and how a cited digest compares."""
        rows = self.present[name]
        out = {"name": name}
        if len(rows) == 1:
            module, file, statement, closure, gloss = rows[0]
            out.update(module=module, file=file, digests={"statement": statement, "closure": closure, "gloss": gloss})
        else:
            out["modules"] = [r[0] for r in rows]
        known = {d for r in rows for d in (r[2], r[3]) if d}
        out["statement"] = "unknown" if not given or not known else "same" if given & known else "changed"
        return out

    def resolve(self, name, digests=None):
        """What the cited declaration is now. `digests`: any of its statement or closure digests as cited."""
        given = {d for d in ([digests] if isinstance(digests, str) else digests or ()) if d}
        asked = {"name": name}
        if not isinstance(name, str) or not name or re.search(r"[\s*{},]", name):
            return {"asked": asked, "status": "unresolved", "why": "a list or a pattern names no one declaration"}
        if name in self.present:
            return {"asked": asked, "status": "identity", "now": self._here(name, given)}
        having = sorted({n for d in given for n in self.having.get(d, ())})
        if len(having) == 1:
            return {"asked": asked, "status": "identity", "now": self._here(having[0], given), "by": "the cited digest"}
        if having:
            return {"asked": asked, "status": "unresolved", "candidates": having[:12],
                    "why": "no declaration has this name, and several have the cited digest"}
        return {"asked": asked, "status": "unresolved", "why": "no declaration of the served corpus has this name"
                + (" or the cited digest" if given else "")}

    def known(self, name, digests=None):
        """ValueError where the citation names no declaration of the corpus."""
        got = self.resolve(name, digests)
        if got["status"] != "identity":
            raise ValueError(got["why"])

    def cite(self, name):
        """`Name@statement digest`: how a store keeps a citation so that it stays readable through later changes.
        ValueError where the name is not one declaration of the served corpus."""
        got = self.resolve(name)
        digest = ((got.get("now") or {}).get("digests") or {}).get("statement")
        if not digest:
            raise ValueError(got.get("why") or "several declarations have this name")
        return f"{got['now']['name']}@{digest}"

    def same(self, a, b):
        """Do two citations name one piece of mathematics, for provenance and exposure? Each is a name or a dict of
        `resolve` arguments. None when that is not settled."""
        a, b = ({"name": x} if isinstance(x, str) else {k: x[k] for k in ("name", "digests") if x.get(k)} for x in (a, b))
        ra, rb = self.resolve(**a), self.resolve(**b)
        if "now" in ra and "now" in rb:
            if ra["now"]["name"] == rb["now"]["name"]:
                return True
            return None if "changed" in (ra["now"]["statement"], rb["now"]["statement"]) else False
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


# -- the generated table

def build(facts, out):
    present = {}
    with open(pathlib.Path(facts) / "facts.jsonl", encoding="utf-8") as stream:
        for line in stream:
            d = json.loads(line)
            g = d.get("digests") or {}
            present.setdefault(d["name"], []).append([d["module"], d["file"], g.get("statement"), g.get("closure"), g.get("gloss")])
    out = pathlib.Path(out)
    out.parent.mkdir(parents=True, exist_ok=True)
    tmp = out.with_suffix(".tmp")
    tmp.write_text(json.dumps({"schema": SCHEMA, "present": present}, ensure_ascii=False, sort_keys=True,
                              separators=(",", ":")) + "\n", encoding="utf-8")
    tmp.replace(out)
    print(json.dumps({"resolver": str(out), "bytes": out.stat().st_size, "present": len(present)}))
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    b = sub.add_parser("build"); b.add_argument("--facts"); b.add_argument("--out")
    q = sub.add_parser("ask"); q.add_argument("name"); q.add_argument("--digest"); q.add_argument("--table")
    a = ap.parse_args(argv)
    if a.cmd == "ask" and a.table:
        table = a.table
    else:
        sys.path.insert(0, str(HERE))
        import tree
        table = tree.DATA / "resolver" / "resolver.json"
        if a.cmd == "build":
            return build(a.facts or tree.DATA / "facts", a.out or table)
    print(json.dumps(Resolver(table).resolve(a.name, a.digest), indent=1, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
