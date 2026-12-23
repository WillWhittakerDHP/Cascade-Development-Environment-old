#!/usr/bin/env python3
"""What an Architect or a Lexicographer might look at first, read off the corpus mechanically (DESIGN §5; CE-39.8).

    leads.py build [--index DIR] [--facts DIR] [--resolver FILE] [--dump DIR] [--out FILE]

Each row is one thing somebody could examine, with the declarations and files it concerns, so that the server can give
a specialist the few that touch its scope (gateway `leads.py`, which adds the sweep's own candidates: generalizations,
unused hypotheses, repeated constructions).  A row is a lead, never a finding, and says only what was computed:

  Architect
    family          one construction or statement under several names, not consolidated; those nobody has compared first
    awaiting        the same, where the merge waits on a foundation that is not adopted
    not_compiled    a file that does not compile, with its first error or what blocks it
    import          a local import none of the module's declarations refer to, or reach only through its other imports
    only_mathlib    a proved theorem whose statement names nothing of Cascade's: Mathlib may have it
  Lexicographer
    names           a family (as above) whose members' own names differ
    label           a module path or namespace carrying a commission label, or beginning with a role's name
    version         a name that calls itself old, new or a numbered version
    convention      a type named in lower case, a theorem named like a type, or a name outside `Cascade`
    retired         a name the corpus no longer has, still written in a file of it (a comment or docstring)

`key` changes when what the row rests on changes, which is how a reader who has seen it is not told again.  Material
kept as history (`integrity.json` `historical_dirs`) is left out."""
import argparse
import collections
import json
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import account  # noqa: E402
import integrity  # noqa: E402
import tree  # noqa: E402

SCHEMA = "CASCADE-LEADS-1"
SETTLED = ("pinned history", "already-done", "foundation")
AWAITING = ("merged on the foundation candidate", "needs-foundation")
ROLES = {"architect": ("not_compiled", "family", "import", "only_mathlib", "awaiting"),
         "lexicographer": ("label", "names", "version", "retired", "convention")}
TYPES = ("structure", "inductive")
VERSION = re.compile(r"(?:[a-z0-9](?:Old|New|V\d+)|_(?:old|new|v\d+))$")
DOTTED = re.compile(r"[^\W\d][\w'!?₀-₉]*(?:\.[\w'!?₀-₉]+)+")
# what an import can supply that no reference in a compiled term shows
UNSEEN = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:scoped\s+|local\s+)?(?:notation|infix[lr]?|prefix|postfix|macro|macro_rules|syntax|elab|"
                    r"elab_rules|declare_syntax_cat|attribute|initialize|register_\w+|simproc)\b|@\[[^\]]*(?:simp|ext|aesop|gcongr|norm)",
                    re.M)


def last(name):
    return name.rsplit(".", 1)[-1]


def generated(name):
    return "«" in name or "_aux_" in name or name.startswith("_private") or last(name).startswith(("inst", "tactic", "term", "command"))


def row(kind, names, files, text, rests, score=1.0):
    return {"kind": kind, "names": sorted(names), "files": sorted(files), "text": text, "score": round(score, 2),
            "key": tree.digest_obj([kind, sorted(names), rests])[:20]}


def families(index, historical):
    """Families not consolidated, those the ledgers already compared after the others, and those whose merge waits on
    the foundation."""
    compared = {i for i, d in account.load_ledgers()[1].items() if d["decision"] == "justified-difference"}
    for path in sorted(pathlib.Path(index).glob("families.*.json")):
        for f in json.loads(path.read_text(encoding="utf-8")).values():
            st = (f.get("standing") or {}).get("status") or "not consolidated"
            live = [m for m in f["members"] if not historical(m["file"])]
            if st in SETTLED or len({m["name"] for m in live}) < 2:
                continue
            names, files = {m["name"] for m in live}, {m["file"] for m in live}
            users = sum(m.get("users") or 0 for m in live)
            kind = "awaiting" if st in AWAITING else "family"
            shown = sorted(names)[:4]
            score = len(names) + min(users, 50) / 10 - (1000 if f["id"] in compared else 0)
            apart = f"; separated by {f['separated_by']}" if f.get("separated_by") else ""
            text = (f"{f['class'].replace('_', ' ')}: " + ", ".join(shown) + (f" and {len(names) - 4} more" if len(names) > 4 else "")
                    + f" ({users} uses{apart}{'; ' + st if kind == 'awaiting' else ''})")
            yield row(kind, names, files, text, [f["digest"], st, f.get("separated_by")], score)
            if len({last(n) for n in names}) > 1 and kind == "family":
                yield row("names", names, files, text, [f["digest"], st, f.get("separated_by")], score)


def not_compiled(dump, historical):
    for u in tree.read_json(pathlib.Path(dump) / "INDEX.json")["units"].values():
        if u["state"] == "ok" or historical(u["file"]):
            continue
        why = ("blocked by " + ", ".join(u["blocked_by"])) if u.get("blocked_by") else \
            " ".join(str((u.get("first_error") or {}).get("text") or u.get("read_error") or u["state"]).split())[:200]
        yield row("not_compiled", [], [u["file"]], f"{u['file']} does not compile: {why}", why, 10)


def imports(dump, historical):
    """Local imports the compiled terms of a module do not need, unless what goes with the import declares syntax,
    attributes or anything else a term does not show."""
    dump = pathlib.Path(dump)
    units = {u: r for u, r in tree.read_json(dump / "INDEX.json")["units"].items() if r["tier"] == "research" and r.get("dump")}
    home, uses = {}, {}
    for u, r in units.items():
        used = set()
        with open(dump / r["dump"], encoding="utf-8") as f:
            for line in f:
                d = json.loads(line)
                home[d["name"]] = u
                used.update((d.get("type") or {}).get("c") or ())
                used.update((d.get("value") or {}).get("c") or ())
        uses[u] = used
    local = {u: [i for i in r.get("imports") or () if i in units] for u, r in units.items()}
    reach_memo = {}

    def reach(u):
        if u not in reach_memo:
            reach_memo[u] = {u}.union(*(reach(i) for i in local[u]))
        return reach_memo[u]
    text = {u: (tree.REPO / r["file"]).read_text(encoding="utf-8") for u, r in units.items()}
    unseen = {u: bool(UNSEEN.search(t)) for u, t in text.items()}
    for u, r in sorted(units.items()):
        if historical(r["file"]) or re.search(r"^#\w", text[u], re.M):     # a command may need what no term shows
            continue
        need = {home[n] for n in uses[u] if n in home} - {u}
        for i in local[u]:
            kept = set().union(set(), *(reach(j) for j in local[u] if j != i))
            if i in need or need - kept:
                continue
            lost = reach(i) - kept
            if any(unseen[x] for x in lost):
                continue
            mod = units[i]["module"]
            how = "reached through its other imports" if not lost else f"{len(lost)} module(s) it would no longer load"
            yield row("import", [], [r["file"]], f"{r['module']} imports {mod}, which none of its terms refer to ({how})",
                      [r["module"], mod], 1 + len(lost))


def from_facts(rows, historical, labels, cfg):
    by_module = collections.defaultdict(list)
    for r in rows:
        if r["tier"] != "research" or historical(r["file"]) or generated(r["name"]):
            continue
        name, kind = last(r["name"]), r["kind"]
        if kind == "theorem" and r.get("established") == "proved" and not r["refs"]["statement"] and r["size"][0] >= 12:
            by_module["only_mathlib", r["file"]].append(r)
        parts = r["name"].split(".")
        if any(VERSION.search(p) for p in parts):
            by_module["version", r["file"]].append(r)
        if parts[0] != "Cascade":
            by_module["convention", r["file"], "outside the namespace Cascade"].append(r)
        elif kind in TYPES and name[:1].islower():
            by_module["convention", r["file"], "types named in lower case"].append(r)
        elif kind == "theorem" and name[:1].isupper() and "_" not in name:
            by_module["convention", r["file"], "theorems named like types"].append(r)
    what = {"only_mathlib": "proved with no notion of Cascade's in the statement, so Mathlib may have it "
                            "(find_related_mathlib_results)",
            "version": "a name that says old, new or a version"}
    for (kind, file, *how), found in sorted(by_module.items()):
        names = [r["name"] for r in found]
        score = max(r["size"][0] for r in found) / 40 if kind == "only_mathlib" else len(names)
        yield row(kind, names, [file], f"{file}: {how[0] if how else what[kind]}: " + ", ".join(names[:3])
                  + (f" and {len(names) - 3} more" if len(names) > 3 else ""), [r["digests"]["statement"] for r in found], score)
    if labels is None:
        return
    files = sorted({r["file"] for r in rows if r["tier"] == "research"})
    decls = collections.defaultdict(list)
    for r in rows:
        if r["tier"] == "research":
            decls[r["file"]].append({"name": r["name"], "authored": True})
    mods, spaces, roles = integrity.label_findings(labels, files, {"corpus": {f: {"decls": d} for f, d in decls.items()}}, cfg)
    for x in mods + spaces:
        yield row("label", [], [x["file"]], f"{x.get('namespace') or x['file']} carries the commission label {x['label']}", x["component"], 10)
    for comp, at in roles.items():
        yield row("label", [], at, f"`{comp}`, in {len(at)} file(s), begins with a role's name", comp, 1)


def retired(rows, resolver, historical):
    """Names the corpus had and has no more, where its own files still write them."""
    have = {r["name"] for r in rows}
    doc = json.loads(pathlib.Path(resolver).read_text(encoding="utf-8"))
    old = doc["old"]
    mods = {r["module"] for r in rows}
    seen = collections.defaultdict(dict)
    for file in sorted({r["file"] for r in rows if r["tier"] == "research" and not historical(r["file"])}):
        for i, line in enumerate((tree.REPO / file).read_text(encoding="utf-8").split("\n"), 1):
            for name in DOTTED.findall(line):
                if name in old and name not in have and name not in mods:
                    seen[name].setdefault(file, i)
    for name, at in sorted(seen.items()):
        now = sorted({e[1] for e in old[name] if e[1]})
        first = next(iter(at.items()))
        yield row("retired", now, at, f"{first[0]}:{first[1]} still writes {name}, "
                  + (f"now {', '.join(now[:2])}" if now else "which has no recorded successor")
                  + (f" (and {len(at) - 1} more files)" if len(at) > 1 else ""), sorted(at), len(at) + bool(now))


def build(index, facts, resolver, dump):
    cfg = integrity.settings()
    historical = lambda f: integrity.historical(f, cfg)  # noqa: E731
    rows = [json.loads(line) for line in open(pathlib.Path(facts) / "facts.jsonl", encoding="utf-8")]
    files = sorted({r["file"] for r in rows if r["tier"] == "research"})
    labels, _, why = integrity.load_labels(tree.REPO, cfg, files, accept_stale=True)
    out = [*families(index, historical), *not_compiled(dump, historical), *imports(dump, historical),
           *from_facts(rows, historical, labels, cfg), *retired(rows, resolver, historical)]
    out.sort(key=lambda r: (r["kind"], -r["score"], r["text"]))
    return {"schema": SCHEMA, "roles": ROLES, "counts": dict(sorted(collections.Counter(r["kind"] for r in out).items())),
            **({"labels_not_read": why} if labels is None else {}), "leads": out}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    b = ap.add_subparsers(dest="cmd", required=True).add_parser("build")
    b.add_argument("--index", default=tree.INDEX)
    b.add_argument("--facts", default=tree.DATA / "facts")
    b.add_argument("--resolver", default=tree.DATA / "resolver" / "resolver.json")
    b.add_argument("--dump", default=tree.DATA / "dump")
    b.add_argument("--out", default=tree.DATA / "leads" / "leads.json")
    a = ap.parse_args(argv)
    doc = build(a.index, a.facts, a.resolver, a.dump)
    pathlib.Path(a.out).parent.mkdir(parents=True, exist_ok=True)
    tree.write_json(pathlib.Path(a.out), doc)
    print(json.dumps(doc["counts"]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
