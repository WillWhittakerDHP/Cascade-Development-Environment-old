#!/usr/bin/env python3
"""The accounting of the adopted release's mathematics against the prospective whole body (CE-40.2; DESIGN §14).

    accounting.py run --dump DIR --out DIR [--tag-source CHECKOUT] [--unified DUMP]
    accounting.py recoveries --dump DIR --out DIR      try the merges proposed on the foundation candidate as checked
                                                       recoveries between declarations that stand today (Lean)

The dump is `finder.py dump`'s, of the corpus built on the adopted foundation.  `compare.py` classifies; this file only
chooses the endpoints, composes the evidence and says which part of the answer is established.

A   the release's mathematics: every declaration of the foundation's compiled modules but those of the engineering
    components (EXCLUDED) and the two executables' roots (EXECUTABLES).  Counted again from the `.olean` files, by a
    reader that shares nothing with the dump.
B   the whole body after the unifying edition: the foundation under `foundation-plan.json` and the corpus under the
    module root `Cascade`.  Nobody has written that source, so B's rows are a *projection*: today's rows with every
    name carried by the plan as `relocate.py` and Lean would carry it.  The engine derives its own σ from the plan.
    So a class here says what the plan promises if it is carried out and nothing else is edited; it becomes
    a finding about an edition when `--unified` gives the compiled facts of the enacted body, read in place of the projection.
σ   the corpus's ledgers, then the plan.  A merge a ledger records of a declaration that still stands in the pinned release was made on a
    foundation candidate, not on `main`: it is set aside and counted, never composed.

A gap filled only by matching structure is not evidence when B was made from A, so such a match is reported and the
declaration stays unresolved, and so does whatever is stated with it.  Exit 0: the accounting ran and its own controls
held; 1: a check or a control failed; 2: it could not run."""
import argparse
import collections
import gzip
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import assess  # noqa: E402
import compare as C  # noqa: E402
import relocate as R  # noqa: E402

SCHEMA = "CASCADE-ACCOUNTING-1"
EXCLUDED = ("Audit", "tests", "controls", "bench", "clients")          # decision 59
EXECUTABLES = ("Main", "Docs")                                         # `lean_exe` roots: engineering (DESIGN §14)
CORPUS_ROOT = {"CascadeMemory": "Cascade"}                             # DESIGN §14, transition, item 2
LISTS = ("tc", "vc", "tn", "vn")                                       # references a source rename carries
STRINGS = ("ts", "vs")                                                 # constants a string prints
COUNT = """import Lean
unsafe def main (args : List String) : IO Unit := do
  for line in (← IO.FS.lines args.head!) do
    let (d, _) ← Lean.readModuleData line
    for n in d.constNames do IO.println s!"{line}\\t{n}"
"""


def root(module):
    return module.split(".")[0]


# ---------------------------------------------------------------- the endpoints

def part(facts, keep):
    """The facts of the modules `keep` accepts, as facts of their own."""
    got = C.Facts([dict(d) for d in facts.decls if keep(d["module"])],
                  None if facts.externals is None else list(facts.externals.values()),
                  failures=[{"module": m, **f} for m, f in facts.failures.items() if keep(m)],
                  imports={m: x for m, x in facts.imports.items() if keep(m)}, identity={
                      k: v for k, v in facts.identity.items() if k != "facts_digest"}, slimmed=True)
    got.adopted = {m for m in facts.adopted if keep(m)}
    return got


def mathematics(facts):
    return part(facts, lambda m: m in facts.adopted and root(m) not in EXCLUDED + EXECUTABLES)


def project(facts, spec):
    """Today's rows with every name where `spec` (a plan's rules) sends it: (facts, {old: new}, the expansion).
    A string that prints a constant's name follows only where Lean derives it again: relocation
    does not edit strings."""
    rows = [{"name": d["name"], "module": d["module"], "kind": d["kind"], "own": d["own"], "parent": d["parent"],
             "private": d["private"], "td": d.get("td"), "vd": d.get("vd"), "tc": d.get("tc", ())} for d in facts.decls]
    ex = R.Expansion(rows, spec)
    new = ex.new
    to = lambda n: new.get(n, n)                                                                      # noqa: E731
    space = lambda n: to(n) if n in new else ex.namespace(n)                                          # noqa: E731
    out = []
    for d in facts.decls:
        r = dict(d, name=to(d["name"]), module=ex.module(d["module"]))
        if d["parent"]:
            r["parent"] = to(d["parent"])
        for k in LISTS + (STRINGS if d["own"] == "generated" else ()):
            if k in d:
                r[k] = tuple(map(to, d[k]))
        for k in ("tns", "vns"):
            if k in d:
                r[k] = tuple(map(space, d[k]))
        if "ctors" in d:
            r["all"] = tuple(map(to, d["all"]))
            r["ctors"] = tuple((to(n), dg, tuple(map(to, cs)), f) for n, dg, cs, f in d["ctors"])
        if "ctor" in d:
            r["ctor"] = (to(d["ctor"][0]), *d["ctor"][1:])
        out.append(r)
    got = C.Facts(out, None if facts.externals is None else list(facts.externals.values()),
                  failures=[{"module": ex.module(m), **f} for m, f in facts.failures.items()],
                  imports={ex.module(m): [ex.module(x) for x in xs] for m, xs in facts.imports.items()},
                  identity={"projection_of": facts.facts_digest, "spec": C.digest_obj(spec)}, slimmed=True)
    got.adopted = {ex.module(m) for m in facts.adopted}
    return got, new, ex


# ---------------------------------------------------------------- the evidence

def split_ledger(entries, a):
    """The ledgers as composable evidence, without what they say of a declaration of A.  A is pinned under the corpus,
    so a declaration a ledger says was merged, renamed or removed there was changed somewhere else.
    ([entry], {ledger: [(old, new)]})"""
    here = {}
    for d in a.decls:
        here.setdefault(d["name"], set()).add(d["module"])
    kept, aside = [], {}
    for key, es in entries:
        label = key.split(":")[0]
        for e in es:
            m = dict(e.get("mapping") or {})
            decls = m.get("declarations") or {}
            stands = lambda n, mod: n in here and (mod is None or mod in here[n])                     # noqa: E731
            pairs = [(o, n, om) for o, n, om, _ in C._pairs(decls)]
            hit = {(o, om) for o, _, om in pairs if stands(o, om)}
            gone = [r for r in e.get("removals") or () if stands(*((r, None) if isinstance(r, str) else (r["name"], r.get("module"))))]
            if hit or gone:
                aside.setdefault(label, []).extend(sorted({(o, n) for o, n, om in pairs if (o, om) in hit}
                                                          | {((r if isinstance(r, str) else r["name"]), None) for r in gone}))
                m["declarations"] = {o: n for o, n in decls.items() if (o, None) not in hit} if isinstance(decls, dict) \
                    else [x for x in decls if (x["old"], x.get("old_module")) not in hit]
                e = dict(e, mapping=m, removals=[r for r in e.get("removals") or () if r not in gone])
            kept.append(e)
    return kept, aside


def plan_entry(plan, facts):
    """The plan as one ledger entry: its namespace and declaration rules as written, its module prefixes spelled out for
    the modules there are (the engine reads module maps, not prefixes), and the corpus's module root."""
    spec = R.plan_map(plan)
    prefixes = {**spec["module_prefixes"], **CORPUS_ROOT}
    mods = {}
    for m in sorted(facts.imports):
        hits = [p for p in prefixes if R.under(m, p)]
        if m in spec["modules"]:
            mods[m] = spec["modules"][m]
        elif hits:
            p = max(hits, key=len)
            mods[m] = prefixes[p] + m[len(p):]
    e = {"schema": C.LEDGER_SCHEMA, "id": "foundation-plan", "kind": "move", "planned": True, "mapping": {
        "declarations": spec["declarations"], "namespaces": spec["namespaces"],
        "modules": {m: n for m, n in mods.items() if m != n}}}
    return e, {**spec, "module_prefixes": prefixes}


# ---------------------------------------------------------------- the checks

def olean_names(lib, modules):
    """[(module, name)] read from the compiled files themselves; raises when they cannot be read."""
    path = {str(pathlib.Path(lib) / (m.replace(".", "/") + ".olean")): m for m in modules}
    with tempfile.TemporaryDirectory() as tmp:
        t = pathlib.Path(tmp)
        (t / "Count.lean").write_text(COUNT, encoding="utf-8")
        (t / "files").write_text("\n".join(sorted(path)), encoding="utf-8")
        p = subprocess.run(["lean", "--run", str(t / "Count.lean"), str(t / "files")], capture_output=True, text=True)
    if p.returncode:
        raise RuntimeError(p.stderr[-500:] or "the compiled files could not be read")
    return [(path[f], n) for f, n in (line.split("\t", 1) for line in p.stdout.splitlines())]


def recount(a, names):
    """The population against an independent list of (module, name)."""
    canon = lambda n: n.replace("«", "").replace("»", "")                                             # noqa: E731
    ours = collections.Counter((d["module"], canon(d["name"])) for d in a.decls)
    theirs = collections.Counter((m, canon(n)) for m, n in names)
    return {"engine": sum(ours.values()), "compiled_files": sum(theirs.values()),
            "only_engine": sorted(map(list, (ours - theirs)))[:20], "only_compiled_files": sorted(map(list, (theirs - ours)))[:20],
            "agrees": ours == theirs}


def tag_check(checkout, project_dir, commit):
    """Whether the compiled foundation's Lean sources are the release's, blob by blob, and none is missing."""
    p = subprocess.run(["git", "-C", str(checkout), "ls-tree", "-r", commit, "--", "NATIVE/LEAN"], capture_output=True, text=True)
    if p.returncode:
        raise RuntimeError(p.stderr.strip())
    differ, n = [], 0
    for line in p.stdout.splitlines():
        meta, path = line.split("\t", 1)
        if not path.endswith(".lean"):
            continue
        n += 1
        f = pathlib.Path(project_dir) / path[len("NATIVE/LEAN/"):]
        text = f.read_bytes() if f.is_file() else b""
        if hashlib.sha1(b"blob %d\0" % len(text) + text).hexdigest() != meta.split()[2]:
            differ.append(path)
    return {"commit": commit, "files": n, "differ": differ, "agrees": n > 0 and not differ}


def rests_on_migrated(a, recs):
    """How many M0 declarations have an M1 one somewhere in their defining context."""
    users = [[] for _ in a.decls]
    for i, d in enumerate(a.decls):
        for c in C._context_refs(d):
            k = a.resolve(c, i)
            if k is not None and k >= 0 and k != i:
                users[k].append(i)
    seen, todo = set(), [i for i, r in enumerate(recs) if r.get("class") == "M1"]
    while todo:
        for u in users[todo.pop()]:
            if u not in seen:
                seen.add(u)
                todo.append(u)
    return sum(1 for i in seen if recs[i].get("class") == "M0")


def controls(a, b, evidence, base):
    """Two defects planted in B, each of which must be seen: a dropped declaration and a retargeted reference."""
    out = []
    j_of = {d["name"]: j for j, d in enumerate(b.decls)}
    clean = {r["name"]: r for r in base if r["status"] == "classified" and r["class"] in ("M0", "M1") and not r.get("own")}
    by_shape = {}
    for d in b.decls:
        if d["kind"] == "theorem" or d["own"] != "authored" or d["module"] not in b.adopted:
            continue
        by_shape.setdefault((d["kind"], d.get("td"), d.get("tc")), []).append(d["name"])

    def judged(name, rows):
        got = C.compare(a, C.Facts(rows, list(b.externals.values()) if b.externals is not None else None, imports=b.imports, slimmed=True),
                        evidence, {"proposals": "report"})
        return next(r for r in got["records"] if r["name"] == name), got["finding"]["version"]["level"]
    pick = next((n for n in sorted(clean) if clean[n]["kind"] == "theorem" and clean[n]["class"] == "M1"), None)
    if pick is None:
        out.append({"control": "a dropped declaration", "caught": False, "why": "no migrated theorem to drop"})
    else:
        gone = clean[pick]["target"]["name"]
        r, level = judged(pick, [dict(d) for d in b.decls if d["name"] != gone])
        out.append({"control": "a dropped declaration", "at": pick, "seen_as": r.get("class") or r["status"], "accounting": r.get("accounting"),
                    "caught": r.get("class") == "M3" and r.get("accounting") == "gap" and level == "major"})
    for n in sorted(clean):
        t = b.decls[j_of[clean[n]["target"]["name"]]]
        swap = next(((k, y) for k, x in enumerate(t["tc"]) if x in j_of
                     for y in by_shape.get(tuple(b.decls[j_of[x]].get(q) for q in ("kind", "td", "tc")), ())
                     if y != x and y not in t["tc"]), None) if clean[n]["kind"] == "theorem" else None
        if swap:
            k, y = swap
            rows = [dict(d) for d in b.decls]
            rows[t["i"]]["tc"] = t["tc"][:k] + (y,) + t["tc"][k + 1:]
            r, level = judged(n, rows)
            out.append({"control": "a retargeted reference", "at": n, "from": t["tc"][k], "to": y, "seen_as": r.get("class") or r["status"],
                        "why": (r.get("local_diff") or [{}])[0].get("why"), "caught": r.get("class") == "M3" and level == "major"})
            break
    else:
        out.append({"control": "a retargeted reference", "caught": False, "why": "no place to plant it"})
    return out


# ---------------------------------------------------------------- what the class does not say

NAME_IN_STRING = r'"(?:[^"\\]|\\.)*"'


def stale_strings(a, dump, project_dir, plan):
    """Declarations whose source writes, inside a string, a name the plan moves (`procedure := "Form.Pres.askQ: …"`).
    No tool edits a string, and editing it by hand changes the declaration's body."""
    index = json.loads((pathlib.Path(dump) / "INDEX.json").read_text(encoding="utf-8"))
    roots = sorted(R.plan_map(plan)["namespaces"])
    word = re.compile(r"(?<![\w.])(?:" + "|".join(map(re.escape, roots)) + r")\.[A-Za-z]")
    mine = {d["module"] for d in a.decls}
    out = []
    for u in index["units"].values():
        if u.get("tier") != "foundation" or u["module"] not in mine:
            continue
        text = (pathlib.Path(project_dir) / (u["modpath"] + ".lean")).read_text(encoding="utf-8")
        lines = {text[:m.start()].count("\n") + 1 for m in re.finditer(NAME_IN_STRING, text) if word.search(m.group())}
        if not lines:
            continue
        for line in open(pathlib.Path(dump) / u["dump"], encoding="utf-8"):
            r = json.loads(line)
            rg = r.get("range")
            if rg and r["own"]["kind"] == "authored" and any(rg[0] <= x <= rg[1] for x in lines):
                out.append(r["name"])
    return sorted(out)


def families(families_json, residuals_json):
    """The finder's families that hold a declaration of the foundation, by where they stand and who else is in them.
    Ids only: `residuals.json` has the members and the reasons."""
    found = json.loads(pathlib.Path(families_json).read_text(encoding="utf-8"))["families"] if families_json else []
    now = {f["id"] for f in found} if families_json else None
    now_foundation = {f["id"] for f in found if any(m["file"].startswith("Cascade:") for m in f["members"])}
    rows = json.loads(pathlib.Path(residuals_json).read_text(encoding="utf-8"))
    out, ids, stale = {}, {}, []
    for f in rows:
        sides = {"foundation" if m["file"].startswith("Cascade:") else "corpus" for m in f["members"]}
        if "foundation" not in sides:
            continue
        if now is not None and f["id"] not in now:
            stale.append(f["id"])
        key = (f["status"], "with the corpus" if len(sides) == 2 else "inside the foundation")
        ids.setdefault(key, []).append(f["id"])
    for (status, side), xs in sorted(ids.items()):
        out.setdefault(status, {})[side] = {"count": len(xs), "ids": sorted(xs)}
    return {"by_status": out, "no_longer_found": stale if now is not None else "not compared",
            "found_and_not_recorded": sorted(now_foundation - {f["id"] for f in rows}) if now is not None else "not compared"}


# ---------------------------------------------------------------- the run

def count(records, key):
    return dict(sorted(collections.Counter(key(r) for r in records).items()))


def bump(release, level):
    x, y, z = map(int, release.split("."))
    return {"patch": f"{x}.{y}.{z + 1}", "minor": f"{x}.{y + 1}.0", "major": f"{x + 1}.0.0"}[level]


def run(args):
    import tree
    out = pathlib.Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    plan = json.loads((HERE / "foundation-plan.json").read_text(encoding="utf-8"))
    release = plan["foundation"]["release"]
    whole = C.load_facts(args.dump, {"release": release})
    a = mathematics(whole)
    today = part(whole, lambda m: not (m in whole.adopted and root(m) in EXCLUDED + EXECUTABLES))
    kept, aside = split_ledger(assess.ledger(HERE / "ledger"), a)
    entry, spec = plan_entry(plan, today)
    evidence = kept + [entry]
    sigma = C.Sigma(kept)
    touched = [d["name"] for d in a.decls if sigma.map(d["name"], d["module"])["how"] != "identity"]
    b, new, ex = project(today, spec)
    if args.unified:
        b = C.load_facts(args.unified)
        b.adopted = {ex.module(m) for m in a.adopted}
    proposals = {"proposals": "verify" if args.unified else "report", "name_cap": 10 ** 6}
    res = C.compare(a, b, evidence, proposals)
    if res["execution"]["status"] != "completed":
        raise RuntimeError(f"the comparison did not run: {res['execution']}")
    recs = res["records"]
    # the same with the plan told what Lean will call the instances it names after their module
    told = {} if args.unified else {r["name"]: new[r["name"]] for r in recs if r.get("proposal") and not r.get("own")}
    named = C.compare(a, b, kept + [dict(entry, mapping=dict(entry["mapping"], declarations={
        **entry["mapping"]["declarations"], **told}))], dict(proposals, records="none")) if told else None

    # the checks, each with its result or the reason it could not run (which is a failure, Release rule 1)
    checks, project_dir = {}, tree.lean_env()[3]
    for name, do in (("population counted from the compiled files", lambda: recount(a, olean_names(
            pathlib.Path(project_dir) / ".lake/build/lib/lean", a.adopted))),
                     ("compiled sources are the release's", lambda: tag_check(args.tag_source, project_dir, plan["foundation"]["commit"])
                      if args.tag_source else {"agrees": False, "why": "no --tag-source given"}),
                     ("no ledger entry composed into σ moves a declaration of A", lambda: {"agrees": not touched, "names": touched[:20]}),
                     ("every record has one class or one reason", lambda: {"agrees": len(recs) == len(a.decls) and all(
                         (r["status"] == "classified") == ("class" in r) and ("reason" in r) == (r["status"] == "unresolved") for r in recs)}),
                     ("no planned final name is taken today", lambda: (lambda t: {"agrees": not t, "names": t[:20]})(
                         sorted({n for o, n in new.items() if o != n} & {d["name"] for d in today.decls})))):
        try:
            checks[name] = do()
        except (OSError, RuntimeError) as exc:
            checks[name] = {"agrees": False, "why": f"could not run: {exc}"}
    planted = controls(a, b, evidence, recs)
    trivial = C.compare(a, today, kept, {"records": "none"})["finding"]["classes"]

    classes = {k: 0 for k in ("M0", "M1", "M2", "M3")} | count((r for r in recs if r["status"] == "classified"), lambda r: r["class"])
    unresolved = [r for r in recs if r["status"] == "unresolved"]
    f = res["finding"]
    level = "major" if classes["M2"] or classes["M3"] else "minor" if classes["M1"] or f["additions"]["count"] else "patch"
    why = ([f"{len(unresolved)} declarations are unresolved"] if unresolved else []) + (
        [] if args.unified else ["the foundation's side of B is projected from the plan, not read from compiled source"])
    tier = {d["name"]: "history (Inherited, Pinned)" if "Inherited" in d["module"].split(".") or root(d["module"]) == "Pinned"
            else "corpus" for d in b.decls if d["module"] not in b.adopted}
    owners = {d["name"]: d["own"] for d in b.decls}
    moved = [d for d in a.decls if new.get(d["name"], d["name"]) != d["name"] or ex.module(d["module"]) != d["module"]]
    seen = {d["name"]: d for d in a.decls}
    doc = {
        "schema": SCHEMA, "release": release, "b": "compiled" if args.unified else "projected",
        "inputs": {"a": a.facts_digest, "dump": whole.facts_digest, "foundation": whole.identity.get("foundation"),
                   "lean": whole.identity.get("lean"), "corpus": (whole.identity.get("build") or {}).get("checkout"),
                   "plan": C.file_sha(HERE / "foundation-plan.json"), "sigma": C.Sigma(evidence).digest(),
                   "tools": dict(C.tool_digests(), accounting=C.file_sha(__file__), relocate=C.file_sha(R.__file__))},
        "population": {
            "declarations": len(a.decls), "modules": len(a.adopted), "modules_without_declarations": len(a.adopted - {d["module"] for d in a.decls}),
            "by_area": count(a.decls, lambda d: root(d["module"])), "by_ownership": count(a.decls, lambda d: d["own"]),
            "by_kind_authored": count((d for d in a.decls if d["own"] == "authored"), lambda d: d["kind"]),
            "excluded_compiled": count((d for d in whole.decls if d["module"] in whole.adopted and d["module"] not in a.adopted), lambda d: root(d["module"])),
            "excluded_not_compiled_here": [x for x in EXCLUDED if not any(root(m) == x for m in whole.adopted)],
            "unread_modules": sorted(a.failures), "engine_exclusions": res["coverage"]["exclusions"]},
        "sigma": {
            "ledger_entries": len(kept), "composed": {k: v for k, v in f["sigma"].items() if k != "reused_by_history"}, "plan": {k: v for k, v in entry["mapping"].items() if k == "namespaces"},
            "modules_moved": sum(1 for m in a.adopted if ex.module(m) != m), "declarations_moved_or_renamed": len(moved),
            "declarations_renamed": sum(1 for d in a.decls if new.get(d["name"], d["name"]) != d["name"]),
            "corpus_modules_moved": sum(1 for m in entry["mapping"]["modules"] if R.under(m, "CascadeMemory")),
            "set_aside_as_made_on_a_foundation_candidate": {k: {"count": len({o for o, _ in v}), "declarations": sorted({o for o, _ in v})}
                                                            for k, v in sorted(aside.items())}},
        "classes": classes, "classes_authored": count((r for r in recs if not r.get("own") and r["status"] == "classified"), lambda r: r["class"]),
        # M0 asks for the same names in the declaration itself; under σ its context is the same mathematics, moved
        "M0_stated_with_something_migrated": rests_on_migrated(a, recs),
        "classes_by_area": {k: count((r for r in recs if root(r["module"]) == k), lambda r: r.get("class", "unresolved")) for k in
                            sorted({root(r["module"]) for r in recs})},
        "as_main_stands": {"classes": trivial, "says": "nothing: main reads the pinned release itself"},
        "unresolved": {
            "count": len(unresolved), "by_reason": count(unresolved, lambda r: r["reason"]["kind"]),
            "authored": sum(1 for r in unresolved if not r.get("own")),
            "roots": [{"name": n, "plan_sends_to": C.Sigma([entry]).map(n, seen[n]["module"])["name"], "lean_will_call_it": m} for n, m in told.items()],
            "with_the_roots_named_in_the_plan": None if named is None else {**named["finding"]["classes"], "unresolved": named["coverage"]["unresolved"]}},
        "locally_identical_upstream_changed": sorted(r["name"] for r in recs if r.get("local") == "same" and r.get("closure") in ("changed", "interchangeable_change")),
        "attribute_changes": f["attribute_changes"]["count"], "new_axioms": f["new_axioms"]["count"], "computability_lost": f["computability_lost"]["count"],
        "reused_names": f["reused_count"], "merged_into": f["merged_into"]["count"],
        "additions": count(((tier.get(n, "foundation"), owners[n]) for n in f["additions"]["names"]), lambda x: f"{x[0]}: {x[1]}"),
        "not_decided_by_a_class": {
            "derived_repr_prints_a_moved_name": sorted(d["name"] for d in a.decls if d["own"] == "generated" and not C.is_artifact(d) and any(
                new.get(x, x) != x for k in STRINGS for x in d.get(k, ()) if x in seen)),
            "source_string_writes_a_moved_name": stale_strings(a, args.dump, project_dir, plan),
            "corpus_attributes_on_the_foundation": attributes_added(args.dump, seen),
            "corpus_instances_lean_renames": {
                d["name"]: new[d["name"]] for d in today.decls if d["name"] not in seen and d["kind"] == "instance" and new[d["name"]] != d["name"]}},
        "families": families(args.families, args.residuals),
        "version": {"status": "lower_bound", "level": level, "at_least": bump(release, level), "no_number_because": why} if why else
                   {"status": "proposed", "level": level, "number": bump(release, level)},
        "checks": checks, "controls": planted}
    (out / "result.json").write_text(json.dumps(doc, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    text = "".join("\t".join([r["name"], r["module"], r.get("class") or "unresolved:" + r["reason"]["kind"],
                              "" if (r.get("target") or {}).get("name", r["name"]) == r["name"] else r["target"]["name"]]) + "\n"
                   for r in sorted(recs, key=lambda r: (r["module"], r["name"])))
    with open(out / "records.tsv.gz", "wb") as raw, gzip.GzipFile(filename="", fileobj=raw, mode="wb", mtime=0) as z:
        z.write(text.encode("utf-8"))
    ok = all(c["agrees"] for c in checks.values()) and all(c["caught"] for c in planted)
    print(json.dumps({k: doc[k] for k in ("classes", "version")} | {"population": len(a.decls), "unresolved": doc["unresolved"]["by_reason"],
                     "checks": {k: v["agrees"] for k, v in checks.items()}, "controls": {c["control"]: c["caught"] for c in planted}}, indent=1))
    return 0 if ok else 1


def attributes_added(dump, seen):
    p = pathlib.Path(dump) / "attributes_added.jsonl"
    return [r for r in map(json.loads, p.read_text(encoding="utf-8").splitlines()) if r["name"] in seen] if p.is_file() else "not recorded"


# ---------------------------------------------------------------- recovery

ADAPTERS = ("@{new}", "by intros; apply {new} <;> assumption", "by intros; exact {new} ..",
            "by intros; first | exact ({new} ..).1 ‹_› | exact ({new} ..).2 ‹_› | exact ({new} ..).1 | exact ({new} ..).2")


def recoveries(args):
    """Each theorem the candidate's ledgers merge into another theorem that stands in today's reading: can the old statement be had from
    the survivor by a recognized adapter?  Read against today's facts on both sides; nothing merged them, so no class
    rests on the answer."""
    import finder
    whole = C.load_facts(args.dump)
    a = mathematics(whole)
    _, aside = split_ledger(assess.ledger(HERE / "ledger"), a)
    one = {n: whole.decls[ix[0]] for n, ix in whole.by_name.items() if len(ix) == 1}
    pairs, other = [], collections.Counter()
    for label, xs in sorted(aside.items()):
        for old, new in sorted(set(xs), key=str):
            if new not in one:
                other["the survivor is not in today's reading (it exists on the candidate only)"] += 1
            elif old not in one or one[old]["kind"] != "theorem" or one[new]["kind"] != "theorem":
                other["not theorem to theorem: a definition needs its body rebuilt and the uses recovered at their own scope"] += 1
            else:
                pairs.append((label, old, new))
    reqs = []
    for _, old, new in pairs:
        lv = [f"u{k}" for k in range(one[old]["shape"][0] if isinstance(one[old]["shape"][0], int) else len(one[old]["shape"][0] or ()))]
        us = ".{" + ", ".join(lv) + "}" if lv else ""
        reqs += [{"kind": "theorem", "levels": lv, "new": new, "adapter": t.format(new=new),
                  "old": {"name": old, "statement": f"type_of% @{old}{us}"}} for t in ADAPTERS]
    env, paths, _, _ = finder.lean_setup()
    env["LEAN_PATH"] = os.pathsep.join([*map(str, finder.search_dirs()), *paths])
    mods = sorted({one[n]["module"] for _, o, w in pairs for n in (o, w)})
    got = C.recover(reqs, whole, whole, None, mods, env=env)
    if got["execution"]["status"] != "completed":
        print(json.dumps(got["execution"], indent=1))
        return 2
    won, lost = {}, {}
    for w in got["witnesses"]:
        won.setdefault((w["old"]["name"], w["new"]["name"]), w["transformation"])
    for r in got["rejected"]:
        q = r["request"]
        lost.setdefault((q["old"]["name"], q["new"]), []).append("; ".join(w.splitlines()[0][:160] for w in r["why"]))
    rows = [{"ledger": label, "old": o, "new": n, **({"recovered_by": won[o, n]} if (o, n) in won else {"rejected": lost[o, n]})}
            for label, o, n in pairs]
    doc = {"schema": SCHEMA + "-RECOVERIES", "dump": whole.facts_digest, "tools": got["tools"], "adapters": list(ADAPTERS),
           "attempted": len(pairs), "recovered": sum("recovered_by" in r for r in rows), "rejected": sum("rejected" in r for r in rows),
           "not_attempted": dict(other), "pairs": rows}
    pathlib.Path(args.out).mkdir(parents=True, exist_ok=True)
    (pathlib.Path(args.out) / "recoveries.json").write_text(json.dumps(doc, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    print(json.dumps({k: doc[k] for k in ("attempted", "recovered", "rejected", "not_attempted")}, indent=1))
    return 0


def main(argv=None):
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    s = p.add_subparsers(dest="cmd", required=True)
    for name in ("run", "recoveries"):
        q = s.add_parser(name)
        q.add_argument("--dump", required=True)
        q.add_argument("--out", required=True)
        if name == "run":
            q.add_argument("--tag-source", help="a checkout of Cascade holding the release's commit")
            q.add_argument("--unified", help="facts of the compiled, enacted whole body, in place of the projection")
            q.add_argument("--families", help="`finder.py families` output of this dump")
            q.add_argument("--residuals", default=str(HERE / "residuals.json"))
    a = p.parse_args(argv)
    try:
        return run(a) if a.cmd == "run" else recoveries(a)
    except (RuntimeError, C.Refusal) as exc:
        print(f"could not run: {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
