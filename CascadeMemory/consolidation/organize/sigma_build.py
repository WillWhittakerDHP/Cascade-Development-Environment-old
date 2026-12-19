#!/usr/bin/env python3
"""σ for the CE-38 organization (DESIGN §14): from the merged survey plan (`plan.json`, one entry per file with its
kind, destination module and {old namespace: new Cascade.* namespace}) and a dump (names, modules and files; facts
v1 is enough), build the σ that `relocate.py plan` accepts, the verbatim moves that are not σ (history, scratch,
negative controls), and a report of what σ cannot express, what will stop a batch, and what the plan leaves open.

    sigma_build.py [--plan PLAN.json] [--dump DUMP] [--repo REPO] [--out DIR]

Read-only over the repository and the dump.  It writes sigma.json, sigma.legacy.json, moves.json and report.json into
--out.  It uses only the standard library, with no Lean and no network.

Which layout σ is keyed for.  `sigma.json` is keyed by the modules of the destination layout (tree root
`CascadeMemory`, module root the repository, Inherited/bridges/History/Controls/... excluded).  That layout is where
the corpus files (Corpus/*) belong to the population; in the legacy layout only the Corpus files a Successor file
imports do.  So the move is a layout batch followed by this σ.  `sigma.legacy.json` is the same σ keyed by the legacy
modules, for one combined batch over what the legacy population holds; the files it cannot reach are listed.

How a declaration's new name is found.  A file's map may name nested namespaces relative to the enclosing one
(`IncRel` inside `A001.LiftVisibility`).  A name is covered from its first component by a chain of keys of its file's
map, each key matching the components after the previous one.  The longest covered prefix decides, and the last key's
target replaces it.  Generated declarations are left to relocate: they follow their parents.  Private names keep their
base and take their new module.

How σ is written.  A namespace rule `F -> V` is used when every authored declaration of the population under the full
namespace F goes to V by its file's map, and F holds nothing from outside the tree (the foundation, Mathlib, Lean).  A
rule also renames `open F`, `namespace F` and `end F` everywhere.  Every other declaration is an explicit entry, and the
explicit entries win over the rules."""
import argparse
import collections
import json
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import relocate  # noqa: E402
import tree  # noqa: E402

parts, join, unmangle, under = relocate.parts, relocate.name_join, relocate.unmangle, relocate.under
SUCC = "CascadeMemory/Successor/"
CORPUS_KINDS = ("mathematics", "check")
STAY = ("CascadeMemory/Inherited/", "CascadeMemory/bridges/")
HISTORY_FILES = {"Atlas/lean/1.0.1/BuildIndex.lean"}          # tooling in the plan, history by the lead's ruling
EXCLUDE = ["Controls", "History", "Inherited", "bridges", "consolidation", "recovery", "subjects", "tools"]
TYPE_KINDS = ("inductive", "structure", "class")


def repo_path(f):
    return f if f.startswith("CascadeMemory/") else SUCC + f


def dotted(path):
    return join(pathlib.PurePosixPath(path).with_suffix("").parts)


def cover(comps, keys):
    """(end, target, key chain) for the longest prefix of `comps` that a chain of keys covers, or None."""
    covered = {0: (None, [])}
    for e in range(1, len(comps) + 1):
        best = None
        for kk, v, k in keys:
            i = e - len(kk)
            if i >= 0 and i in covered and comps[i:e] == kk and (best is None or i < best[0]):
                best = (i, v, k)
        if best:
            covered[e] = (best[1], covered[best[0]][1] + [best[2]])
    e = max(covered)
    return (e, covered[e][0], covered[e][1]) if e else None


def build(plan_path, dump, repo):
    repo = pathlib.Path(repo)
    plan = json.loads(pathlib.Path(plan_path).read_text(encoding="utf-8"))["files"]
    _, units, rows = relocate.load_rows(dump)
    rep = collections.defaultdict(list)

    # ---------------------------------------------------------------- files: the plan, the disk and the dump
    by_file = {}
    for e in plan:
        if e["file"] in by_file:
            rep["plan: a file listed twice"].append(e["file"])
        by_file[e["file"]] = e
    succ_root = repo / SUCC
    disk = {SUCC + p.relative_to(succ_root).as_posix() for p in succ_root.rglob("*.lean")} | \
        {p.relative_to(repo).as_posix() for d in ("Corpus", "Inherited", "bridges")
         for p in (repo / "CascadeMemory" / d).rglob("*.lean")}
    planned = {repo_path(f) for f in by_file}
    rep["plan: files not on disk"] = sorted(planned - disk)
    rep["disk: files the plan does not place"] = sorted(disk - planned)
    unit_of = {u.get("file"): u for u in units.values() if u.get("tier") in ("research", "maintained")}
    rep["dump: planned files the dump did not read (blocked or failed: no declarations, no σ entries)"] = sorted(
        f"{p} ({unit_of[p]['state']})" for p in planned if p in unit_of and unit_of[p].get("state") != "ok")
    file_rows = collections.defaultdict(list)
    for r in rows:
        if r["tier"] in ("research", "maintained"):
            file_rows[r["file"]].append(r)
    outside = [r for r in rows if r["tier"] == "foundation"]

    # the two layouts' module names
    legacy_mod = {}
    for p in disk:
        u = unit_of.get(p)
        legacy_mod[p] = (u or {}).get("module") or (tree.module_of(p[len(SUCC):]) if p.startswith(SUCC) else dotted(p))
    tree.set_layout(repo / "CascadeMemory", repo, EXCLUDE)
    dest_mod = {p: tree.module_of(p[len("CascadeMemory/"):], repo / "CascadeMemory") for p in disk}
    legacy_graph = set()
    tree.set_layout(succ_root, succ_root, [])
    g, _, _ = tree.graph(succ_root)
    for rel in g:
        legacy_graph.add(SUCC + rel if not rel.startswith("../") else "CascadeMemory/" + rel[3:])

    # ---------------------------------------------------------------- where each file goes
    new_mod, verbatim, tooling_names, kind_of = {}, [], collections.defaultdict(list), {}
    for f, e in sorted(by_file.items()):
        kind, p = e["kind"], repo_path(f)
        if f in HISTORY_FILES:
            kind = "history"
        kind_of[p] = kind
        if p.startswith(STAY):
            if e.get("module"):
                rep["plan: Inherited/bridges file given a destination (they stay)"].append(f)
            continue
        if kind in ("history", "scratch"):
            rest = p[len(SUCC):] if p.startswith(SUCC) else p[len("CascadeMemory/"):]
            verbatim.append({"from": p, "to": "CascadeMemory/History/" + rest, "kind": kind})
            continue
        if kind == "negative-control":
            verbatim.append({"from": p, "to": "CascadeMemory/Controls/" + pathlib.PurePosixPath(p).name,
                             "kind": kind})
            continue
        if kind in CORPUS_KINDS:
            if not e.get("module"):
                rep["plan: mathematics or check without a module"].append(f)
                continue
            target = "CascadeMemory." + dotted(e["module"])
        elif kind == "pinned":
            if not p.startswith(SUCC + "Pinned/"):
                rep["plan: pinned file outside Successor/Pinned (left where it is)"].append(f)
                continue
            target = "CascadeMemory." + dotted(p[len(SUCC):])
            if e.get("namespaces"):
                rep["plan: pinned file with a namespace map (pinned namespaces stay; map ignored)"].append(f)
        elif kind == "tooling":
            stem = pathlib.PurePosixPath(p).stem
            tooling_names[stem].append(f)
            target = "CascadeMemory.Tooling." + join([stem])
        else:
            rep["plan: unknown kind"].append(f"{f}: {kind}")
            continue
        if e.get("module") and kind not in CORPUS_KINDS:
            rep["plan: a module given to a file whose kind places it by rule (ignored)"].append(
                f"{f} ({kind}): {e['module']}")
        for comp in parts(target):
            if not tree.IDENT.match(comp) or comp in relocate.KEYWORDS:
                rep["plan: a module path component that is not a plain Lean identifier"].append(f"{f}: {target}")
                break
        new_mod[p] = target
    for stem, fs in sorted(tooling_names.items()):
        if len(fs) > 1:
            rep["placement: tooling files that take one Tooling/<Name>"].append({"name": stem, "files": fs})
    taken = collections.defaultdict(list)
    for p, m in new_mod.items():
        taken[m].append(p)
    rep["plan: two files, one module"] = [{"module": m, "files": ps} for m, ps in sorted(taken.items()) if len(ps) > 1]
    for m, ps in taken.items():
        if len(ps) > 1:
            for q in ps:
                del new_mod[q]                     # left out of σ until the plan names them apart: not guessed
                rep["placement: left out of σ (their destination collides)"].append(q)
    dests = collections.Counter(v["to"] for v in verbatim)
    rep["placement: two verbatim moves to one path"] = sorted(d for d, n in dests.items() if n > 1)
    found_mods = {r["module"] for r in outside}
    rep["plan: a final module that is a foundation module"] = sorted(
        m for m in new_mod.values() if relocate.swap_prefix(m, "CascadeMemory", "Cascade") in found_mods)

    # what stays must not import what leaves the build
    leaving = {v["from"] for v in verbatim}
    leaving_mods = {legacy_mod[p] for p in leaving if p in legacy_mod}
    by_legacy = {m: q for q, m in legacy_mod.items()}
    for p in sorted(disk - leaving):
        for _, _, name in tree.import_spans((repo / p).read_text(encoding="utf-8")):
            q = by_legacy.get(join(parts(name)))
            if q in leaving:
                rep["imports: a file that stays in the build imports one that leaves it"].append(
                    {"file": p, "imports": name, "leaves_to": next(v["to"] for v in verbatim if v["from"] == q)})
    # files outside the population that import moving modules: relocate does not edit them
    moving_mods = {legacy_mod[p]: m for p, m in new_mod.items() if dest_mod.get(p) != m or legacy_mod[p] != m}
    for p, u in sorted(unit_of.items()):
        if not p.startswith(STAY):
            continue
        deps = {units[d].get("module") for d in u.get("imports", ()) if d in units}
        for d in sorted(deps & set(moving_mods)):
            rep["imports: an Inherited/bridges file imports a module that moves (relocate does not edit it)"].append(
                {"file": p, "imports": d, "becomes": moving_mods[d]})
    for p in sorted(disk):
        if not p.startswith(STAY) or p in unit_of and unit_of[p].get("state") == "ok":
            continue
        for _, _, name in tree.import_spans((repo / p).read_text(encoding="utf-8")):
            hit = [q for q, m in legacy_mod.items() if m == join(parts(name)) and q in new_mod]
            for q in hit:
                rep["imports: an Inherited/bridges file imports a module that moves (relocate does not edit it)"].append(
                    {"file": p, "imports": name, "becomes": new_mod[q], "note": "file not built in the dump"})

    # pinned files that import one another: moving them rewrites import lines inside pinned sources
    for p in sorted(q for q in new_mod if kind_of.get(q) == "pinned" or q.startswith(SUCC + "Pinned/")):
        for _, _, name in tree.import_spans((repo / p).read_text(encoding="utf-8")):
            if join(parts(name)) in {legacy_mod[q] for q in new_mod}:
                rep["pinned: a pinned source whose import line the move rewrites"].append({"file": p, "import": name})
    for p in sorted(disk):
        if p.startswith(SUCC + "Pinned/") or p in leaving:
            continue
        for _, _, name in tree.import_spans((repo / p).read_text(encoding="utf-8")):
            if name.startswith("Pinned."):
                rep["pinned: a file outside Pinned/ that imports pinned material"].append({"file": p, "import": name})
    # in the destination layout an excluded file imported by a tree file is not in the graph: the build does not
    # compile it and Lean will not find it
    excluded_dirs = tuple("CascadeMemory/" + e + "/" for e in EXCLUDE)
    for p in sorted(disk):
        if p.startswith(excluded_dirs) or p in leaving:
            continue
        for _, _, name in tree.import_spans((repo / p).read_text(encoding="utf-8")):
            q = "/".join(parts(name)) + ".lean"
            if q.startswith(excluded_dirs) and (repo / q).is_file():
                rep["layout: a tree file imports an excluded file (destination layout cannot build it yet)"].append(
                    {"file": p, "import": name})

    # ---------------------------------------------------------------- declarations
    population = [r for p, rs in file_rows.items() if p not in leaving and not p.startswith(STAY) for r in rs]
    stay_rows = [r for p, rs in file_rows.items() if p.startswith(STAY) for r in rs]
    intended, how, unmapped, dead = {}, {}, collections.defaultdict(list), []
    full_targets = collections.defaultdict(set)
    for f, e in sorted(by_file.items()):
        p = repo_path(f)
        if p not in new_mod or p not in file_rows:
            continue
        keys = [] if kind_of[p] == "pinned" else [(parts(k), v, k) for k, v in (e.get("namespaces") or {}).items()]
        for _, v, k in keys:
            if not under(v, "Cascade"):
                rep["plan: a namespace target outside Cascade"].append(f"{f}: {k} -> {v}")
        used = set()
        for r in file_rows[p]:
            if r["own"] == "generated":
                continue
            mod, base = unmangle(r["name"])
            comps = parts(base)
            c = cover(comps, keys)
            if not c:
                if keys or kind_of[p] in CORPUS_KINDS:
                    unmapped[f].append(r["name"])
                continue
            end, target, chain = c
            used |= set(chain)
            nb = target + ("." + join(comps[end:]) if end < len(comps) else "")
            full_targets[join(comps[:end])].add(target)
            intended[r["name"]] = f"_private.{dest_mod[p]}.0.{nb}" if mod else nb   # module fixed below
            how[r["name"]] = (join(comps[:end]), target, f)
        dead += [f"{f}: {k}" for _, _, k in keys if k not in used]
    rep["plan: namespace keys that match no declaration of their file"] = dead

    # the same full name in two files of the population, or of the population and a file that stays
    homes = collections.defaultdict(list)
    for r in population + stay_rows:
        if r["own"] != "generated" and not unmangle(r["name"])[0]:
            homes[r["name"]].append(r)
    same_name = []
    for n, rs in sorted(homes.items()):
        if len({r["file"] for r in rs}) < 2:
            continue
        targets = {r["file"]: n if r["file"].startswith(STAY) else intended.get(n, n) for r in rs}
        both = sum(1 for r in rs if not r["file"].startswith(STAY))
        same_name.append({"name": n, "files": targets, "digests_equal": len({(r["td"], r["vd"]) for r in rs}) == 1,
                          "differ": len(set(targets.values())) > 1,
                          "case": "two files of the population" if both > 1 else
                          "an Inherited copy (stays, outside the population) and its moving original"})

    # ---------------------------------------------------------------- namespace rules where exact
    foreign = relocate.namespaces_of({r["name"] for r in outside}) | {r["name"] for r in outside}
    tree_names = {r["name"] for r in population + stay_rows}
    for r in rows:
        for cst in r["tc"]:
            if cst not in tree_names:
                foreign.add(cst)
                foreign |= relocate.namespaces_of([cst])
    authored = [r for r in population if r["own"] != "generated"]
    under_ns = collections.defaultdict(list)
    for r in authored + [r for r in stay_rows if r["own"] != "generated"]:
        ps = parts(unmangle(r["name"])[1])
        for i in range(1, len(ps)):
            under_ns[join(ps[:i])].append(r)
    splits = {F: sorted(ts) for F, ts in full_targets.items() if len(ts) > 1}
    rules, blocked = {}, collections.defaultdict(list)
    for F, ts in sorted(full_targets.items(), key=lambda kv: (len(parts(kv[0])), kv[0])):
        if len(ts) != 1 or F in foreign:
            continue
        V = next(iter(ts))
        ok = True
        for r in under_ns.get(F, ()):
            if r["file"].startswith(STAY):
                continue                           # outside relocate's population in either layout: not renamed
            if r["name"] not in how:
                ok = False                         # the rule would drag a declaration the plan leaves unmapped
                blocked[F].append(r["name"])
                break
            hF = how[r["name"]][0]
            if hF == F and intended[r["name"]] != (f"_private.{unmangle(intended[r['name']])[0]}.0." if
                                                    unmangle(r["name"])[0] else "") + V + unmangle(r["name"])[1][len(F):]:
                ok = False
                break
        if not ok:
            continue
        parent = next((P for P in sorted(rules, key=len, reverse=True) if under(F, P)), None)
        if parent and rules[parent] + F[len(parent):] == V:
            continue                               # implied by the enclosing rule
        rules[F] = V
    rule_list = sorted(rules.items(), key=lambda kv: -len(kv[0]))

    def by_rules(base):
        for F, V in rule_list:
            if under(base, F):
                return V + base[len(F):]
        return None

    # ---------------------------------------------------------------- the two σ documents
    def sigma_for(modmap, layout_name, keep, key_mod=None):
        explicit = {}
        for name, new in sorted(intended.items()):
            r_file = how[name][2]
            if repo_path(r_file) not in keep:
                continue
            mod, base = unmangle(name)
            nm = modmap.get(mod) if mod else None
            fixed = f"_private.{nm or mod}.0.{unmangle(new)[1]}" if mod else new
            nb = by_rules(base)
            implied = (f"_private.{nm or mod}.0.{nb}" if mod else nb) if nb else None
            if implied != fixed:
                key = f"_private.{key_mod.get(mod, mod)}.0.{base}" if mod and key_mod else name
                explicit[key] = fixed
        return {"schema": "CE38-ORGANIZATION-SIGMA-0", "layout": layout_name,
                "declarations": explicit, "namespaces": dict(sorted(rules.items())),
                "modules": dict(sorted(modmap.items())), "module_prefixes": {},
                "to_layout": {"tree_root": "CascadeMemory", "module_root": ".", "exclude": EXCLUDE}}

    dest_map = {dest_mod[p]: m for p, m in new_mod.items() if dest_mod[p] != m}
    in_legacy = {p for p in new_mod if p in legacy_graph}
    legacy_map = {legacy_mod[p]: m for p, m in new_mod.items() if p in in_legacy}
    # private names are keyed by the module they are in: in the dump that is the legacy module
    priv_dest = {legacy_mod[p]: m for p, m in new_mod.items()}
    sigma = sigma_for(priv_dest, "destination (after the layout batch)", set(new_mod),
                      key_mod={legacy_mod[p]: dest_mod[p] for p in disk})
    sigma["modules"] = dict(sorted(dest_map.items()))
    sigma_legacy = sigma_for(legacy_map, "legacy (one batch with to_layout)", in_legacy)
    sigma_legacy["not_in_the_legacy_population"] = sorted(set(new_mod) - in_legacy)

    # ---------------------------------------------------------------- relocate's own expansion, and the final names
    ex = relocate.Expansion([dict(r, module=r["module"]) for r in population], sigma_for(priv_dest, "", set(new_mod)))
    differs = [{"name": n, "plan": intended[n], "relocate": ex.new.get(n)} for n in sorted(intended)
               if not unmangle(n)[0] and ex.new.get(n) != intended[n]]
    left = sorted(r["name"] for r in authored if ex.new[r["name"]] == r["name"] and
                  kind_of.get(r["file"]) in CORPUS_KINDS + ("tooling",))
    not_cascade = sorted(n for n in (ex.new[r["name"]] for r in authored if kind_of.get(r["file"]) in CORPUS_KINDS)
                         if not under(unmangle(n)[1], "Cascade"))
    coll = ex.collisions()
    tops = {parts(unmangle(r["name"])[1])[0] for r in outside}
    fplan = {"namespaces": {t: "Cascade." + t for t in tops if t not in ("Cascade", "_private")},
             "module_prefixes": {t: "Cascade." + t for t in {parts(r["module"])[0] for r in outside} if t != "Cascade"}}
    corpus_rows = [dict(r, module=dest_mod.get(r["file"], r["module"])) for r in population]
    fn = relocate.final_name_check(corpus_rows, outside, fplan,
                                   {"declarations": {r["name"]: ex.new[r["name"]] for r in population},
                                    "modules": dest_map})

    # ---------------------------------------------------------------- what will stop a batch
    names_model = relocate.Names(tree_names | {r["name"] for r in outside})
    split_opens = []
    for p in sorted(disk):
        if p in leaving or p.startswith(STAY) or not splits:
            continue
        text = (repo / p).read_text(encoding="utf-8")
        if not any(parts(F)[-1] in text for F in splits):
            continue
        src = relocate.Source(text)
        for o in src.opens:
            for _, _, tok in o["spans"]:
                for t in names_model.resolve_ns(tok, o["ns"]):
                    if t in splits:
                        stops = o["kind"] == "export" or o["names"] is not None or bool(o["hiding"] or o["renaming"])
                        split_opens.append({"file": p, "line": o["line"] + 1, "kind": o["kind"], "namespace": t,
                                            "names": o["names"], "targets": splits[t], "stops_a_batch": stops})
    # a declaration that leaves its type's namespace: dot notation (`x.f`) on it stops a batch
    kinds = {r["name"]: r["kind"] for r in rows}
    leaves_type = []
    for r in authored:
        ps = parts(unmangle(r["name"])[1])
        if len(ps) < 2:
            continue
        T = join(ps[:-1])
        if T not in kinds:
            continue
        newT = ex.new.get(T, T)
        new = unmangle(ex.new[r["name"]])[1]
        if not (under(new, newT) and len(parts(new)) == len(parts(newT)) + 1):
            leaves_type.append({"name": r["name"], "type": T, "type_kind": kinds[T], "new": new, "type_new": newT,
                                "type_outside_tree": T not in tree_names})
    # an auto-named instance mapped by an explicit entry: Lean names it in the namespace block it is written in,
    # which no rule rewrites, so the prediction fails unless the block moves
    anon_explicit = sorted(n for n in sigma["declarations"] if kinds.get(n) == "instance" and
                           parts(unmangle(n)[1])[-1].startswith("inst"))
    # one full name in two files that σ (keyed by name) cannot send to two places
    cannot = [s for s in same_name if s["differ"] and s["case"] == "two files of the population"]
    # why each explicit entry is explicit
    why = collections.Counter()
    why_examples = collections.defaultdict(list)
    for n in sigma["declarations"]:
        if unmangle(n)[0]:
            k = "private name"
        elif (F := how[n][0]) in splits:
            k = "its namespace splits across files"
        elif F in foreign:
            k = "its namespace also holds declarations outside the tree (foundation, Mathlib, Lean)"
        elif F in blocked:
            k = "a declaration the plan leaves unmapped shares its namespace"
        else:
            k = "a deeper namespace of the same prefix goes elsewhere"
        why[k] += 1
        if len(why_examples[k]) < 6:
            why_examples[k].append(f"{n} -> {sigma['declarations'][n]}")

    # ---------------------------------------------------------------- subjects and memory.py
    subjects = []
    by_dest = {dest_mod[p]: (p, m) for p, m in new_mod.items()}
    for sj in sorted((repo / "CascadeMemory" / "subjects").glob("*/subject.json")):
        doc = json.loads(sj.read_text(encoding="utf-8"))
        for m, role in (doc.get("modules") or {}).items():
            if m in by_dest:
                subjects.append({"subject": sj.parent.name, "field": "modules", "role": role, "old": m,
                                 "new": by_dest[m][1]})
            elif not m.startswith("CascadeMemory.Inherited.") and m not in dest_mod.values():
                subjects.append({"subject": sj.parent.name, "field": "modules", "role": role, "old": m,
                                 "new": None, "note": "not a file on disk"})
        for field in ("namespaces", "display_strip"):
            for ns in doc.get(field) or []:
                key = ns.rstrip(".")
                targets = set()
                for r in authored:
                    base = unmangle(r["name"])[1]
                    if not under(base, key):
                        continue
                    suffix, nps = parts(base)[len(parts(key)):], parts(unmangle(ex.new[r["name"]])[1])
                    if suffix and nps[-len(suffix):] != suffix:
                        targets.add("(irregular: " + r["name"] + ")")
                    else:
                        targets.add(join(nps[:len(nps) - len(suffix)]))
                targets = sorted(targets)
                subjects.append({"subject": sj.parent.name, "field": field, "old": ns,
                                 "new": [t + ("." if ns.endswith(".") else "") for t in targets] or None,
                                 **({} if targets else {"note": "nothing of the moving population is under it: "
                                                               "a foundation, Inherited or emptied namespace"})})

    counts = {"plan_files": len(plan), "module_moves_destination": len(dest_map),
              "module_moves_legacy": len(legacy_map), "verbatim_moves": len(verbatim),
              "authored_in_population": len(authored), "authored_mapped": len(intended),
              "namespace_rules": len(rules), "explicit_entries": len(sigma["declarations"]),
              "explicit_entries_legacy": len(sigma_legacy["declarations"]),
              "expansion_changed": len(ex.changed()), "expansion_disagrees_with_plan": len(differs),
              "authored_left_unmapped": len(left), "final_names_outside_Cascade": len(not_cascade),
              "split_namespaces": len(splits),
              "split_opens": len(split_opens), "split_opens_that_stop": sum(o["stops_a_batch"] for o in split_opens),
              "leave_their_type_namespace": len(leaves_type),
              "auto_named_instances_by_explicit_entry": len(anon_explicit),
              "one_name_two_files": len(same_name), "one_name_two_files_of_the_population_two_targets": len(cannot),
              "collisions": len(coll), "final_name_problems": len(fn["problems"]),
              "final_name_duplicates": len(fn["duplicates"])}
    report = {
        "schema": "CE38-ORGANIZATION-SIGMA-REPORT-0", "counts": counts,
        "collisions": coll,
        "final_names": {"verdict": fn["verdict"], "by_kind": dict(collections.Counter(p["kind"] for p in fn["problems"])),
                        "problems": fn["problems"], "duplicates": fn["duplicates"], "foundation_plan": fplan},
        "splits": splits, "split_opens": split_opens, "leave_their_type_namespace": leaves_type,
        "auto_named_instances_by_explicit_entry": anon_explicit,
        "one_name_two_files": same_name,
        "explicit_entries_why": {k: {"count": v, "examples": why_examples[k]} for k, v in why.most_common()},
        "rules_blocked_by_unmapped": {F: ns[:5] for F, ns in sorted(blocked.items())},
        "unmapped": dict(sorted(unmapped.items())),
        "expansion_disagrees_with_plan": differs, "final_names_outside_Cascade": not_cascade,
        "subject_references": subjects,
        "plan": {k: v for k, v in sorted(rep.items())}}
    moves = {"schema": "CE38-ORGANIZATION-MOVES-0", "verbatim": verbatim,
             "removed_from_population": sorted({r["name"] for p in leaving for r in file_rows.get(p, [])}),
             "negative_controls_json": [{"from": v["from"][len(SUCC):], "to": v["to"]}
                                        for v in verbatim if v["kind"] == "negative-control"],
             "settings": {"tree_root": "CascadeMemory", "module_root": ".", "exclude": EXCLUDE}}
    return sigma, sigma_legacy, moves, report


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--plan", default="/home/user/wt/org/plan.json")
    ap.add_argument("--dump", default="/home/user/wt/base/.work/consolidation/dump")
    ap.add_argument("--repo", default=str(tree.REPO))
    ap.add_argument("--out", default=str(HERE / "out"))
    a = ap.parse_args(argv)
    out = pathlib.Path(a.out)
    docs = build(a.plan, a.dump, a.repo)
    index = json.loads((pathlib.Path(a.dump) / "INDEX.json").read_text(encoding="utf-8"))
    inputs = {"plan": a.plan, "plan_sha256": tree.digest_obj(json.loads(pathlib.Path(a.plan).read_text("utf-8"))),
              "dump": a.dump, "dump_checkout": (index.get("build") or {}).get("checkout"),
              "dump_schema": index.get("schema"), "tool": index.get("tool")}
    for d in docs:
        d["inputs"] = inputs
    out.mkdir(parents=True, exist_ok=True)
    for name, doc in zip(("sigma.json", "sigma.legacy.json", "moves.json", "report.json"), docs):
        (out / name).write_text(json.dumps(doc, indent=1, sort_keys=True, ensure_ascii=False) + "\n", encoding="utf-8")
    rep = docs[3]
    print(json.dumps(rep["counts"], indent=1))
    print("final names:", rep["final_names"]["verdict"], rep["final_names"]["by_kind"])
    print("plan findings:", json.dumps({k: len(v) for k, v in rep["plan"].items() if v}, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
