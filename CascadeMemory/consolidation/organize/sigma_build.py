#!/usr/bin/env python3
"""σ for the CE-38 organization (DESIGN §14): from the merged survey plan (`plan.json`, one entry per file with its
kind, destination module and {old namespace: new Cascade.* namespace}), the lead's overrides (`overrides.json`) and a
dump (names, modules and files; facts v1 or v2), build the three steps `relocate.py` applies, in order, and a report
of what σ cannot express, what will stop a batch, and what the plan leaves open.

    sigma_build.py [--plan PLAN.json] [--overrides OVERRIDES.json] [--dump DUMP] [--repo REPO] [--out DIR]

Read-only over the repository and the dump.  It writes into --out:

  moves.json    `relocate.py set-aside --moves moves.json --phase before_layout` (history, scratch, negative controls,
                pinned and tooling sources), then `--phase after_layout` (Corpus/SameStatement, whose importers join
                the population only in the destination layout);
  layout.json   the layout batch: tree root `CascadeMemory`, module root the repository, the exclude list and the
                compiled directories, with the module map from the legacy names to the destination names;
  sigma.json    the σ batch, keyed by the destination layout's modules (so it applies after the layout batch);
  report.json   what each step leaves open.

It uses only the standard library, with no Lean and no network.

How a declaration's new name is found.  A file's map may name nested namespaces relative to the enclosing one
(`IncRel` inside `A001.LiftVisibility`).  A name is covered from its first component by a chain of keys of its file's
map, each key matching the components after the previous one.  The longest covered prefix decides, and the last key's
target replaces it.  The overrides then apply: a forced namespace sends everything under it (in every file) to its
target; a declaration that follows its type takes its type's new namespace; a root-level declaration of a mathematics
or check file goes to its file's topic namespace; names that stay (Cascade.Fml.*, macro-generated «command#…») are
reported, not mapped.  Generated declarations are left to relocate: they follow their parents.  Private names keep
their base and take their new module.

How σ is written.  A namespace rule `F -> V` is used when every authored declaration of the population under the full
namespace F goes to V, and F holds nothing from outside the tree (the foundation, Mathlib, Lean).  A rule also renames
`open F`, `namespace F` and `end F` everywhere.  Where no global rule is exact (a namespace split across files, or one
the foundation also holds) a file's own rule `file_namespaces[module][F] = V` is used when every declaration of that
file under F is mapped and the ones directly under F all go to V: that file's `namespace`/`end` lines follow it and its
auto-named instances are predicted from it.  σ is then expanded exactly as relocate expands it (over the population as
the layout batch leaves it), and every declaration whose expansion differs from its intended name is an explicit
entry.  An auto-named instance cannot take an explicit entry (Lean names it from the block it is written in): such
differences are reported."""
import argparse
import collections
import json
import os
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import relocate  # noqa: E402
import tree  # noqa: E402

parts, join, unmangle, under = relocate.parts, relocate.name_join, relocate.unmangle, relocate.under
SUCC = "CascadeMemory/Successor/"
CORPUS_KINDS = ("mathematics", "check")
STAY = ("CascadeMemory/Inherited/", "CascadeMemory/bridges/", "CascadeMemory/Pinned/", "CascadeMemory/Tooling/")
# (compiled or checked elsewhere, never edited: outside relocation's population in every layout)
EXCLUDE = ["Controls", "History", "Inherited", "Pinned", "Tooling", "bridges", "consolidation", "recovery", "subjects",
           "tools"]
COMPILED = dict(tree.COMPILED_DEFAULT)
REASON = {"history": "history", "scratch": "scratch", "negative-control": "negative control", "tooling": "tooling",
          "pinned": "pinned"}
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


def anonymous_like(r):
    return r["kind"] == "instance" and parts(unmangle(r["name"])[1])[-1].startswith("inst")


def build(plan_path, dump, repo, overrides_path=None):
    repo = pathlib.Path(repo)
    plan = json.loads(pathlib.Path(plan_path).read_text(encoding="utf-8"))["files"]
    ov = json.loads(pathlib.Path(overrides_path).read_text(encoding="utf-8")) if overrides_path else {}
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
    tree.set_layout(repo / "CascadeMemory", repo, EXCLUDE, {repo / d: (repo / b).resolve() for d, b in COMPILED.items()})
    dest_mod = {p: tree.module_of(p[len("CascadeMemory/"):], repo / "CascadeMemory") for p in disk}
    tree.set_layout(succ_root, succ_root, [])
    legacy_graph = set()
    g, _, _ = tree.graph(succ_root)
    for rel in g:
        legacy_graph.add(SUCC + rel if not rel.startswith("../") else os.path.normpath(SUCC + rel))

    # ---------------------------------------------------------------- where each file goes
    history_files = set(ov.get("history_files", ()))
    after_layout = set(ov.get("after_layout", ()))
    tooling_names = ov.get("tooling_names", {})
    new_mod, aside, kind_of = {}, {"before_layout": [], "after_layout": [], "after_sigma": []}, {}
    for f, e in sorted(by_file.items()):
        kind, p = e["kind"], repo_path(f)
        if f in history_files:
            kind = "history"
        kind_of[p] = kind
        if p.startswith(STAY):
            if e.get("module"):
                rep["plan: Inherited/bridges file given a destination (they stay)"].append(f)
            continue                               # compiled where imported, outside the population
        phase = "after_layout" if p in after_layout else "before_layout"
        rest = p[len(SUCC):] if p.startswith(SUCC) else p[len("CascadeMemory/"):]
        if kind in ("history", "scratch"):
            aside[phase].append({"from": p, "to": "CascadeMemory/History/" + rest, "reason": REASON[kind]})
            continue
        if kind == "negative-control":
            aside[phase].append({"from": p, "to": "CascadeMemory/Controls/" + pathlib.PurePosixPath(p).name,
                                 "reason": REASON[kind]})
            continue
        if kind == "pinned":
            if not p.startswith(SUCC + "Pinned/"):
                rep["plan: pinned file outside Successor/Pinned and Inherited (left where it is)"].append(f)
                continue
            # compiled from CascadeMemory/Pinned with module base CascadeMemory: `Pinned.…` names are kept
            aside[phase].append({"from": p, "to": "CascadeMemory/" + rest, "reason": REASON[kind]})
            continue
        if kind == "tooling":
            name = tooling_names.get(f, pathlib.PurePosixPath(p).stem)
            aside[phase].append({"from": p, "to": f"CascadeMemory/Tooling/{name}.lean", "reason": REASON[kind]})
            continue
        if kind not in CORPUS_KINDS:
            rep["plan: unknown kind"].append(f"{f}: {kind}")
            continue
        if not e.get("module"):
            rep["plan: mathematics or check without a module"].append(f)
            continue
        target = "CascadeMemory." + dotted(e["module"])
        for comp in parts(target):
            if not tree.IDENT.match(comp) or comp in relocate.KEYWORDS:
                rep["plan: a module path component that is not a plain Lean identifier"].append(f"{f}: {target}")
                break
        new_mod[p] = target
    # a tooling file that imports the population stays in it until σ is done: it is never edited once set aside, so
    # its import lines and references must already be final (they follow the layout batch and σ like any file's)
    pop_mods = {m for p in disk - {i["from"] for ph in aside.values() for i in ph} if not p.startswith(STAY)
                for m in (legacy_mod[p], dest_mod[p])}
    # a set-aside already made (the source gone, the destination there) is recorded as done, not asked again
    done = [i for ph in aside.values() for i in ph if not (repo / i["from"]).exists() and (repo / i["to"]).is_file()]
    for ph in aside:
        aside[ph] = [i for i in aside[ph] if i not in done]
    for i in list(aside["before_layout"]):
        if i["reason"] == "tooling":
            imps = [n for _, _, n in tree.import_spans((repo / i["from"]).read_text(encoding="utf-8"))
                    if join(parts(n)) in pop_mods]
            if imps:
                aside["before_layout"].remove(i)
                aside["after_sigma"].append(dict(i, imports=imps[:3]))
    every_aside = [i for ph in aside.values() for i in ph] + done
    dests = collections.Counter(i["to"] for i in every_aside)
    rep["placement: two set-aside files to one path"] = sorted(d for d, n in dests.items() if n > 1)
    rep["placement: a set-aside destination that exists"] = sorted(i["to"] for i in every_aside
                                                                  if i not in done and (repo / i["to"]).exists())
    taken = collections.defaultdict(list)
    for p, m in new_mod.items():
        taken[m].append(p)
    rep["plan: two files, one module"] = [{"module": m, "files": ps} for m, ps in sorted(taken.items()) if len(ps) > 1]
    for m, ps in taken.items():
        if len(ps) > 1:
            for q in ps:
                del new_mod[q]                     # left out of σ until the plan names them apart: not guessed
                rep["placement: left out of σ (their destination collides)"].append(q)
    found_mods = {r["module"] for r in outside}
    rep["plan: a final module that is a foundation module"] = sorted(
        m for m in new_mod.values() if relocate.swap_prefix(m, "CascadeMemory", "Cascade") in found_mods)

    # what stays must not import what leaves the build; compiled files must not import what σ moves
    leaving = {i["from"] for i in every_aside if i not in aside["after_sigma"]}      # what leaves before σ
    out_of_build = {i["from"] for i in every_aside if not any(i["to"].startswith(d + "/") for d in COMPILED)}
    by_legacy = {m: q for q, m in legacy_mod.items()}
    by_dest = {m: q for q, m in dest_mod.items()}
    for p in sorted(disk - leaving):
        for _, _, name in tree.import_spans((repo / p).read_text(encoding="utf-8")):
            q = by_legacy.get(join(parts(name))) or by_dest.get(join(parts(name)))
            if q in out_of_build:
                rep["imports: a file that stays in the build imports one set aside out of it"].append(
                    {"file": p, "imports": name, "to": next(i["to"] for i in every_aside if i["from"] == q)})
    compiled_files = sorted(q for q in disk if q.startswith(STAY)) + \
        [i["to"] if i in done else i["from"] for i in every_aside
         if i["reason"] in ("tooling", "pinned") and i not in aside["after_sigma"]]
    for p in compiled_files:
        for _, _, name in tree.import_spans((repo / p).read_text(encoding="utf-8")):
            q = by_legacy.get(join(parts(name))) or by_dest.get(join(parts(name)))
            if q in disk and q not in leaving and not q.startswith(STAY) and \
                    (legacy_mod[q] != dest_mod[q] or new_mod.get(q, dest_mod[q]) != dest_mod[q]):
                rep["imports: a compiled file (never edited), or a bridge, imports a module that σ moves"].append(
                    {"file": p, "imports": name, "becomes": new_mod.get(q, dest_mod[q]),
                     "built_in_dump": (unit_of.get(p) or {}).get("state") == "ok"})
    # the destination population that the legacy one does not hold: a layout batch adds no declarations, so these
    # join without a σ image and need their own step
    dest_population = {p for p in disk - leaving if not p.startswith(STAY)}
    rep["layout: files the destination population holds that the legacy one does not"] = sorted(
        p for p in dest_population if p not in legacy_graph)

    # ---------------------------------------------------------------- declarations
    stay_ns = ov.get("stay", {}).get("namespaces", [])
    stay_pref = ov.get("stay", {}).get("name_prefixes", [])

    def stays(base):
        return any(under(base, n) for n in stay_ns) or any(base.startswith(x) for x in stay_pref)

    population = [r for p, rs in file_rows.items() if p not in leaving and not p.startswith(STAY) for r in rs]
    stay_rows = [r for p, rs in file_rows.items() if p.startswith(STAY) for r in rs]
    intended, how, unmapped, dead, kept = {}, {}, collections.defaultdict(list), [], []
    drop_keys, add_keys = ov.get("drop_keys", {}), ov.get("add_keys", {})
    for f, e in sorted(by_file.items()):
        p = repo_path(f)
        if p not in new_mod or p not in file_rows:
            continue
        nsmap = {k: v for k, v in (e.get("namespaces") or {}).items() if k not in drop_keys.get(f, ())}
        for k in drop_keys.get(f, ()):
            if k not in (e.get("namespaces") or {}):
                rep["overrides: a dropped key the plan does not have"].append(f"{f}: {k}")
        if f in add_keys:
            src = (by_file.get(add_keys[f]["from"]) or {}).get("namespaces") or {}
            for k in add_keys[f]["keys"]:
                if k in src:
                    nsmap.setdefault(k, src[k])
                else:
                    rep["overrides: an added key its source file's map does not have"].append(f"{f}: {k}")
        keys = [(parts(k), v, k) for k, v in nsmap.items()]
        for _, v, k in keys:
            if not under(v, "Cascade"):
                rep["plan: a namespace target outside Cascade"].append(f"{f}: {k} -> {v}")
        topic = "Cascade." + dotted(e["topic"]) if e.get("topic") and ov.get("root_to_topic") else None
        used = set()
        for r in file_rows[p]:
            if r["own"] == "generated":
                continue
            mod, base = unmangle(r["name"])
            if stays(base):
                kept.append(r["name"])
                continue
            comps = parts(base)
            c = cover(comps, keys)
            if not c:
                if len(comps) == 1 and topic:
                    c = (0, topic, [])              # a root-level declaration: its file's topic namespace
                elif keys or kind_of[p] in CORPUS_KINDS:
                    unmapped[f].append(r["name"])
                    continue
                else:
                    continue
            end, target, chain = c
            used |= set(chain)
            nb = target + ("." + join(comps[end:]) if end < len(comps) else "")
            intended[r["name"]] = f"_private.{dest_mod[p]}.0.{nb}" if mod else nb   # module fixed below
            how[r["name"]] = (join(comps[:end]), target, f)
        dead += [f"{f}: {k}" for _, _, k in keys if k not in used]
    rep["plan: namespace keys that match no declaration of their file"] = dead

    def set_base(n, nb, F, V, f):
        mod = unmangle(n)[0]
        intended[n] = f"_private.{unmangle(intended[n])[0] if n in intended else mod}.0.{nb}" if mod else nb
        how[n] = (F, V, f)

    file_of = {r["name"]: r["file"] for r in population}
    rel_of = {repo_path(f): f for f in by_file}
    # forced namespaces: everything under F (any file), F itself included
    for F, V in sorted((ov.get("namespaces") or {}).items(), key=lambda kv: len(kv[0])):
        hit = 0
        for r in population:
            if r["own"] == "generated":
                continue
            base = unmangle(r["name"])[1]
            if under(base, F):
                set_base(r["name"], V + base[len(F):], F, V, rel_of.get(r["file"], r["file"]))
                unmapped[rel_of.get(r["file"], r["file"])] = [x for x in unmapped.get(rel_of.get(r["file"]), [])
                                                              if x != r["name"]]
                hit += 1
        if not hit:
            rep["overrides: a forced namespace with no declaration"].append(F)
    # declarations that follow their type
    for n in ov.get("follow_type", ()):
        T = join(parts(unmangle(n)[1])[:-1])
        if n not in file_of or T not in intended:
            rep["overrides: follow_type names a declaration (or type) that is not mapped"].append(n)
            continue
        f = rel_of.get(file_of[n], file_of[n])
        set_base(n, intended[T] + "." + parts(unmangle(n)[1])[-1], T, intended[T], f)
        unmapped[f] = [x for x in unmapped.get(f, []) if x != n]
    unmapped = {f: ns for f, ns in unmapped.items() if ns}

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
    full_targets = collections.defaultdict(set)
    for n, (F, V, _) in how.items():
        if F:
            full_targets[F].add(V)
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

    def exact(r, F, V):
        nb = unmangle(intended[r["name"]])[1]
        return nb == V + unmangle(r["name"])[1][len(F):]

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
            if how[r["name"]][0] == F and not exact(r, F, V):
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

    # per-file rules where no global rule holds: a split namespace, one the foundation shares, one an unmapped
    # declaration elsewhere blocks
    file_ns, file_ns_not = collections.defaultdict(dict), []
    by_file_rows = collections.defaultdict(list)
    for r in authored:
        by_file_rows[r["file"]].append(r)
    for F, ts in sorted(full_targets.items()):
        if F in rules:
            continue
        for p, rs in sorted(by_file_rows.items()):
            mine = [r for r in rs if under(unmangle(r["name"])[1], F)]
            direct = [r for r in mine if r["name"] in how and how[r["name"]][0] == F]
            if not direct:
                continue
            if all(by_rules(unmangle(r["name"])[1]) == unmangle(intended[r["name"]])[1] for r in direct):
                continue                           # the enclosing global rule already does it
            vs = {how[r["name"]][1] for r in direct}
            loose = [r["name"] for r in mine if r["name"] not in how]
            if len(vs) == 1 and not loose and all(exact(r, F, next(iter(vs))) for r in direct):
                file_ns[dest_mod[p]][F] = next(iter(vs))
            else:
                file_ns_not.append({"file": p, "namespace": F, "targets": sorted(vs), "unmapped_under_it": loose[:5]})

    # ---------------------------------------------------------------- σ, expanded as relocate expands it
    # the population as the layout batch leaves it: destination modules, private names keyed by them
    def to_dest(n):
        mod, base = unmangle(n)
        if mod is None:
            return n
        q = by_legacy.get(mod)
        return f"_private.{dest_mod[q]}.0.{base}" if q in dest_mod else n

    post = [dict(r, name=to_dest(r["name"]), module=dest_mod.get(r["file"], r["module"]),
                 parent=to_dest(r["parent"]) if r.get("parent") else r.get("parent"),
                 tc=[to_dest(c) for c in r["tc"]]) for r in population]
    dest_map = {dest_mod[p]: m for p, m in new_mod.items() if dest_mod[p] != m}

    def final(n):
        """The intended name after the layout batch and σ: private names in their final module."""
        new = intended[n]
        mod, base = unmangle(new)
        if mod is None:
            return new
        dm = dest_mod.get(file_of[n])
        return f"_private.{dest_map.get(dm, dm)}.0.{base}"

    anonymous = {to_dest(r["name"]) for r in population if anonymous_like(r)}
    sigma = {"schema": "CE38-ORGANIZATION-SIGMA-1", "layout": "destination (after the layout batch)",
             "declarations": {}, "namespaces": dict(sorted(rules.items())),
             "file_namespaces": {m: dict(sorted(v.items())) for m, v in sorted(file_ns.items())},
             "modules": dict(sorted(dest_map.items())), "module_prefixes": {}}
    ex0 = relocate.Expansion(post, sigma, anonymous)
    explicit, anon_differs, aux_differs = {}, [], []
    for n in sorted(intended):
        d, want = to_dest(n), final(n)
        if ex0.new.get(d) == want:
            continue
        if d in anonymous:
            anon_differs.append({"name": n, "intended": want, "predicted": ex0.new.get(d)})
            continue
        if relocate.AUX_NAME.match(parts(unmangle(d)[1])[-1]):
            # an auxiliary macro/elaborator/unexpander declaration: Lean names it from the namespace it is declared
            # in, its module and the syntax kind it implements; σ cannot place it, the expansion predicts it
            aux_differs.append({"name": n, "intended": want, "predicted": ex0.new.get(d)})
            continue
        explicit[d] = want
    sigma["declarations"] = explicit
    ex = relocate.Expansion(post, sigma, anonymous)
    aux = {a["name"] for a in aux_differs}
    differs = [{"name": n, "intended": final(n), "relocate": ex.new.get(to_dest(n))} for n in sorted(intended)
               if ex.new.get(to_dest(n)) != final(n) and n not in aux]
    moved_unmapped = sorted(to_dest(n) for ns in unmapped.values() for n in ns
                            if unmangle(ex.new.get(to_dest(n), n))[1] != unmangle(n)[1])
    left = sorted(r["name"] for r in post if r["own"] != "generated" and
                  unmangle(ex.new[r["name"]])[1] == unmangle(r["name"])[1] and
                  kind_of.get(r["file"]) in CORPUS_KINDS)
    outside_cascade = sorted(n for n in (unmangle(ex.new[r["name"]])[1] for r in post if r["own"] != "generated" and
                                         kind_of.get(r["file"]) in CORPUS_KINDS) if not under(n, "Cascade"))
    # auxiliary declarations of syntax declared at the root: Lean's names, beside the root-level kind they implement
    aux_outside = [n for n in outside_cascade if relocate.AUX_NAME.match(parts(n)[-1])]
    not_cascade = [n for n in outside_cascade if n not in set(aux_outside)]
    coll = ex.collisions()
    tops = {parts(unmangle(r["name"])[1])[0] for r in outside}
    fplan = {"namespaces": {t: "Cascade." + t for t in tops if t not in ("Cascade", "_private")},
             "module_prefixes": {t: "Cascade." + t for t in {parts(r["module"])[0] for r in outside} if t != "Cascade"}}
    fn = relocate.final_name_check(post, outside, fplan,
                                   {"declarations": {r["name"]: ex.new[r["name"]] for r in post},
                                    "modules": dest_map})

    # ---------------------------------------------------------------- what will stop a batch
    names_model = relocate.Names(tree_names | {r["name"] for r in outside})
    emptied = {F for F in full_targets if F not in foreign}
    split_opens = []
    for p in sorted(dest_population):
        if not splits:
            break
        text = (repo / p).read_text(encoding="utf-8")
        if not any(parts(F)[-1] in text for F in splits):
            continue
        src = relocate.Source(text)
        for o in src.opens:
            for _, _, tok in o["spans"]:
                for t in names_model.resolve_ns(tok, o["ns"]):
                    if t in splits:
                        stops = o["kind"] == "export" or bool(o["hiding"] or o["renaming"])
                        split_opens.append({"file": p, "line": o["line"] + 1, "kind": o["kind"], "namespace": t,
                                            "names": o["names"], "targets": splits[t], "stops_a_batch": stops,
                                            "how": "one open per target namespace" if o["names"] else
                                            ("opens every target" if t in emptied else
                                             "kept: the namespace still holds outside declarations")})
    # a declaration that leaves its type's namespace: dot notation (`x.f`) on it stops a batch
    kinds = {r["name"]: r["kind"] for r in post}
    leaves_type = []
    for r in post:
        if r["own"] == "generated":
            continue
        ps = parts(unmangle(r["name"])[1])
        if len(ps) < 2:
            continue
        T = join(ps[:-1])
        if T not in kinds:
            continue
        newT = ex.new.get(T, T)
        new = unmangle(ex.new[r["name"]])[1]
        if not (under(new, newT) and len(parts(new)) == len(parts(newT)) + 1):
            leaves_type.append({"name": r["name"], "type": T, "type_kind": kinds[T], "new": new, "type_new": newT})
    cannot = [s for s in same_name if s["differ"] and s["case"] == "two files of the population"]
    why = collections.Counter()
    why_examples = collections.defaultdict(list)
    back = {to_dest(n): n for n in intended}
    for d in sigma["declarations"]:
        n = back[d]
        F = how[n][0]
        if unmangle(n)[0]:
            k = "private name"
        elif F == "":
            k = "a root-level declaration to its file's topic namespace"
        elif F in splits:
            k = "its namespace splits across files, and its file's rule cannot be exact"
        elif F in foreign:
            k = "its namespace also holds declarations outside the tree (foundation, Mathlib, Lean)"
        elif F in blocked:
            k = "a declaration the plan leaves unmapped shares its namespace"
        else:
            k = "a deeper namespace of the same prefix goes elsewhere"
        why[k] += 1
        if len(why_examples[k]) < 6:
            why_examples[k].append(f"{d} -> {sigma['declarations'][d]}")

    # ---------------------------------------------------------------- subjects and memory.py
    subjects = []
    by_destmod = {dest_mod[p]: (p, m) for p, m in new_mod.items()}
    for sj in sorted((repo / "CascadeMemory" / "subjects").glob("*/subject.json")):
        doc = json.loads(sj.read_text(encoding="utf-8"))
        for m, role in (doc.get("modules") or {}).items():
            if m in by_destmod:
                subjects.append({"subject": sj.parent.name, "field": "modules", "role": role, "old": m,
                                 "new": by_destmod[m][1]})
            elif not m.startswith("CascadeMemory.Inherited.") and m not in dest_mod.values():
                subjects.append({"subject": sj.parent.name, "field": "modules", "role": role, "old": m,
                                 "new": None, "note": "not a file on disk"})
        for field in ("namespaces", "display_strip"):
            for ns in doc.get(field) or []:
                key = ns.rstrip(".")
                targets = set()
                for r in post:
                    if r["own"] == "generated":
                        continue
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

    # ---------------------------------------------------------------- the layout batch
    in_legacy = {p for p in dest_population if p in legacy_graph}
    layout_modules = {legacy_mod[p]: dest_mod[p] for p in sorted(in_legacy) if legacy_mod[p] != dest_mod[p]}
    after_aside = {i["from"] for i in aside["after_layout"]}
    layout_modules.update({legacy_mod[p]: dest_mod[p] for p in after_aside
                           if p in legacy_graph and legacy_mod[p] != dest_mod[p]})
    layout = {"schema": "CE38-ORGANIZATION-LAYOUT-0", "declarations": {}, "namespaces": {},
              "modules": dict(sorted(layout_modules.items())), "module_prefixes": {},
              "to_layout": {"tree_root": "CascadeMemory", "module_root": ".", "exclude": EXCLUDE,
                            "compiled": COMPILED}}

    counts = {"plan_files": len(plan), "set_aside_done": len(done), "set_aside_before_layout": len(aside["before_layout"]),
              "set_aside_after_layout": len(aside["after_layout"]),
              "set_aside_by_reason": dict(collections.Counter(i["reason"] for i in every_aside)),
              "layout_module_moves": len(layout_modules), "module_moves": len(dest_map),
              "authored_in_population": len(authored), "authored_mapped": len(intended),
              "kept_by_ruling": len(kept), "namespace_rules": len(rules),
              "file_namespace_rules": sum(len(v) for v in file_ns.values()), "file_rules_not_exact": len(file_ns_not),
              "explicit_entries": len(sigma["declarations"]), "expansion_changed": len(ex.changed()),
              "expansion_differs_from_intended": len(differs), "auto_named_instances_differ": len(anon_differs),
              "auxiliary_names_predicted": len(aux_differs),
              "unmapped_but_moved": len(moved_unmapped), "authored_left_in_place": len(left),
              "final_names_outside_Cascade": len(not_cascade),
              "final_auxiliary_names_outside_Cascade": len(aux_outside), "split_namespaces": len(splits),
              "split_opens": len(split_opens), "split_opens_that_stop": sum(o["stops_a_batch"] for o in split_opens),
              "leave_their_type_namespace": len(leaves_type), "one_name_two_files": len(same_name),
              "one_name_two_files_of_the_population_two_targets": len(cannot), "collisions": len(coll),
              "final_name_problems": len(fn["problems"]), "final_name_duplicates": len(fn["duplicates"])}
    report = {
        "schema": "CE38-ORGANIZATION-SIGMA-REPORT-1", "counts": counts,
        "collisions": coll,
        "final_names": {"verdict": fn["verdict"], "by_kind": dict(collections.Counter(p["kind"] for p in fn["problems"])),
                        "problems": fn["problems"], "duplicates": fn["duplicates"], "foundation_plan": fplan},
        "splits": splits, "file_rules_not_exact": file_ns_not, "split_opens": split_opens,
        "leave_their_type_namespace": leaves_type, "auto_named_instances_differ": anon_differs,
        "auxiliary_names_predicted": aux_differs,
        "one_name_two_files": same_name,
        "explicit_entries_why": {k: {"count": v, "examples": why_examples[k]} for k, v in why.most_common()},
        "rules_blocked_by_unmapped": {F: ns[:5] for F, ns in sorted(blocked.items())},
        "unmapped": dict(sorted(unmapped.items())), "unmapped_but_moved": moved_unmapped,
        "kept_by_ruling": sorted(kept),
        "expansion_differs_from_intended": differs, "final_names_outside_Cascade": not_cascade,
        "final_auxiliary_names_outside_Cascade": aux_outside,
        "subject_references": subjects,
        "plan": {k: v for k, v in sorted(rep.items())}}
    moves = {"schema": "CE38-ORGANIZATION-MOVES-1",
             "set_aside": {ph: sorted(v, key=lambda i: i["from"]) for ph, v in aside.items()},
             "done": sorted(done, key=lambda i: i["from"]),
             "removed_from_population": sorted({r["name"] for p in out_of_build for r in file_rows.get(p, [])}),
             "settings": {"tree_root": "CascadeMemory", "module_root": ".", "exclude": EXCLUDE, "compiled": COMPILED}}
    return {"moves.json": moves, "layout.json": layout, "sigma.json": sigma, "report.json": report}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--plan", default="/home/user/wt/org/plan.json")
    ap.add_argument("--overrides", default=str(HERE / "overrides.json"))
    ap.add_argument("--dump", default="/home/user/wt/base/.work/consolidation/dump")
    ap.add_argument("--repo", default=str(tree.REPO))
    ap.add_argument("--out", default=str(HERE / "out"))
    a = ap.parse_args(argv)
    out = pathlib.Path(a.out)
    docs = build(a.plan, a.dump, a.repo, a.overrides)
    index = json.loads((pathlib.Path(a.dump) / "INDEX.json").read_text(encoding="utf-8"))
    inputs = {"plan": a.plan, "plan_sha256": tree.digest_obj(json.loads(pathlib.Path(a.plan).read_text("utf-8"))),
              "overrides_sha256": tree.digest_obj(json.loads(pathlib.Path(a.overrides).read_text("utf-8"))),
              "dump": a.dump, "dump_checkout": (index.get("build") or {}).get("checkout"),
              "dump_schema": index.get("schema"), "tool": index.get("tool")}
    out.mkdir(parents=True, exist_ok=True)
    for name, doc in docs.items():
        doc["inputs"] = inputs
        (out / name).write_text(json.dumps(doc, indent=1, sort_keys=True, ensure_ascii=False) + "\n", encoding="utf-8")
    rep = docs["report.json"]
    print(json.dumps(rep["counts"], indent=1, ensure_ascii=False))
    print("final names:", rep["final_names"]["verdict"], rep["final_names"]["by_kind"])
    print("plan findings:", json.dumps({k: len(v) for k, v in rep["plan"].items() if v}, indent=1, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
