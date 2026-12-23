#!/usr/bin/env python3
"""What a change does to the mathematics that is already there, and whether it may be integrated (DESIGN §14; CE-39.10).

    assess.py judge --a FACTS --b FACTS [--ledger-a DIR] [--ledger-b DIR] [--cited FILE | --cited-url URL] [--out DIR]
    assess.py pair --base COMMIT [--data DIR] [--cited-url URL] [--out DIR] [--summary FILE]
                    build and read both revisions here (Lean), then judge; for a pull request: --base its merge-base
    assess.py published --dump DIR --out DIR --revision COMMIT [--previous DIR]
                    what the server's refresh publishes with each corpus edition: this reading, the comparison with
                    the reading before it, and the comparison with the last adopted edition
    assess.py plan --base COMMIT [--reader]
                    whether the change could alter any mathematics: `needs=true|false`, without Lean
    assess.py remove NAME [NAME ...] --reason KIND [--by NAME ...] [--commission ID]
                    record that a declaration is meant to go, in ledger/removals.json

`compare.py` says what became of every declaration.  This says what follows from that.  A FACTS is a dump directory or
the one file `compare.py pack` makes.  A ledger DIR is a `ledger/`; the entries B has and A does not are the migration
evidence between the two.

Refused (exit 1):
  - a file that compiled at A and is still there does not compile at B;
  - a declaration something outside the corpus cites (a review, a Library record, a bank application, a Lab
    instrument) is gone, or has another name, with no ledger entry saying so.  When it cannot be learned whether a
    vanished declaration is cited, that is refused too;
  - the comparison of the change itself is unresolved;
  - until the edition arrangements are activated, an M2 or M3 change to a declaration of the adopted release;
  - an axiom outside propext, Classical.choice and Quot.sound.
Everything else is shown and does not block: other M2 and M3 changes, new permitted axioms, computability, attributes,
reused names, names that vanished uncited, and the residual questions.

A residual question is what the comparison could not settle, with the kind of expertise it asks for.  Its key is the
declarations and the digest of the evidence, so the same question on unchanged evidence keeps its key.  It is reported,
never answered here, and nothing is settled because nobody looked."""
import argparse
import gzip
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import time
import urllib.request

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import compare as C  # noqa: E402

SCHEMA = "CASCADE-ASSESSMENT-1"
CAP = 12
PACKET = 12                               # declarations a question's packet spells out
REMOVALS = "removals.json"


# ---------------------------------------------------------------- the evidence between two revisions

def ledger(directory):
    """Every ledger entry in a `ledger/`: (key, entry), the relocations in order and the merge ledgers by file."""
    d = pathlib.Path(directory)
    out = []
    path = d / "relocations.jsonl"
    if path.is_file():
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.strip():
                e = json.loads(line)
                out.append((e.get("id") or C.digest_obj(e)[:16], [e]))
    for p in sorted(d.glob("*.json"), key=C._legacy_phase):
        doc = json.loads(p.read_text(encoding="utf-8"))
        if p.name == REMOVALS:
            for r in doc["removals"]:
                out.append((C.digest_obj(r)[:16], [C.ledger_entry("remove", None, None, removals=[
                    {"name": n, "reason": r["reason"]} for n in r["names"]], authority=r.get("authority"))]))
        elif isinstance(doc, dict) and (str(doc.get("schema", "")).startswith("CASCADE-CONSOLIDATION-LEDGER")
                                        or isinstance(doc.get("entries"), list)):
            out.append((p.name + ":" + C.file_sha(p), C.legacy_entries([(p.stem, doc)])))
    return out


def evidence_between(a, b):
    if b is None:
        return []
    had = {k for k, _ in ledger(a)} if a else set()
    return [e for k, es in ledger(b) if k not in had for e in es]


# ---------------------------------------------------------------- who cites what

def registry_cites(repo):
    """The declarations the Laboratory's instruments cite, read from the registry's syntax."""
    import ast
    p = pathlib.Path(repo) / "CascadeLab/cascadelab/registry.py"
    out = set()
    if p.is_file():
        for node in ast.walk(ast.parse(p.read_text(encoding="utf-8"))):
            if isinstance(node, ast.Dict):
                for k, v in zip(node.keys, node.values):
                    if isinstance(k, ast.Constant) and k.value == "declarations" and isinstance(v, ast.List):
                        out.update(x.value for x in v.elts if isinstance(x, ast.Constant) and isinstance(x.value, str))
    return out


def cited_by(names, repo=None, url=None, known=None):
    """({name: [where]}, why it could not all be learned).  `known`: a mapping already in hand (the server has it)."""
    names = sorted(set(names))
    got = {n: ["a Laboratory instrument"] for n in registry_cites(repo or C.HERE.parents[1]) & set(names)}
    if not names:
        return got, None
    if known is not None:
        for n in names:
            got.setdefault(n, []).extend(known.get(n) or ())
        return {n: w for n, w in got.items() if w}, None
    if not url:
        return got, "nothing here can say what the server's records cite"
    try:
        for i in range(0, len(names), 500):
            req = urllib.request.Request(url, data=json.dumps({"names": names[i:i + 500]}).encode(),
                                         headers={"Content-Type": "application/json"}, method="POST")
            with urllib.request.urlopen(req, timeout=60) as r:
                for n in json.load(r)["cited"]:
                    got.setdefault(n, []).append("a record of the server")
    except Exception as e:  # noqa: BLE001 — not knowing is an answer of its own here
        return got, f"the server could not say what its records cite ({type(e).__name__})"
    return got, None


# ---------------------------------------------------------------- the judgment

def questions(res, a, b):
    """The unresolved declarations grouped by what is in the way, each group one question with its packet."""
    groups = {}
    for r in res.get("records") or ():
        if r["status"] != "unresolved" or r.get("artifact"):
            continue
        reason = r["reason"]
        kind = reason["kind"]
        detail = {k: v for k, v in reason.items() if k not in ("kind", "via_parent")}
        # one failed module is one question, however many declarations it held; so is one unavailable dependency
        shared = kind in ("build_failed", "extraction_failed", "dependency_unavailable")
        key = (kind, json.dumps(detail, sort_keys=True, default=str)) if shared else (kind, r["module"], r["name"])
        groups.setdefault(key, (kind, detail, []))[2].append(r)
    out = []
    for kind, detail, rows in groups.values():
        rows.sort(key=lambda r: r["name"])
        ends = []
        for r in rows:
            da = next((a.decls[i] for i in a.by_name.get(r["name"], ()) if a.decls[i]["module"] == r["module"]), {})
            new = (r.get("target") or {}).get("name")
            db = [b.decls[i] for i in b.by_name.get(new or r["name"], ())]
            ends.append([[da.get(k) for k in ("td", "vd", "tc")], sorted([d["name"], d.get("td"), d.get("vd")] for d in db)])
        text, who = C.REASONS[kind]
        q = {"kind": kind, "asks": who, "what": text, "declarations": [r["name"] for r in rows][:PACKET], "count": len(rows),
             "modules": sorted({r["module"] for r in rows})[:PACKET], "evidence": json.loads(json.dumps(detail, default=str)),
             "successors": sorted({(r.get("target") or {}).get("name") for r in rows if r.get("target")})[:PACKET]}
        q["evidence_digest"] = C.digest_obj([detail if kind not in ("build_failed", "extraction_failed") else
                                             [detail.get("module"), detail.get("diagnostic")], ends])[:16]
        q["key"] = C.digest_obj([kind, sorted(r["name"] for r in rows), q["evidence_digest"]])[:16]
        out.append(q)
    return sorted(out, key=lambda q: (q["kind"], -q["count"], q["key"]))


def judge(a, b, evidence=(), cited=None, activated=False, historical=lambda module: False, config=None):
    """The assessment of revision `b` against `a`.  `cited(names)` answers as `cited_by` does."""
    a, b = C.as_facts(a), C.as_facts(b)
    cfg = dict(config or {})
    # material kept as history that compiles on neither side takes nothing from the comparison
    if a.failures and all(historical(m) and m in b.failures for m in a.failures):
        cfg["allow_missing_facts"] = [*cfg.get("allow_missing_facts", ()), "unread_modules"]
    res = C.compare(a, b, list(evidence), cfg)
    doc = {"schema": SCHEMA, "execution": res["execution"], "inputs": res["inputs"]}
    if res["execution"]["status"] != "completed":
        doc.update(refused=[{"why": "the comparison did not run: " + str(res["execution"].get("reason"))}], questions=[],
                   verdict="could not run")
        return doc, res
    f, recs = res["finding"], res["records"]
    refused, shown = [], []

    def names(rows):
        ns = sorted(r["name"] for r in rows)
        return {"count": len(ns), "names": ns[:CAP]}
    broken = sorted(m for m in b.failures if m not in a.failures)
    broken = [m for m in broken if any(d["module"] == m for d in a.decls) or m in a.imports]
    if broken:
        refused.append({"why": "compiled before and does not now", "count": len(broken), "names": broken[:CAP],
                        "first": (b.failures[broken[0]].get("diagnostic") or "")[:300]})
    gone = [r for r in recs if r.get("accounting") == "gap" and not r.get("artifact")]
    renamed = [r for r in recs if r.get("proposed") and not r.get("artifact") and r["status"] == "classified"]
    at_stake = {r["name"] for r in gone + renamed}
    who, unknown = cited(at_stake) if cited and at_stake else ({}, "nobody was asked" if at_stake else None)
    hit = [r for r in gone + renamed if who.get(r["name"])]
    if hit:
        refused.append({"why": "cited outside the corpus, and gone or renamed with no ledger entry", **names(hit),
                        "cited_by": {r["name"]: who[r["name"]] for r in hit[:CAP]},
                        "remedy": "make the rename with migrate (or relocate.py), record a declaration moved by hand with assess.py moved OLD=NEW --reason renamed, or record the removal: assess.py remove NAME --reason KIND --by OTHER"})
    elif unknown and at_stake:
        refused.append({"why": f"{len(at_stake)} name(s) vanished with no ledger entry, and whether anything cites them is not known: {unknown}",
                        **names(gone + renamed), "remedy": "record a rename or a move with assess.py moved OLD=NEW, so that whatever cites the old name is led to the new one; for a removal, run the check again when the server answers"})
    qs = questions(res, a, b)
    if qs:
        refused.append({"why": "the comparison of this change is unresolved", "count": sum(q["count"] for q in qs),
                        "questions": [q["key"] for q in qs][:CAP]})
    changed = [r for r in recs if r.get("class") in ("M2", "M3") and not r.get("artifact")]
    adopted = [r for r in changed if r["module"] in a.adopted]
    if adopted and not activated:
        refused.append({"why": "changes adopted mathematics outside a candidate (M2 or M3)", **names(adopted)})
    if f["nonstandard_axioms"]:
        refused.append({"why": "an axiom the corpus does not accept", "names": f["nonstandard_axioms"]})
    rest = [r for r in changed if r["module"] not in a.adopted and r not in gone]
    for why, rows in (("restated or strengthened (M2)", [r for r in rest if r["class"] == "M2"]),
                      ("changed (M3)", [r for r in rest if r["class"] == "M3" and r.get("accounting") != "intended_removal"]),
                      ("removed, as the ledger records", [r for r in rest if r.get("accounting") == "intended_removal"]),
                      ("gone, and cited by nothing outside the corpus", [r for r in gone if r not in hit] if not unknown else []),
                      ("renamed without a ledger entry (recognized by structure)", [r for r in renamed if r not in hit] if not unknown else [])):
        if rows:
            shown.append({"what": why, **names(rows)})
    for key, what in (("new_axioms", "newly rest on a permitted axiom"), ("attribute_changes", "attributes changed"),
                      ("computability_lost", "no longer computable"), ("evaluation_changed", "evaluate differently")):
        if f[key]["count"]:
            shown.append({"what": what, "count": f[key]["count"], "names": f[key]["names"][:CAP]})
    if f["reused_count"]:
        shown.append({"what": "names now used for something else", "count": f["reused_count"], "names": [r["name"] for r in f["reused"]][:CAP]})
    doc.update({"verdict": "refused" if refused else "may be integrated", "refused": refused, "shown": shown, "questions": qs,
                "classes": f["classes"], "additions": f["additions"]["count"], "version": f["version"],
                "coverage": {k: res["coverage"][k] for k in ("declarations_a", "declarations_b", "classified", "unresolved", "exclusions")},
                "sigma": f["sigma"], "upstream": [{k: u.get(k) for k in ("kind", "name", "class", "affected_count")} for u in f["upstream_changes"]][:CAP]})
    doc["key"] = C.digest_obj([res["inputs"]["key"], C.file_sha(__file__), sorted(who)])
    return doc, res


def text(doc):
    L = [f"assessment: {doc['verdict']}"]
    if "classes" in doc:
        c = doc["classes"]
        L.append(f"  {doc['coverage']['declarations_a']} declarations before: {c['M0']} unchanged, {c['M1']} moved or renamed with "
                 f"checked evidence, {c['M2']} restated, {c['M3']} changed or gone, {doc['coverage']['unresolved']} unresolved; "
                 f"{doc['additions']} new")
    for x in doc["refused"]:
        L.append(f"  REFUSED: {x['why']}" + (f" ({x['count']})" if x.get("count") else "") +
                 (": " + ", ".join(x["names"][:6]) if x.get("names") else ""))
        L += [f"    {k}: {x[k]}" for k in ("first", "remedy") if x.get(k)]
    for x in doc.get("shown", ()):
        L.append(f"  {x['what']}: {x['count']}: " + ", ".join(x["names"][:4]) + (" …" if x["count"] > 4 else ""))
    for q in doc["questions"][:CAP]:
        L.append(f"  question {q['key']} for the {q['asks']}: {q['what']} {', '.join(q['declarations'][:3])}"
                 + (f" and {q['count'] - 3} more" if q["count"] > 3 else ""))
    return "\n".join(L)


def published(dump, out, revision, previous=None):
    """`reading.json.gz` (what is compared of this revision), `ledger.json.gz` (the migration evidence it has),
    `since.json` (against the reading served before it, `previous`) and `edition.json` (against the last adopted
    edition: until the unifying edition that is the adopted release beneath the corpus)."""
    out = pathlib.Path(out)
    out.mkdir(parents=True, exist_ok=True)
    release = release_of((HERE.parents[1] / "VERSIONS.json").read_text(encoding="utf-8"))
    who = {"revision": revision, "release": release}
    C.pack(dump, out / "reading.json.gz", who)
    now = C.load_facts(out / "reading.json.gz")
    entries = ledger(HERE / "ledger")
    kept = json.dumps(entries, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
    (out / "ledger.json.gz").write_bytes(gzip.compress(kept, 5, mtime=0))      # no time in the file
    past = historical_module()
    said = {}
    if previous and (pathlib.Path(previous) / "reading.json.gz").is_file():
        before = C.load_facts(pathlib.Path(previous) / "reading.json.gz")
        had = {k for k, _ in json.loads(gzip.open(pathlib.Path(previous) / "ledger.json.gz", "rt", encoding="utf-8").read())}
        doc, res = judge(before, now, [e for k, es in entries if k not in had for e in es], historical=past,
                         activated=before.identity.get("release") != release)
        doc["records"] = [r for r in res.get("records") or () if r["status"] == "unresolved" or r.get("class") != "M0"][:2000]
        said["since"] = doc
    if now.adopted:
        base = C.Facts([dict(d) for d in now.decls if d["module"] in now.adopted],
                       None if now.externals is None else list(now.externals.values()),
                       identity={"release": release, "foundation": now.identity.get("foundation")},
                       imports={m: x for m, x in now.imports.items() if m in now.adopted}, slimmed=True)
        base.adopted = set(now.adopted)
        said["edition"] = judge(base, now, historical=past)[0]
        said["edition"]["edition"] = release
        said["edition"]["reads"] = ("The adopted release is read as the corpus stands on it. Until the unifying edition "
                                    "it is a separate, pinned source, so its own declarations cannot differ here; what "
                                    "the corpus adds is counted as additions.")
    for name, doc in said.items():
        doc["revision"] = revision
        if isinstance(doc.get("execution"), dict):
            doc["execution"].pop("seconds", None)          # an edition's records hold no times (refresh.py)
        (out / f"{name}.json").write_text(json.dumps(doc, ensure_ascii=False, indent=1, default=str) + "\n", encoding="utf-8")
        print(f"{name}: " + text(doc).replace("\n", " | ")[:280])


def historical_module():
    import integrity
    cfg = integrity.settings()
    return lambda m: bool(integrity.historical(m.replace("«", "").replace("»", "").replace(".", "/") + ".lean", cfg))


# ---------------------------------------------------------------- both revisions, read here

def read_revision(root, data, out, tools, jobs=None):
    """Build and read the tree under `root` with the tools in `tools`, and pack what is compared."""
    env = {**os.environ, "CASCADE_CONSOLIDATION_DATA": str(data)}
    here = pathlib.Path(root) / "CascadeMemory/consolidation"
    if here.resolve() != pathlib.Path(tools).resolve():
        # both sides are read by one reader, so a difference is never the reader's; the ledger stays the revision's own
        for p in pathlib.Path(tools).iterdir():
            if p.suffix in (".py", ".lean") or p.name == "settings.json":
                shutil.copyfile(p, here / p.name)
    for args, codes in ((["tree.py", "build", "-j", str(jobs or os.cpu_count() or 2), "--quiet"], (0, 1)), (["finder.py", "dump", "-j", str(jobs or 3)], (0,))):
        t0 = time.time()
        p = subprocess.run([sys.executable, "-I", "-B", str(here / args[0]), *args[1:]], cwd=root, env=env, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(f"  {args[0]} {args[1]}: exit {p.returncode}, {time.time() - t0:.0f}s", flush=True)
        if p.returncode not in codes:
            raise SystemExit(f"{args[0]} failed in {root}:\n" + p.stdout[-3000:])
    C.pack(pathlib.Path(data) / "dump", out)


def pair(base, data, url, out, repo, jobs=None):
    out.mkdir(parents=True, exist_ok=True)
    git = lambda *a: subprocess.run(["git", "-C", str(repo), *a], check=True, capture_output=True, text=True).stdout.strip()  # noqa: E731
    base = git("rev-parse", "--verify", base + "^{commit}")
    was, now = release_of(git("show", base + ":VERSIONS.json")), release_of((repo / "VERSIONS.json").read_text(encoding="utf-8"))
    if was != now:
        why = f"the adopted release changes ({was} → {now}); its comparison is the candidate's own (candidate.py), and adoption is the Owner's"
        return {"schema": SCHEMA, "verdict": "could not run", "refused": [{"why": why}], "questions": []}, {}
    a, b = out / f"base-{base[:12]}.json.gz", out / "head.json.gz"
    tree = out / "base-tree"
    if not tree.is_dir():
        git("worktree", "add", "--detach", str(tree), base)
    try:
        ledger_a = out / "base-ledger"
        shutil.rmtree(ledger_a, ignore_errors=True)
        shutil.copytree(tree / "CascadeMemory/consolidation/ledger", ledger_a)
        if not a.is_file():
            print(f"base {base[:12]}", flush=True)
            read_revision(tree, data, a, HERE, jobs)
        print("head", flush=True)
        read_revision(repo, data, b, HERE, jobs)
    finally:
        git("worktree", "remove", "--force", str(tree))
    return judge(a, b, evidence_between(ledger_a, HERE / "ledger"), lambda n: cited_by(n, repo, url), historical=historical_module())


def plan(base, repo, reader=False):
    """What in the change could alter the corpus as it is read, or what is checked over all of it: a Lean file, what
    is read as the corpus, the integrity checks' settings, or the release beneath it.  `reader`: count the reading tools too (their output is kept from one run to the next)."""
    names = subprocess.run(["git", "-C", str(repo), "diff", "--name-only", "--no-renames", base, "HEAD"], check=True,
                           capture_output=True, text=True).stdout.splitlines()
    tools = "CascadeMemory/consolidation/"
    return [n for n in names if n == "VERSIONS.json" or n in (tools + "settings.json", tools + "integrity.json",
                                                              tools + "foundation-plan.json", tools + "negative_controls.json",
                                                              "ci/commission-labels.json")
            or n.startswith("CascadeMemory/") and n.endswith(".lean") and not n.startswith(tools)
            or reader and n in (tools + "tree.py", tools + "finder.py", tools + "Dump.lean")]


REMOVED = ("duplicate", "replaced", "refuted", "consequence", "unused", "scaffolding")
MOVED = ("moved", "renamed", "split", "merged")


def because(kind, names):
    """Why a declaration went: a kind, with the declarations that take its place, refute it or prove it."""
    if any(not re.fullmatch(r"[^\s@{},*]{1,300}", n) for n in names):
        raise SystemExit("--by takes full names of declarations")
    if kind in ("duplicate", "replaced", "refuted", "consequence") and not names:
        raise SystemExit(f"--reason {kind} names the declarations with --by")
    return f"{kind}: {', '.join(names)}" if names else kind


def moved(pairs, reason, commission, path):
    """Record declarations moved from one existing module to another (or renamed) by hand.  The entry only says which
    is which; the comparison decides whether the statement is the same."""
    decls = []
    for x in pairs:
        old, eq, new = x.partition("=")
        if not (eq and old and new) or old == new:
            raise SystemExit(f"{x!r}: write OLD=NEW, two different full names")
        decls.append({"old": old, "new": new})
    e = C.ledger_entry("move", None, None, mapping={"declarations": decls, "modules": {}},
                       authority={"commission": commission} if commission else {}, evidence={"reason": reason})
    with open(path, "a", encoding="utf-8") as f:
        f.write(json.dumps(e, sort_keys=True, ensure_ascii=False) + "\n")
    return e


def release_of(text_):
    return json.loads(text_)["cascade"]["active_release"]


def write(doc, res, out):
    out.mkdir(parents=True, exist_ok=True)
    (out / "assessment.json").write_text(json.dumps(doc, indent=1, ensure_ascii=False, default=str) + "\n", encoding="utf-8")
    if res.get("records") is not None:
        C.write_out(res, out / "comparison")


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    j = sub.add_parser("judge")
    j.add_argument("--a", required=True); j.add_argument("--b", required=True)
    j.add_argument("--ledger-a"); j.add_argument("--ledger-b"); j.add_argument("--cited")
    p = sub.add_parser("pair")
    p.add_argument("--base", required=True)
    p.add_argument("--data", type=pathlib.Path, default=None)
    p.add_argument("--summary", type=pathlib.Path)
    p.add_argument("-j", type=int, help="processes at once (default: every core to build, 3 to read)")
    for q in (j, p):
        q.add_argument("--cited-url"); q.add_argument("--out", type=pathlib.Path); q.add_argument("--json", action="store_true")
    q = sub.add_parser("published")
    for name in ("--dump", "--out", "--revision"):
        q.add_argument(name, required=True)
    q.add_argument("--previous")
    q = sub.add_parser("plan")
    q.add_argument("--base", required=True); q.add_argument("--reader", action="store_true")
    r = sub.add_parser("remove")
    r.add_argument("names", nargs="+"); r.add_argument("--reason", required=True, choices=REMOVED); r.add_argument("--by", nargs="+", default=[], metavar="NAME", help="the declarations it rests on"); r.add_argument("--commission")
    m = sub.add_parser("moved", help="record declarations moved or renamed by hand")
    m.add_argument("pairs", nargs="+", metavar="OLD=NEW"); m.add_argument("--reason", required=True, choices=MOVED); m.add_argument("--commission")
    a = ap.parse_args(argv)
    if a.cmd == "moved":
        e = moved(a.pairs, a.reason, a.commission, HERE / "ledger" / "relocations.jsonl")
        print(f"recorded {len(e['mapping']['declarations'])} declaration(s) as {e['id']}; the comparison checks that each is the same")
        return 0
    if a.cmd == "remove":
        path = HERE / "ledger" / REMOVALS
        doc = json.loads(path.read_text(encoding="utf-8")) if path.is_file() else {"schema": "CASCADE-REMOVALS-1", "removals": []}
        doc["removals"].append({"names": sorted(set(a.names)), "reason": because(a.reason, a.by),
                                **({"authority": {"commission": a.commission}} if a.commission else {})})
        path.write_text(json.dumps(doc, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
        print(f"recorded {len(set(a.names))} removal(s) in {path}")
        return 0
    if a.cmd == "published":
        published(a.dump, a.out, a.revision, a.previous)
        return 0
    if a.cmd == "plan":
        import tree
        hits = plan(a.base, tree.REPO, a.reader)
        print(f"needs={'true' if hits else 'false'}")
        print("".join(f"  {h}\n" for h in hits[:20]) or "nothing that is read as the corpus changes", file=sys.stderr)
        return 0
    if a.cmd == "judge":
        known = json.loads(pathlib.Path(a.cited).read_text(encoding="utf-8")) if a.cited else None
        doc, res = judge(a.a, a.b, evidence_between(a.ledger_a, a.ledger_b), lambda n: cited_by(n, None, a.cited_url, known),
                         historical=historical_module())
    else:
        import tree
        out = a.out or tree.DATA / "assess"
        doc, res = pair(a.base, a.data or tree.DATA, a.cited_url, out.resolve(), tree.REPO, a.j)
    if a.out:
        write(doc, res, a.out)
    print(json.dumps(doc, indent=1, ensure_ascii=False, default=str) if a.json else text(doc))
    if getattr(a, "summary", None):
        with open(a.summary, "a", encoding="utf-8") as f:
            f.write("### Comparison with the merge base\n\n```\n" + text(doc) + "\n```\n")
    return {"may be integrated": 0, "refused": 1}.get(doc["verdict"], 2)


if __name__ == "__main__":
    sys.exit(main())
