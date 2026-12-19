#!/usr/bin/env python3
"""The ownership audit (CE-38): declarations somebody wrote that the earlier reader took for generated ones.

    ownership.py audit [--dump DIR] [--old-dump DIR] [--before-tree DIR] [--before-label REV] [--out PREFIX]

Until facts version 2, Dump.lean called a declaration *auxiliary* when its last name component was on a list of
suffixes Lean uses (`inst`, `elim`, `inj`, `ofNat`, `induct`, …) and the prefix was a constant, when the name was
an internal one (`_…`), or when it had no declaration range.  An auxiliary was folded into its "parent": it left
the account, took no part in a family of its own, and went wherever its parent went.  An authored `Slot.inst`
was taken for a child of `Slot` in this way (CE-36).

The audit has two parts.

1. *In the tree now* (`--dump`, read with facts version 2): every row that the earlier rule calls auxiliary
   and that `own` calls `authored` (a range of its own outside any other declaration).  The earlier rule is
   recomputed from the row (`old_rule`); with `--old-dump` (a dump of the same build by the earlier reader) the
   recomputation is checked against what that reader wrote.  For each row: its old parent, whether its canonical
   digest is shared with another written declaration (a verified duplicate of it exists), and what would keep
   its contribution apart if the parent were merged away.
2. *Deleted since the baseline* (`--before-tree`: the tree's Lean sources at the baseline's commit, read as
   text): declarations written there under a name the earlier rule calls auxiliary, that are no longer declared
   in the tree now.  Each is joined with `mapping.json` and the ledger: a deletion with an entry of its own was
   decided; one without was carried off with its parent.  A deleted declaration is a *verified duplicate* when
   its parent's ledger entry names a survivor, the survivor has the same child now, and the child's source text
   is the same up to the namespace (`source`); otherwise it is a *candidate*: a possible unintended loss that
   needs a look.  No digest of a deleted declaration exists without a build of the baseline, so part 2's
   verification is by source text, and says so.

Writes PREFIX.json and PREFIX.md (default `ownership` beside this file: `OWNERSHIP.json`, `OWNERSHIP.md`).
Standard library only; no git, no network: the before-tree is a directory the caller provides.
"""
import argparse
import collections
import json
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import tree  # noqa: E402

SCHEMA = "CASCADE-CONSOLIDATION-OWNERSHIP-1"
PRIVATE = re.compile(r"^_private\..*?\.0\.")

# the earlier reader's list (Dump.lean before facts version 2), kept here only to recompute its verdict
OLD_SUFFIXES = {"rec", "recOn", "casesOn", "below", "brecOn", "binductionOn", "ibelow", "noConfusion",
                "noConfusionType", "sizeOf_spec", "injEq", "inj", "ctorIdx", "toCtorIdx", "ofNat", "ctorElim",
                "ctorElimType", "elim", "induct", "induct_unfolding", "fun_cases", "fun_cases_unfolding",
                "mutual_induct", "congr_simp", "hcongr", "eq_def", "eq_unfold", "inst", "ndrec", "ndrecOn"}
OLD_PREFIXES = ("sizeOf_spec", "hcongr_", "ctorElim", "noConfusion")
OLD_RECORDS = {"aux_recursor", "no_confusion", "matcher", "recursor"}
INTERNAL = re.compile(r"^(_|match_\d+$|proof_\d+$|eq_\d+$)")


def split_name(n):
    """Components of a Lean name as the dump prints it (`«…»` escapes kept whole)."""
    out, cur, depth = [], "", 0
    for ch in n:
        if ch == "«":
            depth += 1
        elif ch == "»":
            depth -= 1
        if ch == "." and depth == 0:
            out.append(cur); cur = ""
        else:
            cur += ch
    out.append(cur)
    return out


def internal(n):
    return any(INTERNAL.match(c.strip("«»")) for c in split_name(PRIVATE.sub("", n)))


def suffix_hit(n):
    parts = split_name(PRIVATE.sub("", n))
    if len(parts) < 2:
        return None
    s = parts[-1]
    if s in OLD_SUFFIXES or s.startswith(OLD_PREFIXES):
        return s
    return None


def old_rule(d, known):
    """The earlier reader's `auxiliary`, recomputed from a facts-v2 row; `known` holds every constant name."""
    own = d.get("own") or {}
    if internal(d["name"]) or OLD_RECORDS & set(own.get("by", ())) or d["kind"] == "recursor":
        return True
    s = suffix_hit(d["name"])
    if s:
        user = PRIVATE.sub("", d["name"])
        prefix = user[: -(len(s) + 1)]
        if prefix in known or (d.get("private") and d["name"][: -(len(s) + 1)] in known):
            return True
    return d.get("range") is None and d["kind"] != "constructor"


def old_parent(name, known):
    """The earlier reader's parent: the nearest prefix that is a constant and no internal name."""
    parts = split_name(PRIVATE.sub("", name))
    for k in range(len(parts) - 1, 0, -1):
        p = ".".join(parts[:k])
        if p in known and not internal(p):
            return p
    return None


# -- part 1: the tree now

def load_rows(dump):
    dump = pathlib.Path(dump)
    index = json.loads((dump / "INDEX.json").read_text())
    rows = []
    for uid, u in sorted(index["units"].items()):
        if u.get("state") != "ok":
            continue
        with open(dump / u["dump"], encoding="utf-8") as f:
            for line in f:
                d = json.loads(line)
                d["unit_id"] = uid
                d["tier"] = u.get("tier") or uid.split(":")[0]
                d["file"] = u.get("file")
                rows.append(d)
    ext = set()
    p = dump / "externals.jsonl"
    if p.is_file():
        with open(p, encoding="utf-8") as f:
            ext = {json.loads(line)["name"] for line in f if line.strip()}
    return index, rows, ext


def part_now(dump, old_dump):
    import families
    index, rows, ext = load_rows(dump)
    if not rows or "own" not in rows[0]:
        raise SystemExit(f"{dump} was not read with facts version 2 (no `own`): run finder.py dump first")
    known = {PRIVATE.sub("", d["name"]) for d in rows} | {d["name"] for d in rows} | ext
    an = families.Analysis(dump)
    D = an.pop.decls
    by_name = {}
    for d in rows:
        by_name.setdefault(d["name"], d)
    by_i = {}
    for d in D:
        by_i.setdefault(d["name"], d)
    # written declarations by canonical digest: the survivors a row may be a duplicate of
    by_dig = collections.defaultdict(list)
    for d in D:
        if an.top(d) and an.pop.tier[d["unit"]] != "maintained":
            by_dig[an.B.dig[d["i"]]].append(d["name"])
    old = {}
    if old_dump:
        _, orows, _ = load_rows(old_dump)
        old = {d["name"]: d for d in orows}
    agree = collections.Counter()
    differs = []
    kinds = collections.Counter()
    found = []
    for d in rows:
        kinds[(d["tier"], d["own"]["kind"])] += 1
        was = old_rule(d, known)
        if old:
            o = old.get(d["name"])
            if o is not None:
                agree["same" if o["auxiliary"] == was else "differs"] += 1
                if o["auxiliary"] != was:
                    differs.append({"name": d["name"], "earlier_reader": o["auxiliary"], "recomputed": was})
                was = o["auxiliary"]
        if not (was and d["own"]["kind"] == "authored"):
            continue
        a = by_i.get(d["name"])
        dig = an.B.dig[a["i"]] if a else None
        twins = sorted(n for n in by_dig.get(dig, ()) if n != d["name"]) if dig else []
        parent = (old.get(d["name"]) or {}).get("parent") if old else old_parent(d["name"], known)
        parent_now = parent in known if parent else None
        # a `macro_rules`, `elab_rules` or notation command's implementation: its source is the command
        command = internal(d["name"]) and "_aux_" in d["name"]
        found.append({
            "name": d["name"], "file": d["file"], "tier": d["tier"], "kind": d["kind"], "range": d["range"],
            "why_old_rule": ("suffix:" + suffix_hit(d["name"])) if suffix_hit(d["name"])
                            else ("internal_name" if internal(d["name"]) else "other"),
            "old_parent": parent, "old_parent_declared": parent_now, "own": d["own"], "digest": dig,
            "same_digest_as": twins,
            "status": "verified_duplicate" if twins else ("command_generated" if command else "authored_unique"),
            "preserve": ("its content also stands as " + ", ".join(twins[:3]) + "; nothing to restore")
                        if twins else
                        "it is the command's own output and goes with the command; nothing to do" if command else
                        ("keep it as a declaration of its own: with facts v2 it is a family member in its own "
                         "right and is no longer moved or deleted with `" + str(parent) + "`"),
        })
    found.sort(key=lambda r: (r["tier"], r["file"] or "", r["name"]))
    summary = {
        "rows": len(rows),
        "own": {f"{t}:{k}": n for (t, k), n in sorted(kinds.items())},
        "old_rule_check": dict(agree) if old else None,
        "old_rule_differs": differs[:20],
        "authored_taken_for_generated": len(found),
        "by_tier": dict(collections.Counter(r["tier"] for r in found)),
        "verified_duplicates": sum(r["status"] == "verified_duplicate" for r in found),
        "unique": sum(r["status"] == "authored_unique" for r in found),
        "command_generated": sum(r["status"] == "command_generated" for r in found),
    }
    return index, summary, found, known, by_name


# -- part 2: deleted since the baseline

DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial|unsafe|nonrec)\s+)*"
                  r"(def|theorem|lemma|abbrev|instance|structure|inductive|class\s+inductive|class|opaque|axiom)"
                  r"\s+(.*)$")
NS = re.compile(r"^\s*namespace\s+(\S+)")
SECTION = re.compile(r"^\s*(?:noncomputable\s+)?section\b\s*(\S*)")
END = re.compile(r"^\s*end\b\s*(\S*)")


def strip_comments(text):
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and text.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1; continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        out.append(text[i]); i += 1
    return "".join(out)


def parse_decls(text):
    """(full name, line, header and body text) of each declaration written in a Lean file, by namespace."""
    lines = strip_comments(text).split("\n")
    stack, out = [], []
    starts = []
    for k, ln in enumerate(lines):
        m = NS.match(ln)
        if m:
            stack.append(("ns", m.group(1).split("."))); continue
        m = SECTION.match(ln)
        if m and not DECL.match(ln):
            stack.append(("sec", [])); continue
        m = END.match(ln)
        if m and not ln.strip().startswith("end_"):
            if stack:
                stack.pop()
            continue
        m = DECL.match(ln)
        if not m:
            continue
        kw, rest = m.group(1), m.group(2).strip()
        if kw == "instance":
            rest = re.sub(r"^\(priority\s*:=\s*[^)]*\)\s*", "", rest)
            if not rest or rest[0] in ":[({⦃":
                continue
        tok = re.match(r"[^\s:({\[⦃]+", rest)
        if not tok:
            continue
        name = tok.group(0)
        ns = [c for kind, cs in stack if kind == "ns" for c in cs]
        full = name[len("_root_."):] if name.startswith("_root_.") else ".".join(ns + [name])
        starts.append((k, full))
    for j, (k, full) in enumerate(starts):
        end = starts[j + 1][0] if j + 1 < len(starts) else len(lines)
        body = "\n".join(lines[k:end])
        out.append((full, k + 1, body))
    return out


def norm_body(body, full):
    """The declaration's text with whitespace collapsed and its own namespace taken off its name."""
    tail = split_name(full)
    text = " ".join(body.split())
    return text, tail


def deletion_records(ledger_dir, mapping_path):
    """name -> [(source, survivor)] for every deletion with an entry; and every string the ledger mentions."""
    entries = collections.defaultdict(list)
    mentioned = set()

    def walk(x):
        if isinstance(x, str):
            mentioned.add(x)
        elif isinstance(x, list):
            for y in x:
                walk(y)
        elif isinstance(x, dict):
            for y in x.values():
                walk(y)

    for f in sorted(pathlib.Path(ledger_dir).glob("*.json")):
        doc = json.loads(f.read_text())
        walk(doc)
        for e in doc.get("entries", []) if isinstance(doc, dict) else []:
            surv = e.get("survivor")
            surv = surv.get("name") if isinstance(surv, dict) else surv
            for x in e.get("deleted") or []:
                n = x.get("name") if isinstance(x, dict) else x
                if isinstance(n, str):
                    entries[n].append((f"ledger/{f.name}", surv))
    if pathlib.Path(mapping_path).is_file():
        for e in json.loads(pathlib.Path(mapping_path).read_text()):
            entries[e["old"]].append(("mapping.json:" + e["ledger"], e["survivor"]))
            walk(e)
    return entries, mentioned


def part_deleted(before_tree, now_names, known_now, by_name_now, tree_root_now):
    entries, mentioned = deletion_records(HERE / "ledger", HERE / "mapping.json")
    before = {}
    files = sorted(pathlib.Path(before_tree).rglob("*.lean"))
    for p in files:
        rel = p.relative_to(before_tree).as_posix()
        for full, line, body in parse_decls(p.read_text(encoding="utf-8", errors="replace")):
            before.setdefault(full, (rel, line, body))
    known_before = set(before) | known_now
    written_now = set()
    root_now = pathlib.Path(tree_root_now) / tree.TREE_PREFIX
    for p in sorted(root_now.rglob("*.lean")) if root_now.is_dir() else []:
        written_now.update(full for full, _, _ in parse_decls(p.read_text(encoding="utf-8", errors="replace")))
    out, not_fired, unbuilt = [], 0, 0
    for full, (rel, line, body) in sorted(before.items()):
        s = suffix_hit(full)
        why = ("suffix:" + s) if s else ("internal_name" if internal(full) else None)
        if not why:
            continue
        parent = old_parent(full, known_before)
        if s and not internal(full) and full[: -(len(s) + 1)] not in known_before:
            not_fired += 1                                     # the prefix is no constant: the rule did not fire
            continue
        if full in now_names:
            continue                                           # still declared: part 1 covers it
        if full in written_now:
            unbuilt += 1                                       # still written, in a file the build did not reach
            continue
        own_entry = entries.get(full, [])
        parent_entry = entries.get(parent, []) if parent else []
        rec = {"name": full, "file": rel, "line": line, "why_old_rule": why, "old_parent": parent,
               "parent_declared_now": parent in now_names if parent else None,
               "own_entry": [{"source": a, "survivor": b} for a, b in own_entry],
               "mentioned_in_ledger": full in mentioned,
               "parent_entry": [{"source": a, "survivor": b} for a, b in parent_entry]}
        if own_entry:
            rec["status"] = "deleted_with_entry"
            rec["preserve"] = "decided by its own entry"
        else:
            # the child the survivor of its parent has now
            verified = None
            for _, surv in parent_entry:
                if not surv or not parent:
                    continue
                cand = surv + full[len(parent):]
                d = by_name_now.get(cand)
                if d is None:
                    continue
                text_now = source_of(tree_root_now, d)
                if text_now is None:
                    continue
                if same_text(body, full, text_now, cand):
                    verified = cand
                    break
                rec.setdefault("survivor_child_differs", []).append(cand)
            if verified:
                rec["status"] = "verified_duplicate"
                rec["verification"] = "source"
                rec["same_as"] = verified
                rec["preserve"] = (f"nothing lost: `{verified}` is the same text under the survivor; record the "
                                   "deletion with an entry of its own")
            else:
                rec["status"] = "candidate"
                rec["preserve"] = ("restore it (from the baseline commit) as a declaration of its own, or record "
                                   "why its parent's survivor already covers it")
        out.append(rec)
    summary = {"declarations_before": len(before), "files_before": len(files),
               "suffix_names_rule_did_not_fire": not_fired,
               "still_written_not_built": unbuilt,
               "deleted_old_rule_victims": len(out),
               "with_own_entry": sum(r["status"] == "deleted_with_entry" for r in out),
               "verified_duplicates": sum(r["status"] == "verified_duplicate" for r in out),
               "candidates": sum(r["status"] == "candidate" for r in out)}
    return summary, out


def source_of(root, d):
    """The source text of a dumped declaration, from its file and range."""
    rel, rg = d.get("file") if isinstance(d.get("file"), str) else None, d.get("range")
    if not rel or not rg:
        return None
    p = pathlib.Path(root) / rel
    if not p.is_file():
        p = tree.REPO / rel
    if not p.is_file():
        return None
    lines = p.read_text(encoding="utf-8", errors="replace").split("\n")
    return "\n".join(lines[rg[0] - 1: rg[1]])


def same_text(body_before, name_before, text_now, name_now):
    """Equal up to whitespace, comments, and the two names' namespaces (each written by its last components)."""
    a = " ".join(strip_comments(body_before).split())
    b = " ".join(strip_comments(text_now).split())
    ta, tb = split_name(name_before), split_name(name_now)
    k = 0
    while k < min(len(ta), len(tb)) and ta[-1 - k] == tb[-1 - k]:
        k += 1
    # each is written by some suffix of its full name: the longest shared one found in both texts
    for j in range(k, 0, -1):
        short = ".".join(ta[-j:])
        ia, ib = a.find(short), b.find(short)
        if ia >= 0 and ib >= 0:
            return a[ia:].rstrip() == b[ib:].rstrip()
    return False


def write_md(path, doc):
    s1, s2 = doc["now"]["summary"], (doc.get("deleted") or {}).get("summary")
    L = ["# Ownership audit", "",
         f"Generated by `ownership.py audit` ({SCHEMA}). Facts-v2 dump: tool `{doc['inputs']['tool']}`, "
         f"build of checkout `{(doc['inputs']['build'] or {}).get('checkout')}` on foundation "
         f"`{((doc['inputs']['build'] or {}).get('foundation') or {}).get('build_id')}`. "
         f"Baseline tree: `{doc['inputs'].get('before_label')}`.", "",
         "## 1. In the tree now: written declarations the earlier reader took for generated", "",
         f"{s1['authored_taken_for_generated']} rows of {s1['rows']} (by tier: {s1['by_tier']}): "
         f"{s1['verified_duplicates']} verified duplicates (canonical digest shared with another written "
         f"declaration), {s1['unique']} unique. Earlier rule recomputed; check against the earlier reader's dump: "
         f"{s1['old_rule_check']}.", "",
         "| Name | File | Why | Old parent | Status | Same digest as |", "|---|---|---|---|---|---|"]
    for r in doc["now"]["rows"]:
        L.append(f"| `{r['name']}` | {r['file']} | {r['why_old_rule']} | `{r['old_parent']}` | {r['status']} | "
                 + ", ".join(f"`{t}`" for t in r["same_digest_as"][:3]) + " |")
    if s2:
        L += ["", "## 2. Deleted since the baseline", "",
              f"{s2['deleted_old_rule_victims']} declarations written at the baseline under a name the earlier rule "
              f"calls auxiliary are no longer declared: {s2['with_own_entry']} with an entry of their own, "
              f"{s2['verified_duplicates']} verified duplicates (by source text under the parent's survivor), "
              f"{s2['candidates']} candidates.", "",
              "| Name | File at baseline | Why | Old parent | Status | Same as / note |", "|---|---|---|---|---|---|"]
        for r in doc["deleted"]["rows"]:
            note = r.get("same_as") or ", ".join(r.get("survivor_child_differs", [])) or \
                ("; ".join(e["source"] for e in r["own_entry"]) if r["own_entry"] else "")
            L.append(f"| `{r['name']}` | {r['file']}:{r['line']} | {r['why_old_rule']} | `{r['old_parent']}` | "
                     f"{r['status']} | {note} |")
    L += ["", "What would preserve each row's contribution is in `preserve` in the JSON.", ""]
    path.write_text("\n".join(L), encoding="utf-8")


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    a = sub.add_parser("audit")
    a.add_argument("--dump", default=None, help="facts-v2 dump (default: the data directory's)")
    a.add_argument("--old-dump", help="the same build read by the earlier reader, to check the recomputed rule")
    a.add_argument("--before-tree", help="the tree's Lean sources at the baseline commit")
    a.add_argument("--before-label", help="what --before-tree is (e.g. its commit)")
    a.add_argument("--tree-now", default=str(tree.REPO), help="checkout the dump's file paths are relative to")
    a.add_argument("--out", default=str(HERE / "OWNERSHIP"), help="output prefix (.json and .md are added)")
    args = ap.parse_args(argv)
    import finder
    dump = pathlib.Path(args.dump or finder.DUMP)
    index, s1, rows1, known, by_name = part_now(dump, args.old_dump)
    doc = {"schema": SCHEMA,
           "inputs": {"dump": "facts v2", "tool": index.get("tool"), "build": index.get("build"),
                      "dump_schema": index.get("schema"), "old_dump": bool(args.old_dump),
                      "before_label": args.before_label},
           "now": {"summary": s1, "rows": rows1}}
    if args.before_tree:
        s2, rows2 = part_deleted(args.before_tree, set(by_name) | {PRIVATE.sub("", n) for n in by_name}, known,
                                 {PRIVATE.sub("", n): d for n, d in by_name.items()}, args.tree_now)
        doc["deleted"] = {"summary": s2, "rows": rows2}
    out = pathlib.Path(args.out)
    tree.write_json(out.with_suffix(".json"), doc)
    write_md(out.with_suffix(".md"), doc)
    print(json.dumps({"now": s1, "deleted": doc.get("deleted", {}).get("summary")}, indent=1))


if __name__ == "__main__":
    sys.exit(main())
