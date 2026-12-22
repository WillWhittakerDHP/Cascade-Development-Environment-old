#!/usr/bin/env python3
"""Conversion of the inherited store, mechanical stages (CE-40; DESIGN §12, stages 8 and 9). No model call.

    convert.py stage8 --snapshot ID --resolver TABLE [--out DIR]   what each citation is now; exposure; the blocks
    convert.py group  --snapshot ID --resolver TABLE --facts FILE  families, and batches read together
    convert.py returns --snapshot ID --resolver TABLE --returns DIR  the historical returns, as a source
    convert.py index  --facts FILE --out DIR                       the present declarations, as the readers search them
    convert.py check  BATCH RESULT --names FILE --ids FILE         refuse a batch result that leaves a part out
    convert.py tally  --snapshot ID --results DIR ...              coverage of the whole population

Stage 8 separates what a citation can establish. `identity` needs four things at once: the pinned source is read,
the declaration is in it, its text and the text of every definition it rests on are those of the version that
entered the corpus population (or it is adopted), and the shared resolver follows that version by verified evidence
to a present declaration. Anything less is a lead (`correspondence`, `unverified`) or `unresolved`, with the reason.
A record whose citation is an identity has had that citation accounted for, never its prose: every block of prose
goes to the reading stages, where `check` holds a result to all of them.

Private data stays under $CASCADE_RECOVERY_DATA; nothing here writes to a store."""
import argparse
import collections
import json
import pathlib
import re
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "consolidation"))
import common                # noqa: E402
import lean_cite as LC       # noqa: E402
import lean_index as LI      # noqa: E402
import text_md as md         # noqa: E402
import resolver as RS        # noqa: E402

DISPOSITIONS = ("expressed", "extract", "route", "none", "loss")
ROUTES = ("bank", "library", "laboratory")
REASONS = ("duplicate", "superseded", "vacuous", "historical", "not-statable", "incorrect", "withdrawn")
ADMITS = re.compile(r"\b(?:not (?:stated|restated|in the (?:docstring|Lean|corpus)|given|recorded|covered|extracted|said)|"
                    r"no (?:docstring|declaration) (?:says|states|gives)|only (?:partly|loosely|partially)|"
                    r"does(?: not|n't) (?:say|state|cover|mention|give))\b", re.I)
CASE = re.compile(r"\b(?:CP\d\d-[A-Z]\d+-\d+|[A-Z]{2}\d\d-[A-Z]\d-\d{3})\b")


def corpus_version(population):
    """Original path -> blob that entered the corpus population."""
    doc = json.loads(pathlib.Path(population).read_text(encoding="utf-8"))
    return {p: f["blob"] for p, f in doc["files"].items()}


def original_paths(path):
    """The names a file may have in the population: as cited, or without the roots the tree has had."""
    out = [path]
    for prefix in ("CascadeMemory/Successor/", "CascadeMemory/Inherited/", "CascadeMemory/Pinned/", "CascadeMemory/"):
        if path.startswith(prefix):
            out.append(path[len(prefix):])
    return out


def closed(pop, blob, index):
    h = pop.hashes(pop.blobs[blob]["decls"][index], blob)
    return h and h["closed"]


def at_population(pop, versions, row):
    """(population path or None, standing) of a citation read at its pin.

    standing: same-text | changed-since | absent-since | not-in-population"""
    paths = [q for p in {row.get("path"), *pop.blobs[row["blob"]]["paths"]} if p for q in original_paths(p)]
    hit = sorted({p for p in paths if p in versions})
    if not hit:
        return None, "not-in-population"
    name = pop.blobs[row["blob"]]["decls"][row["index"]]["name"]
    want = closed(pop, row["blob"], row["index"])
    seen = "absent-since"
    for p in hit:
        f = pop.blobs.get(versions[p])
        for i, d in enumerate(f["decls"] if f else ()):
            if d["name"] == name:
                if want and closed(pop, versions[p], i) == want:
                    return p, "same-text"
                seen = "changed-since"
    return hit[0], seen


def verdict(pop, versions, table, row):
    """What one citation is now: {status, now?, why}."""
    if row["status"] == "adopted":
        got = table.resolve(row["decl"])
        if got["status"] == "identity" and not got.get("via"):
            return {"status": "identity", "now": got["now"]["name"], "why": "adopted"}
        return {"status": "unresolved", "why": got.get("why", "the adopted name does not resolve to itself")}
    if "blob" not in row:
        cands = sorted({pop.blobs[b]["decls"][i]["name"] for b, i in row.get("cands") or ()})
        got = [table.resolve(n) for n in cands or [row["decl"]]]
        now = sorted({g["now"]["name"] for g in got if "now" in g})
        return {"status": "unverified" if now else "unresolved", **({"candidates": now[:12]} if now else {}),
                "why": row["status"]}
    name = pop.blobs[row["blob"]]["decls"][row["index"]]["name"]
    path, standing = at_population(pop, versions, row)
    got = table.resolve(name, module=RS.module_of(path) if path else None)
    if "now" not in got:
        return {"status": "unresolved", "why": got["why"], "standing": standing,
                **({"candidates": got["candidates"]} if got.get("candidates") else {})}
    now = got["now"]["name"]
    if standing != "same-text":
        return {"status": "unverified", "candidates": [now], "standing": standing,
                "why": "the cited text was not shown to be the text that entered the corpus"}
    return {"status": got["status"], "now": now, "via": got.get("via") or [], "standing": standing}


SECTION = re.compile(r"^#{2,}\s.*\{#([\w-]+)\}\s*$")


def subject_records(root):
    """(records, notes): each section of a subject account as a record of kind `account`, and what each account said
    about the cards it drew on. An account is inherited material like any card, and owes the same dispositions."""
    records, notes = [], collections.defaultdict(list)
    for acc in sorted(pathlib.Path(root).glob("*/account.md")):
        subject, sections = acc.parent.name, [("opening", [])]
        for line in acc.read_text(encoding="utf-8").splitlines():
            m = SECTION.match(line)
            if m:
                sections.append((m.group(1), []))
            sections[-1][1].append(line)
        reviews = collections.defaultdict(list)
        if (acc.parent / "reviews.json").is_file():
            for x in json.loads((acc.parent / "reviews.json").read_text(encoding="utf-8")).get("reviews") or ():
                reviews[x.get("section")].append({k: x[k] for k in ("verdict", "note") if x.get(k)})
        known = {k for k, _ in sections}
        for k, lines in sections:
            body = "\n".join(lines) + "\n"
            records.append({"id": f"subject:{subject}#{k}", "kind": "account", "current": True, "title": lines[0] if lines else k,
                            "body": body, "revision": common.text_digest(body), "reviews": reviews.pop(k, []),
                            "concepts": [subject], "frontmatter": {"relations": []}, "citations": []})
        if set(reviews) - known:
            raise ValueError(f"{subject}: reviews of sections that do not stand: {sorted(set(reviews) - known, key=str)}")
        if (acc.parent / "legacy.json").is_file():
            for i, x in json.loads((acc.parent / "legacy.json").read_text(encoding="utf-8")).get("cards", {}).items():
                notes[i].append({"subject": subject, **{k: x[k] for k in ("disposition", "sections", "note") if x.get(k)}})
    return records, notes


def inherited(snap, subjects):
    """Every inherited record: the snapshot's, then the subject accounts'."""
    extra, notes = subject_records(subjects) if subjects else ([], {})
    return common.read_jsonl(snap / "records.jsonl") + extra, notes


def parts(rec):
    """The record's prose as numbered blocks: the units a disposition is owed for."""
    out = []
    for n, b in enumerate(md.blocks(rec.get("body") or "")):
        if b["kind"] == "rule" or not b["text"].strip():
            continue
        out.append({"n": n, "kind": b["kind"], "section": b["section"], "tail": b["tail"], "text": b["text"],
                    "sha": common.text_digest(b["text"])})
    return out


def retirement(records):
    """{retired record: {"successors": [...], "relation": ..., "complete": bool}} from the relations that retired it.

    A retired record is accounted for when a chain of `supersedes`, or of `carries` that together say `complete`,
    ends at current records. One whose chain does not is read like a current record."""
    byid = {r["id"]: r for r in records}
    current = {r["id"] for r in records if r.get("current", True)}
    steps = collections.defaultdict(list)
    for r in records:
        for x in (r.get("frontmatter") or {}).get("relations") or ():
            if x.get("supersedes"):
                steps[x["supersedes"]].append((r["id"], "supersedes", True))
            if x.get("carries"):
                steps[x["carries"]].append((r["id"], "carries", bool(x.get("complete"))))

    def ends(i, seen):
        if i in current:
            return {i}
        if i in seen or not steps[i] or not any(c for _, _, c in steps[i]):
            return None
        got = [ends(j, seen | {i}) for j, _, _ in steps[i]]
        return None if None in got else set().union(*got)

    out = {}
    for i in sorted(set(byid) - current):
        e = ends(i, frozenset())
        out[i] = {"successors": sorted(e or ()), "relation": sorted({h for _, h, _ in steps[i]}), "complete": bool(e)}
    return out


def stage8(a):
    sys.setrecursionlimit(20000)
    snap = common.snapshot_dir(a.snapshot)
    records, _ = inherited(snap, a.subjects)
    table = RS.Resolver(a.resolver)
    versions = corpus_version(a.population)
    pins = set()
    for r in records:
        for c in r.get("citations") or ():
            _, source, build, _, _ = LC.citation_fields(c)
            m = LC.HEX.match(source if source.startswith("exp:") else build if not source else "")
            if m:
                pins.add(m.group(1))
    pop = LI.Population(LI.Git(a.repo or snap / "history.git"), a.foundation, a.foundation_id, pins=pins,
                        log=lambda *x: print(*x, file=sys.stderr))
    lab = {n.split("/lab/", 1)[1]: c for n, c in pop.ref_list if "/lab/" in n}
    old = retirement(records)
    exposure, rows, texts = [], [], collections.defaultdict(list)
    for r in records:
        cites = []
        for c in r.get("citations") or ():
            row = LC.resolve(pop, r["id"], c, lab)
            cites.append({"decl": row["decl"], "read": row["status"], "path": row.get("path"),
                          "commit": row.get("commit"), **verdict(pop, versions, table, row)})
        ps = parts(r)
        for p in ps:
            if p["kind"] in ("para", "item", "code") and len(p["text"]) > 80:
                texts[p["sha"]].append([r["id"], p["n"]])
        cases = sorted(set(CASE.findall(json.dumps(r["frontmatter"]) + (r.get("body") or ""))))
        if cases:
            exposure.append({"record": r["id"], "families": cases,
                             "declarations": sorted({c["now"] for c in cites if "now" in c})})
        rows.append({"id": r["id"], "kind": r["kind"], "grade": r.get("grade"), "state": r.get("state"),
                     "revision": r.get("revision"), "title": r.get("title"), "retired": old.get(r["id"]),
                     "citations": cites, "parts": len(ps), "chars": len(r.get("body") or "")})
    out = pathlib.Path(a.out) if a.out else common.map_dir(a.snapshot)
    common.write_jsonl(out / "stage8.jsonl", rows)
    common.write_jsonl(out / "exposure.jsonl", exposure, key="record")
    repeats = {k: v for k, v in sorted(texts.items()) if len({x[0] for x in v}) > 1}
    common.write_json(out / "repeats.json", repeats)
    C = collections.Counter
    cites = [c for r in rows for c in r["citations"]]
    report = {
        "records": len(rows), "by_kind": C(r["kind"] for r in rows), "chars": sum(r["chars"] for r in rows),
        "parts": sum(r["parts"] for r in rows), "citations": len(cites),
        "citations_by_status": C(c["status"] for c in cites),
        "why_not_identity": C(f"{c['status']}: {c.get('standing') or ''} {c.get('why') or ''}".strip()
                              for c in cites if c["status"] != "identity").most_common(),
        "records_without_lean": sum(not r["citations"] for r in rows),
        "records_all_citations_identity": sum(bool(r["citations"]) and all(c["status"] == "identity" for c in r["citations"])
                                              for r in rows),
        "records_no_citation_identity": sum(bool(r["citations"]) and not any(c["status"] == "identity" for c in r["citations"])
                                            for r in rows),
        "records_retired": len(old),
        "records_retired_without_complete_successor": sorted(i for i, v in old.items() if not v["complete"]),
        "repeated_blocks": len(repeats), "records_naming_a_case_family": len(exposure),
        "inputs": {"resolver": table.source, "blobs": len(pop.blobs), "unread_blobs": len(pop.unread)}}
    common.write_json(out / "stage8.json", report)
    print(json.dumps(report, indent=1, ensure_ascii=False))
    return 0


# ------------------------------------------------------------------------------------------- historical returns

NAMED = re.compile(r"`((?:[A-Za-z_][\w'!?]*\.)+[A-Za-z_][\w'!?]*)`")
NOT_A_NAME = re.compile(r"\.(?:lean|md|json|py|jsonl|tsv|txt|sh|toml|yml|html|olean|ilean)$")


def returns(a):
    """Inventory of the A, B and RR returns as a source (IMPLEMENTATION CE-40.4). `--returns` holds one
    `commission_status(..., include_text=true)` answer per commission. A dotted name in backticks is followed through
    the resolver; one that leads nowhere and that no inherited record writes is a lead to material kept only here."""
    table = RS.Resolver(a.resolver)
    records, _ = inherited(common.snapshot_dir(a.snapshot), a.subjects)
    written = {m for r in records for m in NAMED.findall(r.get("body") or "")}
    written |= {c.get("decl") for r in records for c in r.get("citations") or () if isinstance(c, dict)}
    tails = {n.rsplit(".", 1)[-1] for n in written if n}
    known = {n.rsplit(".", 1)[-1] for n in [*table.present, *table.old]}
    rows = []
    for f in sorted(pathlib.Path(a.returns).glob("*.json")):
        d = json.loads(f.read_text(encoding="utf-8"))
        c, kept = d["commission"], d.get("preservation") or {}
        if c.get("phase") == "E":
            continue                                   # engineering returns carry no preservation of mathematics
        for r in d.get("returns") or ():
            text = r.get("text") or ""
            names = sorted({n for n in NAMED.findall(text) if not NOT_A_NAME.search(n)})
            only = [n for n in names if n.rsplit(".", 1)[-1] not in known and n.rsplit(".", 1)[-1] not in tails]
            rows.append({"id": f"{c['id']}/{r['return_id']}", "commission": c["id"], "phase": c.get("phase") or c["id"][:2],
                         "participant": r.get("participant_id"), "filed_at": r.get("filed_at"), "chars": len(text),
                         "sha": common.text_digest(text), "preserved": bool(kept.get("passes")) or c.get("state") == "closed",
                         "names": len(names), "only_here": only})
    out = pathlib.Path(a.out) if a.out else common.map_dir(a.snapshot)
    common.write_jsonl(out / "returns.jsonl", rows)
    by = collections.defaultdict(collections.Counter)
    for r in rows:
        by[r["phase"]].update(returns=1, chars=r["chars"], unread_text=not r["chars"], not_preserved=not r["preserved"],
                              with_names_only_here=bool(r["only_here"]), names_only_here=len(r["only_here"]))
    print(json.dumps({"returns": len(rows), "by_phase": by}, indent=1))
    return 0


# ---------------------------------------------------------------------------------------------- stage 9: grouping

def area_of(module, depth=2):
    parts_ = module.split(".")
    return ".".join(parts_[1:1 + depth] if parts_[0] in ("CascadeMemory", "Cascade") else parts_[:depth])


def families(rows, records, present, rounds=6):
    """{record: area}. A record's present declarations vote with their modules, cited ones first and otherwise those
    its prose names; a record without any takes the area of the records it is related to, then of those that share its concept terms, and otherwise stands under
    `unplaced`. Placement decides who reads a record together with what. It establishes nothing."""
    vote = {r["id"]: collections.Counter() for r in rows}
    for r in rows:
        for c in r["citations"]:
            for n in [c["now"]] if "now" in c else c.get("candidates", [])[:3]:
                for q in present.get(n) or ():
                    vote[r["id"]][area_of(q[0])] += 1
    short = collections.defaultdict(set)
    for n in present:
        short[n.rsplit(".", 1)[-1]].add(n)
    for r in records:
        if not vote.get(r["id"], True):                        # no citation places it: the declarations its prose names
            for n in set(re.findall(r"`([A-Za-z_][\w.']*)`", r.get("body") or "")):
                hit = {n} if n in present else short.get(n.rsplit(".", 1)[-1], set())
                if len(hit) == 1:
                    vote[r["id"]][area_of(present[min(hit)][0][0])] += 1
    near = collections.defaultdict(collections.Counter)
    for r in records:
        for x in (r.get("frontmatter") or {}).get("relations") or ():
            for k, v in x.items():
                if isinstance(v, str) and v in vote and v != r["id"]:
                    near[r["id"]][v] += 1
                    near[v][r["id"]] += 1
    terms = collections.defaultdict(collections.Counter)
    place = {i: min(v, key=lambda k: (-v[k], k)) for i, v in vote.items() if v}
    concepts = {r["id"]: [str(c).lower() for c in r.get("concepts") or ()] for r in records}
    for i, home in sorted(place.items()):
        for c in concepts.get(i, ()):
            terms[c][home] += 1
    for _ in range(rounds):
        step = {}
        for i in sorted(vote):
            if i in place:
                continue
            tally = collections.Counter()
            for j, n in near[i].items():
                if j in place:
                    tally[place[j]] += 3 * n
            for c in concepts.get(i, ()):
                total = sum(terms[c].values())
                for home, n in terms[c].items():
                    tally[home] += n / total
            if tally:
                step[i] = min(tally, key=lambda k: (-tally[k], k))
        if not step:
            break
        place.update(step)
    return {i: place.get(i, "unplaced") for i in vote}


def pack(ids, size, near, limit):
    """Batches of related records no larger than `limit` characters (a single larger record stands alone)."""
    left, out = sorted(ids), []
    while left:
        batch, total = [left.pop(0)], 0
        total = size[batch[0]]
        while left:
            fits = [i for i in left if total + size[i] <= limit]
            if not fits:
                break
            best = min(fits, key=lambda i: (-sum(near[i][j] for j in batch), i))
            left.remove(best)
            batch.append(best)
            total += size[best]
        out.append(sorted(batch))
    return out


def statements(facts):
    """{name: its facts row}."""
    out = {}
    for d in common.read_jsonl(facts):
        out[d["name"]] = d
    return out


def packet(rec, row, decls, notes=()):
    """What a reader is given for one record: its numbered blocks, its relations and what each citation is now."""
    fm = rec.get("frontmatter") or {}
    lines = [f"## RECORD {rec['id']} · {rec['kind']} · grade {rec.get('grade')} · state {rec.get('state')}"]
    if row["retired"]:
        lines.append(f"RETIRED; its successors: {', '.join(row['retired']['successors']) or 'none complete'}")
    for x in fm.get("relations") or ():
        rel = next((k for k in x if k not in ("note", "complete", "carries", "preserves", "into", "part")), None)
        if rel:
            lines.append(f"relation: {rel} {x[rel]}" + (f" — {x['note']}" if x.get("note") else ""))
    for x in rec.get("reviews") or ():
        lines.append("review: " + common.canon(x)[:600])
    for x in notes:
        lines.append(f"subject account `{x['subject']}` ({x.get('disposition')}, sections {', '.join(x.get('sections', []))}): "
                     + x.get("note", ""))
    for c in row["citations"]:
        now = c.get("now")
        if c["status"] == "identity" and now in decls:
            continue                                          # shown below as PRESENT
        lines.append(f"cites `{c['decl']}` → {c['status']}"
                     + (f" `{now}`" if now else f" ({c.get('why')}; candidates: {', '.join(c.get('candidates', [])[:4]) or 'none'})"))
    for b in parts(rec):
        lines.append(f"[{b['n']}] ({b['kind']}) {b['text']}")
    sure = {c["now"] for c in row["citations"] if c["status"] == "identity"}
    names = sorted({c["now"] for c in row["citations"] if "now" in c}
                   | {n for c in row["citations"] for n in c.get("candidates", [])[:2]})
    for n in names:
        d = decls.get(n)
        if d:
            lines.append(f"PRESENT{' (cited)' if n in sure else ''} `{n}` ({d.get('kind')}, {d.get('module')}): {(d.get('sig') or '')[:600]}"
                         + (f" /- {d['doc'][:250]} -/" if d.get("doc") else ""))
    return "\n".join(lines) + "\n"


def group(a):
    snap, out = common.snapshot_dir(a.snapshot), pathlib.Path(a.out) if a.out else common.map_dir(a.snapshot)
    records, notes = inherited(snap, a.subjects)
    rows = common.read_jsonl(out / "stage8.jsonl")
    table, decls = RS.Resolver(a.resolver), statements(a.facts)
    place = families(rows, records, table.present)
    byid = {r["id"]: r for r in rows if not (r["retired"] or {}).get("complete")}
    recs = {r["id"]: r for r in records if r["id"] in byid}
    text = {i: packet(recs[i], byid[i], decls, notes.get(i, ())) for i in recs}
    near = collections.defaultdict(collections.Counter)
    for r in records:
        for x in (r.get("frontmatter") or {}).get("relations") or ():
            for v in x.values():
                if isinstance(v, str) and v in recs and v != r["id"]:
                    near[r["id"]][v] += 1
                    near[v][r["id"]] += 1
    fam = collections.defaultdict(list)
    for i, home in place.items():
        if i in recs:
            fam[home].append(i)
    size = {i: len(t) for i, t in text.items()}
    # an area too small for a batch of its own is read with its neighbours under the same first component
    small = collections.defaultdict(list)
    for home in sorted(fam):
        if sum(size[i] for i in fam[home]) < a.limit / 3 and home != "unplaced":
            small[home.split(".")[0]].append(home)
    for top, homes in small.items():
        if len(homes) > 1:
            fam[top + ".(small parts)"] = sorted(i for h in homes for i in fam.pop(h))
    d = out / "batches"
    d.mkdir(parents=True, exist_ok=True)
    for old in d.glob("*.*"):
        old.unlink()                                          # a batch of an earlier grouping is not one of these
    index = []
    for home in sorted(fam):
        for n, ids in enumerate(pack(fam[home], size, near, a.limit), 1):
            key = re.sub(r"[^A-Za-z0-9]+", "-", home).strip("-").lower() + f"-{n:02d}"
            if (d / f"{key}.json").exists():
                raise ValueError(f"two families share the batch name {key}")
            doc = {"schema": "CASCADE-CONVERSION-BATCH-1", "batch": key, "area": home, "snapshot": a.snapshot,
                   "resolver": table.source, "records": [
                       {"id": i, "revision": recs[i].get("revision"),
                        "parts": [{"n": p["n"], "kind": p["kind"], "sha": p["sha"]} for p in parts(recs[i])]} for i in ids]}
            common.write_json(d / f"{key}.json", doc)
            (d / f"{key}.md").write_text(f"# Batch {key} · {home}\n\n" + "\n".join(text[i] for i in ids), encoding="utf-8")
            index.append({"batch": key, "area": home, "records": len(ids), "chars": sum(size[i] for i in ids)})
    common.write_json(out / "batches.json", index)
    write_index(a.facts, out)
    common.write_json(out / "ids.json", sorted(recs))
    print(json.dumps({"areas": len(fam), "batches": len(index), "records": sum(b["records"] for b in index),
                      "chars": sum(b["chars"] for b in index), "unplaced": sum(place[i] == "unplaced" for i in recs),
                      "disposed_by_retirement": len(rows) - len(recs)}))
    return 0


def write_index(facts, out):
    """names.json and decls.txt: what a target may name, and the text the readers search."""
    decls = statements(facts)
    def flat(t):
        return " ".join(str(t or "").split())
    common.write_json(out / "names.json", sorted(decls))
    (out / "decls.txt").write_text("".join(
        f"{n} | {d.get('kind')} | {d.get('module')} | {flat(d.get('sig'))[:700]} | {flat(d.get('doc'))[:400]}\n"
        for n, d in sorted(decls.items())), encoding="utf-8")
    return len(decls)


# --------------------------------------------------------------------------------- stages 10-11: holding a result

def problems(batch, result, names, record_ids):
    """What a batch result leaves out or claims without support. Empty means every part has one accountable home."""
    out, seen = [], {}
    for r in result.get("records") or ():
        if r.get("id") in seen:
            out.append(f"{r.get('id')}: given twice")
        seen[r.get("id")] = r
    want = {r["id"]: r for r in batch["records"]}
    out += [f"{i}: no result" for i in want if i not in seen] + [f"{i}: not in this batch" for i in seen if i not in want]
    for i in sorted(set(want) & set(seen)):
        known = {p["n"]: p["kind"] for p in want[i]["parts"]}
        owed, covered = {n for n, k in known.items() if k not in ("title", "heading")}, set()
        for k, p in enumerate(seen[i].get("parts") or ()):
            at = f"{i} part {k}"
            blocks_ = p.get("blocks") or []
            covered |= set(blocks_)
            if not blocks_ or set(blocks_) - set(known):
                out.append(f"{at}: blocks {sorted(set(blocks_) - set(known)) or 'missing'} are not this record's")
            d = p.get("disposition")
            if not str(p.get("content") or "").strip():
                out.append(f"{at}: says nothing about its content")
            if d not in DISPOSITIONS:
                out.append(f"{at}: disposition {d!r}")
            elif d == "expressed":
                bad = [t for t in p.get("targets") or () if t not in names]
                if not p.get("targets") or bad:
                    out.append(f"{at}: expressed by {bad or 'nothing'}: not declarations of the corpus")
                if p.get("missing") not in ("", None) and not p.get("missing_in"):
                    out.append(f"{at}: its `missing` content has no home: name in `missing_in` the part that extracts it")
                elif p.get("missing") is None:
                    out.append(f"{at}: say in `missing` what of these blocks the targets do not say (\"\" for nothing)")
                elif p.get("missing"):
                    k2 = p["missing_in"]
                    got = seen[i]["parts"][k2] if isinstance(k2, int) and 0 <= k2 < len(seen[i]["parts"]) else {}
                    if got.get("disposition") not in ("extract", "loss", "route"):
                        out.append(f"{at}: part {k2!r} does not extract what is missing here")
                elif ADMITS.search(str(p.get("note") or "")):
                    out.append(f"{at}: the note admits a gap ({ADMITS.search(p['note']).group(0)!r}); put it in `missing`, "
                               "or reword the note if nothing is missing")
            elif d == "extract" and not (str(p.get("statement") or "").strip() and p.get("form")
                                         in ("theorem", "definition", "limit", "wanted")):
                out.append(f"{at}: extract needs `statement` and `form`")
            elif d == "route" and p.get("to") not in ROUTES:
                out.append(f"{at}: route to {p.get('to')!r}")
            elif d == "none":
                if p.get("reason") not in REASONS or not str(p.get("why") or "").strip():
                    out.append(f"{at}: no successor needs `reason` (one of {', '.join(REASONS)}) and `why`")
                elif p["reason"] in ("duplicate", "superseded") and not (
                        p.get("of") in record_ids or p.get("of") in names):
                    out.append(f"{at}: {p['reason']} of {p.get('of')!r}, which is no record or declaration")
            elif d == "loss" and not all(str(p.get(x) or "").strip() for x in ("lost", "cost")):
                out.append(f"{at}: loss needs `lost` and `cost`")
        if owed - covered:
            out.append(f"{i}: blocks {sorted(owed - covered)} have no disposition")
    return out


def check(a):
    batch, result = (json.loads(pathlib.Path(p).read_text(encoding="utf-8")) for p in (a.batch, a.result))
    bad = problems(batch, result, set(json.loads(pathlib.Path(a.names).read_text(encoding="utf-8"))),
                   set(json.loads(pathlib.Path(a.ids).read_text(encoding="utf-8"))))
    print("\n".join(bad[:80]) or "ok")
    return 1 if bad else 0


def tally(a):
    out = pathlib.Path(a.out) if a.out else common.map_dir(a.snapshot)
    names, ids = (set(json.loads(pathlib.Path(p).read_text(encoding="utf-8"))) for p in (a.names, a.ids))
    C, bad, done, missing = collections.Counter(), {}, set(), []
    for b in json.loads((out / "batches.json").read_text(encoding="utf-8")):
        rp = pathlib.Path(a.results) / f"{b['batch']}.json"
        if not rp.is_file():
            missing.append(b["batch"])
            continue
        batch, res = json.loads((out / "batches" / f"{b['batch']}.json").read_text()), json.loads(rp.read_text())
        p = problems(batch, res, names, ids)
        if p:
            bad[b["batch"]] = len(p)
            continue
        for r in res["records"]:
            done.add(r["id"])
            for x in r["parts"]:
                C[(x["disposition"], x.get("reason") or x.get("to") or x.get("form") or "")] += 1
    left = sorted(ids - done)
    print(json.dumps({"records": len(ids), "accounted": len(done), "unaccounted": len(left), "missing_batches": missing,
                      "refused_batches": bad, "parts": {" ".join(k).strip(): v for k, v in sorted(C.items())}}, indent=1))
    return 1 if left or bad else 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("stage8")
    s.add_argument("--snapshot", required=True); s.add_argument("--resolver", required=True)
    s.add_argument("--population", default=str(HERE.parent / "consolidation" / "population.json"))
    s.add_argument("--repo"); s.add_argument("--foundation"); s.add_argument("--foundation-id"); s.add_argument("--out")
    g = sub.add_parser("group")
    g.add_argument("--snapshot", required=True); g.add_argument("--resolver", required=True)
    g.add_argument("--facts", required=True); g.add_argument("--limit", type=int, default=60000); g.add_argument("--out")
    r = sub.add_parser("returns")
    r.add_argument("--snapshot", required=True); r.add_argument("--resolver", required=True)
    r.add_argument("--returns", required=True); r.add_argument("--out")
    for x in (s, g, r):
        x.add_argument("--subjects", default=str(HERE.parent / "subjects"))
    n = sub.add_parser("index")
    n.add_argument("--facts", required=True); n.add_argument("--out", required=True)
    c = sub.add_parser("check")
    c.add_argument("batch"); c.add_argument("result"); c.add_argument("--names", required=True); c.add_argument("--ids", required=True)
    t = sub.add_parser("tally")
    t.add_argument("--snapshot", required=True); t.add_argument("--results", required=True)
    t.add_argument("--names", required=True); t.add_argument("--ids", required=True); t.add_argument("--out")
    a = ap.parse_args(argv)
    if a.cmd == "index":
        print(write_index(a.facts, pathlib.Path(a.out)))
        return 0
    return {"stage8": stage8, "returns": returns, "group": group, "check": check, "tally": tally}[a.cmd](a)


if __name__ == "__main__":
    sys.exit(main())
