#!/usr/bin/env python3
"""Renew the commission registry (CE-40.6): a store holding only what the registry needs, with a Git history of its own.

    registry_renew.py check      --old REPO --cards REPO [--edition REPO]
    registry_renew.py build      --old REPO --new REPO [--declarations FILE]
    registry_renew.py replay     --renewed REPO --old REPO
    registry_renew.py questions  DIR

check      The commissions of the working edition are in the old store, file for file, and so is the map of former claim
           ids at the card repository's head. Run before anything is moved. Exits 1 and names what is missing.
build      A new repository at --new from the old store's HEAD: each commission's number, title, state, the commission it
           continues, its participants and what exposure and permission read; the brief of an open commission; the
           facts of each review of a declaration and each first reading, without their prose; the bare map of former ids, with the
           declarations each claim became where --declarations gives them ({id: ["Name@digest"]}). One commit.
replay     The way back: what was written in the renewed store since it was built, placed on the old one in one commit.
           A review is its declarations with the digests read, reviewer, commission, date, verdict, and any grounds and
           scope given as names or hypotheses. One whose verdict cannot be read without its prose (against a statement
           with no such grounds, or at a scope put in words) carries `needs_fresh_reading` in place of the verdict.
           A first reading is that it was opened and recorded, by whom, on what and when. The committed result is
           compared with the old store field by field, and anything else in it stops the renewal.
questions  Drops from the kept answers to residual questions everything but who answered, when, the label and the disposition, each
           from its fixed list.

It reads and writes only the paths it is given. Deploy step 77 runs it, with commission writes paused.
"""
import argparse, datetime as dt, json, os, re, subprocess, sys
from pathlib import Path

import yaml

SCHEMA = "cascade.commission-registry/2"
REGISTRY, FORMER = "REGISTRY.json", "legacy/former-ids.json"
EVIDENCE = ("declaration-reviews", "first-readings")
KEEP = ("id", "book", "phase", "phase_skill", "kind", "title", "state", "continues", "opened_by", "opened_at", "stopped_by",
        "stopped_at", "closed_by", "closed_at", "closed_owner", "corpus_revision", "revision", "participants")
KEEP_PART = ("id", "role", "issued_at", "issued_by", "issuer_participant", "requested_by", "principal")
SAID = ("commission", "participant", "at", "response", "disposition", "handed_from")       # gateway questions.SAID
REVIEW = ("application", "commission", "participant_id", "filed_at", "filed_by", "answers", "first_readings", "revision",
          "foundation_build", "older_scope")
READING = ("declaration", "commission", "participant_id", "opened_by", "opened_at", "recorded_at", "recorded_by", "revision",
           "foundation_build", "account_sha256", "claim_sha256")
WHO = ("filed_by", "opened_by", "recorded_by")          # authenticated names, as the service put them
DIGESTS = ("name", "statement", "closure", "gloss")
VERDICTS = ("stands", "narrowed", "fails")
GROUNDS = ("hypothesis", "declaration", "limit", "bank_evidence", "intended_claim")          # gateway reviews.GROUNDS
LABELS = {"response": ("deterministic remedy", "judgment-dependent", "premise disputed", "question reframed"),
          "disposition": ("open", "settled", "inapplicable"),
          "handed_from": ("lexicographer", "formalizer", "critic", "architect", "migration-assistant")}    # gateway questions
SENTENCE = re.compile(r"(?:(?<![\w.])[A-Za-z][a-z]+[,;]?\s+){3,}[A-Za-z][a-z]+(?![\w.])")      # four plain words in a row
TARGET = re.compile(r"^\S{1,400}@[0-9a-f]{16,64}$")


def git(repo, *a, raw=False):
    p = subprocess.run(["git", "-C", str(repo), "-c", "core.hooksPath=/dev/null", "-c", "commit.gpgsign=false",
                        "-c", "safe.directory=*", *a], capture_output=True,
                       env={"PATH": "/usr/bin:/bin", "HOME": str(repo), "LC_ALL": "C.UTF-8", "GIT_TERMINAL_PROMPT": "0"})
    if p.returncode:
        raise SystemExit(f"git {a[0]} failed in {repo}: {p.stderr.decode(errors='replace').strip()[-400:]}")
    return p.stdout if raw else p.stdout.decode().strip()


def blobs(repo, *paths):
    """{path: blob id} of HEAD, under the given paths."""
    out = {}
    for line in git(repo, "ls-tree", "-r", "-z", "HEAD", "--", *paths).split("\0"):
        if line:
            meta, name = line.split("\t", 1); out[name] = meta.split()[2]
    return out


def show(repo, name):
    return git(repo, "show", f"HEAD:{name}", raw=True)


def check(a):
    have, missing, n = blobs(a.old), [], 0
    if FORMER not in have:
        missing.append(FORMER)
    elif (at := json.loads(show(a.old, FORMER)).get("card_head")) != (head := git(a.cards, "rev-parse", "HEAD")):
        missing.append(f"{FORMER} is of {str(at)[:12]}, and the card repository is at {head[:12]}")
    if a.edition:
        for name, blob in blobs(a.edition, "research/commissions", *EVIDENCE).items():
            m = re.match(r"research/(commissions/(?:C\d{3}|CT-\d{2,3})/.*)|((?:%s)/.*(?:[/-](?:C\d{3}|CT-\d{2,3})-).*)" % "|".join(EVIDENCE), name)
            if m:
                n += 1
                if have.get(m[1] or m[2]) != blob:
                    missing.append(m[1] or m[2])
    print(json.dumps({"ok": not missing, "edition_files": n, "missing_or_different": missing[:20]}, indent=1))
    return 1 if missing else 0


def reduced(c):
    out = {k: c[k] for k in KEEP if c.get(k) is not None}
    out["participants"] = [{k: p[k] for k in KEEP_PART if p.get(k) is not None} for p in c["participants"]]
    return out


def dump(c):
    return yaml.safe_dump(c, sort_keys=False, allow_unicode=True)


def parts(raw, name):
    m = re.match(rb"---\n(.*?\n)---\n(.*)", raw, re.S)
    if not m or not isinstance(fm := yaml.safe_load(m[1]), dict):
        raise SystemExit(f"{name}: not a review or a reading as the service writes one")
    return fm, m[2].strip()


def given(v):
    return v not in (None, [], "")


def formal(v):
    return isinstance(v, str) and 0 < len(v.strip()) and len(v) <= 300 and "\n" not in v and not SENTENCE.search(v)


def grounds_of(o):
    g = o.get("grounds")
    return g if isinstance(g, list) and g and all(isinstance(x, dict) and set(x) == {"kind", "name"} and x["kind"] in GROUNDS
                                                  and formal(x["name"]) for x in g) else None


def scope_of(o):
    x = o.get("scope")
    return x if isinstance(x, list) and x and all(map(formal, x)) else None


def unreadable(o):
    """Does the verdict say what it says only with the prose beside it?"""
    return o["verdict"] != "stands" and not grounds_of(o) or given(o.get("scope")) and not scope_of(o) \
        or o["verdict"] == "narrowed" and not scope_of(o)


def facts(folder, o, name):
    """What is kept of one review or reading."""
    if folder == "first-readings":
        out = {"digests": {k: o["digests"].get(k) for k in DIGESTS}, **{k: o[k] for k in READING if given(o.get(k))}}
        texts = [v for k, v in out.items() if k not in ("digests", *WHO)]
    else:
        if o.get("verdict") not in VERDICTS and o.get("needs_fresh_reading") is not True:
            raise SystemExit(f"{name}: no verdict the service knows")
        out = {"declarations": [{k: d.get(k) for k in DIGESTS} for d in o["declarations"]],
               **{k: o[k] for k in REVIEW if given(o.get(k))}}
        if o.get("needs_fresh_reading") is True or unreadable(o):
            out["needs_fresh_reading"] = True
        else:
            out.update({"verdict": o["verdict"], **{k: v for k, v in (("grounds", grounds_of(o)), ("scope", scope_of(o))) if v}})
        texts = [v for k, v in out.items() if k in REVIEW and k not in WHO and not isinstance(v, (list, bool))] + [*out.get("answers", ()), *out.get("first_readings", ())]
    if bad := [str(v)[:80] for v in texts if len(str(v)) > 400 or SENTENCE.search(str(v)) or "\n" in str(v)]:
        raise SystemExit(f"{name}: words where a name, a date or a digest belongs: {bad[0]}")
    return out


def compare_evidence(old, new):
    """The evidence of the new store's HEAD against the old one's, field by field: the same files, each fact as it was, a
    verdict only where it is readable, and nothing besides."""
    names, wrong, fresh = {n for n in blobs(old, *EVIDENCE)}, [], 0
    if names != set(blobs(new, *EVIDENCE)):
        raise SystemExit("the new store does not hold a file for each review and reading of the old one, and only those")
    for name in sorted(names):
        (o, _), (n, body) = parts(show(old, name), name), parts(show(new, name), name)
        rows = ("digests",) if name.startswith("first-readings/") else ("declarations",)
        plain = READING if rows == ("digests",) else REVIEW
        same = all(n.get(k) == (o[k] if given(o.get(k)) else None) for k in plain)
        listed = lambda x: [x["digests"]] if "digests" in rows else x["declarations"]  # noqa: E731
        same &= [[d.get(k) for k in DIGESTS] for d in listed(o)] == [[d[k] for k in DIGESTS] for d in listed(n)] \
            and all(set(d) == set(DIGESTS) for d in listed(n))
        more = set(n) - set(plain) - set(rows)
        if "needs_fresh_reading" in n:
            fresh += 1
            same &= more == {"needs_fresh_reading"} and (o.get("needs_fresh_reading") is True or unreadable(o))
        elif rows == ("declarations",):
            same &= more <= {"verdict", "grounds", "scope"} and not o.get("needs_fresh_reading") and not unreadable(o) and all(n.get(k) == (o[k] if given(o.get(k)) else None) for k in ("verdict", "grounds", "scope"))
        else:
            same &= not more
        if not same or body:
            wrong.append(name)
    if wrong:
        raise SystemExit(f"what the new store says of {len(wrong)} review(s) or reading(s) is not what the old one says: {', '.join(wrong[:5])}")
    return {"evidence_files": len(names), "needs_fresh_reading": fresh}


def commit(repo, message, first=False):
    if first:
        git(repo, "init", "-q", "-b", "main")
    git(repo, "config", "user.name", "CascadeCommissions"); git(repo, "config", "user.email", "cascade-research@localhost")
    git(repo, "add", "-A"); git(repo, "commit", "-q", "--allow-empty", "-m", message)
    return git(repo, "rev-parse", "HEAD")


def build(a):
    old, new = Path(a.old), Path(a.new)
    if new.exists():
        raise SystemExit(f"{new} exists: nothing was built")
    have = blobs(old)
    if REGISTRY in have:
        raise SystemExit("the store is already a renewed one")
    declarations = json.loads(Path(a.declarations).read_text()) if a.declarations else {}
    if not isinstance(declarations, dict) or not all(isinstance(v, list) and all(isinstance(t, str) and TARGET.match(t) for t in v)
                                                     for v in declarations.values()):
        raise SystemExit("--declarations: {id: [\"Name@digest\"]}, and nothing else")
    files, states, briefs = {"commissions/.gitkeep": b""}, {}, 0
    for name in have:
        if m := re.fullmatch(r"commissions/([^/]+)/commission\.yaml", name):
            c = yaml.safe_load(show(old, name))
            if c["id"] != m[1] or not c["participants"]:
                raise SystemExit(f"{name}: its id or participants are wrong")
            files[name] = dump(reduced(c)).encode()
            states[c["state"]] = states.get(c["state"], 0) + 1
            brief = f"commissions/{m[1]}/COMMISSION.md"
            if c["state"] == "open" and brief in have:
                files[brief] = show(old, brief); briefs += 1
        elif name.startswith(tuple(f"{e}/" for e in EVIDENCE)):
            folder = name.split("/")[0]
            files[name] = f"---\n{dump(facts(folder, parts(show(old, name), name)[0], name))}---\n".encode()
    former = json.loads(show(old, FORMER))
    unknown = sorted(set(declarations) - set(former["cards"]))
    if unknown:
        raise SystemExit(f"--declarations names {len(unknown)} id(s) the store does not know: {', '.join(unknown[:5])}")
    files[FORMER] = (json.dumps({"keys": former["keys"], "cards": former["cards"], "declarations": declarations},
                                indent=1, sort_keys=True) + "\n").encode()
    files[REGISTRY] = (json.dumps({"schema": SCHEMA, "started_at": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")},
                                  indent=1) + "\n").encode()
    for name, raw in files.items():
        (new / name).parent.mkdir(parents=True, exist_ok=True); (new / name).write_bytes(raw)
    head = commit(new, "Commission registry", first=True)
    evidence = compare_evidence(old, new)
    print(json.dumps({"ok": True, "head": head, "commissions": sum(states.values()), "by_state": states, "briefs": briefs,
                      **evidence, "former_ids": len(former["keys"]), "claims": len(former["cards"]),
                      "claims_with_declarations": len(declarations)}, indent=1))


def replay(a):
    new, old = Path(a.renewed), Path(a.old)
    if git(old, "status", "--porcelain") or git(new, "status", "--porcelain"):
        raise SystemExit("a store has uncommitted changes: nothing was replayed")
    root = git(new, "rev-list", "--max-parents=0", "HEAD")
    changed = [n for n in git(new, "diff", "--name-only", "-z", "--no-renames", root, "HEAD").split("\0") if n]
    placed = []
    for name in changed:
        if name in (REGISTRY, FORMER) or not (new / name).is_file():
            continue
        raw = (new / name).read_bytes()
        if name.endswith("/commission.yaml") and (old / name).exists():        # what the old record alone says is kept
            was, now = yaml.safe_load((old / name).read_text()), yaml.safe_load(raw)
            by = {p["id"]: p for p in was["participants"]}
            now["participants"] = [{**by.get(p["id"], {}), **p} for p in now["participants"]]
            raw = dump({**was, **now}).encode()
        elif name.startswith("first-readings/") and (old / name).exists():     # opened there, recorded here
            (was, _), (now, body) = parts((old / name).read_bytes(), name), parts(raw, name)
            raw = f"---\n{dump({**was, **now})}---\n\n".encode() + body + b"\n"
        (old / name).parent.mkdir(parents=True, exist_ok=True); (old / name).write_bytes(raw); placed.append(name)
    head = commit(old, f"Replay of {len(placed)} files written in the renewed registry\n\nCascade-Research-Op: registry_replayed\n"
                       "Cascade-Research-Principal: cutover") if git(old, "status", "--porcelain") else git(old, "rev-parse", "HEAD")
    print(json.dumps({"ok": True, "replayed": placed, "head": head}, indent=1))


def questions(a):
    n = 0
    for f in sorted(Path(a.dir).glob("Q-*.json")):
        q = json.loads(f.read_text())
        kept = [{k: x[k] for k in SAID if x.get(k) and x[k] in LABELS.get(k, (x[k],))} for x in q.get("answers") or ()]
        if kept != q.get("answers", []):
            st, tmp = f.stat(), f.with_suffix(".new")
            tmp.write_text(json.dumps({**q, "answers": kept}, indent=1, ensure_ascii=False) + "\n")
            os.chmod(tmp, st.st_mode & 0o777)
            if os.geteuid() == 0:
                os.chown(tmp, st.st_uid, st.st_gid)
            os.replace(tmp, f); n += 1
    print(json.dumps({"ok": True, "questions_changed": n}))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name, need, may in (("check", ("--old", "--cards"), ("--edition",)), ("build", ("--old", "--new"), ("--declarations",)),
                            ("replay", ("--renewed", "--old"), ())):
        p = sub.add_parser(name)
        for x in need: p.add_argument(x, required=True)
        for x in may: p.add_argument(x)
    sub.add_parser("questions").add_argument("dir")
    a = ap.parse_args()
    return {"check": check, "build": build, "replay": replay, "questions": questions}[a.cmd](a) or 0


if __name__ == "__main__":
    sys.exit(main())
