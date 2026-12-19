#!/usr/bin/env python3
"""Pattern search against Loogle over the same population (CE-38 step 4; PATTERN-SEARCH-FINDING.md).

    pattern_compare.py run [--queries FILE] [--population DIR] [--loogle CMD ...] [--repeat N] [--out FILE]

Reads the fixed query set (CascadeServer/proposals/mathematical-memory/pattern-queries.json) and the current
population that `population.py build` wrote, and runs every query through

  pattern   the gateway's own search_theorems pattern/related code (cascade_gateway.population, structure.py),
            in this process, over the population's statement trees;
  Loogle    each `--loogle CMD`, a command that starts Loogle on one of the population's import-all modules
            (CascadePopulation<k>; a population of several groups needs one CMD per group), in interactive mode.
            Without --loogle only the pattern side is measured and the report says so.

Relevance is mechanical: the union, by declaration name, of what either tool returns among the population's own
theorems and definitions (the declarations pattern search indexes). Recall of each tool is its share of that union.
Loogle's hits outside the population (Mathlib, core) and of other kinds (inductives, constructors, generated
lemmas) are counted apart and do not enter recall. Latency: cold = loading the population (pattern) or starting
Loogle until ready (its on-disk index read, or built when absent) plus the first run of the query; warm = the best of
`--repeat` later runs in the same process. Standard library only; runs locally and through python_script (there
without Loogle, unless a Loogle binary is on the workspace's path)."""
import argparse
import json
import os
import pathlib
import re
import shutil
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parents[1]
sys.path.insert(0, str(REPO / "CascadeServer/gateway"))
from cascade_gateway import population as PO  # noqa: E402

QUERIES = REPO / "CascadeServer/proposals/mathematical-memory/pattern-queries.json"
SENTINEL = "CE38PatternCompareSentinel"
HIT = re.compile(r"^(\S+) \(from (\S+)\)$")


def default_population():
    sys.path.insert(0, str(HERE))
    import tree  # noqa: E402
    return tree.DATA / "population"


class Loogle:
    """One interactive Loogle process (plain output), queries answered one at a time."""

    def __init__(self, cmd, max_results=100000):
        t0 = time.time()
        # Loogle's plain printer does not flush; line-buffer it so each answer arrives while the process lives
        line_buffered = "stdbuf -oL " if shutil.which("stdbuf") else ""
        self.p = subprocess.Popen(line_buffered + cmd + " -i --max-results " + str(max_results), shell=True, text=True,
                                  stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, bufsize=1)
        self.log = []
        while True:
            line = self.p.stdout.readline()
            if not line:
                raise SystemExit("Loogle exited before it was ready:\n" + "".join(self.log[-20:]))
            self.log.append(line)
            if line.startswith("Loogle is ready"):
                break
        self.ready_secs = round(time.time() - t0, 2)

    def ask(self, query):
        """(names with modules, header/error lines, seconds)."""
        t0 = time.time()
        self.p.stdin.write(query + "\n" + f'"{SENTINEL}"' + "\n")
        self.p.stdin.flush()
        hits, other = [], []
        while True:
            line = self.p.stdout.readline()
            if not line:
                raise SystemExit("Loogle exited during a query")
            line = line.rstrip("\n")
            if SENTINEL in line:
                break
            m = HIT.match(line)
            if m:
                hits.append((m.group(1), m.group(2)))
            elif line.strip():
                other.append(line)
        secs = time.time() - t0
        # the sentinel's own answer (a name search) has been read up to its header; drain nothing more: a name
        # search for a string that no declaration contains prints its header only
        return hits, other, secs

    def close(self):
        try:
            self.p.stdin.write("\n")
            self.p.stdin.flush()
            self.p.wait(timeout=30)
        except Exception:
            self.p.kill()


def run(queries, population, loogle_cmds, repeat=2, log=print):
    pop, why = PO.load(population)
    if pop is None:
        raise SystemExit(why)
    t0 = time.time()
    si = pop.index()
    load_secs = round(time.time() - t0, 2)
    own = {k[1] for k in si.stmts}
    log(f"population: {len(own)} theorems and definitions indexed in {load_secs}s (+ reading the file)")
    # Loogle: one group at a time (one Lean process), every query, then aggregated below
    lres, ready = {}, []
    pq = [q for q in queries if q["kind"] != "related"]
    for cmd in loogle_cmds:
        log(f"starting Loogle: {cmd}")
        lg = Loogle(cmd)
        ready.append({"cmd": cmd, "ready_secs": lg.ready_secs})
        log(f"  ready in {lg.ready_secs}s")
        for q in pq:
            runs = [lg.ask(q["loogle"]) for _ in range(1 + repeat)]
            lres.setdefault(q["id"], []).append(runs)
        lg.close()
    out = []
    for q in queries:
        rec = {"id": q["id"], "kind": q["kind"], "origin": q.get("origin")}
        if q["kind"] == "related":
            times = []
            for _ in range(1 + repeat):
                t = time.time()
                key = PO.find(si, q["related"])
                r = PO.related(si, key) if key else None
                times.append(time.time() - t)
            rec.update(query=q["related"], pattern={
                "found": key is not None,
                "counts": {k: len(v) for k, v in r.items()} if r else None,
                "cold_secs": round(load_secs + times[0], 3), "warm_secs": round(min(times[1:] or times), 4)},
                loogle={"comparable": False, "why": "Loogle has no search by instantiation of a declaration"})
            out.append(rec)
            log(f"{q['id']}: related {rec['pattern']['counts']}")
            continue
        # pattern side
        times, names, err = [], set(), None
        for _ in range(1 + repeat):
            t = time.time()
            try:
                shown, hits = PO.pattern(si, q["cascade"], 10 ** 6)
                names = {k[1] for k, _ in hits}
            except ValueError as e:
                err = str(e)
            times.append(time.time() - t)
        rec["query"] = {"cascade": q["cascade"], "loogle": q.get("loogle")}
        rec["pattern"] = {"hits": len(names), "error": err, "cold_secs": round(load_secs + times[0], 3),
                          "warm_secs": round(min(times[1:] or times), 4)}
        # Loogle side, every group
        if loogle_cmds:
            lnames, outside, lines, first, warm = set(), 0, [], 0.0, 0.0
            for runs in lres[q["id"]]:
                hits, other, secs = runs[0]
                first += secs
                warm += min(r[2] for r in runs[1:]) if len(runs) > 1 else secs
                lines += other[:3]
                for name, _mod in hits:
                    if name in own:
                        lnames.add(name)
                    else:
                        outside += 1
            union = names | lnames
            rec["loogle"] = {"hits_in_population": len(lnames), "hits_outside": outside, "messages": lines[:6],
                             "first_query_secs": round(first, 3), "warm_secs": round(warm, 3)}
            rec["union"] = len(union)
            rec["recall"] = {"pattern": round(len(names) / len(union), 3) if union else None,
                             "loogle": round(len(lnames) / len(union), 3) if union else None}
            rec["only_pattern"] = sorted(names - lnames)[:15]
            rec["only_loogle"] = sorted(lnames - names)[:15]
            rec["only_counts"] = {"pattern": len(names - lnames), "loogle": len(lnames - names)}
        out.append(rec)
        log(f"{q['id']}: pattern {len(names)} {'(' + err[:60] + ')' if err else ''}"
            + (f"; loogle {rec['loogle']['hits_in_population']} (+{rec['loogle']['hits_outside']} outside); "
               f"union {rec['union']}" if loogle_cmds else ""))
    return {"schema": "CASCADE-PATTERN-COMPARISON-1", "population": pop.label(),
            "loogle": ready or "not run (no --loogle given)",
            "pattern_load_secs": load_secs, "repeat": repeat, "results": out}


def table(res):
    rows = ["| id | kind | pattern hits | Loogle hits (in pop. / outside) | union | recall pattern | recall Loogle "
            "| pattern cold / warm s | Loogle first / warm s |", "|---" * 9 + "|"]
    for r in res["results"]:
        if r["kind"] == "related":
            p = r["pattern"]
            rows.append(f"| {r['id']} | related | {p['counts']} | n/a | | | | {p['cold_secs']} / {p['warm_secs']} | |")
            continue
        p, lg = r["pattern"], r.get("loogle") or {}
        rows.append(f"| {r['id']} | {r['kind']} | {p['hits']}{' (error)' if p['error'] else ''} | "
                    f"{lg.get('hits_in_population', '')} / {lg.get('hits_outside', '')} | {r.get('union', '')} | "
                    f"{(r.get('recall') or {}).get('pattern', '')} | {(r.get('recall') or {}).get('loogle', '')} | "
                    f"{p['cold_secs']} / {p['warm_secs']} | {lg.get('first_query_secs', '')} / {lg.get('warm_secs', '')} |")
    return "\n".join(rows)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--queries", type=pathlib.Path, default=QUERIES)
    r.add_argument("--population", type=pathlib.Path)
    r.add_argument("--loogle", action="append", default=[],
                   help="command starting Loogle on one import-all module of the population (repeat per group)")
    r.add_argument("--repeat", type=int, default=2)
    r.add_argument("--out", type=pathlib.Path)
    r.add_argument("--only", nargs="*", help="query ids")
    a = ap.parse_args(argv)
    qs = json.loads(a.queries.read_text(encoding="utf-8"))["queries"]
    if a.only:
        qs = [q for q in qs if q["id"] in a.only]
    res = run(qs, a.population or default_population(), a.loogle, a.repeat)
    if a.out:
        a.out.write_text(json.dumps(res, indent=1, ensure_ascii=False), encoding="utf-8")
    print(table(res))


if __name__ == "__main__":
    main()
