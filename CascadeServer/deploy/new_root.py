#!/usr/bin/env python3
"""Put every live workspace on a main that has no history in common with the main it was made from.

    new_root.py DEPLOYED_COMMIT        as cascade-gw, with the gateway stopped (deploy step 60)

DEPLOYED_COMMIT is the tip of the former main. While main still shares history with it, and no workspace is owed, there is
nothing to do. A workspace's own commits are made again on main's tip, and its uncommitted files are laid over them: a file
it did not change is main's, one that both changed is merged, and where the two changes overlap the workspace's version stays
and is named. Then the former history leaves its Git store. Each workspace is worked out before it is touched, and what
was worked out is kept in its Git directory until it is done, so a run that was stopped is finished by the next. A
workspace at work, or one that cannot be worked out, is left whole and named, and the exit status is 1.

Bundles of held commits, and the commits of retired workspaces, are bundled on main's tip too, so that a backup of them
can be restored without the former history; one that could not be is named, stays as it was, and is tried again. Release workspaces are named: they are checkouts of Cascade.
"""
import concurrent.futures
import json
import os
import re
import shutil
import sys
import tempfile
import threading
from pathlib import Path

sys.path.insert(0, os.environ.get("CASCADE_GATEWAY_CODE", "/opt/cascade/gateway"))
from cascade_gateway import core as C  # noqa: E402

OWED = C.STATE / "new-root.json"          # the tip of the former main, while a workspace may still stand on it
OID = re.compile(r"[0-9a-f]{40}")


def mirror(*args, **kw):
    return C.git("mirror", "-c", f"safe.directory={C.MIRROR}", *args, bare_dir=C.MIRROR, **kw)


class Line:
    """A former line of commits, newest first, and the commit that takes its place."""

    def __init__(self, former, tip):
        self.order = {c: i for i, c in enumerate(former)}
        self.former, self.tip, self.tree = former[0], tip, mirror("rev-parse", f"{tip}^{{tree}}").strip()
        self.present = set(mirror("rev-list", tip).split())


class Crossing:
    """The commits of the Git store `store`, made again on `line.tip`, in a repository of their own at `gd`."""

    def __init__(self, gd, line, *store):
        self.gd, self.line, self.made, self.base, self.trees, self.overlap = gd, line, {}, {}, {}, set()
        self.git("init", "-q", "--bare")
        borrow(gd, *store, C.MIRROR)

    def git(self, *args, **kw):
        return C.git("crossing", "-c", "merge.renames=false", *args, bare_dir=self.gd, **kw)

    def read(self, c):
        head, _, body = self.git("cat-file", "commit", c).partition("\n\n")
        return re.sub(r"\ngpgsig(?:-sha256)? .*(?:\n .*)*", "", head), body

    def commit(self, c):
        """The commit that stands for `c`, parents first. `base` has the commit of the former main it stands on, None when it
        stands on main, and False when it stands on neither, as the untracked files of a stash do."""
        todo = [c]
        while todo:
            x = todo[-1]
            if x in self.made:
                todo.pop()
            elif x in self.line.order:
                self.made[x], self.base[x] = self.line.tip, x
            elif x in self.line.present:
                self.made[x], self.base[x] = x, None
            else:
                head, body = self.read(x)
                parents = re.findall(r"^parent (\S+)$", head, re.M)
                if wait := [p for p in parents if p not in self.made]:
                    todo += wait
                    continue
                on = [self.base[p] for p in parents]
                bases = [b for b in on if b]
                if not bases:
                    self.made[x], self.base[x] = x, None if None in on else False
                    continue
                if None in on:
                    raise C.GatewayError(f"{x[:12]} stands on both mains")
                self.base[x] = min(bases, key=self.line.order.get)
                tree = self.over(x, self.base[x])
                new = list(dict.fromkeys(self.made[p] for p in parents))
                new = [p for p in new if p != self.line.tip] or new
                if len(new) == 1 and tree == self.git("rev-parse", f"{new[0]}^{{tree}}").strip():
                    self.made[x] = new[0]
                    continue
                keep = [h for h in re.split(r"\n(?! )", head) if not h.startswith(("tree ", "parent "))]
                text = "\n".join([f"tree {tree}", *(f"parent {p}" for p in new), *keep]) + "\n\n" + body
                self.made[x] = self.git("hash-object", "-t", "commit", "-w", "--stdin", input=text).strip()
        return self.made[c]

    def names(self, tree):
        return {p: e for e, p in (x.split("\t", 1) for x in self.git("ls-tree", "-rz", tree).split("\0") if x)}

    def over(self, x, base):
        """The tree of main's tip with what the commit or tree `x` changed since the former main's `base`."""
        was, own = (self.git("rev-parse", f"{t}^{{tree}}").strip() for t in (base, x))
        if own in (was, self.line.tree):
            return self.line.tree
        if (was, own) in self.trees:
            return self.trees[was, own]
        who = ("-c", "user.name=x", "-c", "user.email=x")
        one = self.git(*who, "commit-tree", was, "-m", "x").strip()
        ours, theirs = (self.git(*who, "commit-tree", t, "-p", one, "-m", "x").strip() for t in (own, self.line.tree))
        tree, *both = self.git("merge-tree", "--write-tree", "--no-messages", "-z", ours, theirs, check=False).split("\0")
        if not OID.fullmatch(tree):
            raise C.GatewayError("its files could not be merged with main's")
        mine, main = self.names(own), self.names(self.line.tree)
        both = {e.split("\t", 1)[1] for e in both if e}
        # a version that the former main once had there is not the workspace's alone: main went on from it
        past = {p for p in both if p in mine and mine[p].split()[2] in mirror("log", "--format=", "--raw", "--no-abbrev", "--no-renames", "-m", self.line.former, "--", p).split()}
        if both:
            with tempfile.TemporaryDirectory(dir=self.gd) as d:
                index = {"env_extra": {"GIT_INDEX_FILE": d + "/index"}}
                self.git("read-tree", tree, **index)
                self.git("update-index", "-z", "--index-info", **index, input="".join(f"0 {'0' * 40}\t{p}\0" for p in both)
                         + "".join("{0} {2}\t{3}\0".format(*e.split(), p) for p in both if (e := (main if p in past else mine).get(p))))
                tree = self.git("write-tree", **index).strip()
            self.overlap |= both - past
        if not self.names(tree).keys() <= mine.keys() | main.keys():
            raise C.GatewayError("a file of the workspace and a directory of main have the same name")
        self.trees[was, own] = tree
        return tree

    def bundle(self, heads, out):
        """The commits `heads`, bundled on main's tip."""
        new = {self.commit(c) for c in heads} - self.line.present
        if new:
            self.git("update-ref", "--stdin", input="".join(f"update refs/held/{c} {c}\n" for c in new))
            tmp = out.with_name(f".{out.name}.tmp")
            out.parent.mkdir(parents=True, exist_ok=True)
            self.git("bundle", "create", "-q", str(tmp), "--stdin", input="".join(f"refs/held/{c}\n" for c in new) + f"^{self.line.tip}\n")
            if {x.split()[0] for x in self.git("bundle", "list-heads", str(tmp)).splitlines()} != new:
                raise C.GatewayError("the bundle is not whole")
            os.replace(tmp, out)
        return bool(new)


def borrow(gd, *stores):
    (gd / "objects/info").mkdir(exist_ok=True)
    (gd / "objects/info/alternates").write_text("".join(f"{s}/objects\n" for s in stores))


def cross(ws, line):
    """One live workspace. Returns the files whose changes overlapped with main's, None when it stands on main."""
    gd = C.ws_gitdir(ws)
    work = gd / "new-root"
    journal = work / "journal.json"
    if not journal.exists():
        shutil.rmtree(work, ignore_errors=True)
        head = C.git(ws, "rev-parse", "HEAD").strip()
        x = Crossing(work, line, gd)
        refs = dict(r.split() for r in C.git(ws, "for-each-ref", "--format=%(refname) %(objectname)").splitlines())
        kept = {r: c for r, c in refs.items() if r.startswith("refs/heads/") or r == "refs/stash"}
        new = {r: x.commit(c) for r, c in {**kept, "HEAD": head}.items()}
        if any(x.base[c] is False for c in {*kept.values(), head}):
            raise C.GatewayError("it does not stand on the former main")
        if all(new[r] == c for r, c in {**kept, "HEAD": head}.items()) and not set(refs.values()) & line.order.keys():
            shutil.rmtree(work)
            return None
        C.hold_commits(ws)
        C.git(ws, "add", "-A", "--sparse")
        was = C.git(ws, "write-tree").strip()
        now = x.over(was, x.base[head]) if x.base[head] else was
        C.atomic_json(journal, {"was": was, "now": now, "refs": new, "drop": sorted(refs.keys() - kept.keys()), "overlap": sorted(x.overlap)})
    j = json.loads(journal.read_text())
    borrow(gd, work, C.MIRROR)
    lay(ws, gd, j["was"], j["now"])
    base = C.get_ws(ws).get("base")
    ours = f"refs/remotes/origin/{base if base == 'atlas' else 'main'}"
    detached = [] if C.git(ws, "symbolic-ref", "-q", "HEAD", check=False).strip() else ["HEAD"]
    C.git(ws, "update-ref", "--no-deref", "--stdin", input="".join(f"delete {r}\n" for r in j["drop"] if r != ours) + "".join(
        f"update {r} {c}\n" for r, c in {**{r: c for r, c in j["refs"].items() if r != "HEAD" or detached}, ours: line.tip}.items()))
    C.git(ws, "read-tree", "HEAD")
    C.git(ws, "update-index", "-q", "--refresh", check=False)
    if C.git(ws, "config", "--bool", "core.sparseCheckout", check=False).strip() == "true":
        C.git(ws, "sparse-checkout", "reapply")
    # the store keeps its own commits and main's tip, and nothing of the former main
    if mirror("rev-parse", "-q", "--verify", f"{line.tip}^", check=False).strip():
        (gd / "shallow").write_text(line.tip + "\n")
    else:
        (gd / "shallow").unlink(missing_ok=True)
    for ref in ("FETCH_HEAD", "ORIG_HEAD"):
        (gd / ref).unlink(missing_ok=True)
    C.git(ws, "reflog", "expire", "--expire=now", "--all")
    C.git(ws, "repack", "-adq")                    # what it borrowed and refers to, it now has
    (gd / "objects/info/alternates").unlink()
    C.git(ws, "rev-list", "--objects", "--quiet", "--all", "HEAD")
    C.git(ws, "prune", "--expire=now")
    C._mark(ws, head_at_creation=line.tip, base=base if base == "atlas" else "main")
    shutil.rmtree(work)
    return j["overlap"]


def lay(ws, gd, was, now):
    """The checkout, from the tree `was` to the tree `now`. What is on disk and is not `was` stays."""
    repo = C.WS_ROOT / ws / "repo"
    changed = [x for x in C.git(ws, "diff-tree", "-r", "-z", "--no-renames", "--name-status", was, now).split("\0") if x]
    with tempfile.TemporaryDirectory(dir=gd) as d:
        index = {"GIT_INDEX_FILE": d + "/index"}
        C.git(ws, "read-tree", was, env_extra=index)
        C.git(ws, "update-index", "-q", "--refresh", env_extra=index, check=False)
        other = set(C.git(ws, "diff-files", "--name-only", "-z", env_extra=index).split("\0"))
        write = []
        for how, p in zip(changed[::2], changed[1::2]):
            if p in other or how == "A" and os.path.lexists(repo / p):
                continue
            if how != "D":
                write.append(p)
                continue
            (repo / p).unlink()
            for up in (repo / p).parents:
                if up == repo or any(up.iterdir()):
                    break
                up.rmdir()
        C.git(ws, "read-tree", now, env_extra=index)
        C.git(ws, "checkout-index", "-f", "-z", "--stdin", env_extra=index, input="".join(p + "\0" for p in write))


def rebundle(line, state):
    """What is kept in bundles: held commits, and the branches of retired workspaces, whose stores stay as they are."""
    failed = []
    retired = [f.stem for f in (C.STATE / "workspaces").glob("*.json") if (m := json.loads(f.read_text())).get("retired_at")
               and (m.get("kind") or "research") == "research" and m.get("base") != "atlas" and C.ws_gitdir(f.stem).is_dir()]
    for ws, f in [*((None, f) for f in sorted(C.HELD.glob("*/*.bundle"))), *((ws, C.HELD / ws / "retired.bundle") for ws in sorted(retired))]:
        if (name := str(f.relative_to(C.HELD))) in state["bundled"]:
            continue
        with tempfile.TemporaryDirectory(dir=C.STATE) as d:
            try:
                x = Crossing(Path(d) / "x.git", line, *([C.ws_gitdir(ws)] if ws else []))
                if ws:
                    heads = C.git(ws, "for-each-ref", "--format=%(objectname)", "refs/heads", "refs/stash", bare_dir=C.ws_gitdir(ws)).split()
                else:
                    with f.open("rb") as b:
                        needs = [s[1:41].decode() for s in iter(b.readline, b"\n") if s.startswith(b"-")]
                    x.git("update-ref", "--stdin", input="".join(f"create refs/needs/{c} {c}\n" for c in needs))
                    heads = [s.split()[0] for s in x.git("bundle", "unbundle", str(f)).splitlines()]
                x.bundle(heads, f) or ws or f.unlink()
                state["bundled"].append(name)
                C.atomic_json(OWED, state)
            except Exception as e:  # noqa: BLE001 — the bundle stays as it was
                failed.append(f"{ws or name} ({e})")
    return failed


def main(deployed):
    tip = mirror("rev-parse", "refs/heads/main").strip()
    state = json.loads(OWED.read_text()) if OWED.exists() else {"former": deployed, "bundled": []}
    former = mirror("rev-list", "--topo-order", state["former"], "--", check=False).split()
    if not former:
        print(f"new_root: the mirror does not hold {state['former']}; no workspace was looked at")
        return 1 if OWED.exists() else 0
    line = Line(former, tip)
    if line.present & line.order.keys():
        return 0
    C.atomic_json(OWED, state)
    page = mirror("rev-parse", "-q", "--verify", "refs/heads/atlas", check=False).strip()
    done, left, release, lock = 0, [], [], threading.Lock()

    def one(ws):
        nonlocal done
        m = json.loads(C.ws_meta_path(ws).read_text())
        if m.get("retired_at") or not (C.WS_ROOT / ws / "repo").is_dir():
            return
        if (m.get("kind") or "research") != "research":
            return release.append(ws)
        try:
            if C.at_work(ws):
                raise C.GatewayError("a job of it runs")
            its = line
            if m.get("base") == "atlas":
                drawn = C.git(ws, "rev-parse", "-q", "--verify", "refs/remotes/origin/atlas", check=False).strip()
                if not page or not drawn:
                    raise C.GatewayError("there is no atlas branch to put it on")
                its = Line(mirror("rev-list", "--topo-order", drawn).split(), page)
                if its.present & its.order.keys():
                    return
            overlap = cross(ws, its)
            with lock:
                done += overlap is not None
                if overlap:
                    print(f"new_root: {ws}: both it and main changed these, and its version stays: {', '.join(overlap[:40])}")
        except Exception as e:  # noqa: BLE001 — named, and tried again by the next run
            left.append(f"{ws} ({str(e)[:300]})")
    with concurrent.futures.ThreadPoolExecutor(min(8, os.cpu_count() or 2)) as pool:
        list(pool.map(one, sorted(f.stem for f in (C.STATE / "workspaces").glob("*.json"))))
    kept = rebundle(line, state)
    print(f"new_root: {done} workspaces now stand on {tip}")
    if release:
        print(f"new_root: checkouts of Cascade, not looked at: {', '.join(sorted(release))}")
    if kept:
        print("new_root: bundles that still need the former history: " + "; ".join(sorted(kept)))
    if left:
        print("new_root: left as they were: " + "; ".join(sorted(left)))
    elif not kept:
        OWED.unlink()
    return 1 if left else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
