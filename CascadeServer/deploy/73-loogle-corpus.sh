#!/usr/bin/env bash
# Loogle over Cascade (CE-38 follow-up): one Loogle index of the adopted foundation and the whole research corpus at
# the deployed commit, served by search_theorems(match="loogle").
#   shared/loogle/corpus/<key>/                 lib/ (the corpus's compiled modules and CascadeLoogle.olean, which
#                                               imports them all), CascadeLoogle.loogle-index, index.json
#   shared/loogle/corpus/wanted.json            the key this deploy wants (so the gateway can say whether the index
#                                               it serves is current)
#   shared/loogle/corpus/current.json           the newest complete index; the gateway and cascade-job read this
# key = corpus--<ordinary build>--<git tree id of CascadeMemory, 12>--loogle-<Loogle commit, 12>: a deploy that does
# not change CascadeMemory, the build or Loogle finds its index present and does nothing.
# Runs after the gateway restarts (step 60), so a deploy is never held up by it. The build exports CascadeMemory and
# VERSIONS.json from the deployed commit, compiles the tree and the maintained files against the ordinary build
# (CascadeMemory/consolidation/loogle_corpus.py, in the tools' portable mode) and indexes the result: about 10 GiB
# of memory at the indexing peak (measured locally on 22 Dec 2026: 10.3 GiB, 290 s; 420 MB index). It takes no
# admission hold, unlike the Mathlib index (step 47): it must not stop research on every deploy, so it runs as
# cascade-lean under systemd with MemoryMax=index_memory_max, below research on the CPU, and is deferred when
# MemAvailable is under index_min_available_gib. Until it is built the previous index keeps serving, labelled stale.
. "$(dirname "$0")/lib.sh"; need_root
CFG="$SERVER_DIR/config/loogle.json"; L="$CASCADE_ROOT/shared/loogle"; C="$L/corpus"
cfgv() { python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1])).get(sys.argv[2], sys.argv[3]))' "$CFG" "$1" "$2"; }
[ "$(cfgv corpus_index false)" = True ] || { log "Cascade corpus index: off (config/loogle.json corpus_index)"; exit 0; }
cur="$L/current.json"; [ -f "$cur" ] || { log "WARNING Cascade corpus index: no staged Loogle binary (step 46); nothing built"; exit 0; }
read -r BIN COMMIT SEL < <(python3 -I -c 'import json,sys; c=json.load(open(sys.argv[1])); print(c["bin"], c["commit"], c["toolchain"])' "$cur")
store="$CASCADE_ROOT/shared/foundations"
read -r BUILD BTC < <(python3 -I - "$REPO_DIR" "$store" <<'PY'
import json, sys, os
repo, store = sys.argv[1:3]
sys.path.insert(0, os.path.join(repo, "scripts"))
import cascade_versions as cv
b = cv.ordinary_build(None, cv.load(repo))["name"]
ident = json.load(open(os.path.join(store, b, "identity.json")))
print(ident["build_id"], ident["toolchain"]["elan"])
PY
)
[ "$BTC" = "$SEL" ] || { log "WARNING Cascade corpus index: Loogle was built with $SEL, the ordinary build uses $BTC; nothing built"; exit 0; }
name=$(python3 -I -c 'import sys,os; sys.path.insert(0, os.path.join(sys.argv[1], "scripts")); import cascade_versions as cv; print(cv.ordinary_build(None, cv.load(sys.argv[1]))["name"])' "$REPO_DIR")
project=$(realpath "$store/$name")/project
[ -d "$project/.lake/build/lib/lean" ] || { log "WARNING Cascade corpus index: the ordinary build $name has no compiled project"; exit 0; }
rev=$(git -C "$REPO_DIR" rev-parse HEAD); tid=$(git -C "$REPO_DIR" rev-parse HEAD:CascadeMemory)
key="corpus--$BUILD--${tid:0:12}--loogle-${COMMIT:0:12}"
install -d -o cascade-lean -g cascade-lean -m 755 "$C"
python3 -I -c 'import json,sys,time; json.dump({"key": sys.argv[2], "source_revision": sys.argv[3], "foundation_build": sys.argv[4], "at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}, open(sys.argv[1] + ".tmp", "w"), indent=1)' \
  "$C/wanted.json" "$key" "$rev" "$BUILD" && mv "$C/wanted.json.tmp" "$C/wanted.json"
point() {  # make $1 the served index (atomic), keep it and the one it replaces, remove older ones
  local prev; prev=$(python3 -I -c 'import json,sys; print(json.load(open(sys.argv[1])).get("key",""))' "$C/current.json" 2>/dev/null || true)
  python3 -I - "$C/current.json" "$1" "$C/$1/index.json" <<'PY'
import json, sys, os
out, key, meta = sys.argv[1:4]
m = json.load(open(meta))
json.dump({"key": key, **{k: m.get(k) for k in ("source_revision", "foundation_build", "modules_indexed", "built_at")}},
          open(out + ".tmp", "w"), indent=1)
os.replace(out + ".tmp", out)
PY
  chmod a+r "$C/current.json"
  for d in "$C"/corpus--*; do
    [ -d "$d" ] || continue
    case "$(basename "$d")" in "$1"|"$prev") ;; *) rm -rf "$d";; esac
  done
}
dir="$C/$key"
if [ -f "$dir/index.json" ] && [ -f "$dir/CascadeLoogle.loogle-index" ]; then
  point "$key"; log "Cascade corpus index $key present"; exit 0
fi
min=$(cfgv index_min_available_gib 15); mem=$(cfgv index_memory_max 14G); runmax=$(cfgv index_runtime_max_secs 7200)
avail=$(awk '/MemAvailable/ {printf "%d", $2/1048576}' /proc/meminfo)
[ "$avail" -ge "$min" ] || { log "WARNING Cascade corpus index deferred: MemAvailable ${avail} GiB < ${min} GiB (the previous index keeps serving, labelled stale)"; exit 0; }
# src (the export) and tree (the tree's build, kept: keyed by content, so the next deploy recompiles only what
# changed) stay at fixed paths; out is this build's result
work="$C/build"; install -d -o cascade-lean -g cascade-lean "$work" "$work/tree"
rm -rf "$work/src" "$work/out"; install -d -o cascade-lean -g cascade-lean "$work/src"
git -C "$REPO_DIR" archive "$rev" CascadeMemory VERSIONS.json | tar -x -C "$work/src"
chown -R cascade-lean:cascade-lean "$work/src"
jobs=$(( $(nproc) / 4 )); [ "$jobs" -ge 1 ] || jobs=1; [ "$jobs" -le 4 ] || jobs=4
tcb="$CASCADE_ROOT/shared/elan/toolchains/$(echo "$SEL" | sed 's#/#--#; s#:#---#')/bin"
unit="cascade-loogle-corpus-$(date +%s)"
cleanup() { local rc=$?; systemctl stop "$unit" 2>/dev/null || true; rm -rf "$work/out" "$work/src"; exit "$rc"; }
trap cleanup EXIT
trap 'exit 130' INT TERM HUP
log "building the Cascade corpus index $key (MemoryMax=$mem, -j $jobs, MemAvailable ${avail} GiB)"
t0=$(date +%s)
# In the background with `wait`, as in step 47, so a signal stops the unit at once. The memory peak is measured by
# loogle_corpus.py on the indexing process itself (index.json memory_peak): systemd-run's closing summary counts only
# what was charged to the unit and read 1.5M for a build of over 10 GiB (#518).
( systemd-run --wait --pipe --collect --unit="$unit" --uid=cascade-lean --gid=cascade-lean \
  --property=MemoryMax="$mem" --property=MemorySwapMax=0 --property=CPUWeight=25 --property=Nice=10 \
  --property=RuntimeMaxSec="$runmax" --working-directory="$work/src" \
  --setenv=HOME="$work" --setenv=PATH="$tcb:/usr/bin:/bin" --setenv=CASCADE_FOUNDATION="$project" \
  --setenv=CASCADE_CONSOLIDATION_PORTABLE=1 \
  /usr/bin/python3 -I -B "$work/src/CascadeMemory/consolidation/loogle_corpus.py" build --out "$work/out" \
    --loogle "$BIN" -j "$jobs" --foundation-build "$BUILD" --source-revision "$rev" --work "$work/tree" \
  2>&1 | tee /tmp/cascade-loogle-corpus.log | tail -8 ) &
wait $! || true      # a failed build is recorded below, not a failed deploy
secs=$(( $(date +%s) - t0 ))
if [ ! -s "$work/out/CascadeLoogle.loogle-index" ] || [ ! -f "$work/out/index.json" ]; then
  # recorded for the gateway (it reports the failure beside the index it still serves); the deploy itself stands
  python3 -I -c 'import json,sys,time; json.dump({"key": sys.argv[2], "secs": int(sys.argv[3]), "at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "log_tail": open(sys.argv[4], errors="replace").read()[-1500:]}, open(sys.argv[1], "w"), indent=1)' \
    "$C/last-failure.json" "$key" "$secs" /tmp/cascade-loogle-corpus.log || true
  chmod a+r "$C/last-failure.json" 2>/dev/null || true
  log "WARNING Cascade corpus index $key was not built (${secs}s; see /tmp/cascade-loogle-corpus.log); the previous index keeps serving"
  exit 0
fi
rm -f "$C/last-failure.json"
peak=$(python3 -I - "$work/out/index.json" "$key" "$COMMIT" "$secs" <<'PY'
import json, sys
p, key, commit, secs = sys.argv[1:5]
m = json.load(open(p))
m.update(key=key, loogle_commit=commit, total_secs=int(secs))
json.dump(m, open(p, "w"), indent=1, sort_keys=True)
b = (m.get("memory_peak") or {}).get("bytes")
print(f"{b / 2**30:.1f} GiB" if b else "unmeasured")
PY
)
chown -R cascade-lean:cascade-lean "$work/out"; chmod -R a+rX,go-w "$work/out"
rm -rf "$dir"; mv "$work/out" "$dir"
point "$key"
log "Cascade corpus index $key: ${secs}s, indexing process peak ${peak}, $(du -sh "$dir" | cut -f1)"
