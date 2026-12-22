#!/usr/bin/env bash
# Freeze the research memory's cards, or lift the freeze (CE-40.3). Converges production and every working edition to
# deploy/files/cards.state. The service does it under its own lock, on its own socket (/cards/freeze, which the
# gateway never forwards), so no restart is needed and no write is cut off: one already running finishes first, and is
# inside the tag. Repeating the step changes nothing. A failure leaves the store as it was, and the step fails.
#   frozen  the head is pushed and tagged on the private repository, then writes are refused, then a backup is sealed
#   open    writes resume on the frozen head; the corpus changes since the freeze go to the deploy log and /var/log/cascade
. "$(dirname "$0")/lib.sh"; need_root
: "${CASCADE_EDITIONS_ROOT:=/srv/cascade-research-editions}"
WANT=$(sed -n 's/^cards=//p' "$DEPLOY_DIR/files/cards.state" | head -1)
case "$WANT" in open) ON=false;; frozen) ON=true;; *) die "files/cards.state: cards=open or cards=frozen";; esac
CORPUS=$(git -C "$REPO_DIR" rev-parse HEAD)
REPLY_DIR=$(mktemp -d); trap 'rm -rf "$REPLY_DIR"' EXIT

freeze() {  # freeze NAME SOCKET -> the service's reply in $REPLY_DIR/NAME; fails, saying why, unless it is ok
  sudo -u cascade-gw python3 -I -c '
import json, socket, sys
sock, on, corpus = sys.argv[1:4]
b = json.dumps({"principal": "cutover:deploy", "on": on == "true", "corpus": corpus,
                "reason": "deploy/files/cards.state"}).encode()
s = socket.socket(socket.AF_UNIX); s.settimeout(300); s.connect(sock)
s.sendall(b"POST /cards/freeze HTTP/1.1\r\nHost: r\r\nContent-Type: application/json\r\nContent-Length: "
          + str(len(b)).encode() + b"\r\nConnection: close\r\n\r\n" + b)
d = b""
while (c := s.recv(65536)): d += c
r = json.loads(d.split(b"\r\n\r\n", 1)[1]); print(json.dumps(r))
sys.exit(0 if r.get("ok") else 1)' "$2" "$ON" "$CORPUS" > "$REPLY_DIR/$1" || die "$1: $(cat "$REPLY_DIR/$1" 2>/dev/null)"
}
field() {  # field NAME PYTHON-EXPRESSION over the reply r
  python3 -I -c 'import json,sys; r=json.load(open(sys.argv[1])); v=eval(sys.argv[2]); print("" if v is None else v)' "$REPLY_DIR/$1" "$2"
}

stopped=""
for e in "$CASCADE_MEMORY_ROOT" "$CASCADE_EDITIONS_ROOT"/*/; do
  if [ "$e" = "$CASCADE_MEMORY_ROOT" ]; then n=production; sock=/run/cascade-research/research.sock
  else n=$(basename "$e"); sock="/run/cascade-research-edition-$n/research.sock"
    [ -d "$e/repo" ] || continue
    [ -S "$sock" ] || { log "WARNING: edition $n is not running, so it was not asked"; stopped="$stopped $n"; continue; }; fi
  freeze "$n" "$sock"
  if [ "$WANT" = frozen ]; then
    if [ "$(field "$n" 'r["already"]')" = True ]; then
      log "$n: already frozen at $(field "$n" 'r["frozen"]["head"]') $(field "$n" 'r["frozen"].get("tag")')"
    else
      log "$n: FROZEN at $(field "$n" 'r["frozen"]["head"]') $(field "$n" 'r["frozen"].get("tag")')"
    fi
  elif [ -n "$(field "$n" 'r["lifted"]')" ]; then
    log "$n: freeze lifted; writes go on from $(field "$n" 'r["head"]')"
    if [ "$n" = production ]; then
      [ "$(field "$n" 'r["head_unchanged"]')" = True ] || log "WARNING: the head is not the frozen $(field "$n" 'r["lifted"].get("head")')"
      since=$(field "$n" 'r["lifted"].get("corpus")'); out=/var/log/cascade/corpus-since-freeze-$(date -u +%Y%m%dT%H%M%SZ).txt
      if [ -n "$since" ] && git -C "$REPO_DIR" log --reverse --no-renames --name-status --format='%n%H %cI %s' "$since..$CORPUS" -- CascadeMemory > "$out"; then
        log "corpus changes since the freeze ($since..$CORPUS): $(grep -cE '^[0-9a-f]{40} ' "$out" || true) commits, all kept in Git and listed in $out"
        grep -E '^[0-9a-f]{40} ' "$out" | while read -r l; do log "  $l"; done || true
      else log "WARNING: the corpus changes since the freeze could not be listed (frozen at corpus '$since')"; fi
    fi
  else log "$n: open, as wanted"; fi
done
# One sealed backup of the frozen head; the marker makes a repeated step retry a failed one and skip a done one.
if [ "$WANT" = frozen ]; then
  head=$(field production 'r["frozen"]["head"]'); mark=/var/lib/cascade-backup/cards-frozen-sealed
  if [ "$(cat "$mark" 2>/dev/null)" != "$head" ]; then
    /usr/local/sbin/cascade-backup run || die "the cards are frozen, but the backup of the frozen head did not succeed: read its output above, then run this step again"
    echo "$head" > "$mark"; log "the frozen head is sealed in a backup; ops_backup_drill now restores and checks it"
  fi
fi
[ "$WANT" = open ] || [ -z "$stopped" ] || die "production is frozen and sealed, but not the stopped edition(s)$stopped: start them and run this step again, or remove them"
