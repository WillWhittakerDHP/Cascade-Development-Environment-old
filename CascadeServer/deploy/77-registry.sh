#!/usr/bin/env bash
# The commission registry (CE-40.6). Converges the server to files/registry.state (what each word means is said there).
# Forward, each part only once the one before it holds:
#   1. the inherited store is off-server, asked of the backup repository itself, and holds what the working edition had
#   2. commission writes pause; the store as it is, its journals and the staged archives are sealed as the kind
#      `inherited-records`, read back, pushed, and found on the backup repository
#   3. a new store is built from it, checked, and put in its place; the old one goes to $CASCADE_RECOVERY_ROOT (root only)
#   4. what is no longer read is set aside too, and one backup is made of the result
# A failure before 3 leaves everything as it was. A failure in 3 puts the old store back, now or when the
# step is next run. Run the step again after either.
. "$(dirname "$0")/lib.sh"; need_root
CM="$CASCADE_COMMISSIONS_ROOT"; R="$CASCADE_MEMORY_ROOT"; ASIDE="$CASCADE_RECOVERY_ROOT/records"
TOOL="$CASCADE_OPT/research/registry_renew.py"; BACKUP=/usr/local/sbin/cascade-backup
WANT=$(sed -n 's/^registry=//p' "$DEPLOY_DIR/files/registry.state" | head -1)
case "$WANT" in renewed|inherited) ;; *) die "files/registry.state: registry=renewed or registry=inherited";; esac
MARK="$CM/swapping"          # there while the stores change places: it names where the one that was in place went
unswap() {  # the store that was in place comes back, with its journal; what was built is kept as repo.failed
  local old; old=$(cat "$MARK")
  systemctl stop cascade-research || true
  if [ -d "$old/repo" ]; then
    rm -rf "$CM/repo.failed"; [ ! -e "$CM/repo" ] || mv "$CM/repo" "$CM/repo.failed"
    mv "$old/repo" "$CM/repo"; chown -R cascade-research:cascade-research "$CM/repo"; fi
  if [ -d "$old/requests" ]; then
    [ ! -d "$R/requests" ] || cp -an "$R/requests/." "$old/requests/"
    rm -rf "$R/requests"; mv "$old/requests" "$R/requests"; chown -R cascade-research:cascade-research "$R/requests"; fi
  rmdir "$old" 2>/dev/null || true; rm -f "$MARK"; systemctl start cascade-research
}
if [ -f "$MARK" ]; then log "a change of stores was cut short: undoing it"; unswap; fi
[ -d "$CM/repo/.git" ] || die "there is no registry here: run step 65"
HAVE=inherited; [ -f "$CM/repo/REGISTRY.json" ] && HAVE=renewed

pause() {  # pause true|false: the service holds commission writes; every write already running has finished on return
  sudo -u cascade-gw python3 -I -c '
import json, socket, sys
b = json.dumps({"principal": "cutover:registry", "on": sys.argv[1] == "true", "reason": "the registry is being renewed"}).encode()
s = socket.socket(socket.AF_UNIX); s.settimeout(300); s.connect("/run/cascade-research/research.sock")
s.sendall(b"POST /commission/pause HTTP/1.1\r\nHost: r\r\nContent-Length: " + str(len(b)).encode() + b"\r\nConnection: close\r\n\r\n" + b)
d = b""
while (c := s.recv(65536)): d += c
sys.exit(0 if json.loads(d.split(b"\r\n\r\n", 1)[1]).get("ok") else "the pause was refused: %r" % d[-300:])' "$1"
}
as_service() { sudo -u cascade-research env -i PATH=/usr/bin:/bin HOME="$R" python3 -I -B "$TOOL" "$@"; }
commissions_status 'c = r["commissions"]; sys.exit(0 if r["valid"] else "the registry is not valid: %s" % r["errors"])' || die "nothing was changed"
if [ -f "$CM/commissions-paused" ] && ! grep -q '^cutover:registry ' "$CM/commissions-paused"; then
  die "commission writes are paused by something else ($(head -c 200 "$CM/commissions-paused")): nothing was changed"; fi

swap() {  # swap NEWREPO OLDDIR [journal]: the store in place (and its journal) goes to OLDDIR, NEWREPO takes its place
  install -d -m 700 "$CASCADE_RECOVERY_ROOT" "$(dirname "$2")" "$2"
  echo "$2" > "$MARK"
  if systemctl stop cascade-research && mv "$CM/repo" "$2/repo" && mv "$1" "$CM/repo" \
     && { [ -z "${3:-}" ] || { mv "$R/requests" "$2/requests" && install -d -m 700 "$R/requests"; }; } \
     && chown -R cascade-research:cascade-research "$CM/repo" "$R/requests" && systemctl start cascade-research \
     && commissions_status 'sys.exit(0 if r["valid"] else "not valid: %s" % r["errors"])'; then rm -f "$MARK"
  else unswap; pause false; die "the store was put back; what was built is in $CM/repo.failed"; fi
}
held=""; trap '[ -z "$held" ] || { pause false || true; rm -rf "$CM/repo.new" "$CM/repo.old" "$CM/declarations.json"; }' EXIT

if [ "$WANT" = renewed ] && [ "$HAVE" = inherited ]; then
  log "the inherited store: is it off-server, and does the registry hold what the working edition had?"
  if [ -d "$R/repo/.git" ]; then
    $BACKUP offsite-has inherited || die "the kind \`inherited\` is not on the backup repository: deploy the previous release's step 75 first. Nothing was changed"
    ed="$CASCADE_EDITIONS_ROOT/c-trial-1/repo"
    python3 -I -B "$TOOL" check --old "$CM/repo" --cards "$R/repo" $([ ! -d "$ed" ] || echo --edition "$ed") || die "the registry lacks what is named above. Nothing was changed"
  fi
  map="$CASCADE_RECOVERY_ROOT/declarations.json"
  # the map may be handed over in a workspace, which registry.state names; the build below refuses anything but ids, names and digests
  from=$(sed -n 's/^declarations=\([a-z0-9-]*\)$/\1/p' "$DEPLOY_DIR/files/registry.state" | head -1)
  if [ -n "$from" ] && [ ! -f "$map" ]; then
    src="$CASCADE_ROOT/workspaces/$from/declarations.json"
    { [ -f "$src" ] && [ ! -L "$src" ] && [ "$(stat -c %s "$src")" -lt 20000000 ]; } || die "registry.state names the workspace $from, and it holds no declarations.json. Nothing was changed"
    install -d -m 700 "$CASCADE_RECOVERY_ROOT"; install -m 600 "$src" "$map"; fi
  if [ -f "$map" ]; then install -m 600 -o cascade-research -g cascade-research "$map" "$CM/declarations.json"
  else log "WARNING: $map is absent: former claims keep their ids, and name no declarations"; fi
  held=yes; pause true
  $BACKUP seal-records
  rm -rf "$CM/repo.new" "$CM/repo.failed"
  as_service build --old "$CM/repo" --new "$CM/repo.new" $([ ! -f "$CM/declarations.json" ] || echo --declarations "$CM/declarations.json")
  held=""; rm -f "$CM/declarations.json"
  swap "$CM/repo.new" "$ASIDE/$(date -u +%Y%m%dT%H%M%SZ)" journal
  pause false; log "the registry is renewed"
  HAVE=renewed
elif [ "$WANT" = inherited ] && [ "$HAVE" = renewed ]; then
  old=$(ls -d "$ASIDE"/*/ 2>/dev/null | sort | tail -1); old=${old%/}
  [ -d "$old/repo/.git" ] || die "the store it came from is not in $ASIDE: restore it from the archive \`inherited-records\` first (RECOVERY.md)"
  log "putting back the store of $(basename "$old")"
  held=yes; pause true
  rm -rf "$CM/repo.old"; cp -a "$old/repo" "$CM/repo.old"; chown -R cascade-research:cascade-research "$CM/repo.old"
  as_service replay --renewed "$CM/repo" --old "$CM/repo.old"
  held=""
  swap "$CM/repo.old" "$CASCADE_RECOVERY_ROOT/renewed/$(date -u +%Y%m%dT%H%M%SZ)"
  [ ! -d "$old/transcripts" ] || [ -e "$CM/transcripts" ] || { cp -a "$old/transcripts" "$CM/"; chown -R cascade-research:cascade-research "$CM/transcripts"; }
  if [ -d "$old/requests" ]; then cp -an "$old/requests/." "$R/requests/"; chown -R cascade-research:cascade-research "$R/requests"; fi
  h="$CASCADE_ROOT/shared/historical-archives"; [ ! -d "$old/historical-archives" ] || [ -e "$h" ] || cp -a "$old/historical-archives" "$h"
  for k in research atlas historical; do [ ! -d "$old/backups/$k" ] || [ -e "/var/lib/cascade-backup/repo/$k" ] || cp -a "$old/backups/$k" /var/lib/cascade-backup/repo/; done
  pause false; log "the store is back, with everything written since. A commit from before the renewal can now be deployed"
  exit 0
else
  log "the registry is $HAVE, as wanted"
  [ ! -f "$CM/commissions-paused" ] || pause false      # left by a run that was killed
fi
[ "$HAVE" = renewed ] || exit 0

# What nothing reads any more. Moved, never deleted, except what is made again from Git.
last=$(ls -d "$ASIDE"/*/ 2>/dev/null | sort | tail -1); last=${last%/}
if [ -n "$last" ]; then
  aside() { [ ! -e "$1" ] || [ -e "$last/$2" ] || { install -d -m 700 "$(dirname "$last/$2")"; mv "$1" "$last/$2"; log "set aside: $1"; }; }
  aside "$CM/transcripts" transcripts
  aside "$CASCADE_ROOT/shared/historical-archives" historical-archives
  if [ -d "$CASCADE_ROOT/state/gateway/questions" ] && [ ! -e "$last/questions" ]; then
    cp -a "$CASCADE_ROOT/state/gateway/questions" "$last/questions"; fi
fi
[ ! -d "$CASCADE_ROOT/state/gateway/questions" ] || python3 -I -B "$TOOL" questions "$CASCADE_ROOT/state/gateway/questions"
if [ -d "$CASCADE_ROOT/state/gateway/expindex" ]; then        # an index of past commits, made from Git; the gateway keeps units alone
  find "$CASCADE_ROOT/state/gateway/expindex" -mindepth 1 -maxdepth 1 ! -name units -exec rm -rf {} +; fi
commissions_status 'c = r["commissions"]; print("commissions:", c["count"], c["by_state"], "head", c["head"][:12], "paused" if c["paused"] else "")
sys.exit(0 if r["valid"] else 1)'
if [ -n "$last" ] && [ ! -e "$last/backed-up" ]; then
  $BACKUP run || die "the registry is renewed, and the backup of it did not succeed: read its output above, then run this step again"
  touch "$last/backed-up"
fi
if [ -n "$last" ]; then
  for k in research atlas historical; do aside "/var/lib/cascade-backup/repo/$k" "backups/$k"; done
  chown -R root:root "$last"; chmod -R go-rwx "$last"
fi
