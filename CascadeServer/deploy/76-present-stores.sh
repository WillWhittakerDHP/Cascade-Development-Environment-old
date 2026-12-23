#!/usr/bin/env bash
# The live stores without what investigators wrote to one another, once. Goes after 60-services and 66-library (the code
# that no longer writes or serves it) and 70-backups (the command that seals), before 77-registry. In order, and nothing before the originals are sealed and read back:
#   1. the gateway and the Library stop, so that nothing is written after the seal that is not in it (minutes, all of 2-4)
#   2. commits of a workspace that nothing refers to are bundled into the gateway's state; then cascade-backup
#      seal-before-present: the originals, as the backup kind `before-present`, pushed off-server
#   3. the gateway's records and logs, and the Library's sources, cards and question records
#   4. each live research workspace's checkout and private Git store. One with a job still running is cut when the
#      gateway next can. One whose store cannot be read is named and left whole, and nothing is served from it until
#      it is mended or retired (RECOVERY.md); it does not hold up the step
# However the step ends, killed included, both services start again. The bank's ledger and the commissions' store are
# not touched. Running it again finds nothing to do. A failure leaves the rest undone; run the step again. Before a
# deploy, `present_stores.py workspaces` names the workspaces 4 would leave. To go back: RECOVERY.md, `before-present`.
. "$(dirname "$0")/lib.sh"; need_root
P="$DEPLOY_DIR/present_stores.py"; DONE=/var/lib/cascade-backup/present-stores.done
grep -q 'def words_only' "$CASCADE_OPT/gateway/cascade_gateway/usage.py" || die "run step 60-services first"
grep -q '^SERVED_TYPES' "$CASCADE_OPT/library/cascade_library_service.py" || die "run step 66-library first"
[ ! -e "$DONE" ] || { log "done $(cat "$DONE")"; exit 0; }
gw() { sudo -u cascade-gw env CASCADE_ROOT="$CASCADE_ROOT" CASCADE_REPO_SNAPSHOT="$CASCADE_OPT/src" PYTHONDONTWRITEBYTECODE=1 \
         "$CASCADE_OPT/venv/bin/python" - "$@" < "$P"; }
lib() { sudo -u cascade-library python3 -I -B - library --root "$CASCADE_LIBRARY_ROOT" "$@" < "$P"; }

gateway_jobs_note
# The trap starts the services when the step ends or fails; the unit, which outlives it, when it is killed.
systemd-run --quiet --collect --unit="cascade-present-stores-guard-$$" /bin/sh -c \
  "tail --pid=$$ -f /dev/null; systemctl start cascade-library cascade-gateway" || die "no guard for the services: nothing was stopped"
trap 'systemctl start cascade-library cascade-gateway' EXIT
systemctl stop cascade-gateway cascade-library
log "commits that nothing refers to"; gw workspaces --hold
cascade-backup seal-before-present || die "the originals are not sealed: nothing changed"
log "gateway records and logs"; gw gateway --apply
log "library records"; lib --apply
log "workspaces"; gw workspaces --apply
trap - EXIT
systemctl start cascade-library cascade-gateway
date -u +%FT%TZ > "$DONE"; log "done"
