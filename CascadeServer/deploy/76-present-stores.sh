#!/usr/bin/env bash
# The live stores without what investigators wrote to one another, once. Goes after 60-services and 66-library (the code
# that no longer writes or serves it) and 70-backups (the command that seals), before 77-registry. In order, and nothing before the originals are sealed and read back:
#   1. cascade-backup seal-before-present   the originals, as the backup kind `before-present`, pushed off-server
#   2. the gateway's records and logs, with the gateway stopped (seconds)
#   3. the Library's sources, cards and question records, with its service stopped (seconds)
#   4. each live research workspace's checkout and private Git store, with everything running (minutes)
# The bank's ledger and the commissions' store are not touched. Running it again finds nothing to do. A failure leaves
# the rest undone; run the step again. To go back: RECOVERY.md, `before-present`.
. "$(dirname "$0")/lib.sh"; need_root
P="$DEPLOY_DIR/present_stores.py"; DONE=/var/lib/cascade-backup/present-stores.done
grep -q 'def words_only' "$CASCADE_OPT/gateway/cascade_gateway/usage.py" || die "run step 60-services first"
grep -q '^SERVED_TYPES' "$CASCADE_OPT/library/cascade_library_service.py" || die "run step 66-library first"
[ ! -e "$DONE" ] || { log "done $(cat "$DONE")"; exit 0; }
gw() { sudo -u cascade-gw env CASCADE_ROOT="$CASCADE_ROOT" CASCADE_REPO_SNAPSHOT="$CASCADE_OPT/src" PYTHONDONTWRITEBYTECODE=1 \
         "$CASCADE_OPT/venv/bin/python" - "$@" < "$P"; }
lib() { sudo -u cascade-library python3 -I -B - library --root "$CASCADE_LIBRARY_ROOT" "$@" < "$P"; }

cascade-backup seal-before-present || die "the originals are not sealed: nothing changed"
log "gateway records and logs"; gateway_jobs_note
trap 'systemctl start cascade-library cascade-gateway' EXIT
systemctl stop cascade-gateway cascade-library
gw gateway --apply
log "library records"; lib --apply
trap - EXIT
systemctl start cascade-library cascade-gateway
log "workspaces"; gw workspaces --apply || die "some workspaces were left as they were (above); run this step again"
date -u +%FT%TZ > "$DONE"; log "done"
