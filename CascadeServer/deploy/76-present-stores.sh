#!/usr/bin/env bash
# The live stores without what investigators wrote to one another. It runs when present_stores.py counts any of it in the
# gateway's or the Library's records, as after either is restored from an archive older than this step, a copy of the
# foundation, books included, that an earlier Lab made in a workspace's home, or a live research workspace, not of an
# engineering (CE-) commission, that stands on a commit of main investigators are not served. Goes after 60-services and 66-library (the code
# that neither writes nor serves it). It makes no copy of what it takes out. In order:
#   1. the gateway and the Library stop, so that nothing is written meanwhile (minutes, all of 2-3)
#   2. each live research workspace's checkout and private Git store. One with a job still running is cut when the
#      gateway next can. One whose store cannot be read is named and left whole, and nothing is served from it until
#      it is mended or retired (RECOVERY.md); it does not hold up the step
#   3. the gateway's records and logs, those copies of the foundation, and the Library's sources, cards and question
#      records: last, because a step that ended before them is known by them to be unfinished
# However the step ends, killed included, both services start again. The bank's ledger and the commissions' store are
# not touched. Running it again finds nothing to do. A failure leaves the rest undone; run the step again. Before a
# deploy, `present_stores.py workspaces` names the workspaces 2 would leave. RECOVERY.md has the rest.
. "$(dirname "$0")/lib.sh"; need_root
P="$DEPLOY_DIR/present_stores.py"
grep -q 'def words_only' "$CASCADE_OPT/gateway/cascade_gateway/usage.py" || die "run step 60-services first"
grep -q '^SERVED_TYPES' "$CASCADE_OPT/library/cascade_library_service.py" || die "run step 66-library first"
gw() { sudo -u cascade-gw env CASCADE_ROOT="$CASCADE_ROOT" CASCADE_REPO_SNAPSHOT="$CASCADE_OPT/src" PYTHONDONTWRITEBYTECODE=1 \
         "$CASCADE_OPT/venv/bin/python" - "$@" < "$P"; }
lib() { sudo -u cascade-library python3 -I -B - library --root "$CASCADE_LIBRARY_ROOT" "$@" < "$P"; }
if gw gateway && lib; then log "nothing to take out"; exit 0; fi

gateway_jobs_note
# The trap starts the services when the step ends or fails; the unit, which outlives it, when it is killed.
systemd-run --quiet --collect --unit="cascade-present-stores-guard-$$" /bin/sh -c \
  "tail --pid=$$ -f /dev/null; systemctl start cascade-library cascade-gateway" || die "no guard for the services: nothing was stopped"
trap 'systemctl start cascade-library cascade-gateway' EXIT
systemctl stop cascade-gateway cascade-library
log "workspaces"; gw workspaces --apply
log "gateway records and logs"; gw gateway --apply
log "library records"; lib --apply
trap - EXIT
systemctl start cascade-library cascade-gateway
log "done"
