#!/usr/bin/env bash
# Preparation for removing the inherited store (CE-40.6, release 1; RECOVERY.md, "Preparing the removal"). It removes
# nothing and restarts nothing. In order, each part only if it is not done yet:
#   1. the commissions of the working edition c-trial-1 and the map of former card ids, into the Commissions store
#   2. the inherited store, sealed once as the backup kind `inherited`, read back, and pushed off-server
# A failure leaves that part undone; run the step again. Goes with the inherited store.
. "$(dirname "$0")/lib.sh"; need_root
: "${CASCADE_EDITIONS_ROOT:=/srv/cascade-research-editions}"
CM="${CASCADE_COMMISSIONS_ROOT:-/srv/cascade-commissions}"; R="$CASCADE_MEMORY_ROOT"
ED=c-trial-1; EXPECT=CT-01,CT-02,CT-03,CT-04         # what it holds (23 Dec 2026); another set stops the import
[ -e "$R/cards-frozen" ] || { log "the cards are not frozen: nothing to prepare"; exit 0; }
[ -f "$CM/ACTIVE" ] || die "the commissions are not in a store of their own (step 72)"
svc() { sudo -u cascade-research env -i PATH=/usr/bin:/bin HOME="$R" $(grep -v '^#' /etc/cascade/research.env | xargs) python3 -I -B "$CASCADE_OPT/research/$1" "${@:2}"; }

unpaused() { [ ! -e "$CM/commissions-paused" ] || die "commission writes are still paused ($(head -c 200 "$CM/commissions-paused")). If an import was cut short, deploy this step again: it goes back and imports anew"; }
log "commissions of edition $ED, and the former card ids"
rc=0; svc commissions_migrate.py import-edition --research-root "$R" --commissions-root "$CM" --edition-root "$CASCADE_EDITIONS_ROOT/$ED" \
  --edition-socket "/run/cascade-research-edition-$ED/research.sock" --expect "$EXPECT" || rc=$?
unpaused
case $rc in 0) ;; 3) log "WARNING: imported earlier, and no longer equal (above): settle that before release 2";; *) die "nothing was imported: read the report above";; esac

/usr/local/sbin/cascade-backup seal-inherited || die "the inherited store is not sealed off-server: read the lines above"
unpaused
