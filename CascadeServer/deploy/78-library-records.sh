#!/usr/bin/env bash
# The Library holds sources and their texts, and no other record. This deletes every card, formalization, bridge and
# question record, what requests/ and the journal hold of them, and their counters. It cannot be undone and keeps no copy;
# sources, texts and who may read them are not touched. In a deploy that brings this code name it first, `78 60 65`: the
# bank is asked before the bank that does not take such a reference is installed. In order:
#   1. the case bank's ledger, applications and cases refer to none of these records; if one does, the step names it and stops.
#      It also stops here if the bank or the Library's store cannot be read, with every service still running
#   2. the newest library and lab archives are under 30 hours old and read back; if not, it stops
#   3. the gateway and the Library stop, the records go, and step 66 installs and starts the Library that has none
#   4. the gateway starts
# So nothing is served between the old records and the service that does not know them. If it is killed in 3, both services
# start again and the step is run again. With nothing to delete, and that Library installed, it stops no service, so it can
# be run at any time, as after a restore (RECOVERY.md). It always lists the sources the Library does not serve, for someone to look at.
. "$(dirname "$0")/lib.sh"; need_root
P="$DEPLOY_DIR/library_records.py"
bank() { sudo -u cascade-bank python3 -I -B - ledger "$CASCADE_BANK_ROOT/wd" < "$P"; }
lib() { local what=$1; shift; sudo -u cascade-library python3 -I -B - "$what" "$CASCADE_LIBRARY_ROOT" "$@" < "$P"; }
unserved() { lib unserved "$CASCADE_OPT/library/cascade_library_service.py"; }

bank || die "the case bank refers to records this step deletes, at the places above, or could not be read: nothing was deleted"
found=0; lib records || found=$?
case $found in 0|3) ;; *) die "the Library's store could not be read, as said above: nothing was deleted and no service stopped";; esac
if [ $found = 0 ] && cmp -s "$SERVER_DIR/library/cascade_library_service.py" "$CASCADE_OPT/library/cascade_library_service.py"; then log "nothing to delete"; unserved; exit 0; fi
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
for k in library lab; do
  reads_back $k "$t" 2>/dev/null || die "the newest $k archive is missing, over 30 hours old or does not read back (cascade-backup run makes one): nothing was deleted"; done
rm -rf "$t"; log "the newest library and lab archives are current and read back"

gateway_jobs_note
# The trap starts the services when the step ends or fails; the unit, which outlives it, when it is killed.
systemd-run --quiet --collect --unit="cascade-library-records-guard-$$" /bin/sh -c \
  "tail --pid=$$ -f /dev/null; systemctl start cascade-library cascade-gateway" || die "no guard for the services: nothing was stopped"
trap 'systemctl start cascade-library cascade-gateway' EXIT
systemctl stop cascade-gateway cascade-library
lib records --apply
bash "$DEPLOY_DIR/66-library.sh"
unserved
trap - EXIT
systemctl start cascade-gateway
log "done"
