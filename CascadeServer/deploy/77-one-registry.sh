#!/usr/bin/env bash
# The renewed commission registry is the one store: the stores before it are deleted, here and off-server, with their
# sealed copies (Owner, 23 December 2026). Irreversible. Nothing else goes: the kinds bank, commissions, library, lessons,
# lab, retired and before-present stay as they are. It runs only over a renewed registry that is valid, served and has an archive of its own.
# Cut short, it finishes when it is run again; once done it does nothing.
. "$(dirname "$0")/lib.sh"; need_root
CM="$CASCADE_COMMISSIONS_ROOT"; R="$CASCADE_MEMORY_ROOT"; B="${CASCADE_BACKUP_ROOT:-/var/lib/cascade-backup}"
MARK="$B/old-kinds-going"; KINDS="inherited inherited-records research atlas historical"
[ -f "$CM/repo/REGISTRY.json" ] || { log "no renewed registry on this host: nothing to do"; exit 0; }
[ ! -e "$CM/swapping" ] || die "a change of stores was cut short: nothing was deleted"
commissions_status 'c = r["commissions"]; print("commissions:", c["count"], c["by_state"], "head", c["head"][:12])
sys.exit(0 if r["valid"] and c["count"] and not c["paused"] else "the registry is empty, not valid or paused: %s" % r["errors"])' || die "nothing was deleted"
ls "$B"/repo/commissions/*.age >/dev/null 2>&1 || die "the renewed registry has no archive yet (cascade-backup run): nothing was deleted"

gone=()
for p in /srv/cascade-recovery /srv/cascade-research-editions "$R"/{repo,atlas,transcripts,pilot,cards-frozen,push-state.json} "$CM"/{repo.old,repo.new,repo.failed,declarations.json} "$CM"/edition-import*; do
  [ ! -e "$p" ] || gone+=("$p"); done
for k in $KINDS; do [ ! -e "$B/repo/$k" ] || gone+=("$B/repo/$k"); done
if [ ${#gone[@]} -gt 0 ]; then
  touch "$MARK"
  for p in "${gone[@]}"; do log "deleting $p ($(du -sh "$p" 2>/dev/null | cut -f1))"; rm -rf --one-file-system "$p"; done
fi
log "left beside the registry's journal: $(ls -A "$R" | tr '\n' ' ')"
if [ -e "$MARK" ]; then
  CASCADE_BACKUP_DROP_KINDS="$KINDS" /usr/local/sbin/cascade-backup run || die "deleted here; the off-server snapshot was not replaced: run this step again"
  rm -f "$MARK"; log "the off-server snapshot no longer holds them"
fi
log "done"
