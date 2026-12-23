#!/usr/bin/env bash
# Preparation for removing the inherited store (CE-40.6, release 1; RECOVERY.md, "Preparing the removal"). It removes
# nothing and restarts nothing; cards and the atlas answer as before. In order, each part only if it is not done yet:
#   1. the commissions of the working edition c-trial-1 and the map of former card ids, into the Commissions store
#   2. the card atlas as files, compared with every live answer, installed in shared/atlas-archive (not served yet)
#   3. the inherited store, sealed once as the backup kind `inherited`, read back, and pushed off-server
# A failure leaves that part undone; run the step again. Goes with the inherited store.
. "$(dirname "$0")/lib.sh"; need_root
: "${CASCADE_EDITIONS_ROOT:=/srv/cascade-research-editions}"
CM="${CASCADE_COMMISSIONS_ROOT:-/srv/cascade-commissions}"; R="$CASCADE_MEMORY_ROOT"; A="$CASCADE_ROOT/shared/atlas-archive"
ED=c-trial-1; EXPECT=CT-01,CT-02,CT-03,CT-04         # what it holds (23 Dec 2026); another set stops the import
PAGE=774c9247758778bf9075f51ae398876406fdb84a        # the atlas page the archive keeps, on the branch `atlas`
ALSO=81abb4db0391a15b7af264c558f896839ae18600        # an edition the Atlas page and a lesson link to; nobody had opened it
[ -e "$R/cards-frozen" ] || { log "the cards are not frozen: nothing to prepare"; exit 0; }
[ -f "$CM/ACTIVE" ] || die "the commissions are not in a store of their own (step 72)"
svc() { sudo -u cascade-research env -i PATH=/usr/bin:/bin HOME="$R" $(grep -v '^#' /etc/cascade/research.env | xargs) python3 -I -B "$CASCADE_OPT/research/$1" "${@:2}"; }

unpaused() { [ ! -e "$CM/commissions-paused" ] || die "commission writes are still paused ($(head -c 200 "$CM/commissions-paused")). If an import was cut short, deploy this step again: it goes back and imports anew"; }
log "commissions of edition $ED, and the former card ids"
rc=0; svc commissions_migrate.py import-edition --research-root "$R" --commissions-root "$CM" --edition-root "$CASCADE_EDITIONS_ROOT/$ED" \
  --edition-socket "/run/cascade-research-edition-$ED/research.sock" --expect "$EXPECT" || rc=$?
unpaused
case $rc in 0) ;; 3) log "WARNING: imported earlier, and no longer equal (above): settle that before release 2";; *) die "nothing was imported: read the report above";; esac

if [ -s "$A/SHA256SUMS" ]; then log "atlas archive: already installed at $A"; else
  log "atlas archive: building"
  t=$(mktemp -d); trap 'rm -rf "$t" "$A.new"' EXIT; chmod 755 "$t"
  git -C "$CASCADE_ROOT/shared/mirror/repo.git" show "$PAGE:Atlas/app/index.html" > "$t/page.html" || die "the atlas page at $PAGE is not in the mirror"
  svc atlas_archive.py build "$R/atlas/archive" --page "$t/page.html" --page-commit "$PAGE" --also "$ALSO"
  log "atlas archive: comparing it with every live answer"
  svc atlas_archive.py compare "$R/atlas/archive" || die "the archive differs from the live answers: not installed"
  rm -rf "$A.new"; cp -r "$R/atlas/archive" "$A.new"; chown -R root:root "$A.new"; chmod -R u=rwX,go=rX "$A.new"
  (cd "$A.new" && sha256sum -c --status --strict SHA256SUMS) || die "the installed copy is not the archive that was compared"
  mv "$A.new" "$A"; rm -rf "$R/atlas/archive"
  log "atlas archive: installed at $A ($(du -sh "$A" | cut -f1))"
fi

/usr/local/sbin/cascade-backup seal-inherited || die "the inherited store is not sealed off-server: read the lines above"
unpaused
