#!/usr/bin/env bash
# Backup keys and schedule. Creates (once) the server's age identity and an SSH deploy key for the private backup
# repository, and prints their PUBLIC halves for the Owner. Private halves stay in /etc/cascade/secrets (root, 0700).
. "$(dirname "$0")/lib.sh"; need_root
# age 1.4 (post-quantum recipients, `age1pq…`); Ubuntu 24.04 packages 1.1.
AGE_VERSION=v1.4.0; AGE_SHA256=63d2f666efd5456eff86c956449ecb322f2b6eb6c5a5af4714ebb318650867cd
if ! /usr/local/bin/age --version 2>/dev/null | grep -qx "$AGE_VERSION"; then
  t=$(mktemp -d); curl -fsSL -o "$t/age.tgz" "https://github.com/FiloSottile/age/releases/download/$AGE_VERSION/age-$AGE_VERSION-linux-amd64.tar.gz"
  echo "$AGE_SHA256  $t/age.tgz" | sha256sum -c --quiet; tar -xzf "$t/age.tgz" -C "$t"
  install -m 755 "$t/age/age" "$t/age/age-keygen" /usr/local/bin/; rm -rf "$t"
fi
install -m 755 "$SERVER_DIR/sbin/cascade-backup" /usr/local/sbin/cascade-backup
install -m 644 "$DEPLOY_DIR/files/cascade-backup.service" "$DEPLOY_DIR/files/cascade-backup.timer" \
  "$DEPLOY_DIR/files/cascade-backup-drill.service" "$DEPLOY_DIR/files/cascade-backup-drill.timer" /etc/systemd/system/
S=/etc/cascade/secrets
AGE=/usr/local/bin/age-keygen
# The server's own post-quantum identity; an earlier classic key (if any) is kept only to read older archives.
[ -f $S/backup-age-key ] && ! grep -q "AGE-SECRET-KEY-PQ" $S/backup-age-key && mv $S/backup-age-key $S/backup-age-key-classic
[ -f $S/backup-age-key ] || { $AGE -pq -o $S/backup-age-key 2>/dev/null; chmod 600 $S/backup-age-key; }
[ -f $S/backup-deploy-key ] || ssh-keygen -q -t ed25519 -N "" -C "cascade-backup@$(hostname)" -f $S/backup-deploy-key
# Recipients: the server's key plus the Owner's offline recovery key(s) (/etc/cascade/owner-recovery-recipients,
# public halves only). Classic recipients are dropped so archives keep post-quantum protection.
srv=$($AGE -y $S/backup-age-key)
{ echo "$srv"; grep -h '^age1pq1' /etc/cascade/owner-recovery-recipients 2>/dev/null || true; } > /etc/cascade/backup-recipients
chmod 644 /etc/cascade/backup-recipients
systemctl daemon-reload; systemctl enable --now cascade-backup.timer cascade-backup-drill.timer >/dev/null
log "server backup recipient: ${srv:0:24}… (post-quantum)"
log "backup repository deploy key (add with WRITE access to the private backup repo): $(cat $S/backup-deploy-key.pub)"
n=$(wc -l < /etc/cascade/backup-recipients)
log "recipients: $n ($([ "$n" -ge 2 ] && echo "server + Owner recovery" || echo "server only: add the Owner's age1pq… key to /etc/cascade/owner-recovery-recipients"))"

# Once, and irreversible (Owner, 24 December 2026): the backup kind `before-present` and the set-aside clones
# repo.git.pre-238-* are deleted, here and off-server. Nothing goes unless the newest lab, library and commissions archives
# are current and read back. Cut short, it finishes when the step is run again. When it has run, all below can go.
B=${CASCADE_BACKUP_ROOT:-/var/lib/cascade-backup}; MARK=$B/before-present-going; gone=()
for p in "$B/repo/before-present" "$B"/repo.git.pre-238-*; do [ ! -e "$p" ] || gone+=("$p"); done
reads_back() {  # reads_back KIND: the newest archive is under 30 hours old, decrypts, and holds what a restore needs
  local d=$t/$1 f; f=$(ls -1t "$B/repo/$1"/*.age 2>/dev/null | head -1)
  [ -n "$f" ] && [ -n "$(find "$f" -mmin -1800)" ] && mkdir "$d" \
    && /usr/local/bin/age -d -i $S/backup-age-key "$f" | zstd -dq | tar -C "$d" -xf - || return 1
  case $1 in
    lab) tar -tf "$d/gateway-state.tar" gateway >/dev/null && tar -tf "$d/etc-cascade.tar" cascade >/dev/null ;;
    library) tar -tf "$d/library.tar" --wildcards './records/*.json' >/dev/null ;;
    commissions) git init -q --bare "$d/r.git" && git -C "$d/r.git" fetch -q "$d/records.bundle" '+refs/*:refs/*' \
      && git -C "$d/r.git" cat-file -e "$(cat "$d/HEAD")^{commit}" ;;
  esac
}
if [ ${#gone[@]} -gt 0 ]; then
  t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
  for k in lab library commissions; do
    reads_back $k 2>/dev/null || die "the newest $k archive is missing, over 30 hours old or does not read back: nothing was deleted"; done
  log "the newest lab, library and commissions archives are current and read back"
  touch "$MARK"
  for p in "${gone[@]}"; do log "deleting $p ($(du -sh "$p" | cut -f1))"; rm -rf --one-file-system "$p"; done
fi
if [ -e "$MARK" ]; then
  CASCADE_BACKUP_DROP_KINDS=before-present /usr/local/sbin/cascade-backup run || die "deleted here; the off-server snapshot was not replaced: run this step again"
  rm -f "$MARK"; log "the off-server snapshot does not hold before-present"
fi
