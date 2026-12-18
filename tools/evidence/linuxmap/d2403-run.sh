#!/bin/bash
# D-LINUXMAP root run at the PINNED image d69f2a75 (Doug D2403).
#   sudo bash /home/doug/fleet/rw/linuxmap-root/run.sh          the run (root, about 1 min)
#        bash /home/doug/fleet/rw/linuxmap-root/run.sh --dry-run as doug: everything but root-check.py
# Root does only: sha checks, copy of root-check.py into a root-owned dir, 'runuser -u doug' for the launch,
# reads of /proc/PID/{status,exe}, root-check.py PID (read-only: /proc/PID/{maps,pagemap,smaps,status,comm},
# /proc/kpageflags, /proc/iomem) into its own mktemp dir (doug copies the record out), and kill of the
# verified signer PID on failure. Root never writes or chowns through a doug-owned path (reviewer-2 MED-1).
# No sysctl, no host change; root writes only inside its own mktemp dir.
# The signer runs as doug through the real launch path (user.sh = rc-run.sh: deploy gate -> launchcfg -> signer),
# held alive after the seal; no debugger, no ptrace.
set -u
U=doug
H=/home/doug/fleet/rw/linuxmap-root
P=$H/phasec
PHASEC_REV=860ceccbdb57172262fa0b1abd3af319a6a9dbd5
SIGNER=/home/doug/fleet/rw/linuxmap-root/bin/signer-v2.elf
# ^ exec copy (mode 555, same sha) of the pinned record rta-trustv/d2170-v2-nomap-epollnull-2026-12-17/signer-v2.elf,
#   which is mode 444 and cannot be exec'd; launchcfg sha-checks the fd it execs.
WANT=d69f2a7503ffc80b2791ba390ec78c6538e89d38c40c60d930692f6e838d607b
RC_SHA=9489743ce3821fed0e87b1bf01e8dfe7937bacba9f69eb05ea3cd5600a01db9a     # tools/evidence/linuxmap/root-check.py
USER_SHA=fd40c914a5c26e5f64e5898351f92ea613be936b3466e208ea534dc397fb5695     # tools/evidence/linuxmap/d2403-user.sh
# (the D2403 root run of 2026-12-17 used user.sh dcad6234, before the P1b gate-seal stanza; deploy-gate-plants
#  checks USER_SHA = sha256(d2403-user.sh), ct-m3 2026-12-18)
DRY=; [ "${1:-}" = "--dry-run" ] && DRY=1
SPID=; RV=
die() { echo "run.sh: FAIL: $*" >&2; [ -n "${SPID:-}" ] && kill_signer; [ -n "${RV:-}" ] && as_u touch "$RV/done" 2>/dev/null; exit 1; }
uid=$(id -u "$U") || { echo "run.sh: FAIL: no user $U" >&2; exit 1; }   # before die(): as_u is not defined yet (runtime-arch LOW-3)
if [ -n "$DRY" ]; then [ "$(id -u)" = "$uid" ] || die "--dry-run runs as $U"; as_u() { "$@"; }
else [ "$(id -u)" = 0 ] || die "run with sudo (or use --dry-run as $U)"; as_u() { runuser -u "$U" -- env HOME=/home/$U "$@"; }; fi
# 1. identities: image, root-check.py (verified on a root-owned copy), user.sh, the phasec tree
[ "$(sha256sum "$SIGNER" | cut -d" " -f1)" = "$WANT" ] || die "signer sha is not d69f2a75"
T=$(mktemp -d /tmp/linuxmap-root.XXXXXX) || die mktemp
cp "$P/tools/evidence/linuxmap/root-check.py" "$T/root-check.py" && cp "$H/user.sh" "$T/user.sh" || die copy
[ "$(sha256sum "$T/root-check.py" | cut -d" " -f1)" = "$RC_SHA" ] || die "root-check.py sha mismatch"
[ "$(sha256sum "$T/user.sh" | cut -d" " -f1)" = "$USER_SHA" ] || die "user.sh sha mismatch"
[ "$(as_u git -C "$P" rev-parse HEAD)" = "$PHASEC_REV" ] || die "phasec worktree is not at ${PHASEC_REV:0:8}"
[ -z "$(as_u git -C "$P" status --porcelain)" ] || die "phasec worktree is not clean"
chmod 755 "$T"; chmod 644 "$T/root-check.py" "$T/user.sh"
# 2. launch as doug, wait for the hand-off (the sealed signer's PID)
RV=; RV=$(as_u mktemp -d /tmp/linuxmap-rv.XXXXXX) || die "rendezvous dir"
as_u env -i HOME=/home/$U PATH=/usr/local/bin:/usr/bin:/bin bash "$T/user.sh" "$RV" > "$T/user.log" 2>&1 &
UPID=$!
SPID=
kill_signer() { [ -z "$DRY" ] && [ -n "$SPID" ] && [ "$(readlink /proc/$SPID/exe 2>/dev/null)" = "$SIGNER" ] && kill -9 "$SPID"; }  # root: only the verified signer
for i in $(seq 1 600); do [ -s "$RV/pid" ] && break; kill -0 $UPID 2>/dev/null || break; sleep 0.1; done
[ -s "$RV/pid" ] || { cat "$T/user.log" >&2; die "no sealed signer PID from user.sh"; }
SPID=$(cat "$RV/pid"); case "$SPID" in ''|*[!0-9]*) SPID=; die "bad PID";; esac
# 3. the PID must be the pinned signer, run as doug, sealed, single-threaded, blocked
# /proc/PID/exe of the sealed (non-dumpable) signer is readable only by root; the dry run checks argv[0] instead
if [ -n "$DRY" ]; then [ "$(tr '\0' '\n' < /proc/$SPID/cmdline | head -1)" = "$SIGNER" ] || die "PID $SPID argv[0] is not $SIGNER"
else [ "$(readlink /proc/$SPID/exe)" = "$SIGNER" ] || die "PID $SPID is not $SIGNER"; fi
st=$(cat /proc/$SPID/status) || die "PID $SPID gone"
echo "$st" | grep -qE "^Uid:[[:space:]]+$uid[[:space:]]+$uid[[:space:]]+$uid[[:space:]]+$uid$" || die "PID $SPID not running as $U"
echo "$st" | grep -qE "^Seccomp:[[:space:]]+2$" || die "PID $SPID not sealed"
echo "$st" | grep -qE "^Threads:[[:space:]]+1$" || die "PID $SPID not single-threaded"
echo "$st" | grep -qE "^TracerPid:[[:space:]]+0$" || die "PID $SPID is being traced"     # reviewer-2 LOW-1
TS=$(date -u +%Y%m%dT%H%M%SZ); OUT=$H/out/root-check-$TS-d69f2a75.txt
# 4. root-check.py (root only)
if [ -n "$DRY" ]; then
  echo "DRY RUN: signer PID $SPID verified (argv[0], uid $uid, Seccomp 2, Threads 1, TracerPid 0; root checks /proc/PID/exe); as root would run:"
  echo "  python3 -I $T/root-check.py $SPID > $OUT"; rc=0
else
  # root writes ONLY into its own $T (reviewer-2 MED-1: no root write or chown through a doug-writable path);
  # doug copies the record out of $T (755, file 644) into out/
  { echo "# D2403 root run: image sha256 $WANT; root-check.py sha256 $RC_SHA; phasec $PHASEC_REV; launched as $U via deploy gate + launchcfg"
    grep "^Max locked memory" /proc/$SPID/limits     # the limit that let mlockall succeed under runuser (runtime-arch LOW-1)
    python3 -I "$T/root-check.py" "$SPID"; } > "$T/rec"; rc=$?
  chmod 644 "$T/rec"; as_u cp "$T/rec" "$OUT.tmp" && as_u mv "$OUT.tmp" "$OUT" || die "record write"
fi
# 5. release the signer, collect user.sh's status
as_u touch "$RV/done"
wait $UPID; urc=$?
cat "$T/user.log"
SPID=
as_u rm -rf "$RV"; rm -rf "$T"
v=0; if [ -z "$DRY" ]; then for k in ReadDescDisjoint FetchBacked Resident; do grep -q "^VERDICT $k (.*): True" "$OUT" || v=1; done; fi
echo "== summary"
echo "image d69f2a75, signer PID verified; root-check exit $rc; user.sh (gate+launch+signer) exit $urc"
[ -n "$DRY" ] && echo "dry run: no record" || { echo "record $OUT"; grep "^VERDICT" "$OUT" | cut -c1-60 | paste -sd";" -; }
[ $rc = 0 ] && [ $urc = 0 ] && [ $v = 0 ] || exit 1
