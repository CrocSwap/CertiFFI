#!/bin/bash
# user.sh RVDIR  -- the NON-ROOT half of the D-LINUXMAP root run (Doug D2403; run.sh starts it as doug).
# = tools/evidence/linuxmap/rc-run.sh (phasec 860ceccb) with three changes, nothing else:
#   (1) SIGNER/WANT are the PINNED image d69f2a75 (@facts:Signer.sha), not the v1 image (historical: 07fea54d);
#   (2) the tree is the clean phasec worktree run.sh verified (P below), the gate record goes to $H/out;
#   (3) instead of 'sudo root-check.py' it hands the sealed signer's PID to run.sh (RVDIR/pid) and waits
#       for RVDIR/done (run.sh, as root, runs root-check.py in between), at most 120 s.
# Launch path unchanged: deploy gate (launch.sh, profile v1-signer) -> launchcfg.py (v1LaunchCfg, sha-checked,
# execveat of the checked fd, same pid) -> signer. Held after the seal by its final write(1) blocking on a
# pre-filled pipe. Nothing is attached to the signer (no gdb, no ptrace, dumpable untouched).
set -u
H=/home/doug/fleet/rw/linuxmap-root
P=$H/phasec
SIGNER=/home/doug/fleet/rw/linuxmap-root/bin/signer-v2.elf
# ^ exec copy (mode 555, same sha) of the pinned record rta-trustv/d2170-v2-nomap-epollnull-2026-12-17/signer-v2.elf,
#   which is mode 444 and cannot be exec'd; launchcfg sha-checks the fd it execs.
WANT=d69f2a7503ffc80b2791ba390ec78c6538e89d38c40c60d930692f6e838d607b
RV=${1:?usage: user.sh RVDIR}
DEPLOY=$(python3 -I "$P/tools/deploy_library.py") || exit 1
LC="$DEPLOY/checks/LAUNCHCFG/launchcfg.py"
[ "$(sha256sum "$SIGNER" | cut -d" " -f1)" = "$WANT" ] || { echo "signer sha mismatch"; exit 1; }
export DEPLOY_PROGRAM_ROOT="$P"
GATE_LAUNCH="$DEPLOY/tools/launch.sh"
GATE_PROFILE=v1-signer
GATE_REC=$H/out/deploy-gate-v1-signer-$(date -u +%Y%m%dT%H%M%SZ)
# BEGIN deploy-gate (as in rc-run.sh)
GATE_R="${RTA_GATE_RECORD:-/nonexistent}"
if ! { grep -qx PASS "$GATE_R/pre.verdict" && [ -n "${RTA_GATE_NONCE:-}" ] &&
       [ "$(cat "$GATE_R/pre.nonce")" = "$RTA_GATE_NONCE" ] &&
       [ $(( $(date +%s) - $(stat -c %Y "$GATE_R/pre.verdict") )) -lt 60 ]; } 2>/dev/null; then
  exec sh "$GATE_LAUNCH" "$GATE_PROFILE" "$GATE_REC" --image "$SIGNER" -- bash "$0" "$@"
fi
# END deploy-gate
D=$(mktemp -d /tmp/lmr-rc.XXXXXX); mkfifo "$D/p"   # lmr-: not runtime-arch's /tmp/rta-* namespace (runtime-arch LOW-2)
trap 'rm -rf "$D"' EXIT
exec 7<>"$D/p"
python3 -I -c 'import os,fcntl; fcntl.fcntl(7,fcntl.F_SETFL,os.O_NONBLOCK)
n=0
try:
    while True: n += os.write(7, b"\0"*4096)
except BlockingIOError: pass
print("pipe pre-filled with", n, "bytes")'
LC_PLANT=
# BEGIN launchcfg (as in rc-run.sh)
LC_REC="${RTA_GATE_RECORD:?}/launchcfg.txt"
python3 -I "$LC" --record "$LC_REC" --sha "$WANT" --rlimit STACK=8388608:unlimited ${LC_PLANT:-} -- "$SIGNER" </dev/null >"$D/p" 7>&- &
PID=$!; echo "signer PID $PID"
for i in $(seq 1 100); do grep -q "^LAUNCHCFG .* pid $PID \|^LAUNCHCFG FAIL" "$LC_REC" 2>/dev/null && break; python3 -c "import time; time.sleep(0.05)"; done
grep -q "^LAUNCHCFG PASS pid $PID " "$LC_REC" || { echo "launchcfg: no PASS record for pid $PID: $(tail -1 "$LC_REC" 2>/dev/null)"; kill -9 $PID 2>/dev/null; exit 6; }
# END launchcfg
sealed=
for i in $(seq 1 100); do
  st=$(cat /proc/$PID/status 2>/dev/null) || { echo "signer exited early"; exit 1; }
  echo "$st" | grep -q "^Seccomp:[[:space:]]*2" && echo "$st" | grep -q "^State:[[:space:]]*S" && { sealed=1; break; }
  python3 -c "import time; time.sleep(0.05)"
done
[ -n "$sealed" ] || { echo "signer not sealed+blocked within 5 s"; kill -9 $PID 2>/dev/null; exit 1; }
grep -E "^(State|Seccomp|Threads|VmLck)" /proc/$PID/status; echo "wchan: $(cat /proc/$PID/wchan)"
# BEGIN gate-seal (Doug D2451; deploy-gate-plants.py checks this stanza is the same in rc-run.sh and d2403-user.sh)
# The deploy gate's SEAL phase, with the sealed signer's PID: unless it says PASS, the signer is killed before it
# can write its result and the run ends 7 (the exit phase then also FAILs: seal.verdict is not PASS).
python3 -I "$(dirname "$GATE_LAUNCH")/deploy-gate.py" --profile "$GATE_PROFILE" --phase seal --record "$RTA_GATE_RECORD" --pid "$PID" ||
  { echo "deploy gate: seal FAIL (record $RTA_GATE_RECORD)"; kill -9 "$PID" 2>/dev/null; exit 7; }
# END gate-seal
echo "$PID" > "$RV/pid.tmp" && mv "$RV/pid.tmp" "$RV/pid"          # hand-off to run.sh (root-check runs now)
for i in $(seq 1 1200); do [ -e "$RV/done" ] && break; python3 -c "import time; time.sleep(0.1)"; done
[ -e "$RV/done" ] || echo "no done from run.sh within 120 s; releasing the signer anyway"
python3 -I -c 'import os,fcntl; fcntl.fcntl(7,fcntl.F_SETFL,os.O_NONBLOCK)
import time; got=b""
for _ in range(200):
    try: got += os.read(7, 65536)
    except BlockingIOError: time.sleep(0.01)
print("drained", len(got), "bytes; signer output (last 64 bytes):", got[-64:].hex())'
wait $PID; s=$?; echo "signer exit status $s"
exec 7>&-; rm -rf "$D"
exit $s
