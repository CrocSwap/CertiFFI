#!/bin/bash
# R3 P1b evidence (reviewer-2 MED-1 on d1deb6bc): the REAL pinned signer under launch.sh + the deploy gate, held after
# the seal on a pre-filled pipe exactly as rc-run.sh / d2403-user.sh do (no launchcfg, no root part), then the
# shared gate-seal stanza on its PID, then drain, wait, exit phase. Unprivileged (ct-m3-8d40).
set -u
REPO=/home/doug/fleet/rw/ctm3-phasec
SIGNER=/home/doug/fleet/rw/linuxmap-root/bin/signer-v2.elf
WANT=d69f2a7503ffc80b2791ba390ec78c6538e89d38c40c60d930692f6e838d607b
P=$REPO
DEPLOY=$(python3 -I "$P/tools/deploy_library.py") || exit 1
export DEPLOY_PROGRAM_ROOT="$P"
GATE_LAUNCH="$DEPLOY/tools/launch.sh"
GATE_PROFILE=v1-signer
if [ -z "${RTA_GATE_NONCE:-}" ]; then
  [ "$(sha256sum "$SIGNER" | cut -d" " -f1)" = "$WANT" ] || { echo "signer sha mismatch"; exit 1; }
  echo "signer $SIGNER sha256 $WANT"
  exec sh "$GATE_LAUNCH" "$GATE_PROFILE" "$1" --image "$SIGNER" -- bash "$0" "$1"
fi
D=$(mktemp -d /tmp/ct-m3-seal.XXXXXX); mkfifo "$D/p"
exec 7<>"$D/p"
python3 -I -c 'import os,fcntl; fcntl.fcntl(7,fcntl.F_SETFL,os.O_NONBLOCK)
n=0
try:
    while True: n += os.write(7, b"\0"*4096)
except BlockingIOError: pass
print("pipe pre-filled with", n, "bytes")'
env -i "$SIGNER" </dev/null >"$D/p" 7>&- &
PID=$!; echo "signer PID $PID"
for i in $(seq 1 100); do
  st=$(cat /proc/$PID/status 2>/dev/null) || { echo "signer exited early"; exit 1; }
  echo "$st" | grep -q "^Seccomp:[[:space:]]*2" && echo "$st" | grep -q "^State:[[:space:]]*S" && break
  python3 -c "import time; time.sleep(0.05)"
done
grep -E "^(Name|State|Seccomp|NoNewPrivs|THP_enabled|Threads|VmLck)" /proc/$PID/status
# BEGIN gate-seal (Doug D2451; deploy-gate-plants.py checks this stanza is the same in rc-run.sh and d2403-user.sh)
# The deploy gate's SEAL phase, with the sealed signer's PID: unless it says PASS, the signer is killed before it
# can write its result and the run ends 7 (the exit phase then also FAILs: seal.verdict is not PASS).
python3 -I "$(dirname "$GATE_LAUNCH")/deploy-gate.py" --profile "$GATE_PROFILE" --phase seal --record "$RTA_GATE_RECORD" --pid "$PID" ||
  { echo "deploy gate: seal FAIL (record $RTA_GATE_RECORD)"; kill -9 "$PID" 2>/dev/null; exit 7; }
# END gate-seal
python3 -I -c 'import os,fcntl; fcntl.fcntl(7,fcntl.F_SETFL,os.O_NONBLOCK)
import time; got=b""
for _ in range(200):
    try: got += os.read(7, 65536)
    except BlockingIOError: time.sleep(0.01)
print("drained", len(got), "bytes")'
wait $PID; echo "signer exit status $?"
exec 7>&-; rm -rf "$D"
