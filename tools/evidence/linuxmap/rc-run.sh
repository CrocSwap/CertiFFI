#!/bin/bash
# rc-run.sh [--no-root-check]  -- run the PINNED signer as deployed (env -i, no args, stdin /dev/null),
# hold it alive AFTER the seal by making its final 64-byte write(1) block on a pre-filled pipe,
# run root-check.py on it as root, then drain the pipe so the signer finishes and exits normally.
# Nothing is attached to the signer (no gdb, no ptrace, dumpable untouched).
set -u
SIGNER=/home/doug/fleet/sprint/rta-libuv/signer-1657-p2.elf
WANT=07fea54d0a1d74009ad284990221ff3095157781a0a836fbd4c360f24d9bbadf
RC=/home/doug/fleet/rw/rta-trustv/root-check.py
OUT=/home/doug/fleet/rw/rta-trustv/root-check-$(date -u +%Y%m%dT%H%M%SZ).txt
[ "$(sha256sum "$SIGNER" | cut -d" " -f1)" = "$WANT" ] || { echo "signer sha mismatch"; exit 1; }
# deploy gate (Doug D2300/D2306/D2307; reviewer-2 MED-2): this whole procedure runs under launch.sh, which runs
# the gate's pre phase (no launch unless PASS: exit 3), then this script, then the exit phase, and exits 4
# (FAIL) or 5 (INVALID) unless the run record is PASS. The record is $GATE_REC (verdict in $GATE_REC/verdict).
GATE_LAUNCH="$(cd "$(dirname "$0")/../../constraints" && pwd)/launch.sh"
GATE_PROFILE=v1-signer
GATE_REC=/home/doug/fleet/rw/rta-trustv/deploy-gate-v1-signer-$(date -u +%Y%m%dT%H%M%SZ)
# BEGIN deploy-gate (deploy-gate-plants.py runs this stanza as written)
# Already under the gate only if THIS launch's record says pre PASS: pre.nonce must equal the RTA_GATE_NONCE that
# launch.sh exported for this command, and pre.verdict must be under 60 s old (reviewer-2 LOW: a stale env var).
GATE_R="${RTA_GATE_RECORD:-/nonexistent}"
if ! { grep -qx PASS "$GATE_R/pre.verdict" && [ -n "${RTA_GATE_NONCE:-}" ] &&
       [ "$(cat "$GATE_R/pre.nonce")" = "$RTA_GATE_NONCE" ] &&
       [ $(( $(date +%s) - $(stat -c %Y "$GATE_R/pre.verdict") )) -lt 60 ]; } 2>/dev/null; then
  exec sh "$GATE_LAUNCH" "$GATE_PROFILE" "$GATE_REC" -- bash "$0" "$@"
fi
# END deploy-gate
D=$(mktemp -d /tmp/rta-rc.XXXXXX); mkfifo "$D/p"
exec 7<>"$D/p"                                   # holds both ends of the pipe open in this shell only
python3 -I -c 'import os,fcntl; fcntl.fcntl(7,fcntl.F_SETFL,os.O_NONBLOCK)
n=0
try:
    while True: n += os.write(7, b"\0"*4096)
except BlockingIOError: pass
print("pipe pre-filled with", n, "bytes")'
env -i "$SIGNER" </dev/null >"$D/p" 7>&- &     # own BLOCKING open of the fifo (O_NONBLOCK on fd 7 must not be shared); fd 7 closed: signer sees only 0,1,2
PID=$!; echo "signer PID $PID"
for i in $(seq 1 100); do                         # wait until sealed (Seccomp: 2) and blocked (State: S)
  st=$(cat /proc/$PID/status 2>/dev/null) || { echo "signer exited early"; exit 1; }
  echo "$st" | grep -q "^Seccomp:[[:space:]]*2" && echo "$st" | grep -q "^State:[[:space:]]*S" && break
  python3 -c "import time; time.sleep(0.05)"
done
grep -E "^(State|Seccomp|Threads|VmLck)" /proc/$PID/status; echo "wchan: $(cat /proc/$PID/wchan)"
if [ "${1:-}" != "--no-root-check" ]; then
  sudo python3 -I "$RC" "$PID" > "$OUT"; echo "root-check exit $? -> $OUT"; tail -5 "$OUT"
fi
python3 -I -c 'import os,fcntl; fcntl.fcntl(7,fcntl.F_SETFL,os.O_NONBLOCK)
import time; got=b""
for _ in range(200):
    try: got += os.read(7, 65536)
    except BlockingIOError: time.sleep(0.01)
print("drained", len(got), "bytes; signer output (last 64 bytes):", got[-64:].hex())'
wait $PID; echo "signer exit status $?"
exec 7>&-; rm -rf "$D"
