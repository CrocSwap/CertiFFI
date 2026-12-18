#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plants for R1-THP-PROC/linux.py, both ways. FAKE roots: THP_enabled 0/1/missing, no --pid,
the allowlist with and without prctl (167), a re-enable during the run. REAL probes on --root /:
a child that calls PR_SET_THP_DISABLE PASSes; one that does not FAILs; an exec'd grandchild of a
disabling parent inherits it (PASS). Prints 'PLANT <name> <expected> <rc> VERDICT <v>'; a plant
whose reason line is missing prints 'VERDICT NONE'."""
import ctypes, os, shutil, signal, subprocess, sys, tempfile, time

CHECK = os.path.join(os.path.dirname(os.path.abspath(__file__)), "linux.py")
PID = 4242
ALLOW = "94,64,98,22"   # tools/facts/signer.tsv filterAllow


def st(v):
    return {f"proc/{PID}/status": "Name:\tsigner\n" + (f"THP_enabled:\t{v}\n" if v is not None else "")}


def run(root, phase, state, pid, allow, extra=()):
    return subprocess.run([sys.executable, "-I", CHECK, "--root", root, "--phase", phase, "--state",
                           state, *(["--pid", str(pid)] if pid else []),
                           *(["--filter-allow", allow] if allow is not None else []), *extra],
                          capture_output=True, text=True, timeout=60)


def report(name, expect, r, need=()):
    v = [l for l in r.stdout.splitlines() if l.startswith("VERDICT ")]
    for n in need:
        if n not in r.stdout:
            v = [f"VERDICT NONE (missing: {n})"]
    print(f"PLANT {name} {expect} {r.returncode} {v[-1] if v else 'VERDICT NONE'}")
    if os.environ.get("PLANT_VERBOSE"):
        print(r.stdout + r.stderr)


def write(d, files):
    for rel, t in files.items():
        os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True)
        open(os.path.join(d, rel), "w").write(t)


def plant(name, expect, files, pid=PID, allow=ALLOW, during=None, pre_only=False, need=(), extra=()):
    d = tempfile.mkdtemp(prefix="rta-thpproc-")
    try:
        write(d, files)
        s = os.path.join(d, "st.json")
        r = run(d, "pre", s, pid, allow, extra)
        if not pre_only:
            write(d, during or {})
            r = run(d, "exit", s, pid, allow, extra)
        report(name, expect, r, ((f"NODE /proc/{PID}/status",) if pid else ()) + tuple(need))
    finally:
        shutil.rmtree(d)


plant("thp-disabled", "PASS", st("0"))
plant("thp-enabled", "FAIL", st("1"), pre_only=True, need=("THP_enabled 1",))
plant("line-missing", "FAIL", st(None), pre_only=True, need=("THP_enabled <missing>",))
plant("no-pid", "FAIL", st("0"), pid=None, pre_only=True, need=("needs --pid",))
plant("allowlist-has-prctl", "FAIL", st("0"), allow=ALLOW + ",167", pre_only=True,
      need=("NO, allows [167]",))
plant("no-filter-allow", "FAIL", st("0"), allow=None, pre_only=True, need=("needs --filter-allow",))
plant("re-enabled-during-run", "FAIL", st("0"), during=st("1"))
plant("allowlist-has-madvise", "FAIL", st("0"), allow=ALLOW + ",233", pre_only=True, need=("NO, allows [233]",))
# reviewer-2 LOW-1 on d1deb6bc: --require-sealed 1 needs Seccomp 2 and NoNewPrivs 1 in the same status read
SEALED = {f"proc/{PID}/status": "Name:\tsigner\nNoNewPrivs:\t1\nSeccomp:\t2\nTHP_enabled:\t0\n"}
plant("sealed-pid", "PASS", SEALED, extra=("--require-sealed", "1"))
plant("unsealed-pid-is-not-the-signer", "FAIL", st("0"), extra=("--require-sealed", "1"), pre_only=True, need=("Seccomp <missing>",))


def real(name, expect, disable, via_exec, need):
    rd, wr = os.pipe()
    pid = os.fork()
    if pid == 0:
        os.close(rd)
        if disable:
            ctypes.CDLL(None).prctl(41, 1, 0, 0, 0)     # PR_SET_THP_DISABLE 1
        if via_exec:
            os.dup2(wr, 3)
            os.execv("/bin/sh", ["sh", "-c", "echo r >&3; exec 3>&- ; exec sleep 30"])
        os.write(wr, b"r")
        time.sleep(30)
        os._exit(0)
    os.close(wr)
    os.read(rd, 1)
    d = tempfile.mkdtemp(prefix="rta-thpproc-real-")
    try:
        report(name, expect, run("/", "pre", os.path.join(d, "st.json"), pid, ALLOW), need)
    finally:
        os.kill(pid, signal.SIGKILL)
        os.waitpid(pid, 0)
        shutil.rmtree(d)


if os.path.exists("/proc/self/status") and "THP_enabled" in open("/proc/self/status").read():
    real("real-disabled", "PASS", True, False, ("THP_enabled 0",))
    real("real-not-disabled", "FAIL", False, False, ("THP_enabled 1",))
    real("real-disabled-kept-across-exec", "PASS", True, True, ("THP_enabled 0",))
