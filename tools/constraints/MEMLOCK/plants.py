#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plants for MEMLOCK/linux.py, both ways. FAKE roots: memlock unlimited / finite soft / finite
hard / line missing / line twice, no --pid, the allowlist with setrlimit or prlimit64, no
--filter-allow, a change during the run, --require-sealed. REAL probes on --root /: a child that
lowers its RLIMIT_MEMLOCK FAILs; when this process's own limit is unlimited, a child that keeps it
PASSes. Prints 'PLANT <name> <expected> <rc> VERDICT <v>'; a plant whose reason line is missing
prints 'VERDICT NONE'."""
import os, resource, shutil, signal, subprocess, sys, tempfile, time

CHECK = os.path.join(os.path.dirname(os.path.abspath(__file__)), "linux.py")
PID = 4242
ALLOW = "94,64,98,22"   # tools/facts/signer.tsv filterAllow
STAT = f"{PID} (signer) S 1 {PID} {PID} 0 -1 4194560 " + "0 " * 12 + "{} 0 0\n"   # field 22 = starttime
HEAD = "Limit                     Soft Limit           Hard Limit           Units     \n"


def lim(soft, hard, n=1):
    body = HEAD + "Max open files            1024                 524288               files     \n"
    body += f"Max locked memory         {soft:<21}{hard:<21}bytes     \n" * n
    return {f"proc/{PID}/limits": body, f"proc/{PID}/stat": STAT.format(777)}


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
    d = tempfile.mkdtemp(prefix="rta-memlock-")
    try:
        write(d, files)
        s = os.path.join(d, "st.json")
        r = run(d, "pre", s, pid, allow, extra)
        if not pre_only:
            write(d, during or {})
            r = run(d, "exit", s, pid, allow, extra)
        report(name, expect, r, ((f"NODE /proc/{PID}/limits",) if pid else ()) + tuple(need))
    finally:
        shutil.rmtree(d)


U = lim("unlimited", "unlimited")
plant("unlimited", "PASS", U, need=("soft unlimited hard unlimited",))
plant("soft-finite", "FAIL", lim("8388608", "unlimited"), pre_only=True, need=("soft 8388608 hard unlimited",))
plant("hard-finite", "FAIL", lim("unlimited", "8388608"), pre_only=True, need=("soft unlimited hard 8388608",))
plant("line-missing", "FAIL", {f"proc/{PID}/limits": HEAD, f"proc/{PID}/stat": STAT.format(777)}, pre_only=True, need=("soft <missing>",))
plant("pid-reused-at-exit", "FAIL", U, during={f"proc/{PID}/stat": STAT.format(999)}, need=("launch -> exit unchanged",))
plant("line-twice", "FAIL", lim("unlimited", "unlimited", 2), pre_only=True, need=("soft <missing>",))
plant("no-pid", "FAIL", U, pid=None, pre_only=True, need=("needs --pid",))
plant("allowlist-has-setrlimit", "FAIL", U, allow=ALLOW + ",164", pre_only=True, need=("NO, allows [164]",))
plant("allowlist-has-prlimit64", "FAIL", U, allow=ALLOW + ",261", pre_only=True, need=("NO, allows [261]",))
plant("no-filter-allow", "FAIL", U, allow=None, pre_only=True, need=("needs --filter-allow",))
plant("lowered-during-run", "FAIL", U, during=lim("65536", "65536"), need=("launch -> exit unchanged",))
SEALED = dict(U, **{f"proc/{PID}/status": "Name:\tsigner\nNoNewPrivs:\t1\nSeccomp:\t2\n"})
plant("sealed-pid", "PASS", SEALED, extra=("--require-sealed", "1"))
plant("unsealed-pid-is-not-the-signer", "FAIL", dict(U, **{f"proc/{PID}/status": "Name:\tsh\n"}),
      extra=("--require-sealed", "1"), pre_only=True, need=("Seccomp <missing>",))


def real(name, expect, lower, need):
    rd, wr = os.pipe()
    pid = os.fork()
    if pid == 0:
        os.close(rd)
        if lower:
            resource.setrlimit(resource.RLIMIT_MEMLOCK, (65536, 65536))
        os.write(wr, b"r")
        time.sleep(30)
        os._exit(0)
    os.close(wr)
    os.read(rd, 1)
    d = tempfile.mkdtemp(prefix="rta-memlock-real-")
    try:
        report(name, expect, run("/", "pre", os.path.join(d, "st.json"), pid, ALLOW), need)
    finally:
        os.kill(pid, signal.SIGKILL)
        os.waitpid(pid, 0)
        shutil.rmtree(d)


if os.path.exists("/proc/self/limits"):
    real("real-lowered", "FAIL", True, ("soft 65536 hard 65536",))
    if resource.getrlimit(resource.RLIMIT_MEMLOCK) == (resource.RLIM_INFINITY, resource.RLIM_INFINITY):
        real("real-unlimited", "PASS", False, ("soft unlimited hard unlimited",))
