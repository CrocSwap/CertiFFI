#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plants for SSB-MITIGATED/linux.py. FAKE roots for each kernel mode and thread state, both ways,
and, where the real kernel is in prctl mode (GB10), two REAL probes on --root /: a child that
never opts in ('thread vulnerable': FAIL, today's signer v2 at the seal) and a child that calls
prctl(PR_SET_SPECULATION_CTRL, PR_SPEC_STORE_BYPASS, PR_SPEC_DISABLE) first ('thread mitigated':
PASS) and then starts a second thread (inherits it: PASS). Prints
'PLANT <name> <expected> <rc> VERDICT <v>'."""
import ctypes, os, shutil, signal, subprocess, sys, tempfile, threading, time

CHECK = os.path.join(os.path.dirname(os.path.abspath(__file__)), "linux.py")
VUL = "sys/devices/system/cpu/vulnerabilities/spec_store_bypass"
PRCTL = "Mitigation: Speculative Store Bypass disabled via prctl\n"
FORCE = "Mitigation: Speculative Store Bypass disabled\n"
CPU = {"proc/cpuinfo": "processor\t: 0\nFeatures\t: fp asimd sb\n",
       "sys/devices/system/cpu/cpu0/regs/identification/midr_el1": "0x00000000410fd851\n"}
PID = 4242


def thr(tid, v):
    return {f"proc/{PID}/task/{tid}/status": f"Name:\tsigner\nSpeculation_Store_Bypass:\t{v}\n"}


def write(d, files):
    for rel, t in files.items():
        os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True)
        open(os.path.join(d, rel), "w").write(t)


def run(root, phase, st, pids):
    return subprocess.run([sys.executable, "-I", CHECK, "--root", root, "--phase", phase, "--state",
                           st, *sum((["--pid", str(p)] for p in pids), [])],
                          capture_output=True, text=True, timeout=60)


def report(name, expect, r, need=None):
    """`need`: a line the output must contain (the plant fails for the RIGHT reason); else NONE."""
    v = [l for l in r.stdout.splitlines() if l.startswith("VERDICT ")]
    if need is not None and need not in r.stdout:
        v = ["VERDICT NONE (missing: " + need + ")"]
    print(f"PLANT {name} {expect} {r.returncode} {v[-1] if v else 'VERDICT NONE'}")
    if os.environ.get("PLANT_VERBOSE"):
        print(r.stdout + r.stderr)


def plant(name, expect, files, pids=(), during=None, pre_only=False):
    d = tempfile.mkdtemp(prefix="rta-ssb-")
    try:
        write(d, dict(CPU, **files))
        st = os.path.join(d, "st.json")
        r = run(d, "pre", st, pids)
        if not pre_only:
            write(d, during or {})
            r = run(d, "exit", st, pids)
        report(name, expect, r)
    finally:
        shutil.rmtree(d)


plant("prctl-mode-all-threads-mitigated", "PASS", dict({VUL: PRCTL}, **thr(4242, "thread mitigated"),
      **thr(4243, "thread force mitigated")), pids=(PID,))
plant("prctl-mode-one-thread-vulnerable", "FAIL", dict({VUL: PRCTL}, **thr(4242, "thread mitigated"),
      **thr(4243, "thread vulnerable")), pids=(PID,), pre_only=True)
plant("signer-v2-today-thread-vulnerable", "FAIL", dict({VUL: PRCTL}, **thr(4242, "thread vulnerable")),
      pids=(PID,), pre_only=True)
plant("prctl-mode-no-pid", "FAIL", {VUL: PRCTL}, pre_only=True)
plant("prctl-mode-pid-without-threads", "FAIL", {VUL: PRCTL, f"proc/{PID}/cmdline": "x"}, pids=(PID,),
      pre_only=True)
plant("prctl-mode-status-line-missing", "FAIL", dict({VUL: PRCTL}, **{f"proc/{PID}/task/4242/status":
      "Name:\tsigner\n"}), pids=(PID,), pre_only=True)
plant("prctl-mode-unknown", "FAIL", dict({VUL: PRCTL}, **thr(4242, "unknown")), pids=(PID,), pre_only=True)
plant("force-on-no-pid", "PASS", {VUL: FORCE})
plant("force-on-globally-mitigated-thread", "PASS", dict({VUL: FORCE}, **thr(4242, "globally mitigated")),
      pids=(PID,))
plant("not-affected", "PASS", {VUL: "Not affected\n"})
plant("vulnerable-kernel", "FAIL", {VUL: "Vulnerable\n"}, pre_only=True)
plant("force-on-dropped-during-run", "FAIL", {VUL: FORCE}, during={VUL: PRCTL})
plant("sysfs-missing", "FAIL", {}, pre_only=True)
plant("ssbs-hwcap-absent-is-info-only", "PASS", {VUL: FORCE, "proc/cpuinfo": "Features\t: fp\n"})


def real(name, expect, mitigate, need, extra_thread=False):
    """A real child on --root /: optionally opts in, optionally starts a second thread, then waits;
    the check runs on its pid."""
    rd, wr = os.pipe()
    pid = os.fork()
    if pid == 0:
        os.close(rd)
        if mitigate:
            libc = ctypes.CDLL(None, use_errno=True)
            if libc.prctl(53, 0, 4, 0, 0) != 0:   # PR_SET_SPECULATION_CTRL, STORE_BYPASS, DISABLE
                os._exit(3)
        if extra_thread:
            threading.Thread(target=time.sleep, args=(30,), daemon=True).start()
        os.write(wr, b"r")
        time.sleep(30)
        os._exit(0)
    os.close(wr)
    os.read(rd, 1)
    d = tempfile.mkdtemp(prefix="rta-ssb-real-")
    try:
        report(name, expect, run("/", "pre", os.path.join(d, "st.json"), (pid,)), need)
    finally:
        os.kill(pid, signal.SIGKILL)
        os.waitpid(pid, 0)
        shutil.rmtree(d)


try:
    real_mode = open("/" + VUL).read()
except OSError:
    real_mode = ""
if real_mode == PRCTL:
    real("real-child-not-opted-in", "FAIL", False, "Speculation_Store_Bypass 'thread vulnerable'")
    real("real-child-opted-in", "PASS", True, "Speculation_Store_Bypass 'thread mitigated'")
    real("real-child-opted-in-second-thread", "PASS", True, "2 thread(s)", extra_thread=True)
