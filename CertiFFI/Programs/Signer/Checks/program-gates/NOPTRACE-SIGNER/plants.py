#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plants for NOPTRACE-SIGNER/linux.py. The conditions themselves have their plants in the library (checks/NOPTRACE/plants.py).
Here: the gate runs exactly the pinned check and passes on its arguments and its verdict (a made-up library), and it
reaches the real pinned check (a real child that is non-dumpable and under a filter PASSes, a dumpable one FAILs).
Prints 'PLANT <name> <expected> <rc> VERDICT <v>'; a plant whose reason line is missing prints 'VERDICT NONE'."""
from hashlib import sha256
from pathlib import Path
import ctypes, os, signal, struct, subprocess, sys, tempfile, time

GATE = Path(__file__).resolve().with_name("linux.py")
FAKE = '''import sys
print("ARGS", *sys.argv[1:])
ok = "--good" in sys.argv
print("VERDICT", "PASS" if ok else "FAIL")
sys.exit(not ok)
'''
sha = lambda b: sha256(b).hexdigest()


def report(name, expect, r, need):
    v = [l for l in r.stdout.splitlines() if l.startswith("VERDICT ")]
    if need not in r.stdout:
        v = [f"VERDICT NONE (missing: {need})"]
    print(f"PLANT {name} {expect} {r.returncode} {v[-1] if v else 'VERDICT NONE'}")
    if os.environ.get("PLANT_VERBOSE"):
        print(r.stdout + r.stderr)


def run(gate, *args):
    return subprocess.run([sys.executable, "-I", str(gate), *args], capture_output=True, text=True, timeout=60)


def plant(name, expect, need, args=("--good",), code=FAKE, edit=None):
    with tempfile.TemporaryDirectory(prefix="rta-noptrace-signer-") as d:
        d = Path(d)
        lib, gate = d / ".lake/packages/OSWitness/deploy", d / "tools/program-gates/NOPTRACE-SIGNER/linux.py"
        check = lib / "checks/NOPTRACE/linux.py"
        for p in (check, gate):
            p.parent.mkdir(parents=True)
        gate.write_bytes(GATE.read_bytes())
        check.write_text(code)
        lock = f"kind\tpath\tsha256\nfile\tchecks/NOPTRACE/linux.py\t{sha(code.encode())}\n"
        (lib / "lock.tsv").write_text(lock)
        (d / "tools/deploy-programs.tsv").write_text(
            f"profile\tprogram\textends\tosw_release\tlock_sha\np\tq\tb\tv0.0\t{sha(lock.encode())}\n")
        if edit:
            edit(d, lib, check)
        report(name, expect, run(gate, *args), need)


def relock(d, lib, check):   # the check and the library lock both changed: the pin in deploy-programs.tsv must refuse
    check.write_text(FAKE + "#\n")
    (lib / "lock.tsv").write_text(f"kind\tpath\tsha256\nfile\tchecks/NOPTRACE/linux.py\t{sha(check.read_bytes())}\n")


plant("pinned-check-runs", "PASS", "ARGS --good --pid 7", ("--good", "--pid", "7"))
plant("check-verdict-fail-is-kept", "FAIL", "ARGS --pid 7", ("--pid", "7"))
plant("check-edited", "FAIL", "is not the locked one", edit=lambda d, l, c: c.write_text(FAKE + "#\n"))
plant("check-and-lock-edited", "FAIL", "is not the pinned one", edit=relock)
plant("check-missing", "FAIL", "FileNotFoundError", edit=lambda d, l, c: c.unlink())
plant("no-program-row", "FAIL", "is not the pinned one", edit=lambda d, l, c: (d / "tools/deploy-programs.tsv").write_text(
    "profile\tprogram\textends\tosw_release\tlock_sha\n"))
plant("check-without-verdict", "FAIL", "gave no verdict", code="print('nothing')\n")


def real(name, expect, dumpable, need):
    rd, wr = os.pipe()
    pid = os.fork()
    if pid == 0:
        os.close(rd)
        libc = ctypes.CDLL(None, use_errno=True)
        if not dumpable:
            libc.prctl(4, 0, 0, 0, 0)             # PR_SET_DUMPABLE 0
        libc.prctl(38, 1, 0, 0, 0)                # PR_SET_NO_NEW_PRIVS, then an allow-all filter
        filt = ctypes.create_string_buffer(struct.pack("HBBI", 0x06, 0, 0, 0x7fff0000))
        prog = ctypes.create_string_buffer(struct.pack("HxxxxxxQ", 1, ctypes.addressof(filt)))
        libc.syscall(277, 1, 0, prog)             # seccomp(SET_MODE_FILTER): Seccomp 2
        os.write(wr, b"r")
        time.sleep(30)
        os._exit(0)
    os.close(wr)
    os.read(rd, 1)
    try:
        with tempfile.TemporaryDirectory() as d:
            report(name, expect, run(GATE, "--root", "/", "--phase", "pre", "--state", d + "/st.json",
                                     "--pid", str(pid), "--filter-allow", "22,64,94,98"), need)
    finally:
        os.kill(pid, signal.SIGKILL)
        os.waitpid(pid, 0)


if os.geteuid() != 0 and os.path.exists("/proc/sys/kernel/yama/ptrace_scope"):
    real("real-nondumpable", "PASS", False, "status owner 0")
    real("real-dumpable", "FAIL", True, "dumpable)")
