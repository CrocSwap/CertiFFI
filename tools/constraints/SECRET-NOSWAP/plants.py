#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plants for SECRET-NOSWAP/linux.py, both ways. FAKE roots (smaps / status / limits text): a
secret range in a locked VMA PASSes; unlocked, partly locked, unmapped, over the memlock bound,
core dumps possible, allowlist with munlock, no --secret / --pid / --filter-allow FAIL. REAL
probes on --root /: a child that mlock2()s exactly its secret page, sets RLIMIT_CORE 0 and
records its own smaps PASSes; one that does not lock FAILs; one that locks half the range FAILs;
a non-dumpable child read live gives a clear EACCES FAIL and PASSes from its recorded smaps.
Prints 'PLANT <name> <expected> <rc> VERDICT <v>'; a plant whose reason line is missing prints
'VERDICT NONE'."""
import ctypes, mmap, os, resource, shutil, signal, subprocess, sys, tempfile, time

CHECK = os.path.join(os.path.dirname(os.path.abspath(__file__)), "linux.py")
PID = 4242
ALLOW = "94,64,98,22"   # tools/facts/signer.tsv filterAllow
ME = os.geteuid()


def vma(lo, hi, locked):
    kb = (hi - lo) // 1024 if locked else 0
    return (f"{lo:x}-{hi:x} rw-p 00000000 00:00 0\nRss: {kb} kB\nLocked: {kb} kB\n"
            f"VmFlags: rd wr mr mw me ac{' lo' if locked else ''} \n")


def files(smaps, core="0"):
    return {f"proc/{PID}/smaps": smaps,
            f"proc/{PID}/status": f"Name:\tsigner\nUid:\t{ME}\t{ME}\t{ME}\t{ME}\n",
            f"proc/{PID}/limits": f"Max core file size        {core}                    unlimited  bytes\n",
            "proc/swaps": "Filename Type Size Used Priority\n/swap.img file 16 8 -1\n"}


def run(root, phase, st, pid, secrets, allow, extra=()):
    return subprocess.run([sys.executable, "-I", CHECK, "--root", root, "--phase", phase, "--state",
                           st, *(["--pid", str(pid)] if pid else []),
                           *sum((["--secret", x] for x in secrets), []),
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


def plant(name, expect, fs, secrets=("10000-11000",), pid=PID, allow=ALLOW, need=(), extra=()):
    d = tempfile.mkdtemp(prefix="rta-noswap-")
    try:
        for rel, t in fs.items():
            os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True)
            open(os.path.join(d, rel), "w").write(t)
        report(name, expect, run(d, "pre", os.path.join(d, "st.json"), pid, secrets, allow, extra),
               ((f"NODE /proc/{PID}/smaps",) if pid else ()) + tuple(need))
    finally:
        shutil.rmtree(d)


LOCKED = vma(0x8000, 0x10000, False) + vma(0x10000, 0x11000, True) + vma(0x11000, 0x20000, False)
plant("secret-page-locked", "PASS", files(LOCKED), need=("secret 0x10000-0x11000: locked",))
plant("secret-page-not-locked", "FAIL", files(vma(0x8000, 0x20000, False)), need=("not VM_LOCKED",))
plant("secret-range-half-locked", "FAIL", files(LOCKED), secrets=("10000-12000",),
      need=("0x11000-0x20000 not VM_LOCKED",))
plant("secret-range-unmapped", "FAIL", files(vma(0x10000, 0x11000, True)), secrets=("10000-13000",),
      need=("not mapped",))
plant("two-secret-ranges-locked", "PASS", files(vma(0x10000, 0x11000, True) + vma(0x30000, 0x32000, True)),
      secrets=("10000-11000", "30000-32000"))
plant("total-locked-over-bound", "FAIL", files(vma(0x10000, 0x10000 + (9 << 20), True)),
      need=("need <= 8388608",))
plant("core-dump-possible", "FAIL", files(LOCKED, core="unlimited"), need=("RLIMIT_CORE soft unlimited",))
plant("allowlist-has-munlock", "FAIL", files(LOCKED), allow=ALLOW + ",229", need=("NO, allows [229]",))
plant("no-filter-allow", "FAIL", files(LOCKED), allow=None, need=("needs --filter-allow",))
plant("no-secret-declared", "FAIL", files(LOCKED), secrets=(), need=("needs --secret",))
plant("no-pid", "FAIL", files(LOCKED), pid=None, need=("needs --pid",))
plant("smaps-missing", "FAIL", {k: v for k, v in files(LOCKED).items() if not k.endswith("smaps")})


def real(name, expect, lock, need, nodump=False, record=False, half=False):
    d = tempfile.mkdtemp(prefix="rta-noswap-real-")
    rd, wr = os.pipe()
    pid = os.fork()
    if pid == 0:
        os.close(rd)
        libc = ctypes.CDLL(None, use_errno=True)
        m = mmap.mmap(-1, 4 * 4096)
        base = ctypes.addressof(ctypes.c_char.from_buffer(m))
        if lock:
            libc.mlock2(ctypes.c_void_p(base + 4096), 4096 if half else 8192, 0)
        resource.setrlimit(resource.RLIMIT_CORE, (0, resource.RLIM_INFINITY))
        if record or nodump:     # the pre-dumpable probe point: the process's own smaps
            open(os.path.join(d, "smaps.rec"), "w").write(open("/proc/self/smaps").read())
        if nodump:
            libc.prctl(4, 0, 0, 0, 0)    # PR_SET_DUMPABLE 0
        os.write(wr, f"{base + 4096:x}-{base + 3 * 4096:x}\n".encode())
        time.sleep(30)
        os._exit(0)
    os.close(wr)
    rng = os.read(rd, 100).decode().strip()
    try:
        extra = ("--smaps", os.path.join(d, "smaps.rec")) if record else ()
        report(name, expect, run("/", "pre", os.path.join(d, "st.json"), pid, (rng,), ALLOW, extra),
               need)
    finally:
        os.kill(pid, signal.SIGKILL)
        os.waitpid(pid, 0)
        shutil.rmtree(d)


if os.path.exists("/proc/self/smaps") and ME != 0:
    real("real-mlock2-secret-pages", "PASS", True, (": locked",))
    real("real-not-locked", "FAIL", False, ("not VM_LOCKED",))
    real("real-half-locked", "FAIL", True, ("not VM_LOCKED",), half=True)
    real("real-nondumpable-live-unreadable", "FAIL", True, ("unreadable (EACCES",), nodump=True)
    real("real-nondumpable-recorded-smaps", "PASS", True, (": locked", "non-dumpable: True"),
         nodump=True, record=True)
