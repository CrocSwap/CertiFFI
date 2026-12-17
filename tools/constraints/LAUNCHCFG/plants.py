#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plants for launchcfg.py. The parent launches it DIRTY: a variable in the environment, SIGINT,
SIGQUIT (what a bash '&' job inherits), SIGUSR1 and SIGTERM ignored, SIGUSR2 blocked, fds 7 and 9
open, RLIMIT_STACK soft 1 MiB. With every step, the exec'd target (a dynamic /bin tool, so
--interp-ok) must see exactly the declared environment, SigBlk = SigIgn = 0, fds 0-2 only and the
declared RLIMIT_STACK, in the SAME pid; with one step skipped, or a declared fact that cannot hold,
launchcfg must refuse the exec (rc 6). Prints 'PLANT <name> <expected> <rc> VERDICT <v>'."""
import os, resource, signal, subprocess, sys, tempfile

H = os.path.join(os.path.dirname(os.path.abspath(__file__)), "launchcfg.py")
STACK = "STACK=8388608:unlimited"


def dirty():
    for s in (signal.SIGINT, signal.SIGQUIT, signal.SIGUSR1, signal.SIGTERM):
        signal.signal(s, signal.SIG_IGN)
    signal.pthread_sigmask(signal.SIG_BLOCK, [signal.SIGUSR2])
    resource.setrlimit(resource.RLIMIT_STACK, (1 << 20, resource.RLIM_INFINITY))
    for fd in (7, 9):
        os.dup2(1, fd)
        os.set_inheritable(fd, True)


def launch(opts, target):
    return subprocess.run([sys.executable, "-I", H, *opts, "--", *target], capture_output=True,
                          text=True, timeout=60, env={"SECRET": "x", "PATH": "/usr/bin"},
                          preexec_fn=dirty, close_fds=False)


def plant(name, expect, opts, want_env=None, need_err=None):
    """Targets are single /bin tools (no shell: a shell adds PWD and holds pipe fds itself)."""
    r = launch(opts, ["/bin/cat", "/proc/self/status", "/proc/self/limits"])
    ok = False
    if r.returncode == 0:
        kv = dict(l.split(":", 1) for l in r.stdout.splitlines() if ":" in l)
        stack = [l.split()[3:5] for l in r.stdout.splitlines() if l.startswith("Max stack")][0]
        f = launch(opts, ["/bin/ls", "/proc/self/fd"])
        e = launch(opts, ["/usr/bin/env"])
        fds = sorted(int(x) for x in f.stdout.split())
        same_pid = f"pid {kv['Pid'].strip()} " in r.stderr
        # ls holds one fd (its directory listing) open itself: fds 0-2 plus that one (the image fd
        # was close-on-exec and is gone)
        ok = (int(kv["SigBlk"], 16) == 0 and int(kv["SigIgn"], 16) == 0
              and kv["Seccomp"].strip() == "0" and fds[:3] == [0, 1, 2] and len(fds) <= 4
              and stack == ["8388608", "unlimited"] and sorted(e.stdout.splitlines())
              == sorted(want_env or []) and same_pid and f.returncode == 0 and e.returncode == 0)
    elif need_err is not None and need_err not in r.stderr:
        print(f"PLANT {name} {expect} 1 VERDICT NONE (missing: {need_err})")
        return
    v = "PASS" if ok else "FAIL"
    print(f"PLANT {name} {expect} {0 if ok else 1} VERDICT {v}"
          f"{'' if r.returncode in (0, 6) else f' (rc {r.returncode})'}")
    if os.environ.get("PLANT_VERBOSE"):
        print(r.stdout[:300] + r.stderr)


B = ["--interp-ok", "--rlimit", STACK]
plant("dirty-parent-all-steps", "PASS", B)
plant("declared-env-only", "PASS", B + ["--env", "RTA_GATE_NONCE=n1", "--env", "A=b c"],
      want_env=["A=b c", "RTA_GATE_NONCE=n1"])
plant("env-not-cleared", "FAIL", B + ["--skip", "env"], need_err="'SECRET'] != declared []")
plant("mask-not-cleared", "FAIL", B + ["--skip", "mask"], need_err="SigBlk = 0x800")
plant("sig-ign-not-reset", "FAIL", B + ["--skip", "ign"], need_err="SigIgn")
plant("fds-not-closed", "FAIL", B + ["--skip", "fds"], need_err="open fds [0, 1, 2, 3, 7, 9] (need exactly [0, 1, 2] + the close-on-exec image fd 3)")
plant("rlimit-not-set", "FAIL", B + ["--skip", "rlimit"], need_err="RLIMIT_STACK = (1048576")
plant("rlimit-undeclared-stack-differs", "FAIL", ["--interp-ok"])
plant("dynamic-exe-without-interp-ok", "FAIL", ["--rlimit", STACK], need_err="has PT_INTERP")
import hashlib
CAT = hashlib.sha256(open("/bin/cat", "rb").read()).hexdigest()
r = launch(B + ["--sha", CAT], ["/bin/cat", "/proc/self/status"])
print(f"PLANT sha-matches-exec-by-fd PASS {0 if r.returncode == 0 and 'sha256 ' + CAT in r.stderr else 1} "
      f"VERDICT {'PASS' if r.returncode == 0 and 'sha256 ' + CAT in r.stderr else 'FAIL'}")
r = launch(B + ["--sha", "0" * 64], ["/bin/cat", "/proc/self/status"])
print(f"PLANT sha-mismatch-refused FAIL {0 if r.returncode == 0 else 1} "
      f"VERDICT {'PASS' if r.returncode == 0 else 'FAIL' if '!= --sha' in r.stderr else 'NONE'}")
r = launch(B, ["/bin/cat", "/proc/self/status"])
ok = r.returncode == 0 and "'MEMLOCK': (" in r.stderr and "'NOFILE': (" in r.stderr
print(f"PLANT record-has-every-rlimit PASS {0 if ok else 1} VERDICT {'PASS' if ok else 'FAIL'}")
d = tempfile.mkdtemp(prefix="rta-lc-")
try:
    nr = os.path.join(d, "sh")
    open(nr, "wb").write(open("/bin/sh", "rb").read())
    os.chmod(nr, 0o111)    # executable, not readable: exec would clear dumpable
    r = launch(B, [nr, "-c", "true"])
    ok = r.returncode == 0
    miss = "not readable by the caller" not in r.stderr
    print(f"PLANT unreadable-exe-dumpable-cleared FAIL {0 if ok else 1} "
          f"VERDICT {'NONE (missing reason)' if miss and not ok else 'PASS' if ok else 'FAIL'}")
finally:
    os.chmod(nr, 0o700)
    import shutil
    shutil.rmtree(d)
r = launch(B, ["relative/cmd"])
print(f"PLANT relative-cmd-refused FAIL {0 if r.returncode == 0 else 1} "
      f"VERDICT {'PASS' if r.returncode == 0 else 'FAIL'}")
