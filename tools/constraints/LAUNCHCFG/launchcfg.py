#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""LAUNCHCFG (D2311 L3; premise row D-LAUNCHSTATE, class (a)): the deployment's launch
configuration (OSWitness Deploy.LaunchConfig, instance v1LaunchCfg), enforced by the launcher on the
process that becomes the deployment and READ BACK immediately before exec; the exec happens in
this same process (no fork), so the deployment's pid is the launcher's pid.
Fields, as LaunchConfig names them:
  argv            execve(CMD, [CMD, ARG...]); no PATH lookup (v1: [path], no ARG);
  env             EXACTLY the --env NAME=VALUE pairs given on the command line, nothing inherited
                  (v1: env [], so no --env);
  openFds         exactly 0, 1, 2 (each open; every fd >= 3 closed);
  rlimits         each --rlimit RES=SOFT:HARD set and read back (v1: STACK=8388608:unlimited);
  inheritedMask   blocked-signal mask empty (/proc/self/status SigBlk 0);
  inheritedIgnored no signal at SIG_IGN (SigIgn 0; an ignored signal survives exec: a bash '&' job
                  without job control ignores SIGINT/SIGQUIT, SigIgn 0x6, measured on GB10);
  files           v1 [] (ld.so reads nothing): CMD has no PT_INTERP, unless --interp-ok;
  dumpable0       v1 true: exec leaves SUID_DUMP_USER when CMD is readable by the caller, has no
                  setuid/setgid bit and no file capabilities, and the caller's real and effective
                  ids agree (fs/exec.c would_dump/begin_new_exec); these are read back;
  filters0        v1 []: no inherited seccomp filter (/proc/self/status Seccomp 0).
footprint0/syncLocs0 are read off the launch state (A-F7 declared data), not set here.
IMAGE IDENTITY (reviewer-2 LOW-1): CMD is opened ONCE (O_RDONLY, close-on-exec); the SHA-256 is
taken over that fd and must equal --sha WANT when given; the stat, capability and PT_INTERP checks
read the same fd, and the exec is execveat(fd, AT_EMPTY_PATH) of that fd, so no path swap between
check and exec. The record line carries the sha and EVERY rlimit (reviewer-2 LOW-2: the ones not
set are inherited; the run record shows what the deployment got).
On success prints 'LAUNCHCFG PASS ...' (the record line) to stderr and execs; on any mismatch
prints 'LAUNCHCFG FAIL ...' and exits 6 without exec. With --record FILE the line is also
appended to FILE (the run record; opened and closed after the read-back, before the exec, so no fd
leaks into the deployment).
usage: python3 -I launchcfg.py [--record FILE] [--sha HEX] [--env NAME=VALUE]...
       [--rlimit RES=SOFT:HARD]... [--interp-ok] [--skip env|mask|ign|fds|rlimit]
       -- /abs/path/CMD [ARG...]
--skip STEP (plants only): leave one step out; the read-back must then refuse the exec."""
import fcntl, hashlib, os, resource, signal, stat, struct, sys

RES = {"STACK": resource.RLIMIT_STACK, "NOFILE": resource.RLIMIT_NOFILE,
       "CORE": resource.RLIMIT_CORE, "AS": resource.RLIMIT_AS, "DATA": resource.RLIMIT_DATA,
       "MEMLOCK": resource.RLIMIT_MEMLOCK, "NPROC": resource.RLIMIT_NPROC,
       "CPU": resource.RLIMIT_CPU, "FSIZE": resource.RLIMIT_FSIZE}
INF = resource.RLIM_INFINITY


def lim(v):
    return INF if v in ("unlimited", "inf") else int(v)


def has_interp(fd, path):
    b = os.pread(fd, 1 << 16, 0)
    if b[:4] != b"\x7fELF" or b[4] != 2 or b[5] != 1:
        raise ValueError(f"{path}: not a 64-bit little-endian ELF")
    phoff, = struct.unpack_from("<Q", b, 0x20)
    phentsize, phnum = struct.unpack_from("<HH", b, 0x36)
    return any(struct.unpack_from("<I", b, phoff + i * phentsize)[0] == 3 for i in range(phnum))


def enforce(env, rl, skip):
    if skip != "env":
        os.environ.clear()
        os.environ.update(env)
    if skip != "rlimit":
        for r, (s, h) in rl.items():
            resource.setrlimit(RES[r], (s, h))
    if skip != "mask":
        signal.pthread_sigmask(signal.SIG_SETMASK, [])
    if skip != "ign":
        for s in range(1, signal.NSIG):
            if s in (signal.SIGKILL, signal.SIGSTOP):
                continue
            try:
                signal.signal(s, signal.SIG_DFL)
            except (OSError, ValueError):
                pass  # signal numbers the runtime reserves (glibc's RT 32/33)
    if skip != "fds":
        os.closerange(3, 1 << 20)


def sha_fd(fd):
    h, off = hashlib.sha256(), 0
    while True:
        b = os.pread(fd, 1 << 20, off)
        if not b:
            return h.hexdigest()
        h.update(b)
        off += len(b)


def check(cmd, fd, env, rl, interp_ok, want):
    bad = []
    if dict(os.environ) != env:
        bad.append(f"environment {sorted(os.environ)[:6]} != declared {sorted(env)}")
    st = dict(l.split(":", 1) for l in open("/proc/self/status").read().splitlines() if ":" in l)
    blk, ign = int(st["SigBlk"].strip(), 16), int(st["SigIgn"].strip(), 16)
    if blk:
        bad.append(f"SigBlk = {blk:#x} (need 0)")
    if ign:
        bad.append(f"SigIgn = {ign:#x} (need 0)")
    if st["Seccomp"].strip() != "0":
        bad.append(f"Seccomp = {st['Seccomp'].strip()} (need 0: no inherited filter)")
    fds = sorted(int(f) for f in os.listdir("/proc/self/fd"))
    fds = [f for f in fds if os.path.exists(f"/proc/self/fd/{f}")]  # drop listdir's own fd
    if fds != sorted([0, 1, 2, fd]) or not fcntl.fcntl(fd, fcntl.F_GETFD) & fcntl.FD_CLOEXEC:
        bad.append(f"open fds {fds[:8]} (need exactly [0, 1, 2] + the close-on-exec image fd {fd})")
    for r, need in rl.items():
        got = resource.getrlimit(RES[r])
        if got != need:
            bad.append(f"RLIMIT_{r} = {got} (need {need})")
    s = os.fstat(fd)          # readable by the caller: the O_RDONLY open succeeded
    if not stat.S_ISREG(s.st_mode):
        bad.append(f"{cmd} is not a regular file")
    if s.st_mode & (stat.S_ISUID | stat.S_ISGID):
        bad.append(f"{cmd} has a setuid/setgid bit")
    sha = sha_fd(fd)
    if want is not None and sha != want:
        bad.append(f"{cmd} sha256 {sha} != --sha {want}")
    try:
        os.getxattr(fd, "security.capability")
        bad.append(f"{cmd} has file capabilities")
    except OSError:
        pass
    if os.getresuid()[:2] != (os.getuid(),) * 2 or os.getresgid()[:2] != (os.getgid(),) * 2:
        bad.append("real and effective ids differ")
    if not interp_ok and has_interp(fd, cmd):
        bad.append(f"{cmd} has PT_INTERP (files [] needs a static executable)")
    return bad, sha


def main():
    a = sys.argv[1:]
    env, rl, skip, interp_ok, record, want = {}, {}, None, False, None, None
    while a and a[0] != "--":
        if a[0] == "--env" and len(a) > 1 and "=" in a[1]:
            k, v = a[1].split("=", 1)
            env[k] = v
            a = a[2:]
        elif a[0] == "--rlimit" and len(a) > 1 and "=" in a[1] and a[1].split("=")[0] in RES:
            r, sh = a[1].split("=", 1)
            s, h = sh.split(":")
            rl[r] = (lim(s), lim(h))
            a = a[2:]
        elif a[0] == "--record" and len(a) > 1:
            record, a = a[1], a[2:]
        elif a[0] == "--sha" and len(a) > 1:
            want, a = a[1].lower(), a[2:]
        elif a[0] == "--interp-ok":
            interp_ok, a = True, a[1:]
        elif a[0] == "--skip" and len(a) > 1 and a[1] in ("env", "mask", "ign", "fds", "rlimit"):
            skip, a = a[1], a[2:]
        else:
            break
    if a[:1] != ["--"] or len(a) < 2 or not os.path.isabs(a[1]):
        print(__doc__.split("usage: ")[1].split("\n--skip")[0], file=sys.stderr)
        sys.exit(2)
    cmd = a[1]
    enforce(env, rl, skip)
    sha = None
    try:
        fd = os.open(cmd, os.O_RDONLY | os.O_CLOEXEC)
        bad, sha = check(cmd, fd, env, rl, interp_ok, want)
    except PermissionError as e:
        bad = [f"{cmd} not readable by the caller (exec would clear dumpable): {e}"]
    except Exception as e:  # fail closed
        bad = [f"{type(e).__name__}: {e}"]
    allrl = {k: resource.getrlimit(v) for k, v in sorted(RES.items())}
    line = ("LAUNCHCFG FAIL " + "; ".join(bad) if bad else
            f"LAUNCHCFG PASS pid {os.getpid()} sha256 {sha} argv {a[1:]} env {sorted(env)} "
            f"fds [0, 1, 2] rlimits {allrl} SigBlk 0 SigIgn 0 Seccomp 0 dumpable-at-exec")
    print(line, file=sys.stderr)
    if record:
        try:
            with open(record, "a") as f:
                f.write(line + "\n")
        except OSError as e:
            print(f"LAUNCHCFG FAIL record {record}: {e}", file=sys.stderr)
            sys.exit(6)
    if bad:
        sys.exit(6)
    os.execve(fd, a[1:], env)    # execveat(fd, "", AT_EMPTY_PATH): the image that was checked


if __name__ == "__main__":
    main()
