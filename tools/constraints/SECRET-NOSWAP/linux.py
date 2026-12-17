#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""SECRET-NOSWAP, Linux instance (Doug D2382 option (a); replaces D-R1-MLOCK for base grade).
Generic meaning: from the moment a page of the deployment holds secret data (key/scalar buffers,
the card's Fc data objects) until the end of the run, that page is never written to swap or any
other persistent store by the deployment's own memory management: every secret-holding page is
locked in RAM, and the process writes no core dump. CONFIDENTIALITY ONLY: no correctness claim
rests on it (correctness does not need residency at base grade, D2382).
PROGRAM route, base tier, stock Linux (Doug D2373/D2377): the program mlock2()s ONLY its
secret-holding pages, within the stock RLIMIT_MEMLOCK (systemd DefaultLimitMEMLOCK 8 MiB), and
cannot undo it after the seal.
Check, with --pid PID (the deployment at the seal; without --pid FAIL):
  * every --secret LO-HI range (hex, half-open; repeatable; a profile parameter from the static
    facts) lies entirely in VMAs whose VmFlags carry 'lo' (VM_LOCKED). The VMAs are read from
    --smaps FILE (a pre-dumpable probe point or the run record: /proc/PID/smaps is EACCES to a
    non-root reader after PR_SET_DUMPABLE 0, runtime-arch) or, without it, live; unreadable is a
    clear FAIL; no --secret is a FAIL;
  * the total 'Locked:' over all VMAs is at most --memlock-max BYTES (default 8388608, the stock
    limit: the program locks only what it must);
  * no core dump can be written: the process is non-dumpable (root-owned /proc/PID/status with a
    non-root euid) or its RLIMIT_CORE soft limit is 0 (/proc/PID/limits);
  * the program cannot undo the locking after the seal: none of munlock 229, munlockall 231,
    mremap 216, mmap 222 (MAP_FIXED over a locked range) is in the post-seal allowlist,
    --filter-allow N,N,... (a profile parameter from @facts:Signer.filterAllow); without it FAIL.
INFO only: /proc/swaps (with no swap configured the meaning holds trivially, but that is a host
setting, not this route).
ROOT/HOST TRUST: hibernation images, kdump/crash dumps, /dev/mem and other root readers write or
read RAM regardless of mlock.
usage: python3 -I linux.py [--root /] --phase pre|exit --state FILE --pid PID --secret LO-HI...
       [--smaps FILE] [--memlock-max BYTES] --filter-allow N,N,...
'VERDICT PASS' (rc 0) or 'VERDICT FAIL' (rc 1); a missing control or any error fails closed."""
import argparse, json, os, re, sys

POSTSEAL_DENY = (216, 222, 229, 231)   # arm64: mremap, mmap, munlock, munlockall


def filter_allow(spec, deny, cond, why):
    """The deployment's post-seal syscall allowlist (--filter-allow N,N,..., a profile parameter
    taken from the static facts, e.g. @facts:Signer.filterAllow): none of `deny` may be in it."""
    if spec is None:
        cond(False, f"needs --filter-allow (the post-seal syscall allowlist): {why}")
        return
    allow = {int(x) for x in spec.split(",") if x.strip()}
    hit = sorted(n for n in deny if n in allow)
    cond(not hit, f"post-seal allowlist ({len(allow)} syscalls) excludes {sorted(deny)}: "
                  f"{'yes' if not hit else f'NO, allows {hit}'} ({why})")


def vmas(text):
    """[(lo, hi, locked_flag, locked_kb)] from smaps text."""
    out, cur = [], None
    for l in text.splitlines():
        m = re.match(r"^([0-9a-f]+)-([0-9a-f]+) ", l)
        if m:
            cur = [int(m.group(1), 16), int(m.group(2), 16), False, 0]
            out.append(cur)
        elif cur is not None and l.startswith("VmFlags:"):
            cur[2] = "lo" in l.split()[1:]
        elif cur is not None and l.startswith("Locked:"):
            cur[3] = int(l.split()[1])
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default="/")
    ap.add_argument("--phase", choices=("pre", "exit"), required=True)
    ap.add_argument("--state", required=True)
    ap.add_argument("--pid", type=int)
    ap.add_argument("--secret", action="append", default=[])
    ap.add_argument("--smaps")
    ap.add_argument("--memlock-max", type=int, default=8 << 20)
    ap.add_argument("--filter-allow")
    a = ap.parse_args()
    root = os.path.abspath(a.root)
    fail = False

    def cond(ok, what):
        nonlocal fail
        fail |= not ok
        print(f"{'PASS' if ok else 'FAIL'} {what}")

    seen = {}
    if a.pid is None:
        cond(False, "needs --pid (the deployment's process at the seal)")
    else:
        cond(bool(a.secret), f"{len(a.secret)} declared secret range(s)" if a.secret else
             "needs --secret LO-HI (the secret-holding ranges, from the static facts)")
        if a.smaps:
            src = os.path.abspath(a.smaps)
            print(f"NODE {src}")
        else:
            src = os.path.join(root, f"proc/{a.pid}/smaps")
            print(f"NODE /proc/{a.pid}/smaps")
        try:
            vs = vmas(open(src).read())
        except PermissionError:
            vs = None
            cond(False, f"pid {a.pid}: {src} unreadable (EACCES: non-dumpable; give --smaps from "
                        "the pre-dumpable probe point or the run record)")
        if vs is not None:
            cond(bool(vs), f"pid {a.pid}: {len(vs)} VMA(s) in the smaps reading (need >= 1)")
            for r in a.secret:
                lo, hi = (int(x, 16) for x in r.split("-"))
                cover, p, bad = sorted((v for v in vs if v[1] > lo and v[0] < hi)), lo, []
                for v in cover:
                    if v[0] > p:
                        break
                    if not v[2]:
                        bad.append(f"{v[0]:#x}-{v[1]:#x} not VM_LOCKED")
                    p = max(p, v[1])
                if p < hi:
                    bad.append(f"{p:#x}-{hi:#x} not mapped")
                cond(lo < hi and not bad, f"secret {lo:#x}-{hi:#x}: "
                                          + ("locked" if not bad else "; ".join(bad[:4])))
            tot = sum(v[3] for v in vs) * 1024
            seen["locked_bytes"] = tot
            cond(tot <= a.memlock_max, f"pid {a.pid}: total locked {tot} bytes (need <= "
                                       f"{a.memlock_max}: only the secret pages)")
        st_path = os.path.join(root, f"proc/{a.pid}/status")
        print(f"NODE /proc/{a.pid}/status")
        st = dict(l.split(":", 1) for l in open(st_path).read().splitlines() if ":" in l)
        euid, owner = int(st["Uid"].split()[1]), os.stat(st_path).st_uid
        nodump = owner == 0 and euid != 0
        core = None
        try:
            print(f"NODE /proc/{a.pid}/limits")
            for l in open(os.path.join(root, f"proc/{a.pid}/limits")):
                if l.startswith("Max core file size"):
                    core = l.split()[4]
        except OSError:
            pass
        cond(nodump or core == "0", f"pid {a.pid}: no core dump (non-dumpable: {nodump}; "
                                    f"RLIMIT_CORE soft {core}) (need one of them)")
    filter_allow(a.filter_allow, POSTSEAL_DENY, cond, "no munlock/munlockall/mremap/mmap after "
                 "the seal")
    try:
        sw = [l for l in open(os.path.join(root, "proc/swaps")).read().splitlines()[1:]
              if l.strip()]
        print(f"INFO swap devices: {len(sw)} (host setting; not this route)")
    except OSError:
        print("INFO /proc/swaps unreadable")
    if a.phase == "pre":
        json.dump(seen, open(a.state, "w"))
        print(f"STATE {json.dumps(seen)} -> {a.state}")
    print(f"VERDICT {'FAIL' if fail else 'PASS'}")
    sys.exit(1 if fail else 0)


if __name__ == "__main__":
    try:
        main()
    except SystemExit:
        raise
    except Exception as e:  # fail closed
        print(f"ERROR {type(e).__name__}: {e}")
        print("VERDICT FAIL")
        sys.exit(1)
