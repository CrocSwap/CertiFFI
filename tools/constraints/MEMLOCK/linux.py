#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""MEMLOCK, Linux instance (Doug D2487 (4), boss D2490): the deployment runs with an UNLIMITED
locked-memory limit, so its mlockall(MCL_CURRENT|MCL_FUTURE) before the seal (D-R1-MLOCK) is never
cut short by RLIMIT_MEMLOCK. Stock Ubuntu does not give this (default 8 MiB); on GB10 it comes from
the vendor package nvidia-spark-limits (/etc/security/limits.d/99-nv-spark-limits.conf, '* soft/hard
memlock unlimited'), a root host change: tier elevated, satisfier root.
Check, with --pid PID (the deployment at the seal; without --pid FAIL): /proc/PID/limits 'Max locked
memory' is unlimited for both the soft and the hard limit (a missing or unparsable line FAILs
closed; the file is readable under dumpable 0); and the program cannot change it after the seal:
setrlimit (164) and prlimit64 (261) are not in the post-seal syscall allowlist, --filter-allow
N,N,... (a profile parameter, @facts:Signer.filterAllow); without --filter-allow FAIL. With
--require-sealed 1 the same PID must be the sealed deployment (Seccomp 2, NoNewPrivs 1). At exit
the process must still be alive (a dead pid FAILs closed) and be the SAME process: the starttime
(/proc/PID/stat field 22) saved at pre must match (no PID reuse; reviewer-2 LOW-1), and the
reading must be unchanged.
Scope (reviewer-2 LOW-2): another process of the same uid could lower the signer's limit from
outside with prlimit64(pid, ...) after the seal. That does not unlock pages already locked, and
no post-seal mapping exists to be affected (mmap is not in the post-seal allowlist), so residency
is unaffected; the check does not claim the limit stays unlimited against such a writer.
usage: python3 -I linux.py [--root /] --phase pre|exit --state FILE --pid PID --filter-allow N,N,...
       [--require-sealed 0|1]
'VERDICT PASS' (rc 0) or 'VERDICT FAIL' (rc 1); a missing control or any error fails closed."""
import argparse, json, os, re, sys

POSTSEAL_DENY = (164, 261)   # arm64: setrlimit, prlimit64
LINE = re.compile(r"^Max locked memory\s+(\S+)\s+(\S+)\s+bytes\s*$")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default="/")
    ap.add_argument("--phase", choices=("pre", "exit"), required=True)
    ap.add_argument("--state", required=True)
    ap.add_argument("--pid", type=int)
    ap.add_argument("--filter-allow")
    ap.add_argument("--require-sealed", choices=("0", "1"), default="0")
    a = ap.parse_args()
    root = os.path.abspath(a.root)
    fail = False

    def cond(ok, what):
        nonlocal fail
        fail |= not ok
        print(f"{'PASS' if ok else 'FAIL'} {what}")

    seen = {}
    if a.pid is None:
        cond(False, "needs --pid (the deployment's process at the seal): RLIMIT_MEMLOCK is per process")
    else:
        rel = f"proc/{a.pid}/limits"
        print(f"NODE /{rel}")
        m = [LINE.match(l) for l in open(os.path.join(root, rel)).read().splitlines()]
        m = [x for x in m if x]
        soft, hard = (m[0].group(1), m[0].group(2)) if len(m) == 1 else ("<missing>", "<missing>")
        seen["memlock"] = [soft, hard]
        rs_ = f"proc/{a.pid}/stat"
        print(f"NODE /{rs_}")
        seen["starttime"] = open(os.path.join(root, rs_)).read().rsplit(")", 1)[1].split()[19]
        cond(soft == "unlimited" and hard == "unlimited",
             f"pid {a.pid}: Max locked memory soft {soft} hard {hard} (need unlimited unlimited)")
        if a.require_sealed == "1":
            rs = f"proc/{a.pid}/status"
            print(f"NODE /{rs}")
            st = dict(l.split(":", 1) for l in open(os.path.join(root, rs)).read().splitlines() if ":" in l)
            sc, nnp = st.get("Seccomp", "<missing>").strip(), st.get("NoNewPrivs", "<missing>").strip()
            cond(sc == "2" and nnp == "1", f"pid {a.pid}: Seccomp {sc}, NoNewPrivs {nnp} (need 2 and 1: the sealed deployment)")
    if a.filter_allow is None:
        cond(False, "needs --filter-allow (the post-seal syscall allowlist): no setrlimit/prlimit64 after the seal")
    else:
        allow = {int(x) for x in a.filter_allow.split(",") if x.strip()}
        hit = sorted(n for n in POSTSEAL_DENY if n in allow)
        cond(not hit, f"post-seal allowlist ({len(allow)} syscalls) excludes {list(POSTSEAL_DENY)}: "
                      f"{'yes' if not hit else f'NO, allows {hit}'} (the limit cannot change after the seal)")
    if a.phase == "pre":
        json.dump(seen, open(a.state, "w"))
        print(f"STATE {json.dumps(seen)} -> {a.state}")
    else:
        before = json.load(open(a.state))
        cond(before == seen, f"launch -> exit unchanged ({before} -> {seen})")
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
