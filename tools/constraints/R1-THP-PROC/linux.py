#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""R1-THP-PROC, Linux instance: cited to D-R1-THP-SIGNER (boss D2477), the program half of D-R1-THP; the PROGRAM route of D-R1-THP, the base-grade form
under Doug D2373 (a base-grade constraint holds on stock Linux or is satisfiable by the program
itself; host 'THP never' stays the library entry R1-THP for elevated grades). Meaning: no
transparent huge page backs the deployment's memory from the seal on, because the program
disabled THP for its own mm: prctl(PR_SET_THP_DISABLE, 1) before the seal (inherited across fork,
kept across exec; it also takes the mm off khugepaged's list).
Check, with --pid PID (the deployment at the seal; without --pid FAIL): /proc/PID/status
'THP_enabled: 0' (a kernel without the line FAILs closed; the line is readable under dumpable 0);
and the program cannot undo it after the seal: prctl (167) is not in the deployment's post-seal
syscall allowlist, --filter-allow N,N,... (a profile parameter from the static facts,
@facts:Signer.filterAllow); without --filter-allow FAIL. At exit the same reading must hold if
the process is still alive.
usage: python3 -I linux.py [--root /] --phase pre|exit --state FILE --pid PID
       --filter-allow N,N,...
'VERDICT PASS' (rc 0) or 'VERDICT FAIL' (rc 1); a missing control or any error fails closed."""
import argparse, json, os, sys

POSTSEAL_DENY = (167, 233)   # arm64: prctl (PR_SET_THP_DISABLE 0 would re-enable THP); madvise (MADV_HUGEPAGE /
                             # MADV_COLLAPSE would form THP; reviewer-2 LOW-2 on d1deb6bc)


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


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default="/")
    ap.add_argument("--phase", choices=("pre", "exit"), required=True)
    ap.add_argument("--state", required=True)
    ap.add_argument("--pid", type=int)
    ap.add_argument("--filter-allow")
    ap.add_argument("--require-sealed", choices=("0", "1"), default="0")   # reviewer-2 LOW-1 on d1deb6bc
    a = ap.parse_args()
    root = os.path.abspath(a.root)
    fail = False

    def cond(ok, what):
        nonlocal fail
        fail |= not ok
        print(f"{'PASS' if ok else 'FAIL'} {what}")

    seen = {}
    if a.pid is None:
        cond(False, "needs --pid (the deployment's process at the seal): THP_enabled is per process")
    else:
        rel = f"proc/{a.pid}/status"
        print(f"NODE /{rel}")
        st = dict(l.split(":", 1) for l in open(os.path.join(root, rel)).read().splitlines()
                  if ":" in l)
        v = st.get("THP_enabled", "<missing>").strip()
        seen["THP_enabled"] = v
        cond(v == "0", f"pid {a.pid}: THP_enabled {v} (need 0: PR_SET_THP_DISABLE)")
        if a.require_sealed == "1":   # the PID is the SEALED deployment, from the same read (dumpable 0 keeps status readable)
            sc, nnp = st.get("Seccomp", "<missing>").strip(), st.get("NoNewPrivs", "<missing>").strip()
            cond(sc == "2" and nnp == "1", f"pid {a.pid}: Seccomp {sc}, NoNewPrivs {nnp} (need 2 and 1: the sealed deployment)")
    filter_allow(a.filter_allow, POSTSEAL_DENY, cond, "no PR_SET_THP_DISABLE 0 after the seal")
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
