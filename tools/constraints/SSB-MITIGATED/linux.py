#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""SSB-MITIGATED, Linux instance (Doug D2366). Generic meaning: speculative store bypass (SSB,
Spectre v4) is mitigated for every thread of the deployment, for the whole run: no load of a
deployment thread speculatively bypasses an older store to the same address.

A deployment can satisfy it in either of two ways (this entry does not choose):
  (1) PROGRAM: every thread calls prctl(PR_SET_SPECULATION_CTRL, PR_SPEC_STORE_BYPASS,
      PR_SPEC_DISABLE or PR_SPEC_FORCE_DISABLE) before the seal (the mitigation is per task and is
      inherited by threads created afterwards); the kernel is in prctl mode;
  (2) KERNEL: the kernel mitigates every task (ssbd=force-on on the command line: sysfs reports
      'Mitigation: Speculative Store Bypass disabled' without 'via prctl'), or the CPU is not
      affected.
Linux instance, at launch AND at exit:
  * the kernel mode, from /sys/devices/system/cpu/vulnerabilities/spec_store_bypass: 'Vulnerable'
    FAILs; 'Not affected' and the global force-on cover every thread; 'via prctl' covers only the
    threads that opted in, so then --pid is required;
  * with --pid PID (repeatable): every thread of PID (/proc/PID/task/*/status) reports
    Speculation_Store_Bypass as one of 'not vulnerable', 'thread mitigated', 'thread force
    mitigated', 'globally mitigated' ('thread vulnerable', 'vulnerable', 'unknown' FAIL);
  * the exit phase also compares the kernel mode with the launch reading.
Without --pid in prctl mode the check FAILs closed: nothing establishes the mitigation then. The
gate's pre phase runs before the exec, so route (1) is checked with --pid on the running deployment
(at the seal, from the run record); route (2) is checked by the gate itself.
(b) CHIP CONFORMANCE is a premise, not checked here: the mitigation's mechanism must work on the
chip (AArch64: FEAT_SSBS with PSTATE.SSBS = 0 honoured, or the firmware's SMCCC
ARCH_WORKAROUND_2). It is printed as INFO only (MIDRs, the ssbs hwcap). On GB10 (Cortex-X925
0xd85, Cortex-A725 0xd87) the kernel's erratum 3194386 workaround (CONFIG_ARM64_ERRATUM_3194386)
hides the ssbs hwcap from EL0, so EL0 cannot read FEAT_SSBS: the INFO line says so.
usage: python3 -I linux.py [--root /] --phase pre|exit --state FILE [--pid PID ...]
'VERDICT PASS' (rc 0) or 'VERDICT FAIL' (rc 1); a missing control or any error fails closed."""
import argparse, glob, json, os, sys

OK_THREAD = ("not vulnerable", "thread mitigated", "thread force mitigated", "globally mitigated")


def read(root, rel):
    print(f"NODE /{rel}")
    return open(os.path.join(root, rel)).read().strip()


def mode_of(s):
    """'none' (not affected), 'global' (force-on), 'prctl' (per thread), or 'vulnerable'."""
    if s == "Not affected":
        return "none"
    if s.startswith("Mitigation:") and "Speculative Store Bypass disabled" in s:
        return "prctl" if "via prctl" in s else "global"
    return "vulnerable"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--root", default="/")
    ap.add_argument("--phase", choices=("pre", "exit"), required=True)
    ap.add_argument("--state", required=True)
    ap.add_argument("--pid", type=int, action="append", default=[])
    a = ap.parse_args()
    root = os.path.abspath(a.root)
    fail = False

    def cond(ok, what):
        nonlocal fail
        fail |= not ok
        print(f"{'PASS' if ok else 'FAIL'} {what}")

    s = read(root, "sys/devices/system/cpu/vulnerabilities/spec_store_bypass")
    m = mode_of(s)
    cond(m != "vulnerable", f"kernel SSB mode {m!r} (sysfs: {s!r}; need not 'Vulnerable')")
    if m == "prctl":
        cond(bool(a.pid), "prctl mode: the per-thread mitigation needs --pid (the deployment's "
                          "process) to be established" if not a.pid else
                          f"prctl mode: per-thread check of {len(a.pid)} process(es)")
    for pid in a.pid:
        tasks = sorted(glob.glob(os.path.join(root, f"proc/{pid}/task/*/status")))
        cond(bool(tasks), f"pid {pid}: {len(tasks)} thread(s) (need >= 1)")
        for t in tasks:
            print(f"NODE /{os.path.relpath(t, root)}")
            st = dict(l.split(":", 1) for l in open(t).read().splitlines() if ":" in l)
            v = st.get("Speculation_Store_Bypass", "<missing>").strip()
            tid = t.split("/")[-2]
            cond(v in OK_THREAD, f"pid {pid} tid {tid}: Speculation_Store_Bypass {v!r}")
    midr = sorted({read(root, os.path.relpath(p, root)) for p in
                   glob.glob(os.path.join(root, "sys/devices/system/cpu/cpu*/regs/identification/"
                                                "midr_el1"))})
    feats = [l for l in read(root, "proc/cpuinfo").splitlines() if l.startswith("Features")]
    ssbs = bool(feats) and all("ssbs" in l.split() for l in feats)
    print(f"INFO (b) chip premise, not checked: MIDR {midr or 'unreadable'}; ssbs hwcap "
          f"{'present' if ssbs else 'absent (no FEAT_SSBS, or hidden by the kernel, e.g. erratum 3194386)'}")
    if a.phase == "pre":
        json.dump({"mode": m}, open(a.state, "w"))
        print(f"STATE mode {m} -> {a.state}")
    else:
        before = json.load(open(a.state))["mode"]
        cond(before == m, f"kernel SSB mode launch {before!r} -> exit {m!r} (need unchanged)")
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
