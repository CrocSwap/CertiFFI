#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Deploy gate (Doug D2300 design, D2306 build, D2307 rule-4 yes): runs, for one deployment profile, every
constraint tools/deploy-profiles.tsv requires, before the launch and again at exit, and keeps the run
record. Enforcing (D527): the launch wrapper (launch.sh) does not exec the deployment unless 'pre' says
PASS, and the run record's verdict is the 'exit' verdict.
usage: python3 -I deploy-gate.py --profile P --phase pre|exit --record DIR [--root /] [--os linux]
  pre:  run each required check with --phase pre --state DIR/<id>.state; snapshot the metadata (mode,
        uid, gid, POSIX ACL, mtime, ctime) of every node the check declares on a 'NODE <path>' line (and
        only those); a policy check that declares no node FAILs (reviewer-2 MED-1: an empty snapshot
        would watch nothing); write DIR/pre.json and DIR/pre.verdict. VERDICT PASS only if every check passed.
  exit: (needs DIR/pre.json) the same checks with --phase exit; a node whose metadata changed during the
        run FAILs it (reviewer-2 MED-3: a chmod or ACL change mid-run is not invisible); a check verdict
        INVALID makes the run INVALID; write DIR/exit.json and DIR/verdict (PASS|FAIL|INVALID).
An assumption in a profile is listed (ASSUMED), not checked. Unknown profile, a policy without an
instance for --os, a missing pre record, or any error: VERDICT FAIL. rc 0 iff VERDICT PASS.
Residuals, both directions (reviewer-2 MED-1, LOW-2): (1) a kernel that re-instantiates a procfs/sysfs
inode may move its ctime: a false FAIL (safe side); (2) procfs/sysfs need NOT move ctime or mtime on a
VALUE write (a sysctl write, a cpufreq store): the snapshot catches chmod/chown/ACL changes and removal,
while value changes are caught only by each check's exit-phase re-read, so a value toggled and restored
between pre and exit is NOT detected. The honest mid-run guard for sysctls is the exit re-read plus this
stated limit."""
import argparse, json, os, re, subprocess, sys, time

TOOLS = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def tsv(name):
    rows = [l.split("\t") for l in open(os.path.join(TOOLS, name), encoding="utf-8").read().splitlines()]
    return rows[1:]


def meta(p):
    st = os.stat(p)
    try:
        acl = os.getxattr(p, "system.posix_acl_access").hex()
    except OSError:
        acl = ""
    return [st.st_mode, st.st_uid, st.st_gid, acl, st.st_mtime_ns, st.st_ctime_ns]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--profile", required=True)
    ap.add_argument("--phase", choices=("pre", "exit"), required=True)
    ap.add_argument("--record", required=True)
    ap.add_argument("--root", default="/")
    ap.add_argument("--os", default="linux")
    a = ap.parse_args()
    root = os.path.abspath(a.root)
    os.makedirs(a.record, exist_ok=True)
    reg = {r[0]: r for r in tsv("constraints.tsv")}
    req = [c for p, c, _ in tsv("deploy-profiles.tsv") if p == a.profile]
    if not req:
        raise SystemExit(f"profile {a.profile!r} requires nothing or does not exist")
    pre = None
    if a.phase == "exit":
        pre = json.load(open(os.path.join(a.record, "pre.json")))
        if pre.get("profile") != a.profile:
            raise SystemExit("pre.json is for another profile")
    rec, verdict = {"profile": a.profile, "phase": a.phase, "time": time.time(), "checks": {}}, "PASS"
    for cid in req:
        cid_, kind, _, _, inst, row, status = reg[cid]
        if kind == "assumption":
            print(f"ASSUMED {cid} (row {row})")
            continue
        paths = dict(i.split("=", 1) for i in inst.split(","))
        if a.os not in paths:
            raise SystemExit(f"{cid}: no {a.os} instance")
        chk = os.path.join(os.path.dirname(TOOLS), paths[a.os])
        t0 = time.time()
        r = subprocess.run([sys.executable, "-I", chk, "--root", root, "--phase", a.phase,
                            "--state", os.path.join(os.path.abspath(a.record), f"{cid}.state")],
                           capture_output=True, text=True, timeout=120)
        lines = r.stdout.splitlines()
        v = ([l.split()[1] for l in lines if l.startswith("VERDICT ")] or ["FAIL"])[-1]
        if r.returncode != 0 and v == "PASS":
            v = "FAIL"
        nodes = sorted({l[5:].strip() for l in lines if l.startswith("NODE /")})
        snap = {n: meta(os.path.join(root, n.lstrip("/"))) for n in nodes if os.path.exists(os.path.join(root, n.lstrip("/")))}
        moved = []
        if not nodes:
            moved.append("the check declares no NODE: nothing would be watched (reviewer-2 MED-1)")
        if pre is not None:
            before = pre["checks"].get(cid)
            if before is None:
                moved.append("no pre record for this check")
            else:
                for n, m in before["snap"].items():
                    now = snap.get(n) or (meta(os.path.join(root, n.lstrip("/"))) if os.path.exists(os.path.join(root, n.lstrip("/"))) else None)
                    if now != m:
                        moved.append(f"{n} metadata changed during the run" if now else f"{n} vanished during the run")
        if moved:
            v = "FAIL"
        rec["checks"][cid] = {"verdict": v, "rc": r.returncode, "status": status, "secs": round(time.time() - t0, 3),
                              "lines": lines, "snap": snap, "moved": moved}
        print(f"{v} {cid} ({status}) {time.time() - t0:.2f} s" + "".join(f"\n  MOVED {m}" for m in moved))
        if v == "FAIL":
            verdict = "FAIL"
        elif v == "INVALID" and verdict == "PASS":
            verdict = "INVALID"
        elif v != "PASS" and v != "INVALID":
            verdict = "FAIL"
    if a.phase == "pre" and verdict == "INVALID":
        verdict = "FAIL"
    rec["verdict"] = verdict
    json.dump(rec, open(os.path.join(a.record, f"{a.phase}.json"), "w"), indent=1)
    if a.phase == "pre":
        open(os.path.join(a.record, "pre.verdict"), "w").write(verdict + "\n")
    if a.phase == "exit":
        open(os.path.join(a.record, "verdict"), "w").write(verdict + "\n")
    print(f"VERDICT {verdict}")
    sys.exit(0 if verdict == "PASS" else 1)


if __name__ == "__main__":
    try:
        main()
    except SystemExit as e:
        if e.code not in (0, 1, None):
            print(f"ERROR {e.code}")
            print("VERDICT FAIL")
            sys.exit(1)
        raise
    except Exception as e:  # fail closed
        print(f"ERROR {type(e).__name__}: {e}")
        print("VERDICT FAIL")
        sys.exit(1)
