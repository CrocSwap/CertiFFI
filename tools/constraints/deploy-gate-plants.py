#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plants for the deploy gate (deploy-gate.py + launch.sh): each builds a scratch tools tree (the real gate
and wrapper, a fake registry and profile, a fake check FAKE whose verdict per phase is read from the fake
root) and runs launch.sh. Prints 'PLANT <name> <expected> <rc> VERDICT <v>' where rc is 0 iff the run
record is PASS, and v is the record verdict ('FAIL' when the launch was refused). Also asserts the
wrapper's own exit code and whether the command ran; a mismatch prints 'VERDICT WRONG'."""
import os, shutil, stat, struct, subprocess, sys, tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
FAKE = '''import argparse, os, sys
ap = argparse.ArgumentParser(); ap.add_argument("--root"); ap.add_argument("--phase"); ap.add_argument("--state")
a = ap.parse_args()
v = open(os.path.join(a.root, "verdict-" + a.phase)).read().strip()
print("PASS fake /node0 watched node")
print("VERDICT " + v); sys.exit(0 if v == "PASS" else 1)
'''
REG = ("id\\tkind\\tgeneric\\tgrades\\tinstances\\trow\\tstatus\\n"
       "FAKE\\tpolicy\\ta fake host condition\\tCT-P\\tlinux=tools/constraints/FAKE/linux.py\\t-\\trequired:p\\n"
       "LEAK\\tassumption\\tan assumption\\tCT0\\t-\\tD-LEAKCONTRACT\\tcited:D-LEAKCONTRACT\\n").replace("\\\\t", "\\t").replace("\\\\n", "\\n")


def plant(name, expect, pre="PASS", ex="PASS", during="", cmd_rc=0, profile="p", prof_rows="p\tFAKE\tt\n",
          want_rc=None, want_ran=True, skip_pre=False):
    d = tempfile.mkdtemp(prefix="rta-dg-")
    try:
        t = os.path.join(d, "tools", "constraints")
        os.makedirs(os.path.join(t, "FAKE"))
        for f in ("deploy-gate.py", "launch.sh"):
            shutil.copy(os.path.join(HERE, f), t)
        open(os.path.join(t, "FAKE", "linux.py"), "w").write(FAKE)
        open(os.path.join(d, "tools", "constraints.tsv"), "w").write(REG.replace("\\t", "\t").replace("\\n", "\n"))
        open(os.path.join(d, "tools", "deploy-profiles.tsv"), "w").write("profile\tconstraint\tnote\n" + prof_rows)
        root = os.path.join(d, "root")
        os.makedirs(root)
        for ph, v in (("pre", pre), ("exit", ex)):
            open(os.path.join(root, "verdict-" + ph), "w").write(v)
        open(os.path.join(root, "node0"), "w").write("1\n")
        os.chmod(os.path.join(root, "node0"), 0o400)
        rec = os.path.join(d, "rec")
        ran = os.path.join(d, "ran")
        env = dict(os.environ, RTA_ROOT=root)
        # the command: mark that it ran, apply the in-run change, exit with cmd_rc
        sh = f'touch "{ran}"; {during or ":"}; exit {cmd_rc}'
        gate = os.path.join(t, "deploy-gate.py")
        if skip_pre:  # exit without a pre record
            r = subprocess.run([sys.executable, "-I", gate, "--profile", profile, "--phase", "exit", "--record", rec,
                                "--root", root], capture_output=True, text=True, timeout=60)
            rc, out = r.returncode, r.stdout + r.stderr
            v = ([l.split()[1] for l in out.splitlines() if l.startswith("VERDICT ")] or ["NONE"])[-1]
            print(f"PLANT {name} {expect} {0 if v == 'PASS' else 1} VERDICT {v}")
            return
        # launch.sh passes --root only through the gate's default; plants run the gate against the fake root
        wr = os.path.join(t, "launch-plant.sh")
        open(wr, "w").write(open(os.path.join(t, "launch.sh")).read().replace(
            '--record "$R"', '--record "$R" --root "$RTA_ROOT"'))
        os.chmod(wr, 0o755)
        r = subprocess.run(["sh", wr, profile, rec, "--", "sh", "-c", sh.replace("ROOT", root)], capture_output=True,
                           text=True, timeout=120, env=env)
        v = open(os.path.join(rec, "verdict")).read().strip() if os.path.exists(os.path.join(rec, "verdict")) else "FAIL"
        good = (want_rc is None or r.returncode == want_rc) and os.path.exists(ran) == want_ran
        print(f"PLANT {name} {expect} {0 if v == 'PASS' else 1} VERDICT {v if good else 'WRONG'}")
        if os.environ.get("PLANT_VERBOSE") or not good:
            print(f"  (wrapper rc {r.returncode}, want {want_rc}; ran {os.path.exists(ran)}, want {want_ran})\n" + r.stdout + r.stderr)
    finally:
        shutil.rmtree(d)


ACL = struct.pack("<I", 2) + b"".join(struct.pack("<HHI", *x) for x in
      [(1, 4, 0xFFFFFFFF), (2, 4, 4242), (4, 0, 0xFFFFFFFF), (0x10, 4, 0xFFFFFFFF), (0x20, 0, 0xFFFFFFFF)])
plant("quiet-run", "PASS", want_rc=0)
plant("cmd-status-passes-through", "PASS", cmd_rc=7, want_rc=7)
plant("pre-fail-refuses-launch", "FAIL", pre="FAIL", want_rc=3, want_ran=False)
plant("unknown-profile-refuses", "FAIL", profile="nope", want_rc=3, want_ran=False)
plant("exit-fail", "FAIL", ex="FAIL", want_rc=4)
plant("throttled-run-invalid", "INVALID", ex="INVALID", want_rc=5)
plant("chmod-during-run", "FAIL", during='chmod 0444 "ROOT/node0"', want_rc=4)
plant("acl-during-run", "FAIL", during=f'python3 -c "import os; os.setxattr(\'ROOT/node0\', \'system.posix_acl_access\', bytes.fromhex(\'{ACL.hex()}\'))"', want_rc=4)
plant("node-removed-during-run", "FAIL", during='rm -f "ROOT/node0"', want_rc=4)
plant("assumption-in-profile-listed", "PASS", prof_rows="p\tFAKE\tt\np\tLEAK\tt\n", want_rc=0)
plant("exit-without-pre", "FAIL", skip_pre=True)
