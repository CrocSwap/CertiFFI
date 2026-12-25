#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plants for the deploy gate (deploy-gate.py + launch.sh) and for the deployment procedure's gate stanzas: each builds a
scratch tools tree (the real gate and wrapper; a fake registry; a fake check FAKE whose verdict per phase
is read from the fake root; a check NONODE that declares no node; and the REAL NOPERF check) and runs it.
Prints 'PLANT <name> <expected> <rc> VERDICT <v>' where rc is 0 iff the run record is PASS and v is the
record verdict ('FAIL' when the launch was refused). Each plant also asserts the wrapper's exit code and
whether the command ran; a mismatch prints 'VERDICT WRONG'."""
import os, runpy, shutil, struct, subprocess, sys, tempfile
from pathlib import Path

TOOLS = Path(__file__).resolve().parent
api = runpy.run_path(str(TOOLS / "deploy_library.py"))
LIB, _, _ = api["verify"](TOOLS.parent)
REQ = api["projected_composite"](TOOLS.parent)[1]
HERE = LIB / "checks"
# The host reader is outside deploy/. Check it against the package revision
# verified above before the IDVIEW fixture loads it.
helper = LIB.parent / "tools/host_profile.py"
host_source = subprocess.check_output(
    ["git", "-C", LIB.parent, "cat-file", "blob", "HEAD:tools/host_profile.py"])
if helper.is_symlink() or helper.read_bytes() != host_source:
    raise ValueError("unexpected OSWitness host profile helper")

# D3030: the v3 user half is pinned by the matching root half. Exercise its
# actual deploy, launchcfg and seal stanzas against the isolated synthetic program.
RCRUN = os.path.join(TOOLS, "evidence", "linuxmap", "d2403-user.sh")
SEALERS = (RCRUN, os.path.join(TOOLS, "evidence", "thp", "real-seal.sh"))
FAKE = '''import argparse, os, sys
ap = argparse.ArgumentParser(); ap.add_argument("--root"); ap.add_argument("--phase"); ap.add_argument("--state")
a = ap.parse_args()
v = open(os.path.join(a.root, "verdict-" + a.phase)).read().strip()
print("NODE /node0")
print("VERDICT " + v); sys.exit(0 if v == "PASS" else 1)
'''
NONODE = 'import sys\nprint("PASS nothing read")\nprint("VERDICT PASS")\n'
def fixture(d, synthetic):
    """Isolate the real release tools from mutations to the test inputs."""
    import hashlib
    base = Path(d)
    lib = base / "deploy"
    t = base / "tools"
    shutil.copytree(LIB, lib)
    for name in ("programs","program-gates","facts"):
        shutil.copytree(TOOLS / name, t / name)
    for name in ("program-gates","program-profiles","premises","deploy-programs","claims","deploy-params","release"):
        shutil.copy2(TOOLS / (name+".tsv"), t)
    if not synthetic:
        # VHE and IDVIEW read the package-level canonical view. Revalidate
        # the copy inside the isolated fixture as well as the original.
        (t / "host_profile.py").write_bytes(host_source)
        profile = Path(".lake/osw/profile.json")
        (base / profile).parent.mkdir(parents=True)
        shutil.copyfile(LIB.parent / profile, base / profile)
        if runpy.run_path(str(lib / "tools/host_view.py"))["read"]() != ID_TEST["PROFILE"]:
            raise ValueError("deployment fixture profile mismatch")
    if synthetic:
        program = (t / "deploy-programs.tsv").read_text().splitlines()[1].split("\t")
        pairs = [("p","FAKE"), ("q","NONODE"), ("np","NOPERF"), ("pa","FAKE"), ("pa","NORME")]
        for cid, code in [("FAKE",FAKE), ("NONODE",NONODE)]:
            checks = lib / "checks" / cid
            checks.mkdir()
            (checks / "linux.py").write_text(code)
            (checks / "plants.py").touch()
            with (lib / "library.tsv").open("a") as f:
                f.write(f"{cid}\tpolicy\tfixture\tCT0\tlinux=checks/{cid}/linux.py\tD-NOPERF\tcited:D-NOPERF\tbase\tstock\tuntied:fixture\t-\t-\n")
        for folder,file,rows in [
            (lib,"profiles", [[p,c,"test"] for p,c in pairs]),
            (lib,"tiers", [[p,"base","test"] for p in sorted(dict(pairs))]),
            (t,"deploy-programs", [[p,program[1],p,*program[3:]] for p in sorted(dict(pairs))]),
            (t,"deploy-params", []), (t,"program-profiles", [])]:
            path = folder / (file + ".tsv")
            path.write_text(path.read_text().splitlines()[0]+"\n"+"".join("\t".join(r)+"\n" for r in rows))
    return str(lib / "tools")


def seal_inputs(d):
    import hashlib
    lib = Path(d) / "deploy"
    t = Path(d) / "tools"
    sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    (lib / "lock.tsv").write_text(runpy.run_path(str(lib / "tools/relock.py"))["render"](lib))
    path = t / "deploy-programs.tsv"
    head,*rows = path.read_text().splitlines()
    path.write_text(head+"\n"+"".join(r.rsplit("\t",1)[0]+"\t"+sha(lib/"lock.tsv")+"\n" for r in rows))
    (t / "lock.tsv").write_text("kind\tpath\tsha256\n"+"".join(
        f"file\t{p.relative_to(d)}\t{sha(p)}\n" for p in t.rglob("*") if p.is_file()))

NOPERF_ROOT = {"proc/sys/kernel/perf_event_paranoid": "4\n", "proc/sys/kernel/perf_user_access": "0\n",
               "proc/sys/kernel/osrelease": "7.0.0-1019-nvidia\n", "sys/module/arm_spe_pmu/refcnt": "0\n",
               "proc/interrupts": "           CPU0       CPU1\n 255:          0          0  GICv3  21 Level     arm_spe_pmu\n"}


def stanza():
    s = open(RCRUN).read()
    a, b = s.index("# BEGIN deploy-gate"), s.index("# END deploy-gate")
    return s[a:b]


def plant(name, expect, pre="PASS", ex="PASS", during="", cmd_rc=0, profile="p", want_rc=None, want_ran=True,
          skip_pre=False, via_rcrun=False, stale=None):
    d = tempfile.mkdtemp(prefix="rta-dg-")
    try:
        t = fixture(d, True)
        seal_inputs(d)
        root = os.path.join(d, "root")
        for rel, txt in dict(NOPERF_ROOT, **{"verdict-pre": pre, "verdict-exit": ex, "node0": "1\n"}).items():
            os.makedirs(os.path.dirname(os.path.join(root, rel)), exist_ok=True)
            open(os.path.join(root, rel), "w").write(txt)
        os.chmod(os.path.join(root, "node0"), 0o400)
        rec, ran = os.path.join(d, "rec"), os.path.join(d, "ran")
        gate = os.path.join(t, "deploy-gate.py")
        if skip_pre:  # exit without a pre record
            r = subprocess.run([sys.executable, "-I", gate, "--profile", profile, "--phase", "exit", "--record", rec,
                                "--root", root], capture_output=True, text=True, timeout=60, cwd=d)
            v = ([l.split()[1] for l in r.stdout.splitlines() if l.startswith("VERDICT ")] or ["NONE"])[-1]
            print(f"PLANT {name} {expect} {0 if v == 'PASS' else 1} VERDICT {v}")
            return
        wr = os.path.join(d, "launch-plant.sh")   # the real wrapper, pointed at the fake root
        ls = open(os.path.join(t, "launch.sh")).read()
        ls = ls.replace('G="$(dirname "$0")/deploy-gate.py"', f'G="{t}/deploy-gate.py"')
        lp = ls.replace('--record "$R"', '--record "$R" --root "$RTA_ROOT"')
        if ls.count('--record "$R"') != 2 or lp == ls:   # reviewer-2 nit: never fall back to the REAL host root
            raise SystemExit("deploy-gate-plants: launch.sh no longer has the two '--record \"$R\"' gate calls to redirect")
        open(wr, "w").write(lp)
        body = f'touch "{ran}"; {(during or ":").replace("ROOT", root)}; exit {cmd_rc}'
        env = dict(os.environ, RTA_ROOT=root, DEPLOY_PROGRAM_ROOT=d)
        env.pop("RTA_GATE_RECORD", None)
        env.pop("RTA_GATE_NONCE", None)
        if stale:   # an OLD record with pre.verdict PASS, named by a leftover RTA_GATE_RECORD (reviewer-2 LOW)
            old = os.path.join(d, "old-rec")
            os.makedirs(old)
            open(os.path.join(old, "pre.verdict"), "w").write("PASS\n")
            open(os.path.join(old, "pre.nonce"), "w").write("old-nonce\n")
            env["RTA_GATE_RECORD"] = old
            if stale == "nonce":
                env["RTA_GATE_NONCE"] = "old-nonce"
                os.utime(os.path.join(old, "pre.verdict"), (1, 1))
        if via_rcrun:   # rc-run.sh's own BEGIN..END deploy-gate stanza in front of the body (reviewer-2 MED-2)
            # D3030: v3 projects its program via $P/tools/owner_records.py before
            # invoking the launcher. The synthetic program is already a flat view.
            # Supply only that view in the fixture; run the exact shell stanza.
            plant = Path(d) / "plant"
            (plant / "tools").mkdir(parents=True)
            (plant / "tools/owner_records.py").write_text(
                "from pathlib import Path\ndef view(root):\n    return Path(root).parent\n")
            env["P"] = str(plant)
            sc = os.path.join(d, "rc-run-plant.sh")
            open(sc, "w").write(f'#!/bin/bash\nGATE_LAUNCH="{wr}"\nGATE_PROFILE={profile}\nGATE_REC="{rec}"\n'
                                + stanza() + body + "\n")
            cmd = ["bash", sc]
        else:
            cmd = ["sh", wr, profile, rec, "--", "sh", "-c", body]
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=120, env=env, cwd=d)
        v = open(os.path.join(rec, "verdict")).read().strip() if os.path.exists(os.path.join(rec, "verdict")) else "FAIL"
        if name == "stale-exit-pass":
            v = "FAIL" if r.returncode == 4 and v == "PASS" else "WRONG"
        good = (want_rc is None or r.returncode == want_rc) and os.path.exists(ran) == want_ran
        print(f"PLANT {name} {expect} {0 if v == 'PASS' else 1} VERDICT {v if good else 'WRONG'}")
        if os.environ.get("PLANT_VERBOSE") or not good:
            print(f"  (rc {r.returncode}, want {want_rc}; ran {os.path.exists(ran)}, want {want_ran})\n" + r.stdout + r.stderr)
    finally:
        shutil.rmtree(d)


def lc_section(prod=False):
    """The launchcfg section; prod=True also takes rc-run.sh's literal 'LC_PLANT=' line before it."""
    s = open(RCRUN).read()
    a = s.index("# BEGIN launchcfg")
    return s[s.rindex("\nLC_PLANT=", 0, a) + 1 if prod else a:s.index("# END launchcfg")]


def lc_plant(name, expect, extra, want_rc, env_plant=None, want=None):
    """rc-run.sh's own launchcfg section (D2311 L3), run as a bash '&' job exactly as written, with a stand-in
    signer (/usr/bin/yes: dynamic, so --interp-ok, writing to /dev/null): PASS needs rc 0, the record line for
    $PID, $PID's exe = the stand-in (launchcfg exec'd in the SAME pid) and SigIgn 0 in that pid although bash's
    '&' job ignored SIGINT/SIGQUIT; a refused launch must exit 6 with no PASS record."""
    d = tempfile.mkdtemp(prefix="rta-dg-lc-")
    try:
        rec = os.path.join(d, "rec")
        os.makedirs(rec)
        os.symlink("/dev/null", os.path.join(d, "p"))
        sc = os.path.join(d, "lc.sh")
        open(sc, "w").write(
            f'#!/bin/bash\nset -u\nLC="{os.path.join(HERE, "LAUNCHCFG", "launchcfg.py")}"\nSIGNER=/usr/bin/yes\n'
            f'D="{d}"\nRTA_GATE_RECORD="{rec}"\n' +
            (f'WANT={want}\n' if want else 'WANT=$(sha256sum /usr/bin/yes | cut -d" " -f1)\n') +
            (f'LC_PLANT="--interp-ok {extra}"\n' + lc_section() if env_plant is None else lc_section(prod=True)) +
            'echo "EXE $(readlink /proc/$PID/exe) $(grep ^SigIgn: /proc/$PID/status | tr -d "\\t")"\n'
            'kill -9 $PID; wait $PID 2>/dev/null; exit 0\n')
        env = {"PATH": "/usr/bin:/bin", **({"LC_PLANT": env_plant} if env_plant is not None else {})}
        r = subprocess.run(["bash", sc], capture_output=True, text=True, timeout=60, env=env, cwd=d)
        lc = open(os.path.join(rec, "launchcfg.txt")).read() if os.path.exists(os.path.join(rec, "launchcfg.txt")) else ""
        pid = ([l.split()[2] for l in r.stdout.splitlines() if l.startswith("signer PID ")] or ["?"])[0]
        ok = (r.returncode == 0 and f"LAUNCHCFG PASS pid {pid} " in lc
              and f"EXE /usr/bin/yes SigIgn:0000000000000000" in r.stdout)
        good = r.returncode == want_rc and (ok or expect == "FAIL" and "LAUNCHCFG PASS" not in lc)
        if env_plant is not None:   # the env's --interp-ok must have had no effect: refused for PT_INTERP
            good = good and "has PT_INTERP" in lc
        v = "PASS" if ok else "FAIL"
        print(f"PLANT {name} {expect} {0 if ok else 1} VERDICT {v if good else 'WRONG'}")
        if os.environ.get("PLANT_VERBOSE") or not good:
            print(f"  (rc {r.returncode}, want {want_rc})\n" + r.stdout + r.stderr + lc)
    finally:
        shutil.rmtree(d)


ACL = struct.pack("<I", 2) + b"".join(struct.pack("<HHI", *x) for x in
      [(1, 4, 0xFFFFFFFF), (2, 4, 4242), (4, 0, 0xFFFFFFFF), (0x10, 4, 0xFFFFFFFF), (0x20, 0, 0xFFFFFFFF)])
PAR = "ROOT/proc/sys/kernel/perf_event_paranoid"
plant("quiet-run", "PASS", want_rc=0)
plant("cmd-status-passes-through", "PASS", cmd_rc=7, want_rc=7)
plant("pre-fail-refuses-launch", "FAIL", pre="FAIL", want_rc=3, want_ran=False)
plant("unknown-profile-refuses", "FAIL", profile="nope", want_rc=3, want_ran=False)
plant("exit-fail", "FAIL", ex="FAIL", want_rc=4)
plant("stale-exit-pass", "FAIL", during='echo PASS > "$RTA_GATE_RECORD/verdict"', want_rc=4)
plant("throttled-run-invalid", "INVALID", ex="INVALID", want_rc=5)
plant("chmod-during-run", "FAIL", during='chmod 0444 "ROOT/node0"', want_rc=4)
plant("acl-during-run", "FAIL", during=f'python3 -c "import os; os.setxattr(\'ROOT/node0\', \'system.posix_acl_access\', bytes.fromhex(\'{ACL.hex()}\'))"', want_rc=4)
plant("node-removed-during-run", "FAIL", during='rm -f "ROOT/node0"', want_rc=4)
plant("assumption-in-profile-listed", "PASS", profile="pa", want_rc=0)
plant("exit-without-pre", "FAIL", skip_pre=True)
# reviewer-2 MED-1: a check that declares no node is refused; the REAL NOPERF check under the gate
plant("check-declares-no-node-refused", "FAIL", profile="q", want_rc=3, want_ran=False)
plant("real-noperf-quiet", "PASS", profile="np", want_rc=0)
plant("real-noperf-paranoid-lowered-midrun", "FAIL", profile="np", during=f'echo -1 > "{PAR}"', want_rc=4)
plant("real-noperf-paranoid-chmod-midrun", "FAIL", profile="np", during=f'chmod 0666 "{PAR}"', want_rc=4)
plant("real-noperf-spe-irq-midrun", "FAIL", profile="np",
      during='sed -i "s/ 255:          0/ 255:          9/" "ROOT/proc/interrupts"', want_rc=4)
# reviewer-2 MED-2: rc-run.sh's gate stanza (extracted from rc-run.sh itself): the procedure's exit status follows the record
plant("rcrun-quiet", "PASS", via_rcrun=True, want_rc=0)
plant("rcrun-exit-fail-nonzero", "FAIL", ex="FAIL", via_rcrun=True, want_rc=4)
plant("rcrun-invalid-nonzero", "INVALID", ex="INVALID", via_rcrun=True, want_rc=5)
plant("rcrun-pre-fail-refused", "FAIL", pre="FAIL", via_rcrun=True, want_rc=3, want_ran=False)
# reviewer-2 LOW: a stale record must not let rc-run.sh skip the gate: it re-execs under launch.sh, whose exit FAIL -> 4
plant("rcrun-stale-record-no-nonce-still-gated", "FAIL", ex="FAIL", via_rcrun=True, want_rc=4, stale="record")
plant("rcrun-stale-record-old-nonce-still-gated", "FAIL", ex="FAIL", via_rcrun=True, want_rc=4, stale="nonce")
# D2311 L3 (runtime-arch 18:40Z): rc-run.sh's launchcfg section, as written
lc_plant("rcrun-launchcfg-signer-pid-clean", "PASS", "", 0)
lc_plant("rcrun-launchcfg-refused-fails-run", "FAIL", "--skip ign", 6)
lc_plant("rcrun-launchcfg-env-LC_PLANT-ignored", "FAIL", "", 6, env_plant="--interp-ok")
lc_plant("rcrun-launchcfg-wrong-image-sha-refused", "FAIL", "", 6, want="0" * 64)


# reviewer-2 LOW-1 on 10f5cab7 (R3 P1): plants through the REAL v1-signer profile, with the real registry, the
# real profile file and the real checks it requires, on a fake root that satisfies every requirement. Each
# requirement has a plant that breaks only its condition and must refuse the launch; so a profile edit that
# drops a requirement turns that plant PASS (wrong), and a requirement added without a root here fails the
# quiet baseline. VPROOT_BREAK must name exactly the profile's required policies (checked below).

VPROOT = dict(NOPERF_ROOT, **{
    "proc/sys/vm/compact_unevictable_allowed": "0\n",
    "proc/sys/kernel/numa_balancing": "0\n", "sys/devices/system/node/node0/cpulist": "0-19\n",
    "sys/kernel/mm/ksm/run": "0\n", "sys/kernel/mm/ksm/pages_shared": "0\n", "sys/kernel/mm/ksm/pages_sharing": "0\n",
    "sys/devices/system/memory/memory0/state": "online\n", "sys/devices/system/memory/memory1/state": "online\n",
    "proc/meminfo": "MemTotal:       131072 kB\nCmaTotal:              0 kB\n",
    "proc/cmdline": "BOOT_IMAGE=/vmlinuz root=UUID=x ro quiet splash\n"})
# OSWitness v0.21: R1-HOTPLUG also reads the hugetlb pools and fails closed without a size above 4 MiB.
# The four sizes and the values of GB10: no pool, no overcommit, no surplus page.
HUGE = "sys/kernel/mm/hugepages/hugepages-{}kB/{}"
VPROOT.update({HUGE.format(kb, f): "0\n" for kb in (64, 2048, 32768, 1048576)
               for f in ("nr_hugepages", "nr_overcommit_hugepages", "surplus_hugepages")})
# Use the IDVIEW unit plants' synthetic MRS transcript. The copied checker
# below keeps the real comparison and census. No live CPU pinning in plants.
ID_TEST = runpy.run_path(os.path.join(HERE, "IDVIEW", "plants.py"))
VPROOT.update(ID_TEST["BASE"])
VPROOT["mrs"] = "".join(ID_TEST["LINES"])
VPROOT.update({
    "proc/version_signature": "Ubuntu 7.0.0-1019.19~24.04.2-nvidia 7.0.14\n",
    "proc/sys/kernel/random/boot_id": "11111111-1111-1111-1111-111111111111",
    "proc/bootconfig": "", "sys/class/misc/kvm/dev": "10:232",
    "boot/config-7.0.0-1019-nvidia": 'CONFIG_CMDLINE="console=ttyAMA0"\nCONFIG_CMDLINE_FROM_BOOTLOADER=y\nCONFIG_KVM=y\nCONFIG_BOOT_CONFIG=y\n',
    "sys/bus/platform/devices/serial": "",
})
VPROOT.update({f"sys/devices/system/cpu/cpu{i}/regs/identification/midr_el1": f"{midr:#018x}\n"
               for i, midr in enumerate(ID_TEST["PROFILE"]["midrs"])})
VPROOT.update({f"sys/firmware/acpi/tables/{n}": "" for n in ("APIC", "FACP", "DSDT", "dynamic/SSDT1")})
VPROOT.update({f"sys/bus/platform/drivers/sdei/{n}": "" for n in ("bind", "unbind", "uevent")})
# Doug D2451 (R3 P1b): the sealed signer stand-in is PID 4242 in the fake root (THP disabled)
SPID = 4242
def sealed(thp="0", tracer="0"):
    s = (f"Name:\tsigner-v2.elf\nTracerPid:\t{tracer}\nUid:\t1000\t1000\t1000\t1000\nNoNewPrivs:\t1\n"
         f"Seccomp:\t2\nTHP_enabled:\t{thp}\n")
    return {f"proc/{SPID}/status": s, f"proc/{SPID}/task/{SPID}/status": s}
# Doug D3875: NOPTRACE reads the sealed signer. A fake root cannot hold a file owned by root, so the copied
# checker reads the owner of the status file from status.owner (see vplant); everything else is the real check.
VPROOT.update(sealed())
# boss D3917: R1-HOTPLUG reads the hugetlb sizes that contiguous allocation serves
VPROOT.update({f"sys/kernel/mm/hugepages/hugepages-1048576kB/{f}": "0\n"
               for f in ("nr_hugepages", "nr_overcommit_hugepages", "surplus_hugepages")})
VPROOT.update({"proc/sys/kernel/yama/ptrace_scope": "1\n", f"proc/{SPID}/status.owner": "0",
               f"proc/{SPID}/uid_map": "         0          0 4294967295\n"})
# Doug D2487 (4) / boss D2493: MEMLOCK reads the sealed signer's /proc/PID/limits (unlimited locked memory)
LIMITS = "Limit                     Soft Limit           Hard Limit           Units     \nMax locked memory         {0:<21}{0:<21}bytes     \n"
VPROOT[f"proc/{SPID}/limits"] = LIMITS.format("unlimited")
VPROOT[f"proc/{SPID}/stat"] = f"{SPID} (signer-v2.elf) S 1 {SPID} {SPID} 0 -1 4194560 " + "0 " * 12 + "777 0 0\n"
# breaks seen only in the run: the seal phase FAILs (the launcher stops the signer: rc 7) or the exit phase FAILs;
# either way the run record is FAIL and launch.sh exits 4, after the command ran
VPROOT_BREAK_RUN = {
    "R1-THP-PROC": dict(brk=sealed(thp="1")),
    "NOPTRACE-SIGNER": dict(brk=sealed(tracer="777")),
    "IMAGE-IMMUTABLE": dict(during='printf x >> "IMG"'),
    "MEMLOCK": dict(brk={f"proc/{SPID}/limits": LIMITS.format("8388608")}),
}
# Change one register in the first CPU row, independent of its actual value.
bad_mrs = ID_TEST["LINES"].copy()
cpu, ctr, dczid, cntfrq = map(int, bad_mrs[0].split())
bad_mrs[0] = f"{cpu} {ctr} {dczid ^ 1} {cntfrq}\n"
if [i for i, (a, b) in enumerate(zip(VPROOT["mrs"].split(), "".join(bad_mrs).split(),
                                     strict=True)) if a != b] != [2]:
    raise ValueError("expected one changed DCZID field")
VPROOT_BREAK = {
    "VHE": {"sys/class/misc/kvm/dev": "10:233"},
    "NOFWFIRST": {"sys/firmware/acpi/tables/HEST": ""},
    "IDVIEW": {"mrs": "".join(bad_mrs)},
    "NOPERF": {"proc/sys/kernel/perf_event_paranoid": "-1\n"},
    "R1-COMPACT": {"proc/sys/vm/compact_unevictable_allowed": "1\n"},
    "R1-NUMABAL": {"proc/sys/kernel/numa_balancing": "1\n"},
    "R1-KSM": {"sys/kernel/mm/ksm/run": "1\n"},
    "R1-HOTPLUG": {"sys/devices/system/memory/memory1/state": "offline\n"},
}


def vplant(name, expect, brk=None, want_rc=0, want_ran=True, profile="v1-signer", during="", image=True, seal="--pid PID",
           params_edit=None):
    d = tempfile.mkdtemp(prefix="rta-dg-v1-")
    try:
        t = fixture(d, False)
        if params_edit:
            pf = os.path.join(d, "tools", "deploy-params.tsv")
            ptxt = params_edit(open(pf).read())
            open(pf, "w").write(ptxt)
        img = os.path.join(d, "signer-v2.elf")
        open(img, "wb").write(b"\x7fELF" + b"\0" * 60)
        check = Path(d) / "deploy/checks/IDVIEW/linux.py"
        reader = check.rename(check.with_name("reader.py"))
        ID_TEST["stub"](check, reader)
        check = Path(d) / "deploy/checks/NOPTRACE/linux.py"
        text, owner = check.read_text(), "owner = os.stat(st_path).st_uid"
        if text.count(owner) != 1:
            raise ValueError("NOPTRACE no longer reads the owner in one place")
        check.write_text(text.replace(owner, 'owner = int(open(st_path + ".owner").read())'))
        # NOPTRACE-SIGNER finds the pinned library at the package path
        package = Path(d) / ".lake/packages/OSWitness"
        package.parent.mkdir(parents=True, exist_ok=True)
        package.symlink_to(d)
        seal_inputs(d)
        root = os.path.join(d, "root")
        for rel, txt in dict(VPROOT, **(brk or {})).items():
            os.makedirs(os.path.dirname(os.path.join(root, rel)), exist_ok=True)
            open(os.path.join(root, rel), "w").write(txt)
        rec, ran = os.path.join(d, "rec"), os.path.join(d, "ran")
        wr = os.path.join(d, "launch-plant.sh")
        ls = open(os.path.join(t, "launch.sh")).read()
        ls = ls.replace('G="$(dirname "$0")/deploy-gate.py"', f'G="{t}/deploy-gate.py"')
        lp = ls.replace('--record "$R"', '--record "$R" --root "$RTA_ROOT"')
        if ls.count('--record "$R"') != 2 or lp == ls:   # reviewer-2 nit: never fall back to the REAL host root
            raise SystemExit("deploy-gate-plants: launch.sh no longer has the two '--record \"$R\"' gate calls to redirect")
        open(wr, "w").write(lp)
        env = dict(os.environ, RTA_ROOT=root, DEPLOY_PROGRAM_ROOT=d)
        env.pop("RTA_GATE_RECORD", None)
        env.pop("RTA_GATE_NONCE", None)
        gate = os.path.join(t, "deploy-gate.py")
        body = (f'touch "{ran}"; ' + (during.replace("IMG", img) + "; " if during else "") +
                (f'python3 -I "{gate}" --profile {profile} --phase seal --record "$RTA_GATE_RECORD" --root "{root}" '
                 f'{seal.replace("PID", str(SPID))} || exit 7' if seal is not None else ":"))
        r = subprocess.run(["sh", wr, profile, rec] + (["--image", img] if image else []) + ["--", "sh", "-c", body],
                           capture_output=True, text=True, timeout=120, env=env, cwd=d)
        v = open(os.path.join(rec, "verdict")).read().strip() if os.path.exists(os.path.join(rec, "verdict")) else "FAIL"
        good = r.returncode == want_rc and os.path.exists(ran) == want_ran
        print(f"PLANT {name} {expect} {0 if v == 'PASS' else 1} VERDICT {v if good else 'WRONG'}")
        if os.environ.get("PLANT_VERBOSE") or not good:
            print(f"  (rc {r.returncode}, want {want_rc}; ran {os.path.exists(ran)}, want {want_ran})\n" + r.stdout + r.stderr)
    finally:
        shutil.rmtree(d)


V1REQ = sorted(c for p,c,_ in REQ if p == "v1-signer")
V1POL = sorted(c for c in V1REQ if any((f / c / "linux.py").is_file() for f in [HERE,TOOLS/"program-gates"]))
BROKEN = sorted(set(VPROOT_BREAK) | set(VPROOT_BREAK_RUN))
print(f"PLANT v1-signer-plant-set-matches-profile PASS {0 if V1POL == BROKEN else 1} VERDICT "
      f"{'PASS' if V1POL == BROKEN else 'FAIL'}")
if V1POL != BROKEN:
    print(f"  (profile requires {V1POL}; plants break {BROKEN})")
vplant("v1-signer-quiet", "PASS")
for c in sorted(VPROOT_BREAK):
    vplant(f"v1-signer-{c.lower()}-broken-refused", "FAIL", VPROOT_BREAK[c], want_rc=3, want_ran=False)
for c in sorted(VPROOT_BREAK_RUN):
    vplant(f"v1-signer-{c.lower()}-broken-run-fails", "FAIL", want_rc=4, **VPROOT_BREAK_RUN[c])
# With overcommit above 0 any user can get a 1 GiB page, which moves memory: the launch is refused.
vplant("v1-signer-r1-hotplug-overcommit-refused", "FAIL", {HUGE.format(1048576, "nr_overcommit_hugepages"): "4\n"},
       want_rc=3, want_ran=False)
# Doug D2451: a missing parameter or a skipped seal phase fails closed
vplant("v1-signer-no-image-refused", "FAIL", image=False, want_rc=3, want_ran=False)
vplant("stale-seal", "FAIL", seal=None, during='echo PASS > "$RTA_GATE_RECORD/seal.verdict"; echo "{}" > "$RTA_GATE_RECORD/seal.json"', want_rc=4)
vplant("v1-signer-seal-phase-skipped-fails", "FAIL", seal=None, want_rc=4)
vplant("v1-signer-seal-without-pid-fails", "FAIL", seal="", want_rc=4)
vplant("v1-signer-seal-pid-not-sealed-fails", "FAIL", want_rc=4,   # reviewer-2 LOW-1 on d1deb6bc
       brk={f"proc/{SPID}/status": "Name:\tsh\nNoNewPrivs:\t0\nSeccomp:\t0\nTHP_enabled:\t0\n"})
vplant("v1-signer-dumpable-fails", "FAIL", want_rc=4, brk={f"proc/{SPID}/status.owner": "1000"})   # Doug D3875
vplant("v1-signer-1g-overcommit-refused", "FAIL", want_rc=3, want_ran=False,   # boss D3917
       brk={"sys/kernel/mm/hugepages/hugepages-1048576kB/nr_overcommit_hugepages": "4\n"})
vplant("v1-signer-foreign-userns-fails", "FAIL", want_rc=4, brk={f"proc/{SPID}/uid_map": "         0       1000          1\n"})
vplant("v1-signer-param-unknown-fact-fails", "FAIL", want_rc=4,
       params_edit=lambda s: s.replace("@facts:Signer.filterAllow", "@facts:Signer.noSuchFact"))
SEALS = []
for f in SEALERS:
    s = open(f).read()
    SEALS.append(s[s.index("# BEGIN gate-seal"):s.index("# END gate-seal")] if "# BEGIN gate-seal" in s else None)
ok = SEALS[0] is not None and SEALS[0] == SEALS[1] and "--phase seal" in SEALS[0] and "exit 7" in SEALS[0]
print(f"PLANT launchers-share-the-seal-stanza PASS {0 if ok else 1} VERDICT {'PASS' if ok else 'FAIL'}")
# ct-m3 2026-12-18: d2403-run.sh (root half) runs the user half only if its sha256 is USER_SHA; a P1b edit of
# d2403-user.sh had left USER_SHA at the pre-P1b file, so the committed pair could not run. An edited user half FAILs.
import hashlib as _h, re as _re
_ud = os.path.join(os.path.dirname(RCRUN), "d2403-user.sh")
_pin = _re.search(r"(?m)^USER_SHA=([0-9a-f]{64})\b", open(os.path.join(os.path.dirname(RCRUN), "d2403-run.sh")).read())
for _name, _exp, _bytes in (("root-run-pins-the-user-half", "PASS", open(_ud, "rb").read()),
                            ("root-run-refuses-an-edited-user-half", "FAIL", open(_ud, "rb").read() + b"# edited\n")):
    _ok = bool(_pin) and _pin[1] == _h.sha256(_bytes).hexdigest()
    print(f"PLANT {_name} {_exp} {0 if _ok else 1} VERDICT {'PASS' if _ok else 'FAIL'}")
