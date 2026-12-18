#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Plants for C-constraint (tools/constraints/registry.py): each scenario mutates a scratch copy of the
registry files and expects OK or BAD with a needle. Usage: python3 -I tools/constraints/test-registry.py [--root DIR]
Prints 'test-registry: N/N OK' (rc 0) or the failing scenarios (rc 1)."""
import argparse, hashlib, os, shutil, subprocess, sys, tempfile

ap = argparse.ArgumentParser()
ap.add_argument("--root", default=".")
a = ap.parse_args()
ROOT = os.path.abspath(a.root)
REG = os.path.join(ROOT, "tools", "constraints", "registry.py")
HEAD = "id\tkind\tgeneric\tgrades\tinstances\trow\tstatus\ttier\tsatisfier\n"
GOOD_CHECK = "import sys; print('VERDICT PASS'); sys.exit(0)\n"
GOOD_PLANTS = "print('PLANT clean PASS 0 VERDICT PASS')\nprint('PLANT open FAIL 1 VERDICT FAIL')\n"


def tree(rows="", profiles="", files=None, lock_skip=(), tiers=None, claims="T\tS\tp\t-\tscoped by CLAIM-X\tPROVED\t-\t-\n"):
    d = tempfile.mkdtemp(prefix="rta-creg-")
    os.makedirs(os.path.join(d, "tools", "constraints"))
    shutil.copy(os.path.join(ROOT, "tools", "premises.tsv"), os.path.join(d, "tools", "premises.tsv"))
    # D2461 P8: retired rows live in the program sets, which the registry also resolves
    if os.path.isdir(os.path.join(ROOT, "tools", "programs")):
        shutil.copytree(os.path.join(ROOT, "tools", "programs"), os.path.join(d, "tools", "programs"))
    if claims is not None:
        open(os.path.join(d, "tools", "claims.tsv"), "w").write("theorem\tstatement\tprogram\tpremises\tnote\tstatus\twitness\tunexercised\n" + claims)
    shutil.copy(REG, os.path.join(d, "tools", "constraints", "registry.py"))
    if tiers is None:  # default: every profile used is base (D2373)
        tiers = "".join(f"{p}\tbase\tt\n" for p in sorted({l.split(chr(9))[0] for l in profiles.splitlines() if l}))
    w = {"tools/constraints.tsv": HEAD + rows, "tools/deploy-profiles.tsv": "profile\tconstraint\tnote\n" + profiles,
         "tools/deploy-tiers.tsv": "profile\ttier\tnote\n" + tiers}
    w.update(files or {})
    for rel, text in w.items():
        os.makedirs(os.path.dirname(os.path.join(d, rel)), exist_ok=True)
        open(os.path.join(d, rel), "w", encoding="utf-8").write(text)
    lock = ["kind\tpath\tsha256"]
    for rel in ["tools/constraints.tsv", "tools/deploy-profiles.tsv", "tools/deploy-tiers.tsv", "tools/constraints/registry.py"] + list(files or {}):
        if rel not in lock_skip:
            lock.append(f"file\t{rel}\t{hashlib.sha256(open(os.path.join(d, rel), 'rb').read()).hexdigest()}")
    open(os.path.join(d, "tools", "lock.tsv"), "w").write("\n".join(lock) + "\n")
    return d


def run(d):
    r = subprocess.run([sys.executable, "-I", os.path.join(d, "tools", "constraints", "registry.py"), "--root", d],
                       capture_output=True, text=True, timeout=120)
    return r.returncode, r.stdout + r.stderr


P = "HOST-X\tpolicy\tno principal outside T reads X\tCT-P\tlinux=tools/constraints/HOST-X/linux.py\t-\t{st}\tbase\tstock\n"
PF = {"tools/constraints/HOST-X/linux.py": GOOD_CHECK, "tools/constraints/HOST-X/plants.py": GOOD_PLANTS}
A = "LEAK-X\tassumption\thidden state is a function of the observation\tCT0\t-\t{row}\tcited:{row}\tbase\t-\n"
L = "LAUNCH-X\tlauncher\tthe launcher sets the launch state\tfunctional\tlauncher=tools/constraints/LAUNCH-X/launch.py\tD-LAUNCHSTATE\tcited:D-LAUNCHSTATE\tbase\tprogram\n"
LF = {"tools/constraints/LAUNCH-X/launch.py": "pass\n", "tools/constraints/LAUNCH-X/plants.py": GOOD_PLANTS}
CC = "CLAIM-X\tclaim-condition\tthe claim covers only quiet entries\tCT0\t{inst}\t{row}\t{st}\tbase\t-\n"   # Doug D2434
PE = P.replace("\tbase\tstock\n", "\televated\troot\n")   # D2373: an elevated (root) entry
# boss D2493: a program-gate entry (policy rules, scoped to the program whose set holds its row)
PG = "PROG-X\tprogram-gate\tthe deployed program X holds at the seal\tfunctional\tlinux=tools/constraints/PROG-X/linux.py\t{row}\tcited:{row}\tbase\tprogram\n"
PGF = {"tools/constraints/PROG-X/linux.py": GOOD_CHECK, "tools/constraints/PROG-X/plants.py": GOOD_PLANTS}
DPG = lambda m: dict(PGF, **{"tools/deploy-programs.tsv": "profile\tprogram\n" + m})
S = [
    ("empty registry", tree(), None),
    ("D2493: program-gate on a set row, required by its program's profile", tree(PG.format(row="D-SEALMARK"), "dev\tPROG-X\tn\n", files=DPG("dev\tsigner-v2\n")), None),
    ("D2493: program-gate citing a premises.tsv row", tree(PG.format(row="D-LINUXMAP"), files=PGF), "a program-gate must cite a program-set row"),
    ("D2493: program-gate citing no row", tree(PG.format(row="-").replace("cited:-", "library"), files=PGF), "a program-gate must cite a program-set row"),
    ("D2493: program-gate required by an unmapped profile", tree(PG.format(row="D-SEALMARK"), "dev\tPROG-X\tn\n", files=PGF), "deploys 'no listed program'"),
    ("D2493: program-gate required by another program's profile", tree(PG.format(row="D-SEALMARK"), "dev\tPROG-X\tn\n", files=DPG("dev\tsigner-v1x\n")), "has no program set"),
    ("D2493: deploy-programs.tsv not lock-listed", tree(PG.format(row="D-SEALMARK"), "dev\tPROG-X\tn\n", files=DPG("dev\tsigner-v2\n"), lock_skip=("tools/deploy-programs.tsv",)), "deploy-programs.tsv is not lock-listed"),
    ("D2373: base entry with satisfier root", tree(P.format(st="library").replace("\tbase\tstock", "\tbase\tstock,root"), files=PF), "base tier with satisfier root"),
    ("D2373: elevated entry without root", tree(P.format(st="library").replace("\tbase\tstock", "\televated\tprogram"), files=PF), "elevated tier without satisfier root"),
    ("D2373: elevated library entry", tree(PE.format(st="library"), files=PF), None),
    ("D2373: base profile requires an elevated entry", tree(PE.format(st="required:v1-signer"), "v1-signer\tHOST-X\tt\n", PF), "base profile v1-signer requires elevated entry HOST-X"),
    ("D2373: elevated profile requires an elevated entry", tree(PE.format(st="required:v1-signer"), "v1-signer\tHOST-X\tt\n", PF, tiers="v1-signer\televated\tt\n"), None),
    ("D2373: profile without a tier", tree(P.format(st="required:v1-signer"), "v1-signer\tHOST-X\tt\n", PF, tiers=""), "has no tier"),
    ("D2373: tier for an unknown profile", tree(P.format(st="library"), files=PF, tiers="ghost\tbase\tt\n"), "not a deploy-profiles.tsv profile"),
    ("D2373: bad tier value", tree(P.format(st="library").replace("\tbase\tstock", "\tmiddle\tstock"), files=PF), "tier 'middle'"),
    ("D2373: bad satisfier", tree(P.format(st="library").replace("\tbase\tstock", "\tbase\tvendor"), files=PF), "satisfier 'vendor'"),
    ("D2373: assumption with a satisfier", tree(A.format(row="D-LEAKCONTRACT").replace("\tbase\t-", "\tbase\tstock")), "satisfier must be '-'"),
    ("D2373: tiers file not lock-listed", tree(lock_skip=("tools/deploy-tiers.tsv",)), "deploy-tiers.tsv is not lock-listed"),
    ("D2373: tiers file missing column", tree(tiers="v1-signer\tbase\n", profiles="v1-signer\tHOST-X\tt\n", rows=P.format(st="required:v1-signer"), files=PF), "registry unreadable"),
    ("policy, library, plants green", tree(P.format(st="library"), files=PF), None),
    ("policy, required by its profile", tree(P.format(st="required:v1-signer"), "v1-signer\tHOST-X\tt\n", PF), None),
    ("assumption cites its model-premise row", tree(A.format(row="D-LEAKCONTRACT")), None),
    ("P3a: assumption cites a chip-level row", tree(A.format(row="D-NORME")), None),
    ("P3a: assumption cites a firmware chip row", tree(A.format(row="D-FIRMWARE-EL3")), None),
    ("P3a: assumption on an os-deployment row", tree(A.format(row="D-TLBMAINT")), "model-premise row or a chip-level row"),
    ("duplicate id", tree(P.format(st="library") * 2, files=PF), "duplicate id"),
    ("bad grade", tree(P.format(st="library").replace("CT-P", "CT-Q"), files=PF), "grades"),
    ("assumption on a deployment row", tree(A.format(row="D-NOPERF")), "model-premise row"),
    ("assumption with a check", tree(A.format(row="D-LEAKCONTRACT").replace("\t-\tD-LEAK", "\tlinux=tools/constraints/LEAK-X/linux.py\tD-LEAK")), "no host check"),
    ("check missing", tree(P.format(st="library"), files={"tools/constraints/HOST-X/plants.py": GOOD_PLANTS}), "linux.py missing"),
    ("check not lock-listed", tree(P.format(st="library"), files=PF, lock_skip=("tools/constraints/HOST-X/linux.py",)), "not lock-listed"),
    ("plants missing", tree(P.format(st="library"), files={"tools/constraints/HOST-X/linux.py": GOOD_CHECK}), "plants.py missing"),
    ("instance names another id", tree(P.format(st="library").replace("HOST-X/linux", "HOST-Y/linux"), files=PF), "bad instance"),
    ("required without a profile row", tree(P.format(st="required:v1-signer"), files=PF), "no (v1-signer, HOST-X) row"),
    ("profile requires a library entry", tree(P.format(st="library"), "v1-signer\tHOST-X\tt\n", PF), "status is library"),
    ("profile requires an unknown id", tree(profiles="v1-signer\tNOPE\tt\n"), "unknown constraint"),
    ("cited names another row", tree(P.format(st="cited:D-NOPERF"), files=PF), "must name its row column"),
    ("P8: cited row only in a program set (retired)", tree(P.format(st="cited:D-SEALMARK").replace("\t-\tcited:D-SEALMARK", "\tD-SEALMARK\tcited:D-SEALMARK"), files=PF), None),
    ("row not in premises", tree(P.format(st="library").replace("\t-\tlibrary", "\tD-NOSUCH\tlibrary"), files=PF), "not a premises.tsv id"),
    ("plant expectation not met", tree(P.format(st="library"), files={**PF, "tools/constraints/HOST-X/plants.py": "print('PLANT open FAIL 0 VERDICT PASS')\n"}), "does not meet"),
    ("plants print nothing", tree(P.format(st="library"), files={**PF, "tools/constraints/HOST-X/plants.py": "pass\n"}), "0 plants"),
    ("launcher, cited, plants green", tree(L, files=LF), None),
    ("launcher plants run", tree(L, files={**LF, "tools/constraints/LAUNCH-X/plants.py": "pass\n"}), "0 plants"),
    ("launcher instance names another id", tree(L.replace("LAUNCH-X/launch.py", "LAUNCH-Y/launch.py"), files=LF), "bad instance"),
    ("launcher not lock-listed", tree(L, files=LF, lock_skip=("tools/constraints/LAUNCH-X/launch.py",)), "not lock-listed"),
    ("profile requires a launcher", tree(L, "v1-signer\tLAUNCH-X\tt\n", LF), "no deploy profile may require it"),
    # Doug D2451 (R3 P1b): tools/deploy-params.tsv
    ("params for a required check", tree(P.format(st="required:v1-signer"), "v1-signer\tHOST-X\tt\n", {**PF, "tools/deploy-params.tsv": "profile\tconstraint\targ\tvalue\nv1-signer\tHOST-X\t@phases\tseal\nv1-signer\tHOST-X\t--pid\t$PID\nv1-signer\tHOST-X\t--image\t$IMAGE\n"}), None),
    ("params for a check the profile does not require", tree(P.format(st="library"), files={**PF, "tools/deploy-params.tsv": "profile\tconstraint\targ\tvalue\nv1-signer\tHOST-X\t--image\t$IMAGE\n"}), "not a deploy-profiles.tsv requirement"),
    ("params name an unknown $-value", tree(P.format(st="required:v1-signer"), "v1-signer\tHOST-X\tt\n", {**PF, "tools/deploy-params.tsv": "profile\tconstraint\targ\tvalue\nv1-signer\tHOST-X\t--x\t$HOME\n"}), "unknown ['$HOME']"),
    ("$PID outside the seal phase", tree(P.format(st="required:v1-signer"), "v1-signer\tHOST-X\tt\n", {**PF, "tools/deploy-params.tsv": "profile\tconstraint\targ\tvalue\nv1-signer\tHOST-X\t--pid\t$PID\n"}), "$PID needs @phases with seal"),
    ("bad @phases", tree(P.format(st="required:v1-signer"), "v1-signer\tHOST-X\tt\n", {**PF, "tools/deploy-params.tsv": "profile\tconstraint\targ\tvalue\nv1-signer\tHOST-X\t@phases\tlaunch\n"}), "not a subset of pre,seal,exit"),
    ("params not lock-listed", tree(P.format(st="required:v1-signer"), "v1-signer\tHOST-X\tt\n", {**PF, "tools/deploy-params.tsv": "profile\tconstraint\targ\tvalue\n"}, lock_skip=("tools/deploy-params.tsv",)), "deploy-params.tsv is not lock-listed"),
    ("claim-condition citing a deployment premise", tree(CC.format(inst="-", row="D-VHE", st="cited:D-VHE")), None),
    ("claim-condition, no row, library", tree(CC.format(inst="-", row="-", st="library")), None),
    ("claim-condition with a host check", tree(CC.format(inst="linux=tools/constraints/CLAIM-X/linux.py", row="D-VHE", st="cited:D-VHE")), "no host check"),
    ("claim-condition citing a missing premise", tree(CC.format(inst="-", row="D-NOSUCH", st="cited:D-NOSUCH")), "not a premises.tsv id"),
    ("claim-condition required by a profile", tree(CC.format(inst="-", row="D-VHE", st="required:v1-signer"), "v1-signer\tCLAIM-X\tt\n"), "no deploy profile may require it"),
    ("claim-condition cited names another row", tree(CC.format(inst="-", row="D-VHE", st="cited:D-NOPERF")), "must name its row column"),
    ("claims note names a claim-condition", tree(CC.format(inst="-", row="D-VHE", st="cited:D-VHE").replace("CLAIM-X", "CC-CLAIM-X"), claims="T\tS\tp\t-\tscoped by CC-CLAIM-X\tPROVED\t-\t-\n"), None),
    ("orphan claim-condition (no claims note names it)", tree(CC.format(inst="-", row="D-VHE", st="cited:D-VHE"), claims=""), "named by no tools/claims.tsv note"),
    ("claims note names an unknown CC id", tree(claims="T\tS\tp\t-\tscoped by CC-NOSUCH\tPROVED\t-\t-\n"), "not a claim-condition row"),
    ("claims note names a CC id of another kind", tree(A.format(row="D-LEAKCONTRACT").replace("LEAK-X", "CC-LEAK-X"), claims="T\tS\tp\t-\tscoped by CC-LEAK-X\tPROVED\t-\t-\n"), "not a claim-condition row"),
    ("registry not lock-listed", tree(lock_skip=("tools/constraints.tsv",)), "constraints.tsv is not lock-listed"),
]
fails = []
for name, d, needle in S:
    rc, out = run(d)
    ok = (rc == 0 and "C-constraint: OK" in out) if needle is None else (rc == 1 and needle in out and "C-constraint: BAD" in out)
    print(f"{'ok ' if ok else 'FAIL'} {name}: rc {rc}" + ("" if ok else f"\n{out}"))
    if not ok:
        fails.append(name)
    shutil.rmtree(d)
print(f"test-registry: {len(S) - len(fails)}/{len(S)} OK")
sys.exit(1 if fails else 0)
