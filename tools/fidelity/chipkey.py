#!/usr/bin/env python3
"""The D2464 chip key (runtime-arch Q4; D-VHE/D-NORME's MIDR method, a T4 record): sha256 over the sorted unique
/sys/devices/system/cpu/cpu*/regs/identification/midr_el1 values, then /sys/class/dmi/id/bios_version, each
stripped and newline-terminated. tools/ladder.tsv and tools/fidelity/stamps.tsv record it; the fidelity
harness computes it on the machine it stamps. usage: chipkey.py [SYSROOT]"""
import glob, hashlib, os, sys

root = sys.argv[1] if len(sys.argv) > 1 else "/"
midr = sorted({open(f).read().strip() for f in glob.glob(os.path.join(root, "sys/devices/system/cpu/cpu*/regs/identification/midr_el1"))})
if not midr:
    sys.exit("chipkey: no midr_el1 under " + root)
bios = open(os.path.join(root, "sys/class/dmi/id/bios_version")).read().strip()
print(hashlib.sha256(("\n".join(midr) + "\n" + bios + "\n").encode()).hexdigest())
