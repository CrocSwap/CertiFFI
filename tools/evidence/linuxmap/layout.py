#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""D-LINUXMAP (v) layout record (boss D2476): the unprivileged facts behind 'every user VA is below 2^48, so
bits [63:56] are 0'. Prints one TSV record on stdout: boot_id, version_signature, the /boot/config VA_BITS and
TAGGED_ADDR_ABI lines, this process's AT_HWCAP2 (auxv; bit 18 = HWCAP2_MTE) and its [vvar] range. Run as any
user: python3 -I tools/evidence/linuxmap/layout.py > tools/evidence/linuxmap/layout-<date>.txt"""
import datetime, os, struct

def rd(p): return open(p).read().strip()
rel = rd("/proc/sys/kernel/osrelease")
cfg = [l for l in open("/boot/config-" + rel).read().splitlines()
       if l.startswith(("CONFIG_ARM64_VA_BITS=", "CONFIG_ARM64_TAGGED_ADDR_ABI="))]
aux = open("/proc/self/auxv", "rb").read()
av = dict(struct.iter_unpack("<QQ", aux))
vv = [l.split()[0] for l in open("/proc/self/maps") if l.rstrip().endswith("[vvar]")]
print("# D-LINUXMAP (v) layout record (boss D2476). Read %s by layout.py, unprivileged."
      % datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
print("boot_id\t" + rd("/proc/sys/kernel/random/boot_id"))
print("version_signature\t" + rd("/proc/version_signature"))
for l in cfg: print("config\t" + l)
print("AT_HWCAP2\t%#x" % av[26])
for v in vv: print("vvar\t" + v)
