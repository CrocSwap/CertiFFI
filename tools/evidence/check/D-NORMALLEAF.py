"""R3 evidence check for premise D-NORMALLEAF (the recorded and static parts; D2177: facts table only).

 (1) tools/evidence/gb10-maps-at-seal-2026-12-16.txt: every MAPS_AT_SEAL block (one per run, at least 2) lists
     exactly the count it states (16); the only mapping with VmFlags io or pf is [vvar]; no mapping is a device file.
 (2) The 10 full-strace runs of the pinned image (external.txt, hashed): no mmap, mmap2, mremap or ioctl call at all,
     and every openat is of a /proc or /sys file or of a non-literal path (the dynamic one is the binary reading its
     own pages, never a /dev file); post-seal only write and exit_group.
 (3) mmap 222, openat 56 and ioctl 29 are not in @facts:Signer.filterAllow (post-seal they are a seccomp kill).
NOT re-checked: the kernel source argument (MAIR_EL1_SET, protection_map, [vvar] vm_page_prot); historical: the maps log was
taken on v1 07fea54d (the row says so).
usage: python3 -I tools/evidence/check/D-NORMALLEAF.py [REPO_ROOT]"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, facts, strace_runs, strace_shape, EV

c = Check("D-NORMALLEAF")
fx = facts(c)
log = open(os.path.join(EV, "gb10-maps-at-seal-2026-12-16.txt"), encoding="utf-8").read()
blocks = re.split(r"(?m)^MAPS_AT_SEAL (\d+)\n", log)[1:]
if len(blocks) < 4: c.fail("fewer than 2 MAPS_AT_SEAL blocks")
for n, b in zip(blocks[0::2], blocks[1::2]):
    ms = [l for l in b.splitlines() if re.match(r"^[0-9a-f]+-[0-9a-f]+ ", l)]
    if len(ms) != int(n): c.fail("block states %s mappings, lists %d" % (n, len(ms)))
    iopf = [l.split()[2] for l in ms if {"io", "pf"} & set(l.split("|")[1].split())]
    if iopf != ["[vvar]"]: c.fail("io/pf mappings %r" % iopf)
    if any(l.split()[2].startswith("/dev/") for l in ms): c.fail("a /dev mapping")
c.result("mapsAtSeal", "%d runs x %s mappings; io/pf only [vvar]" % (len(blocks) // 2, blocks[0]))

runs = strace_runs(c)
for (p, ls), _ in zip(runs, strace_shape(c, runs)):
    bad = [l for l in ls if re.match(r"(mmap2?|mremap|ioctl)\(", l)]
    if bad: c.fail("%s: %r" % (p, bad[:3]))
    for l in ls:
        m = re.match(r'openat\(AT_FDCWD, ("([^"]*)"|0x[0-9a-f]+)', l)
        if l.startswith("openat(") and (not m or (m.group(2) is not None and not m.group(2).startswith(("/proc/", "/sys/")))):
            c.fail("%s: openat %s" % (p, l[:80]))
c.result("straceRuns", "%d runs: no mmap/mremap/ioctl; openat only /proc, /sys or non-literal" % len(runs))
allow = {int(x) for x in fx.raw("filterAllow").split(",")}
if allow & {222, 56, 29}: c.fail("filterAllow %r admits mmap/openat/ioctl" % sorted(allow))
c.ok("maps at seal: io/pf only [vvar]; %d strace runs map nothing and open no device; 222/56/29 not allowed" % len(runs))
