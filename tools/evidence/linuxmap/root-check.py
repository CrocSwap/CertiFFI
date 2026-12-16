#!/usr/bin/env python3
# root-check.py PID  -- run AS ROOT (CAP_SYS_ADMIN + CAP_SYS_PTRACE) while the signer PID is alive,
# ideally right after the seal. Read-only: it reads /proc/PID/{maps,pagemap}, /proc/kpageflags, /proc/iomem.
# Closes the measured part of D-LINUXMAP (LinuxMapLaw):
#   ReadDescDisjoint: no physical page mapped into ANY signer VMA is a page-table page (KPF_PGTABLE),
#     and the process's page-table pages exist (VmPTE > 0) only as kernel pages.
#   FetchBacked: every present user PFN lies in a "System RAM" range of /proc/iomem.
#   Residency: every page of every VMA except [vvar]/[vdso] is present (mlockall).
# Output is plain text; send it back for the evidence file. No writes anywhere.
import os, struct, sys
pid = int(sys.argv[1])
KPF_PGTABLE, KPF_NOPAGE, KPF_THP, KPF_HUGE = 26, 20, 22, 17
ram = []
for l in open("/proc/iomem"):
    if l.strip().endswith("System RAM") and not l.startswith(" "):
        lo, hi = [int(x, 16) for x in l.split(":")[0].strip().split("-")]
        ram.append((lo, hi))
if not ram or all(r == (0, 0) for r in ram):
    sys.exit("iomem addresses read as 0: not root")
print("PID", pid, "comm", open("/proc/%d/comm" % pid).read().strip())
print("status:", " | ".join(l.strip() for l in open("/proc/%d/status" % pid) if l.split(":")[0] in ("VmPTE", "VmLck", "VmRSS")))
print("System RAM ranges:", len(ram))
pm = open("/proc/%d/pagemap" % pid, "rb"); kf = open("/proc/kpageflags", "rb")
tot = dict(pages=0, present=0, pfnzero=0, pgtable=0, notram=0, thp=0)
for l in open("/proc/%d/maps" % pid):
    p = l.split(); lo, hi = [int(x, 16) for x in p[0].split("-")]; name = p[5] if len(p) > 5 else "[anon]"
    v = dict(pages=0, present=0, pfnzero=0, pgtable=0, notram=0, thp=0)
    for a in range(lo, hi, 4096):
        pm.seek(a // 4096 * 8); e = struct.unpack("<Q", pm.read(8))[0]; v["pages"] += 1
        if not e >> 63 & 1: continue
        v["present"] += 1; pfn = e & ((1 << 55) - 1)
        if pfn == 0: v["pfnzero"] += 1; continue
        pa = pfn << 12
        if not any(r0 <= pa <= r1 for r0, r1 in ram): v["notram"] += 1
        kf.seek(pfn * 8); f = struct.unpack("<Q", kf.read(8))[0]
        if f >> KPF_PGTABLE & 1: v["pgtable"] += 1
        if f >> KPF_THP & 1 or f >> KPF_HUGE & 1: v["thp"] += 1
    for k in tot: tot[k] += v[k]
    print("%s %s %-40s pages=%d present=%d pfn0=%d PGTABLE=%d notSystemRAM=%d thp/huge=%d"
          % (p[0], p[1], name, v["pages"], v["present"], v["pfnzero"], v["pgtable"], v["notram"], v["thp"]))
print("TOTAL", tot)
print("VERDICT ReadDescDisjoint(user-mapped PFNs are never page-table pages):", tot["pgtable"] == 0 and tot["pfnzero"] == 0)
print("NOTE: [vvar] is a PFN mapping (io/pf) of kernel data pages; its notSystemRAM/pfn0 counts are expected to differ and it is outside the R1 ranges.")
