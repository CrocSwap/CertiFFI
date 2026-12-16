#!/usr/bin/env python3
# root-check.py PID  -- run AS ROOT while the signer PID is alive (ideally after the seal).
# Read-only: /proc/PID/{maps,pagemap,status,comm}, /proc/kpageflags, /proc/iomem. Writes nothing.
# Closes the measured part of D-LINUXMAP (LinuxMapLaw) for one run:
#   ReadDescDisjoint: no physical page mapped into a signer VMA is a page-table page (KPF_PGTABLE).
#   FetchBacked: every present user PFN lies in a "System RAM" range of /proc/iomem.
#   Residency: every page of every ordinary VMA is present (mlockall).
#   No PMD-mapped THP (smaps AnonHugePages/FilePmdMapped/ShmemPmdMapped = 0). v3: large folios (KPF_THP)
#   are reported as INFO only; page-cache large folios on file mappings are PTE-mapped (possibly contPTE).
# [vvar] and [vdso] are kernel special mappings (PFN-mapped kernel data/text) outside the R1 ranges:
# they are listed but excluded from the verdicts.
import struct, sys
pid = int(sys.argv[1])
KPF_PGTABLE, KPF_THP, KPF_HUGE = 26, 22, 17
SPECIAL = {"[vvar]", "[vdso]", "[vvar_vclock]"}
ram = []
for l in open("/proc/iomem"):
    if l.strip().endswith("System RAM") and not l.startswith(" "):
        lo, hi = [int(x, 16) for x in l.split(":")[0].strip().split("-")]
        ram.append((lo, hi))
if not ram or all(r == (0, 0) for r in ram):
    sys.exit("iomem addresses read as 0: not root")
print("PID", pid, "comm", open("/proc/%d/comm" % pid).read().strip())
print("status:", " | ".join(l.strip() for l in open("/proc/%d/status" % pid)
      if l.split(":")[0] in ("State", "Seccomp", "Threads", "VmPTE", "VmLck", "VmRSS")))
print("System RAM ranges:", len(ram))
pm = open("/proc/%d/pagemap" % pid, "rb"); kf = open("/proc/kpageflags", "rb")
keys = ("pages", "present", "pfnzero", "pgtable", "notram", "thp")
tot = dict.fromkeys(keys, 0); notpresent_vmas = []
for l in open("/proc/%d/maps" % pid):
    p = l.split(); lo, hi = [int(x, 16) for x in p[0].split("-")]
    name = p[5] if len(p) > 5 else "[anon]"
    v = dict.fromkeys(keys, 0)
    for a in range(lo, hi, 4096):
        pm.seek(a // 4096 * 8); e = struct.unpack("<Q", pm.read(8))[0]; v["pages"] += 1
        if not e >> 63 & 1: continue
        v["present"] += 1; pfn = e & ((1 << 55) - 1)
        if pfn == 0: v["pfnzero"] += 1; continue
        if not any(r0 <= pfn << 12 <= r1 for r0, r1 in ram): v["notram"] += 1
        kf.seek(pfn * 8); f = struct.unpack("<Q", kf.read(8))[0]
        if f >> KPF_PGTABLE & 1: v["pgtable"] += 1
        if f >> KPF_THP & 1 or f >> KPF_HUGE & 1: v["thp"] += 1
    special = name in SPECIAL
    if not special:
        for k in keys: tot[k] += v[k]
        if v["present"] != v["pages"]: notpresent_vmas.append(p[0] + " " + name)
    print("%s %s %-40s pages=%d present=%d pfn0=%d PGTABLE=%d notSystemRAM=%d thp/huge=%d%s"
          % (p[0], p[1], name, v["pages"], v["present"], v["pfnzero"], v["pgtable"], v["notram"],
             v["thp"], "   (special: excluded from verdicts)" if special else ""))
pmd_kb = sum(int(l.split()[1]) for l in open("/proc/%d/smaps" % pid) if l.split()[0] in ("AnonHugePages:", "FilePmdMapped:", "ShmemPmdMapped:"))
print("TOTAL over ordinary VMAs:", tot)
print("VERDICT ReadDescDisjoint (no user-mapped PFN is a page-table page):", tot["pgtable"] == 0 and tot["pfnzero"] == 0)
print("VERDICT FetchBacked (every present user PFN in System RAM):", tot["notram"] == 0 and tot["pfnzero"] == 0)
print("VERDICT Resident (every page of every ordinary VMA present):", not notpresent_vmas, notpresent_vmas or "")
print("INFO pages in large folios (KPF_THP/HUGE; page-cache large folios on file mappings are expected, PTE-mapped):", tot["thp"])
print("VERDICT no PMD-mapped (THP) pages: see /proc/PID/smaps AnonHugePages/FilePmdMapped/ShmemPmdMapped =", pmd_kb, "kB ->", pmd_kb == 0)
