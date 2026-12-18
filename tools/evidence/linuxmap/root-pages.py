#!/usr/bin/env python3
# root-pages.py PID  -- AS ROOT, read-only. For the signer's ELF file mappings: the large-folio
# structure (runs of KPF_COMPOUND_HEAD + KPF_COMPOUND_TAIL), whether each run is naturally aligned
# in VA and PA at 64 KiB (arm64 contPTE candidate) or 2 MiB (PMD candidate), and the folio holding
# the card's pages (historical: v1 07fea54d offsets, the image this measured): code line [img+0x1a5240, +140) and
# the .rodata object scalarModulus img+0x54c98.
import struct, sys
pid = int(sys.argv[1])
F = dict(LOCKED=0, LRU=5, MMAP=11, ANON=12, HEAD=15, TAIL=16, HUGE=17, THP=22, PGTABLE=26)
pm = open("/proc/%d/pagemap" % pid, "rb"); kf = open("/proc/kpageflags", "rb")
def pfn(va):
    pm.seek(va // 4096 * 8); e = struct.unpack("<Q", pm.read(8))[0]
    return (e & ((1 << 55) - 1)) if e >> 63 & 1 else None
def flags(p):
    kf.seek(p * 8); f = struct.unpack("<Q", kf.read(8))[0]
    return {k for k, b in F.items() if f >> b & 1}
vmas = []
for l in open("/proc/%d/maps" % pid):
    p = l.split()
    if len(p) > 5 and p[5].endswith(".elf"):
        lo, hi = [int(x, 16) for x in p[0].split("-")]; vmas.append((lo, hi, p[1], int(p[2], 16)))
img = min(v[0] for v in vmas if v[3] == 0)
print("image base %#x" % img)
def folio_of(va):
    p0 = pfn(va); f = flags(p0)
    if "HEAD" not in f and "TAIL" not in f: return (va, va + 4096, p0, 0)
    a = va
    while "TAIL" in flags(pfn(a)) and pfn(a - 4096) == pfn(a) - 1: a -= 4096
    b = a + 4096
    while pfn(b) is not None and pfn(b) == pfn(b - 4096) + 1 and "TAIL" in flags(pfn(b)): b += 4096
    return (a, b, pfn(a), (b - a) // 4096)
for lo, hi, perm, off in vmas:
    va = lo; runs = {}
    while va < hi:
        a, b, hp, n = folio_of(va)
        if n > 1:
            al64 = (a % 0x10000 == 0) and (hp * 4096 % 0x10000 == 0) and n >= 16
            al2m = (a % 0x200000 == 0) and (hp * 4096 % 0x200000 == 0) and n >= 512
            key = (n, al64, al2m); runs[key] = runs.get(key, 0) + 1
        va = max(b, va + 4096)
    print("VMA %#x-%#x %s off %#x: large-folio runs (pages-in-VMA, VA+PA 64K-aligned&>=16, 2M-aligned&>=512): count = %s"
          % (lo, hi, perm, off, sorted(runs.items())))
for name, va in (("card code line base", img + 0x1a5240), ("card code line end", img + 0x1a5240 + 139),
                 ("rodata scalarModulus+8", img + 0x54c98 + 8), ("rodata scalarModulus+39", img + 0x54c98 + 39)):
    a, b, hp, n = folio_of(va & ~0xfff)
    print("%-26s va %#x pfn %#x flags %s | folio run va %#x-%#x (%d pages) head pfn %#x | VA64K-aligned %s PA64K-aligned %s"
          % (name, va, pfn(va), sorted(flags(pfn(va))), a, b, n, hp, a % 0x10000 == 0, hp * 4096 % 0x10000 == 0))
