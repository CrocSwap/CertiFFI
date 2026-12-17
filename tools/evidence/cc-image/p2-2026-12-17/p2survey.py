import os, struct, sys, collections
sys.path.insert(0, os.path.expanduser("~/fleet/sprint/pipeline-scratch/pf"))
import factsloc as F
E = os.path.expanduser("~/fleet/rw/rta-trustv/d2170-v2-nomap-epollnull-2026-12-17/signer-v2.elf")
D = os.path.expanduser("~/fleet/rw/rta-trustv/d2177-p2-mimalloc-symset-2026-12-17")
img = F.Img(E)
fns = []
for l in open(f"{D}/mimalloc-v2.image-funcs.tsv").read().splitlines()[1:]:
    n, va, sz, b = l.split("\t"); fns.append((int(va, 16), int(sz, 16), n))
fns.sort()
lo, hi = fns[0][0], fns[-1][0] + fns[-1][1]
print("fns", len(fns), "region", hex(lo), hex(hi), "span", hi - lo, "sum", sum(s for _, s, _ in fns))
gaps = [(fns[i][0] + fns[i][1], fns[i + 1][0]) for i in range(len(fns) - 1) if fns[i][0] + fns[i][1] != fns[i + 1][0]]
print("gaps", len(gaps), [(hex(a), b - a) for a, b in gaps[:12]])
# what lies in gaps
for a, b in gaps[:12]:
    print("  gap", hex(a), b - a, [n for n, xs in img.syms.items() if any(a <= x[0] < b for x in xs)][:4])
inm = lambda t: any(v <= t < v + s for v, s, _ in fns)
ent = {v: n for v, _, n in fns}
byaddr = {}
for n, xs in img.syms.items():
    for x in xs:
        if x[2] == 2: byaddr.setdefault(x[0], n)
out = collections.Counter(); svc = []; ind = []; cond_out = []
for v, s, n in fns:
    ws = struct.unpack(f"<{s // 4}I", img.read(v, s))
    for i, w in enumerate(ws):
        at = v + 4 * i
        if w & 0xFFE0001F == 0xD4000001: svc.append((n, hex(at)))
        if w & 0xFFFFFC1F in (0xD63F0000, 0xD61F0000):
            ind.append((n, hex(at), "blr" if w & 0x200000 else "br"))
        if w >> 26 in (0b100101, 0b000101):
            imm = w & 0x3ffffff; t = at + 4 * (imm - 0x4000000 if imm & 0x2000000 else imm)
            if not inm(t): out[(byaddr.get(t, hex(t)), "bl" if w >> 31 else "b")] += 1
        t = None
        if w & 0xFF000010 == 0x54000000 or w & 0x7E000000 == 0x34000000:  # b.cond / cbz/cbnz
            imm = (w >> 5) & 0x7FFFF; t = at + 4 * (imm - 0x80000 if imm & 0x40000 else imm)
        elif w & 0x7E000000 == 0x36000000:  # tbz/tbnz
            imm = (w >> 5) & 0x3FFF; t = at + 4 * (imm - 0x4000 if imm & 0x2000 else imm)
        if t is not None and not (v <= t < v + s):
            cond_out.append((n, hex(at), byaddr.get(t, hex(t)), inm(t)))
print("svc", svc); print("indirect", len(ind), ind[:20])
print("cond branches leaving their fn", len(cond_out), cond_out[:10])
print("outbound direct targets:")
for k, c in sorted(out.items()): print("  ", k, c)
print("BLR/BR by function:")
for k, c in sorted(collections.Counter((n, kind) for n, _, kind in ind).items()): print("  ", k, c)
# transitive static closure from the helper set (direct BL/B only), stop at BLR (report)
POOL = {"v2_pool_mmap", "v2_pool_munmap", "v2_pool_mprotect", "v2_pool_madvise"}
helpers = sorted({k[0] for k in out}.difference(POOL))
fsz = {}
for n, xs in img.syms.items():
    for x in xs:
        if x[2] == 2 and x[1]: fsz.setdefault(x[0], (n, x[1]))
BAD = {"__mmap", "mmap", "__munmap", "munmap", "__mprotect", "mprotect", "__madvise", "madvise",
       "mremap", "__mremap", "__mmap64"}
def callees(a):
    n, s = fsz[a]; ws = struct.unpack(f"<{s // 4}I", img.read(a, s)); r = set(); sv = 0; bl = 0
    for i, w in enumerate(ws):
        at = a + 4 * i
        if w & 0xFFE0001F == 0xD4000001: sv += 1
        if w & 0xFFFFFC1F in (0xD63F0000, 0xD61F0000): bl += 1
        if w >> 26 in (0b100101, 0b000101):
            imm = w & 0x3ffffff; t = at + 4 * (imm - 0x4000000 if imm & 0x2000000 else imm)
            if not (a <= t < a + s) and t in fsz: r.add(t)
    return r, sv, bl
name2a = {n: a for a, (n, _) in fsz.items()}
for h in helpers:
    if h not in name2a: print("  helper", h, "no sized symbol"); continue
    seen, st, svc_fns, blr = set(), [name2a[h]], [], 0
    while st:
        a = st.pop()
        if a in seen: continue
        seen.add(a); r, sv, bl = callees(a); blr += bl
        if sv: svc_fns.append(fsz[a][0])
        st += list(r)
    bad = sorted(fsz[a][0] for a in seen if fsz[a][0] in BAD)
    print(f"  {h}: closure {len(seen)} fns, svc-fns {len(svc_fns)}, blr {blr}, mapping {bad}")
print("shortest static paths to a mapping fn:")
from collections import deque
for h in ["__pthread_mutex_lock", "fputs", "clock", "__prctl", "__sysconf", "read", "__cxa_throw"]:
    s = name2a[h]; par = {s: None}; q = deque([s]); hit = None
    while q:
        a = q.popleft()
        if fsz[a][0] in BAD: hit = a; break
        for t in callees(a)[0]:
            if t not in par: par[t] = a; q.append(t)
    p = []
    while hit is not None: p.append(fsz[hit][0]); hit = par[hit]
    print("  ", " <- ".join(p))
cut = name2a["__libc_message_impl"]
print("helpers reaching a mapping fn with __libc_message_impl cut:")
for h in helpers:
    if h not in name2a: continue
    seen, st = set(), [name2a[h]]
    while st:
        a = st.pop()
        if a in seen or a == cut: continue
        seen.add(a); st += list(callees(a)[0])
    bad = sorted(fsz[a][0] for a in seen if fsz[a][0] in BAD)
    if bad: print("  ", h, bad)
print("done")
