"""R3 evidence check for premise D-LEANHEAP (static row conditions; D2177: facts table and symbols only).
The image pin itself (SignerImage.lean from gen-signer-image.py) is gated by C-regen; this check covers the rest.

On the pinned image (facts sha):
 (1) C1 code pin: isCanonical's code bytes (@facts:Signer.isCanonical.fileoff, @facts:Signer.isCanonicalSize,
     228 B) sit at the file offset that maps to @facts:Signer.isCanonicalOff in the R+X PT_LOAD. They occur
     exactly once in the ELF file, and every prefix of 16, 32, 64 and 128 B is unique. They occur 0 times
     (16-B prefix included) in the recorded GB10 [vdso] dump that D-VDSO checks.
 (2) Region: v2_pool [@facts:Signer.v2PoolOff, +@facts:Signer.v2PoolSize) lies in the zero tail
     [vaddr+filesz, vaddr+memsz) of a writable PT_LOAD, outside GNU_RELRO and every R / R+X load. The
     allocator's static state (@facts:Signer.mi.theapMain, mi.statsMain, mi.processHeapMain) lies in
     writable loads, outside GNU_RELRO and outside the pool: private_, not the protected image.
     allocSmall, freeObject and isCanonical lie in the R+X load.
 (3) C2 after the seal: mmap 222 and mprotect 226 are not in @facts:Signer.filterAllow.
 (4) The persistent case: the R PT_LOAD holds N 8-aligned rc-0 Scalar-shaped headers (m_rc 0, m_cs_sz 72,
     m_other 0, m_tag 0); the row records 52. The call-chain shape: isCanonical has 3 bl callers;
     secp_lean_ecdsa_verify_key and ECDSA_fastCheck have 1 each; none has a b caller or an adr/adrp+add form.
NOT re-checked: the Lean side (non-vacuity lemmas, plants), the gap.gdb measurement (C2's runtime part),
the strace 'no mmap' measurement, the decref-args entry facts, and argument freshness.
usage: python3 -I tools/evidence/check/D-LEANHEAP.py [REPO_ROOT]"""
import os, re, struct, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, facts, image, run, EV

c = Check("D-LEANHEAP")
fx = facts(c)
img, sha = image(c, fx)
d = open(img, "rb").read()
ph = []
for l in run("readelf", "-lW", img).splitlines():
    p = l.split()
    if p and p[0] in ("LOAD", "GNU_RELRO"):
        flg = "".join(p[6:-1])
        ph.append((p[0], int(p[1], 16), int(p[2], 16), int(p[4], 16), int(p[5], 16), flg))
loads = [x for x in ph if x[0] == "LOAD"]
relro = [x for x in ph if x[0] == "GNU_RELRO"]
if len(relro) != 1: c.fail("GNU_RELRO count %d" % len(relro))
_, _, rv, _, rm, _ = relro[0]
def inload(a, n, want):
    return [x for x in loads if x[2] <= a and a + n <= x[2] + x[4] and x[5] == want]

# (1)
off, n, va = fx.hex("isCanonical.fileoff"), fx.hex("isCanonicalSize"), fx.hex("isCanonicalOff")
rx = inload(va, n, "RE")
if len(rx) != 1 or rx[0][1] + (va - rx[0][2]) != off: c.fail("isCanonical not at its file offset in the R+X load")
code = d[off:off + n]
if n != 228: c.fail("isCanonical size %d, the row says 228" % n)
occ = [m.start() for m in re.finditer(re.escape(code), d)]
if occ != [off]: c.fail("isCanonical code occurs at %r" % list(map(hex, occ)))
for k in (16, 32, 64, 128):
    if len(re.findall(re.escape(code[:k]), d)) != 1: c.fail("prefix %d not unique" % k)
vd = open(os.path.join(EV, "vdso", "vdso-7.0.0-1019-nvidia.so"), "rb").read()
if vd.count(code[:16]): c.fail("isCanonical prefix occurs in [vdso]")
c.result("codePin", "%d B once at %#x; vdso 0" % (n, off))

# (2)
po, ps = fx.hex("v2PoolOff"), fx.hex("v2PoolSize")
tail = [x for x in loads if "W" in x[5] and x[2] + x[3] <= po and po + ps <= x[2] + x[4]]
if len(tail) != 1: c.fail("pool not in a writable load's zero tail")
if po < rv + rm and rv < po + ps: c.fail("pool meets GNU_RELRO")
for x in loads:
    if "W" not in x[5] and po < x[2] + x[4] and x[2] < po + ps: c.fail("pool meets a read-only load")
for k in ("mi.theapMain", "mi.statsMain", "mi.processHeapMain"):
    a = fx.hex(k)
    if not inload(a, 8, "RW"): c.fail("%s not in a writable load" % k)
    if rv <= a < rv + rm or po <= a < po + ps: c.fail("%s in GNU_RELRO or the pool" % k)
syms = {p[2]: int(p[0], 16) for p in (l.split() for l in run("nm", img).splitlines()) if len(p) == 3}
for k in ("allocSmall", "freeObject"):
    if fx.sym(k) not in syms or not inload(syms[fx.sym(k)], 4, "RE"): c.fail("%s not in the R+X load" % k)
c.result("pool", "[%#x, +%#x) in RW zero tail" % (po, ps))

# (3)
allow = {int(x) for x in fx.raw("filterAllow").split(",")}
if allow & {222, 226}: c.fail("filterAllow %r admits mmap/mprotect" % sorted(allow))

# (4)
r = [x for x in loads if x[5] == "R"]
if len(r) != 1: c.fail("R loads %d" % len(r))
pat = struct.pack("<iHBB", 0, 72, 0, 0)
lo, hi = r[0][1], r[0][1] + r[0][3]
cands = [i for i in range((lo + 7) & ~7, hi - 7, 8) if d[i:i + 8] == pat]
c.result("rc0ScalarConstants", len(cands))
dis = run("objdump", "-d", "--no-show-raw-insn", img)
chain = (("lp_secp256k1_Secp256k1_Scalar_isCanonical", 3), ("secp_lean_ecdsa_verify_key", 1), ("lp_secp256k1_Secp256k1_ECDSA_fastCheck", 1))
if syms.get(chain[0][0]) != va: c.fail("isCanonicalOff is not the isCanonical symbol")
pages, refs = {}, {}
for l in dis.splitlines():
    m = re.match(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$", l)
    if not m: continue
    op, o = m.group(2), [x.strip() for x in m.group(3).split("//")[0].split(",")]
    if op == "adrp": pages[o[0]] = int(o[1].split()[0], 16); continue
    if op == "adr": refs[int(o[1].split()[0], 16)] = refs.get(int(o[1].split()[0], 16), 0) + 1
    if op == "add" and len(o) == 3 and o[1] in pages and o[2].startswith("#"):
        a = pages[o[1]] + int(o[2][1:], 0); refs[a] = refs.get(a, 0) + 1
    if o and o[0] in pages: pages.pop(o[0], None)
for f, want in chain:
    a = syms.get(f)
    bl = len(re.findall(r"\sbl\s+%x <%s>" % (a, re.escape(f)), dis))
    b = len(re.findall(r"\s(?:b|b\.\w+|cbn?z\s+\w+,|tbn?z\s+\w+,\s*#\d+,)\s+%x <%s>" % (a, re.escape(f)), dis))
    if (bl, b, refs.get(a, 0)) != (want, 0, 0): c.fail("%s: bl %d, b %d, adr %d (want %d, 0, 0)" % (f, bl, b, refs.get(a, 0), want))
c.result("callChain", "isCanonical 3, verify_key 1, fastCheck 1; no b, no adr")
c.ok("image %s: C1 code pin unique (vdso 0); pool in the RW zero tail, allocator state private; 222/226 not allowed; "
     "%d rc-0 Scalar-shaped constants; call-chain shape as recorded" % (sha[:8], len(cands)))
