import os, sys, struct
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import factsloc as F
E1 = os.path.expanduser("~/fleet/sprint/rta-libuv/signer-1657-p2.elf")
E2 = os.path.expanduser("~/fleet/rw/rta-trustv/d2170-v2-nomap-epollnull-2026-12-17/signer-v2.elf")
fn = "lp_secp256k1_Secp256k1_Scalar_isCanonical"
def name_at(img, a):
    o = [(v, z, n) for v, z, n, t in img.sized if v <= a < v + max(z, 1)]
    o = min(o, key=lambda h: h[1]) if o else None
    if o: return f"{o[2]}+{a - o[0]:#x}"
    s = img.section_of(a); return f"{s[0]}+{s[1]:#x}" if s else hex(a)
def tgt(img, va, ws, i):
    w, at = ws[i], va + 4 * i
    if F.bl_target(w, at) is not None: return "bl " + name_at(img, F.bl_target(w, at))
    if w & 0x9F000000 == 0x90000000:
        imm = ((w >> 29) & 3) | (((w >> 5) & 0x7FFFF) << 2)
        if imm & (1 << 20): imm -= 1 << 21
        return f"adrp page {((at & ~0xfff) + (imm << 12)):#x}"
    return None
out = []
for E in (E1, E2):
    img = F.Img(E); va, ws = img.words(fn); out.append((img, va, ws))
(i1, a1, w1), (i2, a2, w2) = out
assert len(w1) == len(w2)
nw1, nw2 = F.norm(w1), F.norm(w2)
print("normalized equal:", nw1 == nw2)
for i in range(len(w1)):
    if w1[i] != w2[i]:
        t1, t2 = tgt(i1, a1, w1, i), tgt(i2, a2, w2, i)
        extra = ""
        if w1[i] & 0xFFC00000 == 0xF9400000 and i and w1[i-1] & 0x9F000000 == 0x90000000:
            def ldr(img, va, ws):
                pg = int(tgt(img, va, ws, i - 1).split()[-1], 16); off = ((ws[i] >> 10) & 0xFFF) * 8
                return name_at(img, pg + off)
            t1, t2 = "ldr " + ldr(i1, a1, w1), "ldr " + ldr(i2, a2, w2)
        print(f"word {i}: {w1[i]:#010x} -> {w2[i]:#010x}  v1 {t1}  v2 {t2}")
