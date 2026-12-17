"""factsloc seccomp decoder: both pinned filters decode with ALLOW witnesses; arch-branch plants refuse."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # tools/card-gen
import factsloc as F
for E, sym in ((os.path.expanduser("~/fleet/sprint/rta-libuv/signer-1657-p2.elf"), "v1_filter"),
               (os.path.expanduser("~/fleet/rw/rta-trustv/d2170-v2-nomap-epollnull-2026-12-17/signer-v2.elf"), "v2_filter")):
    r = F.seccomp_filter(F.Img(E), sym)
    print(sym, r["insns"], r["allow"], {n: [hex(a) for a in w] for n, w in r["witness"].items()})
# plants (must refuse)
img = F.Img(os.path.expanduser("~/fleet/rw/rta-trustv/d2170-v2-nomap-epollnull-2026-12-17/signer-v2.elf"))
import struct
va, size, _ = img.sym("v2_filter"); data = img.read(va, size)
ins = [struct.unpack_from("<HBBI", data, i) for i in range(0, size, 8)]
print("insn1", ins[1], "target", ins[1 + 1 + ins[1][2]])
def plant(name, f):
    p = [list(x) for x in ins]; f(p); p = [tuple(x) for x in p]
    try: F.decode_filter(p, name); print("PLANT", name, "NOT REFUSED")
    except F.Refuse as e: print("PLANT", name, "refused:", e)
allow_rets = [i for i, x in enumerate(ins) if x[0] == F.RET and x[3] == F.ALLOW]
def p1(p): p[1][2] = allow_rets[0] - 2   # insn-1 jf -> a RET ALLOW
plant("arch-jf-to-allow", p1)
def p2(p): p[1][1] = 3                   # arch match jumps somewhere
plant("arch-jt-nonzero", p2)
def p3(p): p[ins.index(ins[1]) + 1 + ins[1][2]] = (F.RET, 0, 0, F.ALLOW)  # arch-mismatch RET becomes ALLOW
plant("arch-target-allow", p3)
def p4(p): p[5] = (0x35, 0, 0, 1)        # unknown opcode JGE
plant("unknown-opcode", p4)
