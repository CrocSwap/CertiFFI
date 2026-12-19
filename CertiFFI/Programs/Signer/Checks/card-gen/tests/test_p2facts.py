"""p2facts.py plants (must refuse): a BL from mimalloc to __mmap; a syscall site whose W0 is 222;
a BLR outside the scanned set is listed; a sign-extending load into X0 in a site window
(LDRSW, LDRSB, LDURSW; burn-3 MED-1). Control: the real image passes."""
import os, struct, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # tools/card-gen
import factsloc as F
import p2facts as P
from cardgen import Refuse
SPEC = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "../../Inputs/golden",
                    "signer_p2_v2_spec.py")
with open(sys.argv[1], "rb") as f:
    raw = f.read()
real_read = F.Img.read


def plant(name, patch):
    def read(self, va, n):
        b = bytearray(real_read(self, va, n))
        for a, w in patch(self).items():
            if va <= a < va + n:
                b[a - va:a - va + 4] = struct.pack("<I", w)
        return bytes(b)
    F.Img.read = read
    try:
        P.main(SPEC, emit=False, image=raw)
        print("PLANT", name, "NOT REFUSED"); return 1
    except Refuse as e:
        print("PLANT", name, "refused:", e); return 0
    finally:
        F.Img.read = real_read


def bl(a, t):
    return 0x94000000 | (((t - a) // 4) & 0x3FFFFFF)


r = P.main(SPEC, emit=False, image=raw)
print("control: real image passes;", len(r["sites"]), "syscall sites")
bad = 0
site = r["sites"][0]
bad += plant("bl-to-__mmap", lambda img: {site[0]: bl(site[0], img.sym("__mmap", func=True)[0])})
bad += plant("syscall-w0-222", lambda img: {site[1]: 0x52800000 | (222 << 5)})
bad += plant("svc-in-mimalloc", lambda img: {r["fns"][3][0]: 0xD4000001})
# burn-3 MED-1: a sign-extending load into X0 inside a site window (between MOVZ W0 and BL)
mv = site[1]
for nm, w in (("ldrsw-x0", 0xB9800020), ("ldrsb-x0", 0x39800020), ("ldursw-x0", 0xB8800020)):
    bad += plant(nm + "-in-window", lambda img, w=w: {mv + 4: w})
sys.exit(1 if bad else 0)
