"""programfacts.check_placement (row V): the v2 spec's write / read ranges pass; plants refuse.

Plants: a .rodata range (scalarModulusValue) in the write list, the RELRO .got word in the
write list, a .bss range in the read list, an unknown mode."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))  # tools/card-gen
import factsloc as F
import programfacts as PF
E = os.path.expanduser("~/fleet/rw/rta-trustv/d2170-v2-nomap-epollnull-2026-12-17/signer-v2.elf")
d = open(E, "rb").read()
img = F.Img(E)
_, loads = PF.loads_of(d)
pool = img.sym("v2_pool")
sm = img.sym("lp_secp256k1_Secp256k1_Words_scalarModulus___closed__0_value")
got = F.resolve(img, ("gotrel", "lp_secp256k1_Secp256k1_Words_scalarModulus"))
good = [("v2Pool", pool[0], pool[1], "w"), ("scalarModulusValue", sm[0], sm[1], "r"),
        ("gotDataSlotWord", got, 8, "r")]
PF.check_placement(loads, img.relro, good)
print("good ranges: pass")
bad = 0
for name, rs in (("rodata-in-write", [("scalarModulusValue", sm[0], sm[1], "w")]),
                 ("relro-got-in-write", [("gotDataSlotWord", got, 8, "w")]),
                 ("bss-in-read", [("v2Pool", pool[0], pool[1], "r")]),
                 ("unknown-mode", [("v2Pool", pool[0], pool[1], "rw")])):
    try:
        PF.check_placement(loads, img.relro, rs)
        print("PLANT", name, "NOT REFUSED"); bad += 1
    except PF.Refuse as e:
        print("PLANT", name, "refused:", e)
sys.exit(1 if bad else 0)
