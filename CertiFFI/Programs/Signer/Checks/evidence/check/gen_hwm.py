"""B8 (per-program-manual-steps): generate the decref high-water gdb script from Facts, not by hand.
usage: python3 -I tools/evidence/check/gen_hwm.py [REPO_ROOT] > decref-hwm.gdb
Takes tools/evidence/decref-stack/decref-hwm.gdb as the template and replaces exactly two things: the SITES
dict (return address -> label) from @facts:Signer.decref.{isCanonDC, highBit10c, highBit130, FEadd, FEhalf,
FEmul} (each a bl lean_dec_ref_cold; its return address is site + 4), and the load-bias offset, which is the
image address of main from the symbol table. Each replacement must match exactly once, or it fails."""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, facts, image, run, EV

SITES = (("isCanonDC", "isCanonical"), ("highBit10c", "highBit"), ("highBit130", "highBit"),
         ("FEadd", "FE_add"), ("FEhalf", "FE_half"), ("FEmul", "FE_mul"))

def generate(c, fx, img):
    t = open(os.path.join(EV, "decref-stack", "decref-hwm.gdb")).read()
    main = [int(p[0], 16) for p in (l.split() for l in run("nm", img).splitlines())
            if len(p) == 3 and p[1] in "tT" and p[2] == "main"]
    if len(main) != 1: c.fail("main: %r" % main)
    items = ["%#x: \"%s %#x\"" % (fx.hex("decref." + k) + 4, lab, fx.hex("decref." + k)) for k, lab in SITES]
    sites = "SITES = {" + ", ".join(items[:3]) + ",\n         " + ", ".join(items[3:]) + "}"
    t, n1 = re.subn(r"(?m)^SITES = \{[^}]*\}", lambda m: sites, t)
    t, n2 = re.subn(r'(\(unsigned long\)&main"\)\) - )0x[0-9a-f]+', lambda m: m.group(1) + "%#x" % main[0], t)
    if (n1, n2) != (1, 1): c.fail("template substitutions %r" % ((n1, n2),))
    return t

if __name__ == "__main__":
    c = Check("B8-gen-hwm")
    fx = facts(c)
    img, _ = image(c, fx)
    sys.stdout.write(generate(c, fx, img))
