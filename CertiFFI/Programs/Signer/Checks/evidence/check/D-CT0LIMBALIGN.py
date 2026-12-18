"""R3 evidence check for premise D-CT0LIMBALIGN (Doug D2404(b); CT0 condition (A): pa.toNat % 8 = 0 and pb.toNat % 8 = 0,
the object bases; the limbs are at +8).

Record: the D-CT0LAYOUT all-entries record (tools/evidence/ct0/E-2026-12-17-d69f2a75.txt): at EVERY post-seal card entry
(1..N, window sealPos..exit), x0 % 8 == 0 and x1 % 8 == 0; lb page-aligned. Static part: x1 = lb +
scalarModulusValueOff at the entries where the operand is n, with the offset 8-aligned.
NOT re-checked: 8-alignment in OTHER runs for pool objects (Lean object slots; source argument, see the row).
usage: python3 -I tools/evidence/check/D-CT0LIMBALIGN.py [REPO_ROOT]"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, EV, facts

c = Check("D-CT0LIMBALIGN")
fx = facts(c)
E = open(os.path.join(EV, "ct0", "E-2026-12-17-d69f2a75.txt"), encoding="utf-8").read()
m = re.search(r"(?m)^mode E lb ([0-9a-f]+)$", E)
we = re.findall(r"(?m)^E window end: tracee exited status 0; post-seal card entries (\d+)$", E)
if not m or len(we) != 1: c.fail("E record: no lb or no window end")
lb, N = int(m.group(1), 16), int(we[0])
if lb % 4096: c.fail("lb not page-aligned")
ents = re.findall(r"(?m)^E entry (\d+) pc lb\+[0-9a-f]+ x0 ([0-9a-f]+) x1 ([0-9a-f]+) ", E)
if N == 0 or [int(e[0]) for e in ents] != list(range(1, N + 1)): c.fail("E record: entries are not exactly 1..%d" % N)
for k, a0, a1 in ents:
    for o, a in ((0, a0), (1, a1)):
        if int(a, 16) % 8: c.fail("entry %s: x%d %s not 8-aligned" % (k, o, a))
no = fx.hex("scalarModulusValueOff")
if no % 8: c.fail("scalarModulusValueOff not 8-aligned")
nn = sum(1 for _, a0, a1 in ents for a in (a0, a1) if int(a, 16) == lb + no)
c.result("align", "x0 and x1 8-aligned at all %d post-seal card entries; n (%d operand uses) at lb + an 8-aligned facts offset" % (N, nn))
c.ok("both limb objects 8-aligned at every post-seal card entry of the record")
