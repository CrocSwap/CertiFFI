"""R3 evidence check for premise D-LTBTYPE (static parts (1)-(4a) of the row; D2177: facts table only).

On the pinned image (facts sha), for the entry @facts:Signer.lessThanBitOff (symbol from its derivation):
 (1) every instruction whose operand is the entry is a BL (no b, b.cond, cbz/tbz, adr), and there is one at least;
 (2) no ADRP to the entry's page resolves (with its add) to the entry;
 (3) no .rela.dyn addend equals the entry;
 (4) every 8-byte copy of the entry in the file lies in a non-SHF_ALLOC, non-NOBITS section (recomputed;
     callsites.py mislabels offsets under a NOBITS section);
 (5) the instruction before the entry is RET;
 (6) no PT_GNU_PROPERTY and no AArch64 feature note (the page is not BTI-guarded).
The seal-time VmFlags and strace parts are logs of runs, not re-run here.
usage: python3 -I tools/evidence/check/D-LTBTYPE.py [REPO_ROOT]"""
import os, re, struct, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, facts, image, run, EV

c = Check("D-LTBTYPE")
fx = facts(c)
ent, sym = fx.hex("lessThanBitOff"), fx.sym("lessThanBitOff")
img, sha = image(c, fx)
out = run("python3", "-I", os.path.join(EV, "r1-census", "callsites.py"), img, sym)
m = re.search(r"^ENTRY \S+ 0x([0-9a-f]+)$", out, re.M)
if not m or int(m.group(1), 16) != ent: c.fail("callsites entry %r is not the fact" % (m and m.group(0)))
sec = re.search(r"^\(1\).*?\n(.*?)^\(2\)", out, re.M | re.S).group(1)
kinds = dict((k, int(n)) for k, n in re.findall(r"^  (\S+): (\d+)$", sec, re.M))
if set(kinds) != {"bl"} or kinds["bl"] < 1: c.fail("operand refs not all BL: %r" % kinds)
adrp = re.search(r"^\(2\).*?\n(.*?)^\(3\)", out, re.M | re.S).group(1)
res = re.findall(r"-> (\S+)", adrp)
if any(r == "?" or int(r, 16) == ent for r in res): c.fail("an ADRP resolves to the entry or is unresolved: %r" % res)
if not re.search(r"^\(3\) RELA entries with addend 0x[0-9a-f]+: 0$", out, re.M): c.fail("RELA addend equals the entry")
# (4) is recomputed here: callsites.py labels a file offset by section ranges including NOBITS sections,
# whose sh_offset/sh_size cover no file bytes (on d69f2a75 the 0x1405b258-byte .bss "covers" .symtab).
secs = []
for l in run("readelf", "-SW", img).splitlines():
    m = re.match(r"^\s*\[\s*\d+\]\s+(\S+)\s+(\S+)\s+[0-9a-f]+\s+([0-9a-f]+)\s+([0-9a-f]+)\s+\S+\s*(\S*)", l)
    if m and m.group(2) != "NOBITS":
        secs.append((m.group(1), int(m.group(3), 16), int(m.group(4), 16), "A" in m.group(5)))
data = open(img, "rb").read()
v = struct.pack("<Q", ent)
cps, j = [], data.find(v)
while j >= 0:
    s = [x for x in secs if x[1] <= j < x[1] + x[2]]
    if len(s) != 1 or s[0][3]: c.fail("8-byte copy at file 0x%x in %r (allocated or unplaced)" % (j, s))
    cps.append((j, s[0][0])); j = data.find(v, j + 1)
if not re.search(r"^\(5\) instruction before entry: \s*[0-9a-f]+:\s+ret\b", out, re.M): c.fail("no RET before the entry")
if not re.search(r"^\(6\) PT_GNU_PROPERTY present: False \| AArch64 feature note: none", out, re.M):
    c.fail("image carries GNU_PROPERTY / feature note")
c.result("bl", kinds["bl"]); c.result("adrp", len(res)); c.result("copies", ",".join(sorted(set(n for _, n in cps))) + ":%d" % len(cps))
c.ok("image %s entry %s: %d BL refs only, %d ADRP none to entry, 0 RELA, %d non-alloc copies, RET before, no BTI note"
     % (sha[:8], sym, kinds["bl"], len(res), len(cps)))
