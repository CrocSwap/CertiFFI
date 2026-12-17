"""R3 evidence check for premise D-NORESIDUAL (the recorded and static parts).

 (1) tools/evidence/gb10-maps-at-seal-2026-12-16.txt: in every MAPS_AT_SEAL block, the signer ELF has exactly one
     r-xp mapping, and its VmFlags are exactly 'rd ex mr mw me lo' (no io, no pf: not a PFN or device mapping).
 (2) The code leaf's Normal attribute in every later state rests on D-NORMALLEAF (its check) and the source argument.
NOT re-checked: the reduction (Spec.lean:382-385) and the kernel source argument.
usage: python3 -I tools/evidence/check/D-NORESIDUAL.py [REPO_ROOT]"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, EV

c = Check("D-NORESIDUAL")
log = open(os.path.join(EV, "gb10-maps-at-seal-2026-12-16.txt"), encoding="utf-8").read()
blocks = re.split(r"(?m)^MAPS_AT_SEAL \d+\n", log)[1:]
if len(blocks) < 2: c.fail("fewer than 2 MAPS_AT_SEAL blocks")
for b in blocks:
    ms = [l for l in b.splitlines() if re.match(r"^[0-9a-f]+-[0-9a-f]+ ", l)]
    ex = [l for l in ms if l.split()[1] == "r-xp" and l.split()[2].endswith(".elf")]
    if len(ex) != 1: c.fail("%d r-xp ELF mappings" % len(ex))
    if ex[0].split("|")[1].split() != "rd ex mr mw me lo".split(): c.fail("text VmFlags %r" % ex[0].split("|")[1])
c.result("textVmFlags", "rd ex mr mw me lo (%d runs)" % len(blocks))
c.ok("the text mapping is a plain file mapping (VmFlags rd ex mr mw me lo, no io/pf) in %d runs" % len(blocks))
