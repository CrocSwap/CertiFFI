"""Evidence check for the program premise D-NORESIDUAL-SIGNER (tools/programs/signer-v2; D2461 P8 split of D-NORESIDUAL).

The signer's side of no-residual fetch, its own part, on the pinned signer-v3 image, its recorded runs and the
dumpable-twin record (facts table only, D2177):
 (1) Filter: @facts:Signer.filterAllow is a subset of NONMAP (_common), so after the seal mmap 222, openat 56 and
     ioctl 29 are seccomp kills and the signer cannot map a device file.
 (2) The 10 hashed strace runs (own external.txt rows; the same files D-NOPTRACE reads): no mmap call in any run.
 (3) The twin record of the pinned image (tools/evidence/linuxmap/linuxmap-*.txt, the file D-LINUXMAP (2) checks): the
     snapshot is taken at the post-seal card entry (its TWIN line, pc = base + ct.envelope; linuxmap_twin requires
     it), and there the card code [lessThanBitOff, + lessThanBitSize), at base + vaddr, lies in ONE VMA. That VMA is the image's r-xp file
     mapping, with VmFlags exactly rd ex mr mw me lo, so no io/pf/mt: an ordinary file VMA, not a device or PFN mapping.
NOT checked here (host half, constraint NORESIDUAL): the reduction 'residuals = [] iff the code leaf is not Device', and
that an ordinary file VMA's leaf is Normal (the MAIR/attribute law). (3) is a snapshot of one run, while (1) and (2) carry
the claim that nothing remaps. A pre-seal path that the 10 runs did not take may still map (the same residual as
D-TLBMAINT-SIGNER).
usage: python3 -I tools/evidence/check/D-NORESIDUAL-SIGNER.py [REPO_ROOT]"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, facts, nonmap_allow, strace_no_mmap, linuxmap_twin, vma_of, image, run

c = Check("D-NORESIDUAL-SIGNER")
fx = facts(c)
allow = nonmap_allow(c, fx)
runs = strace_no_mmap(c)
c.result("straceRuns", "%d runs: no mmap" % len(runs))
vm, base, _ = linuxmap_twin(c, fx)
# D3003: bind the entry function itself and retain the whole CT text range.
elf, _ = image(c, fx)
entry = fx.hex("ct.envelope")
symbol = fx.sym("ct.envelope")
matches = {(int(q[1], 16), int(q[2], 0)) for line in run("readelf", "-sW", elf).splitlines()
           if len(q := line.split()) >= 8 and q[3] == "FUNC" and q[7] == symbol}
if len(matches) != 1:
    c.fail("missing or ambiguous envelope function: %r" % matches)
start, length = matches.pop()
if start != entry or not 0 < length <= 0x2e90:
    c.fail("envelope symbol not within the CT text span")
for label, off, size in (
    ("envelope symbol", start, length),
    ("lessThanBit", int(fx.raw("lessThanBitOff"), 16), int(fx.raw("lessThanBitSize"), 16)),
    ("ct.envelope", int(fx.raw("ct.envelope"), 16), 0x2e90),  # Full CT text through ct_rfc6979_next (EntryWitness.witnessLayout).
):
    v = vma_of(vm, base + off, base + off + size)
    if not v or v[2] != "r-xp" or not v[3].endswith(".elf"): c.fail("%s code is not in one r-xp image VMA: %r" % (label, v))
    if sorted(v[4]) != sorted("rd ex mr mw me lo".split()): c.fail("%s VMA flags %r, want exactly rd ex mr mw me lo" % (label, v[4]))
c.result("envelopeBytes", str(length))
c.result("codeVma", "lessThanBit + ct_ecdsa_sign_envelope in r-xp image VMA, VmFlags %s" % " ".join(v[4]))
c.ok("filterAllow %r within NONMAP; %d strace runs: no mmap; twin: lessThanBit and signing envelope in the r-xp image VMA, VmFlags rd ex mr mw me "
     "lo (no io/pf/mt)" % (sorted(allow), len(runs)))
