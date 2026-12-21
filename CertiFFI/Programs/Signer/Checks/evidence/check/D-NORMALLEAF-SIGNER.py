"""Check the v3 signing envelope snapshot for D-NORMALLEAF-SIGNER.

Check the post-seal syscall filter, the recorded traces, read-only tables,
bump arena and stack buffers in the twin. The snapshot does not observe
LessThanBit operands or establish the host MAIR and PTE attribute law.
usage: python3 -I tools/evidence/check/D-NORMALLEAF-SIGNER.py [REPO_ROOT]"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, facts, nonmap_allow, strace_no_mmap, linuxmap_twin, vma_of

c = Check("D-NORMALLEAF-SIGNER")
fx = facts(c)
allow = nonmap_allow(c, fx)
runs = strace_no_mmap(c)
c.result("straceRuns", "%d runs: no mmap" % len(runs))
vm, base, ent = linuxmap_twin(c, fx)
BAD = {"io", "pf", "mt"}
iopf = [v[3] or "anon" for v in vm if BAD & set(v[4])]
if iopf != ["[vvar]"]: c.fail("io/pf/mt VMAs %r, want only [vvar]" % iopf)
r0, r1 = int(fx.raw("rodata.start"), 16), int(fx.raw("rodata.end"), 16)
rv = vma_of(vm, base + r0, base + r1)
if not rv or rv[2] != "r--p" or not rv[3].endswith(".elf") or BAD & set(rv[4]): c.fail(".rodata VMA %r" % (rv,))
p0 = int(fx.raw("arena.base"), 16); p1 = p0 + 4 * 1024 * 1024
pv = vma_of(vm, base + p0, base + p1)
if not pv or BAD & set(pv[4]): c.fail("bump arena VMA %r" % (pv,))
for cname, coff, clen in (
    ("CT_G_TABLE", int(fx.raw("ct.gTable"), 16), 0x480),
    ("SHA256_K", int(fx.raw("ct.sha256K"), 16), 0x100),
    ("scalarModulus", int(fx.raw("scalarModulusValueOff"), 16), 40),
):
    if vma_of(vm, base + coff, base + coff + clen) is not rv:
        c.fail("%s [%#x, +%#x) not inside .rodata VMA" % (cname, coff, clen))
x0, x1, x2 = ent["x0"], ent["x1"], ent["x2"]
sv0, sv1, sv2 = vma_of(vm, x0, x0 + 65), vma_of(vm, x1, x1 + 32), vma_of(vm, x2, x2 + 32)
if not sv0 or sv0 is not sv1 or sv0 is not sv2 or sv0[3] != "[stack]" or BAD & set(sv0[4]):
    c.fail("ct_ecdsa_sign_envelope operands x0=%#x x1=%#x x2=%#x not in clean [stack] VMA: %r" % (x0, x1, x2, sv0))
c.result("operands", "ct_ecdsa_sign_envelope x0/x1/x2 in [stack] (%s); CT_G_TABLE+SHA256_K+scalarModulus in .rodata" % " ".join(sv0[4]))
c.result("dataVmas", ".rodata in r--p image VMA (%s); bump arena in %s VMA (%s); [stack] (%s); io/pf/mt only [vvar]"
         % (" ".join(rv[4]), pv[2], " ".join(pv[4]), " ".join(sv0[4])))
c.ok("filterAllow %r within NONMAP; %d runs without mmap; envelope x0/x1/x2 on stack; "
     "read-only tables and bump arena in ordinary VMAs; only [vvar] has io/pf/mt; "
     "LessThanBit operands unmeasured" % (sorted(allow), len(runs)))
