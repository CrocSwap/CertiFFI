"""Evidence check for the program premise D-NORMALLEAF-SIGNER (tools/programs/signer-v2; D2461 P8 split of D-NORMALLEAF).

The signer's side of NormalLeaf for the card's EL0 data reads, its own part, on the pinned signer-v2 image, its
recorded runs and the dumpable-twin record (facts table only, D2177):
 (1) Filter: @facts:Signer.filterAllow is a subset of NONMAP (_common), so after the seal mmap 222, openat 56 and
     ioctl 29 are seccomp kills.
 (2) The 10 hashed strace runs (own external.txt rows; the same files D-NOPTRACE reads): no mmap call in any run.
 (3) The twin record of the pinned image (tools/evidence/linuxmap/linuxmap-*.txt): the card's two operand areas, all of
     .rodata [rodata.start, rodata.end) and the whole static pool [v2PoolOff, + v2PoolSize) (the allocator's memory,
     D2139), each lie in ONE VMA without io/pf/mt. The .rodata VMA is an r--p mapping of the image file. The only
     io/pf/mt VMA of the process is [vvar]. This is a snapshot taken at the post-seal card entry (TWIN line; pc = base +
     lessThanBitOff, which linuxmap_twin requires).
 (4) The card's operands at that entry (reviewer-2 MED-1). Each operand's limb range [x+8, x+40) (Lean object header 8,
     4 limbs) lies inside a VMA checked by (3): x1 = base + @facts:Signer.scalarModulusValueOff exactly, inside that
     .rodata object [off, + scalarModulusValueSize) and the .rodata VMA; and x0's range lies inside the pool and its VMA.
     Why they are ALWAYS there, not only in this snapshot (cited, not re-checked here): operand B is the constant
     scalarModulus value, a fixed .rodata object reached only through the GOT data slot, and D-DATASLOT shows that slot
     is never written (0 stores). Operand A is allocator memory, which D2139 confines to the static pool (D-ALLOCOUT,
     D-LEANHEAP).
NOT checked here (host half, constraint NORMALLEAF): the MAIR and user-PTE attribute law that makes such a VMA's leaf
Normal. Which object the card reads within those areas is a card/Lean fact, not this check's. (3) is a snapshot of one
run, while (1) and (2) carry the claim that nothing remaps. A pre-seal path that the 10 runs did not take may still map.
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
c.ok("filterAllow %r within NONMAP; %d strace runs: no mmap; twin at card entry: .rodata and the whole pool in VMAs "
     "without io/pf/mt, operands x1 (scalarModulus) and x0 (pool) inside them; only [vvar] is io/pf" % (sorted(allow), len(runs)))
