"""Check the v3 signing envelope snapshot for D-NORMALLEAF-SIGNER.

Check the post-seal syscall filter, the recorded traces, read-only tables,
bump arena and stack buffers in the twin. Check LessThanBit operands in a separate
pre-seal snapshot. Neither establishes the host MAIR and PTE attribute law.
usage: python3 -I tools/evidence/check/D-NORMALLEAF-SIGNER.py [REPO_ROOT]"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, facts, nonmap_allow, strace_no_mmap, linuxmap_twin, ltb_preseal, vma_of, image, run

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
# D3005: apply the original operand checks only at the actual LessThanBit PC.
lvm, lb, entry = ltb_preseal(c, fx)
if [v[3] for v in lvm if BAD & set(v[4])] != ["[vvar]"]:
    c.fail("unexpected pre-seal io/pf/mt VMA")
ro = vma_of(lvm, lb + r0, lb + r1)
pool = vma_of(lvm, lb + p0, lb + p1)
if not ro or ro[2] != "r--p" or not ro[3].endswith(".elf") or BAD & set(ro[4]):
    c.fail("pre-seal .rodata VMA")
if not pool or BAD & set(pool[4]):
    c.fail("pre-seal bump arena VMA")
sm = fx.hex("scalarModulusValueOff")
elf, _ = image(c, fx)
name = fx.sym("scalarModulusValueOff")
objects = {(int(q[1], 16), int(q[2], 0)) for line in run("readelf", "-sW", elf).splitlines()
           if len(q := line.split()) >= 8 and q[3] == "OBJECT" and q[7] == name}
if len(objects) != 1:
    c.fail("missing or ambiguous scalarModulus object")
addr, size = objects.pop()
x0, x1 = entry["x0"], entry["x1"]
if addr != sm or x1 != lb + sm or x1 + 40 > lb + sm + size or vma_of(lvm, x1 + 8, x1 + 40) is not ro:
    c.fail("pre-seal x1 is not the scalarModulus object")
if not (lb + p0 <= x0 + 8 and x0 + 40 <= lb + p1) or vma_of(lvm, x0 + 8, x0 + 40) is not pool:
    c.fail("pre-seal x0 limbs outside the arena")
c.result("ltbPreSeal", "LessThanBit x0 limbs in arena, x1 = scalarModulus; Seccomp 0")
c.ok("filterAllow %r within NONMAP; %d runs without mmap; envelope x0/x1/x2 on stack; "
     "read-only tables and bump arena in ordinary VMAs; only [vvar] has io/pf/mt; "
     "LessThanBit operands checked pre-seal only" % (sorted(allow), len(runs)))
