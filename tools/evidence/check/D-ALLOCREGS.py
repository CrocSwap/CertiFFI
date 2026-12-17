"""R3 evidence check for premise D-ALLOCREGS, part (A) (static; D2177: facts table only).

On the pinned image (facts sha), for roots @facts:Signer.allocSmall and @facts:Signer.freeObject (symbols from
their derivations): closure_b.py --resolve-indirect --prune-noreturn gives each root's sound indirect closure,
and no function in it has an msr. Every msr in the image (objdump) lies outside both closures.
Part (B) (per-site callee-saved, persite.py) is not re-checked here: the row records it as not re-run at v2.
usage: python3 -I tools/evidence/check/D-ALLOCREGS.py [REPO_ROOT]"""
import os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, facts, image, run, EV

c = Check("D-ALLOCREGS")
fx = facts(c)
roots = [fx.sym("allocSmall"), fx.sym("freeObject")]
img, sha = image(c, fx)
out = run("python3", "-I", os.path.join(EV, "s34b", "closure_b.py"), img, *roots, "--resolve-indirect", "--prune-noreturn")
if not re.search(r"^# address-taken functions total: \d+; functions in image: \d+; resolve-indirect=True$", out, re.M):
    c.fail("closure_b did not run with resolve-indirect")
heads = re.findall(r"^## root (\S+): (\d+) functions", out, re.M)
if sorted(h[0] for h in heads) != sorted(roots): c.fail("closure roots %r" % heads)
fns = re.findall(r"^  0x[0-9a-f]+\s+0x[0-9a-f]+ [0-9a-f]{64} (\S+) \| msr=(\d+) ", out, re.M)
nocode = re.findall(r"^  (\S+): NO CODE", out, re.M)
# closure_b scans .text only, so _fini (in .fini) shows as NO CODE. It is checked here directly: a leaf with
# no msr and no call or branch out. Any other unscanned function fails.
if set(nocode) - {"_fini"}: c.fail("closure has functions without code: %r" % sorted(set(nocode))[:5])
if nocode:
    fini = [l.split("\t")[1:] for l in run("objdump", "-d", "--no-show-raw-insn", "-j", ".fini", img).splitlines()
            if re.match(r"^\s+[0-9a-f]+:\t", l)]
    ops = [f[0].strip() for f in fini if f]
    if not ops or ops[-1] != "ret" or any(o in ("msr", "bl", "blr", "br", "b", "svc") or o.startswith("b.") for o in ops):
        c.fail("_fini is not a msr-free leaf: %r" % ops)
if len(fns) + len(nocode) != sum(int(n) for _, n in heads):
    c.fail("closure listing has %d+%d functions, headers say %r" % (len(fns), len(nocode), heads))
if [f for f, n in fns if n != "0"] or re.search(r"^\s+MSR ", out, re.M): c.fail("msr in the closure")
inclosure = {f for f, _ in fns}
msr, fn = [], None
for l in run("objdump", "-d", "--no-show-raw-insn", img).splitlines():
    m = re.match(r"^[0-9a-f]+ <(.+)>:$", l)
    if m: fn = m.group(1); continue
    if re.match(r"^\s*[0-9a-f]+:\s+msr\s", l): msr.append(fn)
if set(msr) & inclosure: c.fail("image msr inside the closure: %r" % sorted(set(msr) & inclosure))
c.result("closure", ",".join("%s:%s" % h for h in heads)); c.result("imageMsr", len(msr)); c.result("unscanned", ",".join(sorted(set(nocode))))
c.result("imageMsrFns", ",".join(sorted(set(msr))))
c.ok("image %s: roots %s, closures %s functions, 0 msr; image has %d msr in %s, all outside"
     % (sha[:8], "+".join(roots), "/".join(n for _, n in heads), len(msr), ",".join(sorted(set(msr)))))
