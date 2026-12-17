"""R3 evidence check for premise D-VDSO (static parts, over the committed vDSO dump; allowlist from facts).

 (0) the dump tools/evidence/vdso/vdso-*.so hashes to the sha256 recorded in the scan log vdso-scan-*.txt;
 (1) objdump: 0 msr; every mrs reads cntvctss_el0;
 (2) closure_vdso.py over every exported __kernel_* function: every function 'callee-saved OK' with msr=0,
     indirect=0, jt=0;
 (3) every svc has x8 set by an immediate mov in its function, and no such number is in
     @facts:Signer.filterAllow (so each fallback is a seccomp kill post-seal).
That the running kernel maps the same bytes is a per-boot host fact (launch check), not checked here.
usage: python3 -I tools/evidence/check/D-VDSO.py [REPO_ROOT]"""
import glob, hashlib, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, facts, run, EV

c = Check("D-VDSO")
fx = facts(c)
allow = {int(x) for x in fx.raw("filterAllow").split(",")}
VD = os.path.join(EV, "vdso")
sos = sorted(glob.glob(os.path.join(VD, "vdso-*.so")))
if len(sos) != 1: c.fail("expected one vdso dump, found %r" % sos)
so = sos[0]
h = hashlib.sha256(open(so, "rb").read()).hexdigest()
logged = {m for f in glob.glob(os.path.join(VD, "vdso-scan-*.txt")) for m in re.findall(r"^([0-9a-f]{64})\s", open(f).read(), re.M)}
if logged != {h}: c.fail("dump sha %s, scan log records %r" % (h[:16], sorted(logged)))

dis = run("objdump", "-d", "--no-show-raw-insn", so)
ins = []
fn = None
for l in dis.splitlines():
    m = re.match(r"^[0-9a-f]+ <(.+)>:$", l)
    if m: fn = m.group(1); continue
    m = re.match(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$", l)
    if m: ins.append((fn, int(m.group(1), 16), m.group(2), m.group(3).split("//")[0].strip()))
if any(op == "msr" for _, _, op, _ in ins): c.fail("msr in the vDSO")
mrs = [a for _, _, op, a in ins if op == "mrs"]
if any(not re.match(r"^[xw]\d+, cntvctss_el0$", a) for a in mrs): c.fail("mrs of another register: %r" % mrs)

exports = sorted(m.group(1) for m in re.finditer(r" T (__kernel_\w+)(?:@@\S+)?$", run("nm", "-D", so), re.M))
if not exports: c.fail("no exported __kernel_* functions")
out = run("python3", "-I", os.path.join(VD, "closure_vdso.py"), so, *exports)
rows = re.findall(r"^  0x[0-9a-f]+\s+0x[0-9a-f]+ [0-9a-f]{64} (\S+) \| msr=(\d+) svc=\d+ indirect=(\d+) .*jt=(\d+) \| (.*)$", out, re.M)
heads = re.findall(r"^## root (\S+): (\d+) functions", out, re.M)
if sorted(r for r, _ in heads) != exports or len(rows) != sum(int(n) for _, n in heads): c.fail("closure listing: %r" % heads)
bad = [r for r in rows if r[1] != "0" or r[2] != "0" or r[3] != "0" or r[4].strip() != "callee-saved OK"]
if bad: c.fail("closure functions failing: %r" % bad)

svcs, x8, cur = [], None, None
for f, a, op, args in ins:
    if f != cur: cur, x8 = f, None
    ops = [o.strip() for o in args.split(",")]
    if ops and ops[0] in ("x8", "w8"):
        x8 = int(ops[1][1:], 0) if op == "mov" and len(ops) == 2 and ops[1].startswith("#") else None
    if op == "svc":
        if x8 is None: c.fail("svc at %#x in %s with unresolved x8" % (a, f))
        svcs.append(x8)
if not svcs or set(svcs) & allow: c.fail("svc numbers %r meet the allowlist %r" % (sorted(set(svcs)), sorted(allow)))
c.result("sha", h); c.result("mrs", len(mrs)); c.result("closureFns", len(rows)); c.result("svcNrs", ",".join(map(str, sorted(set(svcs)))))
c.ok("vdso %s: 0 msr, %d mrs all cntvctss_el0; %d exports, %d closure functions callee-saved OK; svc %s outside %s"
     % (h[:8], len(mrs), len(exports), len(rows), sorted(set(svcs)), sorted(allow)))
