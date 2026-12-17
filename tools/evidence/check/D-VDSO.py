"""R3 evidence check for premise D-VDSO (static parts, over the committed vDSO dump; allowlist from facts).

 (0) the dump tools/evidence/vdso/vdso-*.so hashes to the sha256 recorded in the scan log vdso-scan-*.txt;
 (1) objdump: 0 msr; every mrs reads cntvctss_el0;
 (2) closure_vdso.py over every exported __kernel_* function: every function 'callee-saved OK' with msr=0,
     indirect=0, jt=0;
 (3) every svc has x8 resolved (_common.svc_numbers, conservative) to an immediate, and none is in
     @facts:Signer.filterAllow (so each fallback is a seccomp kill post-seal);
 (4) (Doug D2396, D2311 L4 option A) on the pinned image (facts sha): the post-seal code is the tail of the function
     holding @facts:Signer.postSealRootOff, which has no control transfer but bl; its sound indirect closure
     (closure_b --resolve-indirect --prune-noreturn from those bl targets) reaches the vDSO only through the functions
     this row names: every image function that reads a glibc _dl_vdso_* pointer, directly or through its GOT slot
     (an R_AARCH64_RELATIVE word whose addend is that pointer; adrp/adr/add value tracking per function), is
     clock_gettime, gettimeofday, clock_getres or getrandom; the only other references are stores in
     _dl_non_dynamic_init, which is outside the post-seal closure; and the closure does reach a reader (non-vacuity).
That the running kernel maps the same bytes is a per-boot host fact (launch check), not checked here.
usage: python3 -I tools/evidence/check/D-VDSO.py [REPO_ROOT]"""
import glob, hashlib, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import collections
from _common import Check, facts, image, run, svc_numbers, EV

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

sv = svc_numbers(dis.splitlines())
if [s for s in sv if s[2] is None]: c.fail("svc with unresolved x8: %r" % [s[:2] for s in sv if s[2] is None])
svcs = [n for _, _, n in sv]
if not svcs or set(svcs) & allow: c.fail("svc numbers %r meet the allowlist %r" % (sorted(set(svcs)), sorted(allow)))
# (4) post-seal vDSO reach = the named functions (Doug D2396)
img, isha = image(c, fx)
NAMED = {"clock_gettime", "gettimeofday", "clock_getres", "getrandom"}
names = collections.defaultdict(set)
for l in run("nm", img).splitlines():
    p = l.split()
    if len(p) == 3: names[int(p[0], 16)].add(p[2])
V = {a for a, ns in names.items() if any(n.startswith("_dl_vdso_") for n in ns)}
rel = {int(o, 16): int(v, 16) for o, v in re.findall(r"^([0-9a-f]+)\s+\S+\s+R_AARCH64_RELATIVE\s+([0-9a-f]+)", run("readelf", "-rW", img), re.M)}
G = {o for o, v in rel.items() if v in V}
if not V or len(G) != len(V): c.fail("vDSO pointers %r, GOT slots %r" % (sorted(V), sorted(G)))
T = V | G
refs, start, body = collections.defaultdict(set), {}, collections.defaultdict(list)
fn, val = None, {}
for l in run("objdump", "-d", "--no-show-raw-insn", img).splitlines():
    m = re.match(r"^([0-9a-f]+) <(.+)>:$", l)
    if m: fn = m.group(2); start[fn] = int(m.group(1), 16); val = {}; continue
    m = re.match(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$", l)
    if not m: continue
    a, op, ar = int(m.group(1), 16), m.group(2), m.group(3).split("//")[0].strip()
    body[fn].append((a, op, ar))
    t = re.match(r"^(x\d+), ([0-9a-f]+)", ar)
    if op in ("adrp", "adr") and t:
        val[t.group(1)] = int(t.group(2), 16)
        if val[t.group(1)] in T: refs[fn].add("adr")
        continue
    t = re.match(r"^(x\d+), (x\d+), #0x([0-9a-f]+)(, lsl #12)?$", ar)
    if op == "add" and t and t.group(2) in val:
        v = val[t.group(2)] + int(t.group(3), 16) * (4096 if t.group(4) else 1)
        if v in T: refs[fn].add("add")
        val[t.group(1)] = v; continue
    for r, v in list(val.items()):
        mm = re.search(r"\[%s(?:, #(-?\d+))?\]" % r, ar)
        if mm and v + int(mm.group(1) or 0) in T: refs[fn].add(op)
    d = re.match(r"^([xw]\d+)", ar)
    if d and not re.match(r"^(st\w*|cmp|cmn|tst|b|bl|b\.\w+|cbn?z|tbn?z)$", op): val.pop("x" + d.group(1)[1:], None)
    if op in ("bl", "blr"): val = {k: v for k, v in val.items() if int(k[1:]) >= 19}
named = lambda f: bool(names[start[f]] & NAMED)
readers = sorted(f for f, k in refs.items() if k - {"str", "stp", "stur"})
writers = sorted(f for f, k in refs.items() if not k - {"str", "stp", "stur"})
if not readers or [f for f in readers if not named(f)]: c.fail("vDSO pointer readers %r: not all named by D-VDSO" % readers)
if writers != ["_dl_non_dynamic_init"]: c.fail("vDSO pointer writers %r" % writers)
ps = fx.hex("postSealRootOff")
own = [f for f, b in body.items() if any(a == ps for a, _, _ in b)]
if len(own) != 1: c.fail("postSealRootOff in %r" % own)
tail = [(a, op, ar) for a, op, ar in body[own[0]] if a >= ps]
if [op for _, op, _ in tail if op != "bl" and re.match(r"^(b|blr|br|ret\w*|b\.\w+|cbn?z|tbn?z|eret\w*)$", op)]:
    c.fail("post-seal tail has a control transfer other than bl")
roots = [re.search(r"<([^>+]+)>", ar).group(1) for _, op, ar in tail if op == "bl"]
out = run("python3", "-I", os.path.join(EV, "s34b", "closure_b.py"), img, *roots, "--resolve-indirect", "--prune-noreturn")
if not re.search(r"resolve-indirect=True$", out, re.M): c.fail("closure_b did not run with resolve-indirect")
cl = {int(a, 16) for a in re.findall(r"^  (0x[0-9a-f]+)\s+0x[0-9a-f]+ [0-9a-f]{64} \S+ \|", out, re.M)}
reach = sorted(f for f in refs if start[f] in cl)
if not reach or [f for f in reach if f not in readers]: c.fail("post-seal closure vDSO-pointer users %r" % reach)
c.result("postSealRoots", ",".join(roots)); c.result("postSealClosure", len(cl)); c.result("postSealVdso", ",".join(reach))
c.result("vdsoReaders", ",".join(readers))
c.result("sha", h); c.result("mrs", len(mrs)); c.result("closureFns", len(rows)); c.result("svcNrs", ",".join(map(str, sorted(set(svcs)))))
c.ok("post-seal closure %d functions reaches the vDSO only via %s (D-VDSO named); "
     % (len(cl), ",".join(reach)) + "vdso %s: 0 msr, %d mrs all cntvctss_el0; %d exports, %d closure functions callee-saved OK; svc %s outside %s"
     % (h[:8], len(mrs), len(exports), len(rows), sorted(set(svcs)), sorted(allow)))
