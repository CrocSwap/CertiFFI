"""R3 evidence check for premise D-RSEQ (static parts (1)-(4) of the row; D2177: facts table only).

On the pinned image (facts sha):
 (1) every `svc` whose x8/w8 resolves (last mov in the function) to rseq (293) is in __tls_init_tp or start_thread;
 (2) __rseq_offset / __rseq_size (symbols) are reached only from __tls_init_tp (slotstores.py census of each,
     through the GOT words whose RELATIVE addend is the symbol);
 (3) no section named *rseq*, and the only symbols named *rseq* are __rseq_offset and __rseq_size;
 (4) tpstores.py: at least one tpidr_el0 site and 0 stores into [tp - size, tp), with size taken from the
     measured log rseq/off-*.txt (__rseq_offset = -__rseq_size; the census window must equal it).
The gdb measurements (one registration, rseq_cs = 0 at entries) are logs of runs, not re-run here.
usage: python3 -I tools/evidence/check/D-RSEQ.py [REPO_ROOT]"""
import glob, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, facts, image, run, EV

c = Check("D-RSEQ")
fx = facts(c)
img, sha = image(c, fx)
RS = os.path.join(EV, "rseq")
ALLOWED_SVC = {"__tls_init_tp", "start_thread"}

offs = [l for f in sorted(glob.glob(os.path.join(RS, "off-*.txt"))) for l in open(f) if l.startswith("OFF ")]
ms = [re.search(r"__rseq_offset=(-?\d+) __rseq_size=(\d+)", l) for l in offs]
if not ms or any(m is None for m in ms): c.fail("no OFF line in rseq/off-*.txt")
vals = {(int(m.group(1)), int(m.group(2))) for m in ms}
if len(vals) != 1: c.fail("off logs disagree: %r" % vals)
(roff, rsize), = vals
if roff != -rsize: c.fail("__rseq_offset %d != -__rseq_size %d" % (roff, rsize))

dis = run("objdump", "-d", "--no-show-raw-insn", img)
HDR = re.compile(r"^([0-9a-f]+) <(.+)>:$"); INS = re.compile(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$")
fn, x8, svc293, unresolved, nsvc = None, None, set(), 0, 0
for l in dis.splitlines():
    m = HDR.match(l)
    if m: fn, x8 = m.group(2), None; continue
    m = INS.match(l)
    if not m: continue
    op, args = m.group(2), m.group(3).split("//")[0].strip()
    ops = [o.strip() for o in args.split(",")]
    if ops and ops[0] in ("x8", "w8"):
        x8 = int(ops[1][1:], 0) if op == "mov" and len(ops) == 2 and ops[1].startswith("#") else None
    if op == "svc":
        nsvc += 1
        if x8 is None: unresolved += 1
        elif x8 == 293: svc293.add(fn)
    if op in ("bl", "blr", "ret", "br", "b"): x8 = None if op != "b" else x8
if not svc293 or not svc293 <= ALLOWED_SVC: c.fail("rseq svc sites in %r" % sorted(svc293))

syms = {}
for l in run("nm", img).splitlines():
    f = l.split()
    if len(f) == 3: syms.setdefault(f[2], int(f[0], 16))
rsyms = sorted(s for s in syms if re.search(r"(^|_)rseq", s))
if rsyms != ["__rseq_offset", "__rseq_size"]: c.fail("rseq symbols %r" % rsyms)
if any("rseq" in l.split()[1] for l in run("readelf", "-SW", img).splitlines() if re.match(r"^\s*\[\s*\d+\]", l)):
    c.fail("a section named *rseq*")

forms = 0
for s in rsyms:
    out = run("python3", "-I", os.path.join(EV, "s36", "slotstores.py"), img, hex(syms[s]))
    hits = [l for l in out.splitlines() if l.startswith("0x")]
    where = {l.rsplit(" in ", 1)[1] for l in hits}
    if not hits or where != {"__tls_init_tp"}: c.fail("%s reached from %r" % (s, sorted(where)))
    forms += len(hits)

src = open(os.path.join(RS, "tpstores.py")).read()
if not re.search(r"off \+ w > -%d\b" % rsize, src): c.fail("tpstores.py window is not [tp-%d, tp)" % rsize)
out = run("python3", "-I", os.path.join(RS, "tpstores.py"), img)
m = re.search(r"sites followed: (\d+); stores into \[tp-(\d+), tp\): (\d+)", out)
if not m or int(m.group(1)) < 1 or int(m.group(2)) != rsize or int(m.group(3)) != 0: c.fail("tp census: %r" % out[:300])
c.result("svc", nsvc); c.result("svcUnresolvedX8", unresolved); c.result("rseqSvcFns", ",".join(sorted(svc293)))
c.result("rseqSymRefs", forms); c.result("tpSites", int(m.group(1))); c.result("tpStores", 0)
c.ok("image %s: rseq svc only in %s (%d svc, %d with unresolved x8); __rseq_offset/size reached only from"
     " __tls_init_tp (%d refs); no rseq section; %s tp sites, 0 stores into [tp-%d, tp)"
     % (sha[:8], ",".join(sorted(svc293)), nsvc, unresolved, forms, m.group(1), rsize))
