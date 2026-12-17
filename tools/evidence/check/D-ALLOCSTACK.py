"""R3 evidence check for premise D-ALLOCSTACK (static parts; D2177: facts table and symbols only).

On the pinned image (facts sha):
 (1) S3.5 stack.py --prune-noreturn on the roots @facts:Signer.allocSmall and @facts:Signer.freeObject: the
     acyclic direct-closure bounds (result rows; the row records 5296 / 5680 B). They are NOT a sound bound
     (recursion, indirect calls); the check requires that stack.py still lists both caveats per root.
 (2) The Terminal line, static part. The handler @facts:Signer.segvHandler (= symbol segv_handler) has exactly
     one ret, and the straight-line block that ends in it calls sigaction with no branch and no branch target
     between the call and the ret. Every other way out is the final bl abort, and every branch stays inside
     segv_handler. abort never returns: no ret, br or blr, and no branch out of its range; its first svc
     (address order) resolves to 131, 134 or 135 and is not in filterAllow (reviewer-2 MED-1). sigaction tail-branches to
     __libc_sigaction, whose svc sites all have x8 = 134 (rt_sigaction). None of the syscalls the row names,
     openat 56, rt_sigaction 134, rt_sigprocmask 135 and tgkill 131, is in @facts:Signer.filterAllow.
 (3) The high-water scripts take their sites from facts. s35b/hwm.gdb breaks only at *<allocSmall>,
     *<freeObject> and _mi_malloc_generic, all symbols of the image. B8: gen_hwm.py renders
     decref-stack/decref-hwm.gdb with SITES and the main offset from facts and symbols; each site is a
     bl lean_dec_ref_cold, and the rendered sha256 is a result row.
NOT re-checked: the gdb measurements (1312 / 96 / 0 B), K itself (a premise constant), the kernel delivery path,
the main-thread and RLIMIT facts, and whether every path through sigaction reaches the svc.
usage: python3 -I tools/evidence/check/D-ALLOCSTACK.py [REPO_ROOT]"""
import hashlib, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, facts, image, run, svc_numbers, EV
import gen_hwm

c = Check("D-ALLOCSTACK")
fx = facts(c)
img, sha = image(c, fx)
roots = [fx.sym("allocSmall"), fx.sym("freeObject")]

# (1)
st = run("python3", "-I", os.path.join(EV, "s35", "stack.py"), img, "--prune-noreturn", *roots)
b = dict(re.findall(r"^## root (\S+): direct-closure stack bound (\d+) bytes below the caller's SP$", st, re.M))
if sorted(b) != sorted(roots): c.fail("stack.py roots %r" % b)
for blk in re.split(r"(?m)^## root ", st)[1:]:
    if "recursion (cycle members, bound NOT valid through them)" not in blk or "unknown frame or indirect call" not in blk:
        c.fail("stack.py no longer states the recursion / indirect caveat for %s" % blk.split(":")[0])
c.result("boundAlloc", b.get(roots[0])); c.result("boundFree", b.get(roots[1]))

# (2)
dis = run("objdump", "-d", "--no-show-raw-insn", img)
fns, cur = {}, None
for l in dis.splitlines():
    m = re.match(r"^([0-9a-f]+) <(.+)>:$", l)
    if m: cur = m.group(2); fns[cur] = []; continue
    m = re.match(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$", l)
    if m and cur: fns[cur].append((int(m.group(1), 16), m.group(2), m.group(3).split("//")[0].strip()))
sh = fx.sym("segvHandler")
if sh != "segv_handler" or not fns.get(sh) or fns[sh][0][0] != fx.hex("segvHandler"): c.fail("segvHandler is not segv_handler")
ins = fns[sh]
allow = {int(x) for x in fx.raw("filterAllow").split(",")}
BR = re.compile(r"^(b|b\.\w+|cbn?z|tbn?z)$")
tgt = {int(m.group(1), 16) for _, op, a in ins if BR.match(op) for m in [re.search(r"\b([0-9a-f]+) <", a)] if m}
rets = [i for i, (_, op, _) in enumerate(ins) if op == "ret"]
if len(rets) != 1: c.fail("segv_handler has %d ret" % len(rets))
j = rets[0] - 1
while j >= 0 and not (ins[j][1] == "bl" and ins[j][2].endswith("<sigaction>")):
    if BR.match(ins[j][1]) or ins[j][1] in ("bl", "blr", "br", "ret"): c.fail("branch/call between sigaction and ret at %#x" % ins[j][0])
    j -= 1
if j < 0: c.fail("no bl sigaction before the ret")
if any(ins[i][0] in tgt for i in range(j + 1, rets[0] + 1)): c.fail("a branch target between bl sigaction and ret")
if not (ins[-1][1] == "bl" and ins[-1][2].endswith("<abort>")): c.fail("segv_handler does not end in bl abort: %r" % (ins[-1],))
if any(op in ("br", "blr") for _, op, _ in ins): c.fail("indirect branch in segv_handler")
lo, hi = ins[0][0], ins[-1][0]
if any(not lo <= x <= hi for x in tgt): c.fail("segv_handler branches out of its range (reviewer-2 LOW-1)")
# reviewer-2 MED-1: abort never returns, and its first syscall is not allowed
ab = fns.get("abort", [])
if not ab: c.fail("no abort")
alo, ahi = ab[0][0], ab[-1][0]
for x, op, a in ab:
    if op in ("ret", "br", "blr"): c.fail("abort has %s at %#x" % (op, x))
    m = re.search(r"\b([0-9a-f]+) <", a)
    if (op == "b" or re.match(r"^(b\.\w+|cbn?z|tbn?z)$", op)) and m and not alo <= int(m.group(1), 16) <= ahi:
        c.fail("abort branches out of its range at %#x" % x)
asv = [n for f, x, n in svc_numbers(dis.splitlines()) if f == "abort"]
if not asv or asv[0] is None or asv[0] in allow or asv[0] not in (131, 134, 135):
    c.fail("abort's first svc is %r (filterAllow %r)" % (asv[:1], sorted(allow)))
sa = fns.get("sigaction", [])
if not any(op == "b" and a.endswith("<__libc_sigaction>") for _, op, a in sa): c.fail("sigaction does not branch to __libc_sigaction")
lines = [l for l in dis.splitlines()]
nums = {n for f, _, n in svc_numbers(lines) if f == "__libc_sigaction"}
if nums != {134}: c.fail("__libc_sigaction svc numbers %r" % nums)
if allow & {56, 131, 134, 135}: c.fail("filterAllow %r admits a handler-path syscall" % sorted(allow))
c.result("handlerTerminal", "sigaction->134,abort; filterAllow %s" % ",".join(map(str, sorted(allow))))

# (3)
hw = open(os.path.join(EV, "s35b", "hwm.gdb")).read()
locs = re.findall(r'^(?:Entry|Slow)\("([^"]+)"', hw, re.M)
if sorted(locs) != sorted(["*" + roots[0], "*" + roots[1], "_Z18_mi_malloc_genericP10mi_theap_smmPP9mi_page_s"]):
    c.fail("hwm.gdb breakpoints %r" % locs)
if "_Z18_mi_malloc_genericP10mi_theap_smmPP9mi_page_s" not in fns: c.fail("no _mi_malloc_generic in the image")
if re.search(r"0x[0-9a-f]{5,}", hw): c.fail("hwm.gdb has a literal address")
g = gen_hwm.generate(c, fx, img)
for ret, lab in re.findall(r"(0x[0-9a-f]+): \"(\w+ 0x[0-9a-f]+)\"", g.split("SITES = ", 1)[1].split("}", 1)[0]):
    a = int(lab.split()[1], 16)
    if int(ret, 16) != a + 4: c.fail("SITES %s -> %s" % (ret, lab))
    if not any(x == a and op == "bl" and arg.endswith("<lean_dec_ref_cold>") for f in fns.values() for x, op, arg in f if x == a):
        c.fail("SITES %s is not a bl lean_dec_ref_cold" % lab)
c.result("decrefHwmGdb", hashlib.sha256(g.encode()).hexdigest())
c.ok("image %s: stack.py bounds %s / %s B (caveats stated); segv_handler Terminal (sigaction->rt_sigaction 134 or abort; "
     "none allowed); hwm sites from symbols, decref-hwm SITES generated from facts (B8)" % (sha[:8], b.get(roots[0]), b.get(roots[1])))
