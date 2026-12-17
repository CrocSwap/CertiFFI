"""R3 evidence check for premise D-ALLOCOUT, part (3) (static census; D2177: facts table and symbols only).

On the pinned image (facts sha):
 (1) persite.py (S3.4c) on the roots @facts:Signer.allocSmall and @facts:Signer.freeObject. Its RESOLVED
     targets, minus NULL, together with the two roots are the enlarged roots. The FAIL-CLOSED sites must be
     exactly the hand-argued set of s34c/s34c-note.txt: A (arena commit_fun, in mi_arena_try_alloc_at,
     mi_arenas_page_alloc_fresh and _mi_os_purge_ex), B (__clock_gettime through the vDSO) and C (the
     __sysconf jump table).
 (2) closure.py --prune-noreturn over the enlarged roots gives the S3.4c closure (its size is a result row).
 (3) The S3.4d out-census over that closure, with every address derived and none literal: the gating slots
     are the show_errors entry (@facts:Signer.mi.options) and the verbose entry (@facts:Signer.mi.options.verbose),
     value and init (+8) of each, plus the symbols mi_out_default, mi_error_handler and deferred_free;
     their pages are the taint sources. A register is tainted if it is formed by adrp of such a page or
     derived from a tainted register by add/sub/mov/orr. Every store through a tainted base is classified;
     a base not statically known is COMPUTED (fails closed). Required: the stores that hit a gating slot or
     are COMPUTED are exactly @facts:Signer.mi.optionSet3c and @facts:Signer.mi.optionSet40 (in mi_option_set).
 (4) mi_option_set's init write is the constant 2 (the only definition of w9/x9 in it is mov w9, #0x2), and
     inside the closure it is called only from mi_option_init.
 (5) The registrars mi_register_error, mi_register_output and mi_register_deferred_free have no direct
     call or branch, no adrp+add/adr reference, and no RELATIVE relocation with their address as addend.
NOT re-checked: (a) the seal state (gdb, 3 runs); (c) the launch environment (strace, the launch check);
and the gating argument of (2) in the row text (the message functions return when the values are 0). The
facts OCC rows mi.errorMsgGate, mi.warnMsgGate and mi.verboseMsgGate pin those instruction words only.
usage: python3 -I tools/evidence/check/D-ALLOCOUT.py [REPO_ROOT]"""
import os, re, shutil, sys, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, facts, image, run, EV

c = Check("D-ALLOCOUT")
fx = facts(c)
img, sha = image(c, fx)
roots = [fx.sym("allocSmall"), fx.sym("freeObject")]

# (1) persite.py imports closure.py from its own directory: run both from a private copy
tmp = tempfile.mkdtemp(prefix="d-allocout-")
try:
    shutil.copy(os.path.join(EV, "s34c", "persite.py"), tmp)
    shutil.copy(os.path.join(EV, "s34", "closure.py"), tmp)
    ps = run("python3", "-I", os.path.join(tmp, "persite.py"), img, *roots)
finally:
    shutil.rmtree(tmp)
heads = re.findall(r"^## root (\S+): (\d+) indirect sites", ps, re.M)
if sorted(h[0] for h in heads) != sorted(roots): c.fail("persite roots %r" % heads)
sites = re.findall(r"^- (0x[0-9a-f]+) (blr|br) \S+ in (\S+): (RESOLVED|FAIL-CLOSED); targets (\[.*\])$", ps, re.M)
if len(sites) != sum(int(n) for _, n in heads):
    c.fail("persite lists %d sites, headers say %r" % (len(sites), heads))
failfns = {f for _, _, f, st, _ in sites if st == "FAIL-CLOSED"}
FAIL_OK = {"_ZL21mi_arena_try_alloc_atP10mi_arena_smbmP10mi_memid_s", "_ZL26mi_arenas_page_alloc_freshP10mi_theap_smmmb",
           "_Z15_mi_os_purge_exP12mi_subproc_sPvmbmPFbbS1_mPbS1_ES1_", "__clock_gettime", "__sysconf"}
if failfns != FAIL_OK: c.fail("fail-closed sites in %r, s34c-note argues %r" % (sorted(failfns), sorted(FAIL_OK)))
targets = set()
for *_, t in sites:
    targets |= set(re.findall(r"'([^']+)'", t)) - {"NULL"}
enl = roots + sorted(targets - set(roots))
c.result("enlargedRoots", len(enl))

# (2) the enlarged closure
cl = run("python3", "-I", os.path.join(EV, "s34", "closure.py"), img, *enl, "--prune-noreturn")
ch = re.findall(r"^## root (\S+): (\d+) functions", cl, re.M)
if sorted(h[0] for h in ch) != sorted(enl): c.fail("closure roots %r" % ch)
funcs = set(re.findall(r"^  0x[0-9a-f]+\s+0x[0-9a-f]+ [0-9a-f]{64} (\S+) \|", cl, re.M))
if not funcs: c.fail("empty closure")
c.result("closureFunctions", len(funcs))

# (3) the out-census, addresses from facts and symbols
syms = {}
for l in run("nm", "-S", img).splitlines():
    p = l.split()
    if len(p) == 4: syms[p[3]] = (int(p[0], 16), int(p[1], 16))
def S(name):
    if name not in syms: c.fail("no symbol %s" % name)
    return syms[name][0]
opt, verb = fx.hex("mi.options"), fx.hex("mi.options.verbose")
if syms.get("_ZL10mi_options", (None,))[0] != opt: c.fail("mi.options is not _ZL10mi_options")
OPT_LO, OPT_HI = opt, opt + syms["_ZL10mi_options"][1]
TGT = {opt: "show_errors.value", opt + 8: "show_errors.init", verb: "verbose.value", verb + 8: "verbose.init",
       S("_ZL14mi_out_default.0"): "mi_out_default", S("_ZL16mi_error_handler"): "mi_error_handler",
       S("_ZL13deferred_free.0"): "deferred_free"}
PAGES = {a & ~0xfff for a in TGT}
X = lambda r: "x" + r[1:] if re.fullmatch(r"[wx]\d+", r) else r
cur, val, taint, hits = None, {}, set(), []
calls_set, w9defs = set(), []
dis = run("objdump", "-d", "--no-show-raw-insn", img)
for line in dis.splitlines():
    m = re.match(r"^([0-9a-f]+) <(.+)>:$", line)
    if m: cur = m.group(2); val = {}; taint = set(); continue
    m = re.match(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$", line)
    if not m: continue
    a, op, args = int(m.group(1), 16), m.group(2), m.group(3).split("//")[0].strip()
    o = [x.strip() for x in re.split(r",(?![^\[]*\])", args)]
    if cur == "mi_option_set" and o and o[0] and X(o[0]) == "x9" and not op.startswith(("st", "cmp", "cmn", "tst", "b", "cb", "tb")):
        w9defs.append((op, args))
    if op == "bl" and args.endswith("<mi_option_set>") and cur in funcs: calls_set.add(cur)
    if cur not in funcs: continue
    mm = re.search(r"\[(x\d+)(?:,\s*([^\]]+))?\]", args)
    if op.startswith("st") and mm and X(mm.group(1)) in taint:
        b = X(mm.group(1)); rest = mm.group(2) or ""
        A = val[b] + (int(rest[1:], 0) if rest.startswith("#") else 0) if b in val and (rest == "" or rest.startswith("#")) else None
        width = 16 if op.startswith("stp") else 8
        hit = ("COMPUTED" if A is None else ", ".join(v for k, v in TGT.items() if A <= k < A + width)
               or ("options-other" if OPT_LO <= A < OPT_HI else "other"))
        hits.append((cur, a, hit))
    if not o or not o[0] or op.startswith(("st", "cmp", "cmn", "tst", "b", "cb", "tb", "ret", "nop", "prfm")): continue
    d = X(o[0])
    if op == "adrp":
        v = int(o[1].split()[0], 16)
        if v in PAGES: taint.add(d); val[d] = v
        else: taint.discard(d); val.pop(d, None)
        continue
    srcs = [X(s.split()[0]) for s in o[1:] if re.match(r"[xw]\d+", s)]
    if op in ("add", "sub", "mov", "orr") and any(s in taint for s in srcs):
        taint.add(d)
        if op == "add" and len(o) == 3 and o[2].startswith("#") and X(o[1]) in val:
            val[d] = val[X(o[1])] + int(o[2][1:].split()[0], 0)
        elif op == "mov" and len(o) == 2 and X(o[1]) in val: val[d] = val[X(o[1])]
        else: val.pop(d, None)
    else:
        taint.discard(d); val.pop(d, None)
        if op.startswith("ldp") and len(o) > 1: taint.discard(X(o[1])); val.pop(X(o[1]), None)
gate = sorted((a, f, h) for f, a, h in hits if h not in ("other", "options-other"))
want = sorted({fx.hex("mi.optionSet3c"), fx.hex("mi.optionSet40")})
if [a for a, _, _ in gate] != want or {f for _, f, _ in gate} != {"mi_option_set"}:
    c.fail("gating/COMPUTED stores %r, facts mi.optionSet3c/40 %r" % ([(hex(a), f, h) for a, f, h in gate], list(map(hex, want))))
if any(h in ("mi_out_default", "mi_error_handler", "deferred_free") for _, _, h in hits):
    c.fail("a store reaches mi_out_default, mi_error_handler or deferred_free")
c.result("taintedStores", len(hits))
c.result("gateStores", ",".join(hex(a) for a in want))

# (4) mi_option_set: init write 2, called in the closure only from mi_option_init
if w9defs != [("mov", "w9, #0x2")]: c.fail("mi_option_set defines x9 by %r" % w9defs)
if calls_set != {"_ZL14mi_option_initP16mi_option_desc_s"}: c.fail("mi_option_set called in the closure from %r" % sorted(calls_set))

# (5) the registrars are unreachable
reg = {n: S(n) for n in ("mi_register_error", "mi_register_output", "mi_register_deferred_free")}
for n, a in reg.items():
    if re.search(r"\s(b|bl|b\.\w+|cbn?z|tbn?z)\s+(\w+,\s*)*(#\d+,\s*)?%x <%s>" % (a, re.escape(n)), dis):
        c.fail("%s has a direct caller" % n)
cur, page = None, {}
for line in dis.splitlines():
    m = re.match(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$", line)
    if not m: continue
    op, args = m.group(2), m.group(3).split("//")[0].strip()
    o = [x.strip() for x in args.split(",")]
    if op == "adrp": page[o[0]] = int(o[1].split()[0], 16); continue
    if op == "adr" and int(o[1].split()[0], 16) in reg.values(): c.fail("adr of a registrar at %s" % m.group(1))
    if op == "add" and len(o) == 3 and o[1] in page and o[2].startswith("#"):
        if page[o[1]] + int(o[2][1:], 0) in reg.values(): c.fail("adrp+add of a registrar at %s" % m.group(1))
    if o and o[0] in page and op != "adrp": page.pop(o[0], None)
for l in run("readelf", "-rW", img).splitlines():
    p = l.split()
    if len(p) >= 4 and "RELATIVE" in p[2] and int(p[-1], 16) in reg.values():
        c.fail("RELATIVE relocation to a registrar at %s" % p[0])
c.result("registrarsUnreachable", ",".join(sorted(reg)))
c.ok("image %s: %d enlarged roots, closure %d functions; %d tainted stores, the only gating/COMPUTED ones are "
     "mi.optionSet3c/40 in mi_option_set (init write 2, called only from mi_option_init); 0 to out_default/handler/"
     "deferred_free; registrars unreachable" % (sha[:8], len(enl), len(funcs), len(hits)))
