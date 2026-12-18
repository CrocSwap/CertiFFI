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
     inside the closure it is called only from mi_option_init (ldp's second register counts as a definition).
 (5) The registrars mi_register_error, mi_register_output and mi_register_deferred_free have no direct
     call or branch, no adrp+add/adr reference, no RELATIVE relocation with their address as addend, and
     their address is no 8-byte word of .data*, .rodata*, .init_array, .fini_array or .got* (reviewer-2 LOW-1).
 Taint (reviewer-2 MED-1/MED-2): _common.taint_census keeps every register tainted anywhere in a function
 at each of its branch targets (fixpoint) with values dropped, so a store reached by another path is
 COMPUTED; and no call in the closure may have a tainted argument register (x0..x7).
 The tainted-store count is reported but NOT pinned (reviewer-2 MED-3: the row says 19, the re-run gives 34).
NOT re-checked: (a) the seal state (gdb, 3 runs); (c) the launch environment (strace, the launch check);
and the gating argument of (2) in the row text (the message functions return when the values are 0). The
facts OCC rows mi.errorMsgGate, mi.warnMsgGate and mi.verboseMsgGate pin those instruction words only.
usage: python3 -I tools/evidence/check/D-ALLOCOUT.py [REPO_ROOT]"""
import os, re, shutil, struct, sys, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from _common import Check, facts, image, run, parse_funcs, taint_census, const_states, LOADPAIR, EV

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
funcs_all = parse_funcs(run("objdump", "-d", "--no-show-raw-insn", img).splitlines())
dis = "\n".join("%x:\t%s\t%s" % (x, op, args) for f in funcs_all.values() for x, op, args in f)
stores, escapes = taint_census(funcs_all, funcs, PAGES)
hits = []
for f, a, op, args, A in stores:
    m = re.match(r"__aarch64_\w+?(\d+)_", op)
    width = int(m.group(1)) if m else 16 if op.startswith("stp") else 8
    hits.append((f, a, "COMPUTED" if A is None else ", ".join(v for k, v in TGT.items() if A <= k < A + width)
                 or ("options-other" if OPT_LO <= A < OPT_HI else "other")))
calls_set = {f for f in funcs for x, op, args in funcs_all.get(f, []) if op == "bl" and args.endswith("<mi_option_set>")}
w9defs = []
for x, op, args in funcs_all.get("mi_option_set", []):
    o = [s.strip() for s in re.split(r",(?![^\[]*\])", args)] if args else []
    if op.startswith(("st", "cmp", "cmn", "tst", "b", "cb", "tb")) or not o: continue
    if "x9" in [re.sub(r"^w", "x", r) for r in (o[:2] if op in LOADPAIR else o[:1])]: w9defs.append((op, args))
gate = sorted((a, f, h) for f, a, h in hits if h not in ("other", "options-other"))
want = sorted({fx.hex("mi.optionSet3c"), fx.hex("mi.optionSet40")})
if [a for a, _, _ in gate] != want or {f for _, f, _ in gate} != {"mi_option_set"}:
    c.fail("gating/COMPUTED stores %r, facts mi.optionSet3c/40 %r" % ([(hex(a), f, h) for a, f, h in gate], list(map(hex, want))))
if any(h in ("mi_out_default", "mi_error_handler", "deferred_free") for _, _, h in hits):
    c.fail("a store reaches mi_out_default, mi_error_handler or deferred_free")
# MED-2: a tainted argument register at a call lets the callee store through an untainted base
def symoff(v):
    """static address -> 'symbol+off' of the nm -S object holding it (None if unknown or in no object)"""
    if v is None: return None
    for n, (a, s) in syms.items():
        if a <= v < a + max(s, 1) and not n.startswith("$"): return "%s+%#x" % (n, v - a)
    return None
ESC = {}
for f, a, cal, rv in escapes:
    ESC.setdefault((cal, tuple((r, symoff(v)) for r, v in rv)), []).append((f, a))
# The argued escapes (reviewer-2 MED-2). Each callee receives a pointer into a tainted page:
#  - pthread mutex lock/unlock of mimalloc's out_buf mutex, mi_lock_acquire of the page-map lock and the once, _mi_os_alloc_aligned's memid out-parameter and
#    _mi_prim_mem_init's mi_os_mem_config: the
#    callee writes inside the object passed, which holds no gating slot (checked below by object bounds);
#  - mi_option_init(desc) for option entries of mi_options. For a desc that is not a gating entry it writes that
#    desc's own 32-byte entry (row (3)); for the show_errors / verbose entries (gating) every such call is guarded
#    by cbz on the entry's init word, i.e. it runs only while init == 0 (row (2)), checked below. A desc of
#    unknown value (mi_process_init_once's loop over the entries) needs the same guard on the register passed.
MIOI = "_ZL14mi_option_initP16mi_option_desc_s"
OBJ_OK = {"___pthread_mutex_lock", "___pthread_mutex_unlock", "_ZL15mi_lock_acquireP9mi_lock_s", "_Z20_mi_os_alloc_alignedP12mi_subproc_smmbbP10mi_memid_s",
          "_Z17_mi_prim_mem_initP18mi_os_mem_config_s"}
gating_entries = {opt, verb}
bad = []
for (cal, rv), sites in sorted(ESC.items(), key=str):
    vals = [v for f, a, cal2, rvs in escapes for r, v in rvs if cal2 == cal and (f, a) in sites]
    if any(v is None for v in vals) and cal != MIOI:
        bad.append((cal, rv, "unknown value at %r" % [(f, hex(a)) for f, a in sites])); continue
    if cal in OBJ_OK:
        for v in vals:
            n = symoff(v).split("+")[0]
            lo = syms[n][0]; hi = lo + syms[n][1]
            if n == "_ZL10mi_options" or any(lo <= k < hi for k in TGT): bad.append((cal, rv, "object holds a gating slot"))
    elif cal == MIOI and len(rv) == 1 and rv[0][0] == "x0":
        for (f, a), v in zip(sites, vals):
            if v is not None and not (OPT_LO <= v < OPT_HI and (v - OPT_LO) % 32 == 0):
                bad.append((cal, rv, "desc is not an option entry")); continue
            if v is None or v in gating_entries:
                # guard: the block holding the call starts at a label T with no fallthrough into it; T is reached
                # only by cbz wN where wN = ldr [static v+8] in the cbz's block; no other label up to the call
                ins = funcs_all[f]; idx = {x: i for i, (x, _, _) in enumerate(ins)}
                i = idx[a]; j = i
                tg = {}
                for k, (x, op, args) in enumerate(ins):
                    m2 = re.search(r"\b([0-9a-f]+) <", args)
                    if re.match(r"^(b|b\.\w+|cbn?z|tbn?z)$", op) and m2: tg.setdefault(int(m2.group(1), 16), []).append(k)
                while j > 0 and ins[j][0] not in tg and ins[j - 1][1] not in ("b", "ret", "br") and not re.match(r"^(b\.\w+|cbn?z|tbn?z|blr?)$", ins[j - 1][1]): j -= 1
                ok = ins[j][0] in tg and j > 0 and ins[j - 1][1] in ("b", "ret", "br") and not any(ins[k][0] in tg for k in range(j + 1, i + 1))
                if ok:
                    for k in tg[ins[j][0]]:
                        x, op, args = ins[k]
                        reg = args.split(",")[0].strip()
                        if op != "cbz" or not reg.startswith("w"): ok = False; break
                        # the defining load in the same straight-line stretch, with a static page
                        src, pg = None, {}
                        for x2, op2, a2 in ins[max(0, k - 16):k]:
                            o2 = [s.strip() for s in a2.split(",")]
                            if op2 == "adrp": pg[o2[0]] = int(o2[1].split()[0], 16)
                            m3 = re.match(r"\[(x\d+),\s*#(\d+)\]$", ",".join(o2[1:]).strip())
                            if o2 and o2[0][1:] == reg[1:] and o2[0][0] in "wx": src = (pg.get(m3.group(1)) + int(m3.group(2))) if (op2 == "ldr" and m3 and m3.group(1) in pg) else "other"
                            elif o2 and o2[0] in pg and op2 != "adrp": pg.pop(o2[0], None)
                        if v is not None:
                            if src != v + 8: ok = False; break
                        else:
                            # unknown desc (a loop over the entries): the cbz tests [xB, #8] and the call
                            # passes x0 = xB, with xB unchanged from the load to the call
                            ld = [(k2, ins[k2]) for k2 in range(k - 1, max(0, k - 4), -1)
                                  if [s.strip() for s in ins[k2][2].split(",")][0][1:] == reg[1:]][:1]
                            mv = [ins[k3] for k3 in range(j, i)]
                            m4 = re.match(r"^\[(x\d+),\s*#8\]$", ",".join(s.strip() for s in ld[0][1][2].split(",")[1:])) if ld and ld[0][1][1] == "ldr" else None
                            if not m4 or mv != [mv[0]] or mv[0][1] != "mov" or mv[0][2].replace(" ", "") != "x0,%s" % m4.group(1):
                                ok = False; break
                            B = m4.group(1)
                            if any([s.strip() for s in ins[k4][2].split(",")][0][1:] == B[1:] for k4 in range(ld[0][0] + 1, k)):
                                ok = False; break
                if not ok: bad.append((cal, rv, "call at %#x not guarded by cbz on init" % a))
    else:
        bad.append((cal, rv, "callee not argued"))
if bad: c.fail("tainted argument escapes not covered by the argument: %r" % bad[:8])
# reviewer-2 C2: post-seal, show_errors / verbose stay put only while their init word is nonzero (the guard above).
# Their writers: mi_option_set (init write 2, (4) below) and mi_option_init itself. In mi_option_init, called with a
# gating desc, every store is at a static address inside that desc's entry, and every store to the init word
# [desc+8, desc+12) stores a register whose possible values (constant propagation) are known and all nonzero.
mi = funcs_all.get(MIOI, [])
cst = const_states(mi)
initst = set()
for V in sorted(gating_entries):
    st2, es2 = taint_census(funcs_all, {MIOI}, PAGES, entry={MIOI: {"x0": V}})
    if es2: c.fail("mi_option_init(desc=%#x) passes the desc on: %r" % (V, [(hex(a), cal) for _, a, cal, _ in es2]))
    for f, a, op, args, A in st2:
        if A is None or not V <= A < V + 32: c.fail("mi_option_init(desc=%#x) stores outside the entry at %#x" % (V, a))
        width = int(re.match(r"__aarch64_\w+?(\d+)_", op).group(1)) if op.startswith("__aarch64") else 16 if op.startswith("stp") else 8 if op in ("str", "stur") and args.startswith("x") else 4 if op in ("str", "stur") else 2 if "h" in op[2:] else 1 if "b" in op[2:] else 8
        if A < V + 12 and V + 8 < A + width:
            if op not in ("str", "stur") or not args.startswith("w") or A != V + 8:
                c.fail("mi_option_init init-word store of unexpected form at %#x: %s %s" % (a, op, args))
            i = [k for k, (x, _, _) in enumerate(mi) if x == a][0]
            vals = (cst[i] or {}).get("x" + args.split(",")[0].strip()[1:])
            if vals is None or 0 in vals: c.fail("mi_option_init init store at %#x may store %r" % (a, sorted(vals) if vals else "anything"))
            initst.add("%#x:%s" % (a - mi[0][0], "/".join(map(str, sorted(vals)))))
if not initst: c.fail("no init-word store found in mi_option_init (the C2 check would be vacuous)")
c.result("optionInitInitStores", ",".join(sorted(initst)))

c.result("escapes", ";".join("%s(%s)x%d" % (cal.split("P")[0], ",".join("%s=%s" % rv1 for rv1 in rv), len(s)) for (cal, rv), s in sorted(ESC.items(), key=str)))
# MED-3 (reviewer-2): the tainted-store count is NOT pinned until the row and its artifact agree (19 vs 34)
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
secs = [l.split() for l in run("readelf", "-SW", img).splitlines() if re.match(r"^\s*\[\s*\d+\]", l)]
raw = open(img, "rb").read()
for s in secs:
    s = s[s.index("]") + 1:] if "]" in s else s[1:]
    name, typ, off, size = s[0], s[1], int(s[3], 16), int(s[4], 16)
    if typ == "NOBITS" or name in (".text", ".fini", ".init", ".plt", ".iplt"): continue
    if not re.match(r"^\.(data|rodata|init_array|fini_array|got|data\.rel\.ro)", name): continue
    blob = raw[off:off + size]
    for n, a in reg.items():
        if struct.pack("<Q", a) in blob: c.fail("%s address appears as a word in %s" % (n, name))
c.result("registrarsUnreachable", ",".join(sorted(reg)))
c.ok("image %s: %d enlarged roots, closure %d functions; %d tainted stores, the only gating/COMPUTED ones are "
     "mi.optionSet3c/40 in mi_option_set (init write 2, called only from mi_option_init); 0 to out_default/handler/"
     "deferred_free; registrars unreachable" % (sha[:8], len(enl), len(funcs), len(hits)))
