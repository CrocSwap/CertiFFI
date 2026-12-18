"""Shared helpers for the R3 evidence checks (tools/evidence/check/*.py).

Every image constant comes from the generated facts table (tools/facts/signer.tsv, D2177); the image is
found through tools/images.tsv by the facts sha and its sha256 is re-checked. A check prints result rows
`RESULT<TAB>row<TAB>key<TAB>value` (collected into tools/evidence/results/<program>.tsv by run.py) and a
final `<row>: OK ...` line, or exits nonzero with `<row>: FAIL: ...`."""
import collections, glob
import hashlib, os, re, subprocess, sys

ROOT = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else ".")
EV = os.path.join(ROOT, "tools", "evidence")

class Check:
    def __init__(self, row):
        self.row = row
    def fail(self, msg):
        sys.exit("%s: FAIL: %s" % (self.row, msg))
    def result(self, key, value):
        print("RESULT\t%s\t%s\t%s" % (self.row, key, value))
    def ok(self, msg):
        print("%s: OK %s" % (self.row, msg))

def external_file(chk, key):
    """(path, sha256, bytes) of the out-of-repo file external.txt lists for (chk.row, key); see external_sha."""
    p, h = external_sha(chk, key)
    return p, h, _EXT_DATA.pop(p)


_EXT_DATA = {}


def external_sha(chk, key):
    """sha256 of an out-of-repo file (reviewer-2 C1). Its path is the one tools/evidence/check/external.txt
    (lock-pinned) lists for (chk.row, key), as `path<TAB>row<TAB>key`; checks never name outside paths (the
    run.py lint). The sha is the result row (row, key), so run.py --cheap re-hashes it on every land. Prints an
    EXTERNAL line that run.py matches against external.txt (the list cannot drift). Returns (path, sha)."""
    ext = [l.split("\t") for l in open(os.path.join(EV, "check", "external.txt"), encoding="utf-8").read().splitlines()
           if l and not l.startswith("#")]
    ps = [e[0] for e in ext if e[1:3] == [chk.row, key]]
    if len(ps) != 1: chk.fail("tools/evidence/check/external.txt lists %d files for %s %s" % (len(ps), chk.row, key))
    try:
        data = open(os.path.expanduser(ps[0]), "rb").read()
    except OSError as e:
        chk.fail("%s: %s" % (ps[0], e.strerror))
    h = hashlib.sha256(data).hexdigest(); _EXT_DATA[ps[0]] = data
    print("EXTERNAL\t%s\t%s\t%s" % (chk.row, key, ps[0]))
    chk.result(key, h)
    return ps[0], h


def facts(chk, program="signer"):
    F = {}
    for l in open(os.path.join(ROOT, "tools", "facts", program + ".tsv")).read().splitlines()[1:]:
        f = l.split("\t")
        F[f[0]] = (f[1], f[3] if len(f) > 3 else "")
    class Facts:
        def hex(self, k):
            if k not in F: chk.fail("fact %s missing" % k)
            return int(F[k][0], 16)
        def raw(self, k):
            if k not in F: chk.fail("fact %s missing" % k)
            return F[k][0]
        def sym(self, k):
            """The symbol a BUILTIN `sym NAME` / SYM `'NAME'` fact is derived from."""
            if k not in F: chk.fail("fact %s missing" % k)
            d = F[k][1]
            if d.startswith("sym "): return d[4:]
            if d.startswith("'") and d.endswith("'"): return d[1:-1]
            chk.fail("fact %s has no symbol derivation (%r)" % (k, d))
    return Facts()

def image(chk, fx):
    sha = fx.raw("sha").removeprefix("0x")
    for l in open(os.path.join(ROOT, "tools", "images.tsv")).read().splitlines()[1:]:
        h, p = l.split("\t")[:2]
        if h == sha:
            img = os.path.expanduser(p)
            if hashlib.sha256(open(img, "rb").read()).hexdigest() != sha:
                chk.fail("image hash mismatch: %s" % img)
            return img, sha
    chk.fail("image %s not in tools/images.tsv" % sha[:8])

def pinned_images(chk):
    """{sha: path} for EVERY image pinned in tools/programs.tsv (A6-PINMAP), each sha-checked through
    tools/images.tsv, like image()."""
    paths = {}
    for l in open(os.path.join(ROOT, "tools", "images.tsv")).read().splitlines()[1:]:
        if l.strip(): h, p = l.split("\t")[:2]; paths[h] = p
    out = {}
    for l in open(os.path.join(ROOT, "tools", "programs.tsv")).read().splitlines()[1:]:
        if not l.strip(): continue
        sha = l.split("\t")[1]
        if sha not in paths: chk.fail("pinned image %s not in tools/images.tsv" % sha[:8])
        img = os.path.expanduser(paths[sha])
        if hashlib.sha256(open(img, "rb").read()).hexdigest() != sha: chk.fail("image hash mismatch: %s" % img)
        out[sha] = img
    return out

def run(*a):
    """Run a tool; `python3` means this interpreter (sys.executable), the one run.py's cache key hashes."""
    a = [sys.executable if x == "python3" else x for x in a]
    return subprocess.run(a, capture_output=True, text=True, check=True).stdout

LOADPAIR = ("ldp", "ldnp", "ldpsw", "ldxp", "ldaxp", "casp", "caspa", "caspl", "caspal")
BRANCH = re.compile(r"^(b|b\.\w+|cbz|cbnz|tbz|tbnz|bl)$")

def svc_numbers(lines):
    """Syscall numbers at each `svc`, by a conservative scan of objdump -d lines.

    Per function, x8 is known only after `mov x8|w8, #imm` with no intervening event that may change it or
    join paths: ANY other instruction writing x8/w8 (first operand; second of a load pair; a writeback base
    `[x8, ...]!` / `[x8], #`), any call (bl, blr; x8 is caller-saved), and every branch target inside the
    function (a label reached by b/b.cond/cbz/cbnz/tbz/tbnz) reset it to unknown; in a function with any
    `br` (jump table, unlabelled targets) no svc resolves. Returns a list of
    (function, address, number or None)."""
    HDR = re.compile(r"^([0-9a-f]+) <(.+)>:$"); INS = re.compile(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$")
    funcs, fn = {}, None
    for l in lines:
        m = HDR.match(l)
        if m: fn = m.group(2); funcs.setdefault(fn, []); continue
        m = INS.match(l)
        if m and fn is not None: funcs[fn].append((int(m.group(1), 16), m.group(2), m.group(3).split("//")[0].strip()))
    out = []
    for fn, ins in funcs.items():
        targets = set()
        for a, op, args in ins:
            if BRANCH.match(op) and op != "bl":
                m = re.search(r"\b([0-9a-f]+) <", args)
                if m: targets.add(int(m.group(1), 16))
        x8 = None
        hasbr = any(op == "br" for _, op, _ in ins)   # jump tables: targets unlabelled, nothing resolves
        for a, op, args in ins:
            if a in targets or hasbr: x8 = None
            ops = [o.strip() for o in re.split(r",(?![^\[]*\])", args)] if args else []
            if op == "svc":
                out.append((fn, a, x8)); continue
            if op in ("bl", "blr"): x8 = None; continue
            dests = ops[:2] if op in LOADPAIR else ops[:1]
            wb = re.search(r"\[(x8|w8)[^\]]*\]!|\[(x8|w8)\],", args)
            if any(d in ("x8", "w8") for d in dests) or wb:
                x8 = int(ops[1][1:], 0) if (op == "mov" and len(ops) == 2 and ops[0] in ("x8", "w8")
                                            and re.match(r"^#(0x[0-9a-f]+|\d+)$", ops[1])) else None
    return out


def parse_funcs(lines):
    """objdump -d lines -> {function: [(address, op, args)]} (comments stripped)."""
    HDR = re.compile(r"^([0-9a-f]+) <(.+)>:$"); INS = re.compile(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$")
    funcs, fn = {}, None
    for l in lines:
        m = HDR.match(l)
        if m: fn = m.group(2); funcs.setdefault(fn, []); continue
        m = INS.match(l)
        if m and fn is not None: funcs[fn].append((int(m.group(1), 16), m.group(2), m.group(3).split("//")[0].strip()))
    return funcs


# pool_only: functions where the closure stops, each with its reason (reviewer-2 MED-1 on 1ec6d6f5). They are
# checked at their call sites or by name; their own callees are not followed.
POOL_STOPS = {
    "v2_pool_mmap": "the pool hook itself: checked below (bound, callees, no svc)",
    "syscall": "generic syscall(): the number is resolved and checked at every call site in the closure",
    "__libc_message_impl": "glibc fatal-message path: maps the message buffer, then the process aborts "
                           "(ABORT-ONLY, checked: see POOL_LIBC_STOPS)",
    "_nl_load_domain": "gettext catalog load: maps the .mo file PROT_READ, MAP_PRIVATE (READ-ONLY, checked: see "
                       "POOL_LIBC_STOPS); mimalloc writes every block, so no object can live there",
}
# The two libc stops, each with a CHECKED reason (reviewer-2 LOW-1 on 54b66500):
#   ABORT-ONLY: reached only through POOL_ABORT, functions that certainly end the process (assert failure,
#     fortify failure, __libc_fatal, std::terminate, abort): the closure that also stops at POOL_ABORT must not
#     reach it;
#   READ-ONLY: every mmap call in it passes a resolved prot of PROT_READ (1): mimalloc writes every block it hands
#     out, so no object can live in such a mapping.
POOL_ABORT = ("__libc_assert_fail", "__fortify_fail", "__libc_fatal", "abort", "__abort_message",
              "_ZSt9terminatev", "_ZSt11__terminatePFvvE", "__clang_call_terminate")
POOL_LIBC_STOPS = {"__libc_message_impl": "abort-only", "_nl_load_domain": "read-only"}


def pool_only(lines, pool_size):
    """D-CT0LAYOUT (3), reviewer-2 LOW-2 and MED-1: mimalloc obtains address space only through the v2_pool_mmap
    hook. lines = objdump -d of the image. Seeds: functions named with 'mi_' or 'unix_mmap'. Closure: every
    function reachable from a seed by a direct bl, b or b.cond to another function, not entering POOL_STOPS.
    Problems: any svc in a seed (mimalloc has none); in ANY function of the closure: a direct call or tail call to mmap/__mmap/__mmap64/mremap/__mremap/
    brk/__brk/sbrk/__sbrk/mprotect/__mprotect/pkey_mprotect (so no closure function can make the read-only stop's
    mapping writable); a svc whose number (svc_numbers) is unresolved or is mmap (222), mremap (216), brk (214),
    mprotect (226) or pkey_mprotect (288); a call to syscall() whose number (w0) is unresolved or forbidden: w0 is known only after
    `mov w0|x0, #imm`, reset by any other write of x0/w0 (the second register of a load pair included), any call
    (bl, blr) and every branch target, and nothing resolves in a function with a `br`. And: v2_pool_mmap missing,
    with a svc, an indirect branch or a callee other than __errno_location, or without pool_size as an immediate;
    unix_mmap_prim_aligned not calling v2_pool_mmap.
    And, per POOL_LIBC_STOPS: an abort-only stop still reachable when the closure also stops at POOL_ABORT; a
    read-only stop with an mmap call whose prot (w2/x2, resolved like w0 above) is not PROT_READ (1).
    Returns (problems, seeds, sorted non-seed closure, resolved syscall()/svc numbers, indirect branches in the
    closure). Indirect calls (blr) are NOT followed: the residual."""
    funcs = parse_funcs(lines)
    callee = lambda x: (re.search(r"<([^>+]+)(\+0x[0-9a-f]+)?>", x) or [None, None])[1]
    M = {f for f in funcs if "mi_" in f or "unix_mmap" in f}
    def closure(stops):
        C, todo = set(M), sorted(M)
        while todo:
            f = todo.pop()
            for a, op, x in funcs[f]:
                if op == "bl" or (BRANCH.match(op) and op.startswith("b")):
                    g = callee(x)
                    if g and g != f and g in funcs and g not in C and g not in stops:
                        C.add(g); todo.append(g)
        return C
    C = closure(POOL_STOPS)
    bad, nums = [], []
    C2 = closure(set(POOL_STOPS) | set(POOL_ABORT))
    def regat(ins, reg, want):
        """[(addr, value or None)] of register reg (0..30) at each bl/b to a function in want; same resolver."""
        targets = {int(m.group(1), 16) for a, op, x in ins if BRANCH.match(op) and op != "bl"
                   for m in [re.search(r"\b([0-9a-f]+) <", x)] if m}
        hasbr = any(op == "br" for _, op, _ in ins); v = None; out = []; names = ("x%d" % reg, "w%d" % reg)
        for a, op, x in ins:
            if a in targets or hasbr: v = None
            ops = [o.strip() for o in x.split(",")] if x else []
            if op in ("bl", "b") and callee(x) in want: out.append((a, v))
            if op in ("bl", "blr"): v = None; continue
            if ops and ops[0] in names:
                v = int(ops[1][1:], 0) if op == "mov" and len(ops) == 2 and re.match(r"^#(0x[0-9a-f]+|\d+)$", ops[1]) else None
            elif op in LOADPAIR and len(ops) > 1 and ops[1] in names: v = None
        return out
    for s, kind in sorted(POOL_LIBC_STOPS.items()):
        if kind == "abort-only":
            for f in sorted(C2):
                if any((op == "bl" or (BRANCH.match(op) and op.startswith("b"))) and callee(x) == s for _, op, x in funcs[f]):
                    bad.append("abort-only stop %s reached from %s on a path that avoids %s" % (s, f, "/".join(POOL_ABORT)))
        elif kind == "read-only":
            sites = regat(funcs.get(s, []), 2, {"mmap", "__mmap", "__mmap64"})
            for a, v in sites:
                if v != 1: bad.append("read-only stop %s: mmap at %x with prot %s, not PROT_READ" % (s, a, v))
            if any(op in ("svc", "blr") for _, op, _ in funcs.get(s, [])) or any(op in ("bl", "b") and callee(x) in ("mremap", "__mremap", "mprotect", "__mprotect") for _, op, x in funcs.get(s, [])):
                bad.append("read-only stop %s has a svc, an indirect call, or an mremap/mprotect call" % s)
    BADC = {"mmap", "__mmap", "__mmap64", "mremap", "__mremap", "brk", "__brk", "sbrk", "__sbrk",
            "mprotect", "__mprotect", "pkey_mprotect"}   # mprotect: reviewer-2 LOW-1 on 882ba16f (read-only stop)
    BADN = (222, 216, 214, 226, 288)                         # mmap, mremap, brk, mprotect, pkey_mprotect
    for f, a, n in svc_numbers(lines):
        if f in M: bad.append("svc in mimalloc function %s at %x" % (f, a)); continue
        if f in C:
            if n is None or n in BADN: bad.append("svc in %s at %x: number %s" % (f, a, n))
            else: nums.append(n)
    for f in sorted(C):
        ins = funcs[f]
        for a, op, x in ins:
            if (op == "bl" or (BRANCH.match(op) and op.startswith("b"))) and callee(x) in BADC:
                bad.append("%s calls %s at %x" % (f, callee(x), a))
        targets = {int(m.group(1), 16) for a, op, x in ins if BRANCH.match(op) and op != "bl"
                   for m in [re.search(r"\b([0-9a-f]+) <", x)] if m}
        hasbr = any(op == "br" for _, op, _ in ins); v = None
        for a, op, x in ins:
            if a in targets or hasbr: v = None
            ops = [o.strip() for o in x.split(",")] if x else []
            if op == "bl":
                if callee(x) == "syscall":
                    if v is None or v in BADN: bad.append("syscall() in %s at %x: number %s" % (f, a, v))
                    else: nums.append(v)
                v = None; continue
            if op == "blr": v = None; continue
            if ops and ops[0] in ("x0", "w0"):
                v = int(ops[1][1:], 0) if op == "mov" and len(ops) == 2 and re.match(r"^#(0x[0-9a-f]+|\d+)$", ops[1]) else None
            elif op in LOADPAIR and len(ops) > 1 and ops[1] in ("x0", "w0"): v = None
    hk = funcs.get("v2_pool_mmap")
    if hk is None: bad.append("no v2_pool_mmap")
    else:
        if any(op in ("svc", "blr", "br") for _, op, _ in hk) or {callee(x) for _, op, x in hk if op in ("bl", "b") and callee(x) != "v2_pool_mmap"} - {"__errno_location"}:
            bad.append("v2_pool_mmap has a svc, an indirect branch or a call other than __errno_location")
        if not any(op == "mov" and re.fullmatch(r"x\d+, #(0x[0-9a-f]+|\d+)", x) and int(x.split("#")[1], 0) == pool_size for _, op, x in hk):
            bad.append("v2_pool_mmap does not carry the pool size as an immediate")
    um = [f for f in M if "unix_mmap_prim_aligned" in f]
    if len(um) != 1 or "v2_pool_mmap" not in {callee(x) for _, op, x in funcs[um[0]] if op == "bl"}:
        bad.append("unix_mmap_prim_aligned does not call v2_pool_mmap")
    nblr = sum(1 for f in C for _, op, _ in funcs[f] if op in ("blr", "br"))
    return bad, sorted(M), sorted(C - M), nums, nblr


def taint_census(funcs, scope, pages, entry=None):
    """S3.4d taint scan as a forward dataflow over each function's CFG (reviewer-2 MED-1 on D-ALLOCOUT),
    with argument escapes (MED-2).

    State per instruction: register -> static address or None (tainted, value unknown); absent = untainted.
    A register becomes tainted when it is formed by `adrp` of a page in `pages` (value known), or by
    add/sub/mov/orr from a tainted register (value kept through add #imm and mov); a writeback addressing
    mode drops its base's value; any other write of a register, the second register of a load pair
    included, untaints it. A call (bl/blr) untaints x0..x18 (caller-saved), except that x0 is tainted
    (value unknown) after a call to a function of `scope` that may return a tainted x0 (a ret with x0
    tainted, or a tail b to such a function); a blr counts as such a call if any function does; iterated to a fixpoint over
    `scope`. Successors: the next instruction (unless b, ret or br) and the target of
    b/b.cond/cbz/cbnz/tbz/tbnz inside the function; a `br` (jump table) flows to EVERY instruction of the
    function. Join: tainted if tainted on any predecessor; value kept only if every predecessor on which it
    is tainted has the same value. Iterated to a fixpoint, so a store reached along any path through a
    tainted base is listed, COMPUTED (None) unless its address is the same on every such path.
    An outline atomic (bl __aarch64_{cas,swp,ldadd,ldclr,ldeor,ldset}N_*) is a store through its pointer
    argument (x2 for cas, else x1), listed with op = the helper's name.
    Returns (stores, escapes): stores = [(fn, addr, op, args, static address or None)]; escapes =
    [(fn, addr, callee, [(register, static value or None)])] for every bl/blr, and every b leaving the
    function, at which an argument register x0..x7 (other than an atomic's pointer) is tainted."""
    X = lambda r: "x" + r[1:] if re.fullmatch(r"[wx]\d+", r) else r
    TOPV = object()
    def join(s1, s2):
        out = dict(s1)
        for r, v in s2.items():
            out[r] = v if r not in out else (out[r] if out[r] == v else None)
        return out
    CALLER_SAVED = ["x%d" % i for i in range(19)]
    def transfer(st, op, args, R):
        st = dict(st)
        if op in ("bl", "blr"):
            callee = args.split("<")[-1].rstrip(">") if "<" in args else None
            for r in CALLER_SAVED: st.pop(r, None)
            if (callee in R) if op == "bl" else bool(R): st["x0"] = None
            return st
        o = [x.strip() for x in re.split(r",(?![^\[]*\])", args)] if args else []
        mm = re.search(r"\[(x\d+|sp)(?:,\s*([^\]]+))?\]", args)
        if mm and re.search(r"\]!|\],\s*#", args) and X(mm.group(1)) in st: st[X(mm.group(1))] = None
        if not o or not o[0] or op.startswith(("st", "cmp", "cmn", "tst", "b", "cb", "tb", "ret", "nop", "prfm")):
            return st
        d = X(o[0])
        if op == "adrp":
            v = int(o[1].split()[0], 16)
            if v in pages: st[d] = v
            else: st.pop(d, None)
            return st
        srcs = [X(s.split()[0]) for s in o[1:] if re.match(r"[xw]\d+", s)]
        if op in ("add", "sub", "mov", "orr") and any(s in st for s in srcs):
            if op == "add" and len(o) == 3 and re.fullmatch(r"#(0x[0-9a-f]+|\d+)", o[2]) and st.get(X(o[1])) is not None:
                st[d] = st[X(o[1])] + int(o[2][1:], 0)
            elif op == "mov" and len(o) == 2 and X(o[1]) in st: st[d] = st[X(o[1])]
            else: st[d] = None
        else:
            st.pop(d, None)
            if op in LOADPAIR and len(o) > 1: st.pop(X(o[1]), None)
        return st
    R = set()
    while True:
        stores, escapes, R2 = [], [], set()
        for fn in sorted(scope):
            s, e, rt = _census_fn(funcs.get(fn, []), fn, transfer, join, R, X, (entry or {}).get(fn, {}))
            stores += s; escapes += e
            if rt: R2.add(fn)
        if R2 <= R: return stores, escapes
        R |= R2


def _census_fn(ins, fn, transfer, join, R, X, start):
    stores, escapes, rets = [], [], False
    if True:
        if not ins: return [], [], False
        idx = {a: i for i, (a, _, _) in enumerate(ins)}
        succ = []
        for i, (a, op, args) in enumerate(ins):
            s = []
            if op == "br": s = list(range(len(ins)))
            elif op != "ret" and op != "b": s = [i + 1] if i + 1 < len(ins) else []
            if BRANCH.match(op) and op != "bl":
                m = re.search(r"\b([0-9a-f]+) <", args)
                if m and int(m.group(1), 16) in idx: s.append(idx[int(m.group(1), 16)])
            succ.append(s)
        IN = [None] * len(ins); IN[0] = dict(start)
        work = [0]
        while work:
            i = work.pop()
            out = transfer(IN[i], ins[i][1], ins[i][2], R)
            for j in succ[i]:
                nj = out if IN[j] is None else join(IN[j], out)
                if nj != IN[j]: IN[j] = nj; work.append(j)
        for i, (a, op, args) in enumerate(ins):
            st = IN[i]
            if st is None: continue      # unreachable from the entry inside the function
            callee = None
            if op in ("bl", "blr"): callee = args.split("<")[-1].rstrip(">") if "<" in args else args
            elif op == "b":
                m = re.search(r"\b([0-9a-f]+) <([^>]+)>", args)
                if m and int(m.group(1), 16) not in idx: callee = m.group(2)
            if op == "ret" and "x0" in st: rets = True
            if callee is not None:
                if op == "b" and callee in R: rets = True       # a tail call returns what its target returns
                m = re.match(r"__aarch64_(cas|swp|ld(add|clr|eor|set))(\d+)_", callee)
                if m:   # outline atomics: a store of N bytes through x1 (swp/ld*) or x2 (cas)
                    p = "x2" if m.group(1) == "cas" else "x1"
                    if p in st: stores.append((fn, a, callee, p, st[p]))
                    regs = sorted(r for r in st if re.fullmatch(r"x[0-7]", r) and r != p)
                else:
                    regs = sorted(r for r in st if re.fullmatch(r"x[0-7]", r))
                if regs: escapes.append((fn, a, callee, [(r, st[r]) for r in regs]))
            mm = re.search(r"\[(x\d+|sp)(?:,\s*([^\]]+))?\]", args)
            if op.startswith("st") and mm and X(mm.group(1)) in st:
                b, rest = X(mm.group(1)), mm.group(2) or ""
                A = (st[b] + (int(rest[1:], 0) if rest.startswith("#") else 0)
                     if st[b] is not None and (rest == "" or re.fullmatch(r"#-?(0x[0-9a-f]+|\d+)", rest)) else None)
                stores.append((fn, a, op, args, A))
    return stores, escapes, rets


def const_states(ins):
    """Constant propagation over one function (reviewer-2 C2 on D-ALLOCOUT): for each instruction, the state
    before it maps a register (x-name) to the frozenset of constants it may hold; a register not in the map
    may hold anything. Defs: mov #imm / movz without shift / mov from wzr|xzr / mov reg (copy) / csel, csinc
    and cset (from both inputs; csinc's second input + 1, cset 0 or 1); any other write, and any call for
    x0..x18, makes it unknown. Same CFG and join (union, unknown absorbing) as taint_census."""
    X = lambda r: "x" + r[1:] if re.fullmatch(r"[wx]\d+", r) else ("zr" if r in ("wzr", "xzr") else r)
    def val(st, r):
        return frozenset([0]) if X(r) == "zr" else st.get(X(r))
    def transfer(st, op, args):
        st = dict(st)
        if op in ("bl", "blr"):
            for i in range(19): st.pop("x%d" % i, None)
            return st
        o = [x.strip() for x in re.split(r",(?![^\[]*\])", args)] if args else []
        if not o or op.startswith(("st", "cmp", "cmn", "tst", "b", "cb", "tb", "ret", "nop", "prfm")): return st
        d = X(o[0]); new = None
        if op in ("mov", "movz") and len(o) == 2 and re.fullmatch(r"#(0x[0-9a-f]+|\d+)", o[1]): new = frozenset([int(o[1][1:], 0)])
        elif op == "mov" and len(o) == 2: new = val(st, o[1])
        elif op == "csel" and len(o) == 4:
            a, b = val(st, o[1]), val(st, o[2]); new = a | b if a is not None and b is not None else None
        elif op == "csinc" and len(o) == 4:
            a, b = val(st, o[1]), val(st, o[2]); new = a | frozenset(x + 1 for x in b) if a is not None and b is not None else None
        elif op == "cset": new = frozenset([0, 1])
        if new is None: st.pop(d, None)
        else: st[d] = new
        if op in LOADPAIR and len(o) > 1: st.pop(X(o[1]), None)
        return st
    def join(s1, s2):
        return {r: s1[r] | s2[r] for r in s1.keys() & s2.keys()}
    idx = {a: i for i, (a, _, _) in enumerate(ins)}
    succ = []
    for i, (a, op, args) in enumerate(ins):
        s = []
        if op == "br": s = list(range(len(ins)))
        elif op not in ("ret", "b"): s = [i + 1] if i + 1 < len(ins) else []
        if BRANCH.match(op) and op != "bl":
            m = re.search(r"\b([0-9a-f]+) <", args)
            if m and int(m.group(1), 16) in idx: s.append(idx[int(m.group(1), 16)])
        succ.append(s)
    IN = [None] * len(ins)
    if not ins: return IN
    IN[0] = {}; work = [0]
    while work:
        i = work.pop()
        out = transfer(IN[i], ins[i][1], ins[i][2])
        for j in succ[i]:
            nj = out if IN[j] is None else join(IN[j], out)
            if nj != IN[j]: IN[j] = nj; work.append(j)
    return IN


def strace_runs(chk):
    """The full-strace runs external.txt lists for chk.row under keys strace1, strace2, ...: [(path, [lines])].
    Each line is 'PID call(args) = ret'; the pid prefix is dropped."""
    ext = [l.split("\t") for l in open(os.path.join(EV, "check", "external.txt"), encoding="utf-8").read().splitlines()
           if l and not l.startswith("#")]
    keys = sorted((e[2] for e in ext if e[1] == chk.row and re.fullmatch(r"strace\d+", e[2])), key=lambda k: int(k[6:]))
    if not keys: chk.fail("external.txt lists no strace runs for %s" % chk.row)
    out = []
    for k in keys:
        p, _, data = external_file(chk, k)
        out.append((p, [re.sub(r"^\d+\s+", "", l) for l in data.decode("utf-8", "replace").splitlines() if l.strip()]))
    return out


def strace_shape(chk, runs):
    """Common shape of the recorded runs: exactly one seccomp(SECCOMP_SET_MODE_FILTER ...) = 0, and after it only
    write(...) and a final exit_group(...). Returns [(pre-seal calls, post-seal calls)]."""
    out = []
    for p, ls in runs:
        s = [i for i, l in enumerate(ls) if l.startswith("seccomp(SECCOMP_SET_MODE_FILTER")]
        if len(s) != 1 or not ls[s[0]].endswith("= 0"): chk.fail("%s: %d seccomp filter installs" % (p, len(s)))
        post = ls[s[0] + 1:]
        if not post or not post[-1].startswith("exit_group(") or any(not l.startswith(("write(", "exit_group(")) for l in post):
            chk.fail("%s: post-seal calls %r" % (p, [l.split("(")[0] for l in post]))
        out.append((ls[:s[0]], post))
    return out


TRUST_RETIRED = {"D-SIGNERLAUNCH": "retired by D-TRUSTVL (burn-3 00:15Z)"}
# R3 conjunct rows not yet machine-covered, each with the piece that closes it (boss D2448). A cited row that is
# uncovered must be here (else FAIL); an entry that is covered now, or no longer cited, prints INFO to drop it.
TRUST_OPEN = {"D-SEALRES": "R3 P8 (root run)", "D-READDESCDISJ": "R3 P9 (root run)",
              # boss D2477 (D2461 P8): R1-THP-PROC (PR_SET_THP_DISABLE at the seal) is cited to its true content, the
              # program half D-R1-THP-SIGNER. The host row keeps only 'the kernel honours MMF_DISABLE_THP for that mm',
              # which is source-only (no host check; host-wide 'never' is the elevated R1-THP). Flagged for Doug.
              "D-R1-THP": "source-only after D2477 (kernel honours PR_SET_THP_DISABLE; R1-THP-PROC now checks D-R1-THP-SIGNER)"}   # D-IMAGEUNMOD: deploy-gate since P1b; D-R1-THP-SIGNER: deploy-gate (R1-THP-PROC) since D2477
# Rows no host or static check can show (boss D2448 R3 P7, plan class 'doc/attestation, no check possible'): named
# here with their basis so they are never silently 'pending'. Reported as class ATTESTED, never as checked.
TRUST_ATTESTED = {"D-EXTDEBUG": "Doug D1702 attestation: no external debugger since cold reset; the nine external-debug "
                                "atoms' reset values are IMPDEF and assumed 0 (not readable from Linux without a "
                                "CoreSight/APB debug reader)"}


def trust_refs(text, self_ids, all_ids=()):
    """Premise ids a row's statement+evidence text cites: D-/M-/R- ids, minus self_ids. A prose wildcard such as
    'D-R1-*' EXPANDS to every id in all_ids with that prefix (reviewer-2 LOW-1 on 4326d5a6), so a new row covered
    only by the wildcard is still required."""
    ids = set(re.findall(r"\b((?:[DM]-[A-Z0-9][A-Z0-9-]*[A-Z0-9])|R-\d+)\b(?!-\*)", text))
    for pre in re.findall(r"\b([DM]-[A-Z0-9][A-Z0-9-]*-)\*", text):
        ids |= {i for i in all_ids if i.startswith(pre)}
    return sorted(ids - set(self_ids))


def trust_cover(refs, kinds, required, gated, open_=None, retired=None):
    """Coverage of the cited conjunct rows (boss D2448 R3 P6). kinds: id -> premises kind; required: C-evidence
    required ids; gated: id -> deploy-gate constraint ids (cited:<id>, required by a profile). Returns
    (bad, info, table) where table = [(id, class)]."""
    open_ = TRUST_OPEN if open_ is None else open_
    retired = TRUST_RETIRED if retired is None else retired
    bad, info, table = [], [], []
    for i in refs:
        if i in retired:
            if i in kinds: bad.append("%s is listed retired but is a premises.tsv row" % i)
            table.append((i, "retired")); continue
        if i not in kinds: bad.append("cites %s, which is not a premises.tsv row" % i); continue
        cls = ("C-evidence" if i in required else "deploy-gate:" + ",".join(gated[i]) if gated.get(i) else
               "model-premise (named, Lean-side)" if kinds[i] == "model-premise" else
               "firmware-premise (attestation)" if kinds[i] == "firmware-premise" else
               "ATTESTED (no check possible): " + TRUST_ATTESTED[i] if i in TRUST_ATTESTED else None)
        if cls is None:
            if i in open_: cls = "OPEN: " + open_[i]
            else: bad.append("conjunct row %s (%s) has no check (not in required.txt, no profile-required cited policy) and is not OPEN" % (i, kinds[i]))
        elif i in open_: info.append("%s is covered now (%s): drop it from TRUST_OPEN" % (i, cls))
        if cls: table.append((i, cls))
    for i in sorted(set(open_) - set(refs)): info.append("TRUST_OPEN lists %s, which the row no longer cites" % i)
    return bad, info, table


def program_sets(root):
    """D2461 P7 (reviewer-2 LOW-2): the program premise sets VALIDATED, {id: (program, row)}, with the rules of
    gates.py program_premises: each sets.tsv sha equals its tools/programs.tsv pin; 10 columns; level 'program';
    no id in two sets. ValueError otherwise, so a standalone run.py or check never reads a stale or unpinned set."""
    t = os.path.join(root, "tools")
    sp = os.path.join(t, "program-premises", "sets.tsv")
    if not os.path.isfile(sp): return {}
    rows = lambda p: [l.split("\t") for l in open(p, encoding="utf-8").read().splitlines()[1:] if l.strip()]
    pins = {r[0]: r[1] for r in rows(os.path.join(t, "programs.tsv")) if len(r) >= 2}
    out = {}
    for s in rows(sp):
        if len(s) != 4 or pins.get(s[0]) != s[1]:
            raise ValueError("program-premises/sets.tsv: %s is not its tools/programs.tsv pin" % "\t".join(s)[:80])
        for r in rows(os.path.join(t, "programs", s[0], "premises.tsv")):
            if len(r) != 10 or r[7] != "program":
                raise ValueError("programs/%s/premises.tsv: %s: %d columns, level %r (want 10, 'program')" % (s[0], r[0], len(r), r[7] if len(r) > 7 else None))
            if r[0] in out:
                raise ValueError("programs/%s/premises.tsv: %s is also in the %s set" % (s[0], r[0], out[r[0]][0]))
            out[r[0]] = (s[0], r)
    return out


def premise_rows(root):
    """{id: row} over tools/premises.tsv and the program premise sets (D2461 P7, boss D2473): a program set row
    (tools/programs/<program>/premises.tsv, the same first 8 columns + tie, relation) counts where premises.tsv
    has no row of that id (during the migration premises.tsv's row stands; gates.py checks that they agree)."""
    t = os.path.join(root, "tools")
    P = {r[0]: r for r in (l.split("\t") for l in open(os.path.join(t, "premises.tsv"), encoding="utf-8").read().splitlines()[1:] if l)}
    for pid, (_prog, r) in program_sets(root).items():
        P.setdefault(pid, r)
    return P


def trust_inputs(root, profile="v1-signer"):
    t = os.path.join(root, "tools")
    P = list(premise_rows(root).values())
    req = {l.strip() for l in open(os.path.join(t, "evidence", "check", "required.txt"), encoding="utf-8")
           if l.strip() and not l.startswith("#")}
    C = [l.split("\t") for l in open(os.path.join(t, "constraints.tsv"), encoding="utf-8").read().splitlines()[1:] if l]
    # only the signer's own profile counts (reviewer-2 LOW-2 on 4326d5a6): a dev/test profile covers no signer conjunct
    prof = {l.split("\t")[1] for l in open(os.path.join(t, "deploy-profiles.tsv"), encoding="utf-8").read().splitlines()[1:]
            if l and l.split("\t")[0] == profile}
    gated = {}
    for c in C:
        if c[6].startswith("cited:") and c[0] in prof: gated.setdefault(c[6][6:], []).append(c[0])
    return {r[0]: r for r in P}, req, gated
_MOVI = re.compile(r"^([xw])([0-8]), #(0x[0-9a-f]+|\d+)$")


def _movi(op, args):
    """`mov xN|wN, #imm` (N <= 8) -> (N, imm), else None."""
    m = _MOVI.match(args.replace("  ", " ")) if op == "mov" else None
    return (int(m.group(2)), int(m.group(3), 0)) if m else None


def mlock_seal(lines, allow):
    """D-R1-MLOCK static (boss D2448 R3 P5; FIXED SHAPES, fail closed: reviewer-2 MED-1/2/3, LOW-1 on b78c8d6c).
    On objdump -d lines of the pinned image, with allow = the post-seal filter's allowlist:
     (a) allow has none of munlock 229, mlockall 230 (mlockall(MCL_FUTURE) alone CLEARS VM_LOCKED on every current
         VMA, mm/mlock.c apply_mlockall_flags), munlockall 231;
     (b) the image has exactly one resolved svc 230 (mlockall) and exactly one resolved svc 277 (seccomp), in the
         same function F, 230 before 277;
     (c) the lock's arguments, by shape: the instructions right before the 230 svc are a run of `mov xN|wN, #imm`
         (N <= 8) only; in it the last x0 move is #0x3 (MCL_CURRENT|MCL_FUTURE, no MCL_ONFAULT) and the last x8
         move is #0xe6, and no branch target lies after either of them (through the svc). Anything else before the
         svc that could set x0 (an svc, a call, a load, a register move) ends the run, so x0 is then unknown: FAIL;
     (d) from the 230 svc to the 277 svc the code is straight line: no branch target, call, b, br or ret; the only
         other svc is prctl 167, whose shape is as in (c) with x0 = #0x26 (PR_SET_NO_NEW_PRIVS) and x8 = #0xa7;
         every svc is followed at once by `cbnz x0, T` with one T for all;
     (e) T is `bl X`, and X is exactly: `mov xN, #imm`* then one svc resolving to 94 (exit_group) then brk or udf:
         straight line, so a failed lock or prctl can only exit, never reach the seal.
    Returns (bad, F, unresolved svc functions)."""
    bad = []
    if allow & {229, 230, 231}: bad.append("post-seal allowlist admits %r (munlock/mlockall/munlockall)" % sorted(allow & {229, 230, 231}))
    sv = svc_numbers(lines)
    unres = sorted({f for f, _, n in sv if n is None})
    s230 = [(f, a) for f, a, n in sv if n == 230]
    s277 = [(f, a) for f, a, n in sv if n == 277]
    if len(s230) != 1 or len(s277) != 1 or s230[0][0] != s277[0][0] or s230[0][1] >= s277[0][1]:
        return bad + ["mlockall svc %r, seccomp svc %r: not one each, in one function, mlockall first" % (s230, s277)], None, unres
    F, a0, a1 = s230[0][0], s230[0][1], s277[0][1]
    HDR = re.compile(r"^([0-9a-f]+) <(.+)>:$"); INS = re.compile(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$")
    funcs, fn = {}, None
    for l in lines:
        m = HDR.match(l)
        if m: fn = m.group(2); funcs.setdefault(fn, []); continue
        m = INS.match(l)
        if m and fn is not None: funcs[fn].append((int(m.group(1), 16), m.group(2), m.group(3).split("//")[0].strip()))
    ins = funcs[F]
    targets = {int(m.group(1), 16) for f in funcs.values() for _, op, args in f if BRANCH.match(op)
               for m in [re.search(r"\b([0-9a-f]+) <", args)] if m}

    def shape(k, x0want, x8want, what):
        """ins[k] is an svc: the maximal run of mov-immediates right before it must set x0 = x0want and
        x8 = x8want, with no branch target after either move (through the svc)."""
        j = k
        while j > 0 and _movi(ins[j - 1][1], ins[j - 1][2]): j -= 1
        run_ = [(ins[q][0], _movi(ins[q][1], ins[q][2])) for q in range(j, k)]
        for reg, want in ((0, x0want), (8, x8want)):
            last = [q for q, (a, mv) in enumerate(run_) if mv[0] == reg]
            if not last or run_[last[-1]][1][1] != want:
                bad.append("%s at %x: x%d is %s, not #%#x by a mov right before (fixed shape)" % (
                    what, ins[k][0], reg, "#%#x" % run_[last[-1]][1][1] if last else "unknown", want)); continue
            if any(a in targets for a, _ in run_[last[-1] + 1:]) or ins[k][0] in targets:
                bad.append("%s at %x: a branch target after the x%d move" % (what, ins[k][0], reg))

    ix = [k for k, (a, _, _) in enumerate(ins) if a == a0][0]
    shape(ix, 0x3, 0xe6, "mlockall")
    T, k = set(), ix
    while True:
        a, op, args = ins[k]
        if a > a1: break
        if a != a0 and a in targets: bad.append("branch target %x between mlockall and seccomp" % a)
        if op in ("bl", "blr", "br", "ret", "b") or (BRANCH.match(op) and op != "cbnz"):
            bad.append("%s at %x between mlockall and seccomp" % (op, a))
        if op == "svc":
            n = [n for f, s, n in sv if s == a][0]
            if n not in (230, 167, 277): bad.append("svc %r at %x between mlockall and seccomp" % (n, a))
            if n == 167: shape(k, 0x26, 0xa7, "prctl")
            nx = ins[k + 1] if k + 1 < len(ins) else (0, "", "")
            m = re.match(r"x0, ([0-9a-f]+) <", nx[2]) if nx[1] == "cbnz" else None
            if not m: bad.append("svc at %x not followed by cbnz x0" % a)
            else: T.add(int(m.group(1), 16))
        elif op == "cbnz" and not args.startswith("x0,"): bad.append("cbnz on %s at %x" % (args.split(",")[0], a))
        k += 1
    if len(T) != 1:
        bad.append("failure targets %r: not one" % sorted(T))
    else:
        t = [(op, args) for a, op, args in ins if a == min(T)]
        m = re.match(r"[0-9a-f]+ <([^>+]+)>", t[0][1]) if t and t[0][0] == "bl" else None
        if not m or m.group(1) not in funcs: bad.append("failure target %x is %r, not a bl to a function" % (min(T), t))
        else:
            X = m.group(1); xi = funcs[X]
            ops = [op for _, op, _ in xi]
            q = 0
            while q < len(xi) and _movi(xi[q][1], xi[q][2]): q += 1
            xs = [n for f, _, n in sv if f == X]
            if not (len(xi) == q + 2 and ops[q] == "svc" and ops[q + 1] in ("brk", "udf") and xs == [94]):
                bad.append("failure handler %s is %r with svc %r, not mov-immediates, exit_group 94, brk/udf (fixed shape)" % (X, ops, xs))
    return bad, F, unres


NONMAP = {22: "epoll_pwait", 63: "read", 64: "write", 93: "exit", 94: "exit_group", 98: "futex"}   # cannot change a mapping


def nonmap_allow(chk, fx):
    """The post-seal allow-set (@facts:Signer.filterAllow) must be a subset of NONMAP, an allow-list of calls that cannot
    create, remove, remap or re-protect a mapping or open a file (reviewer-2 LOW-1 on D-TLBMAINT-SIGNER). Returns it."""
    allow = {int(x) for x in fx.raw("filterAllow").split(",")}
    if not allow <= set(NONMAP): chk.fail("filterAllow %r admits calls outside the non-mapping list %r" % (sorted(allow), sorted(NONMAP)))
    return allow


def strace_no_mmap(chk):
    """The 10 recorded runs (chk.row's strace1..10 in external.txt): exactly 10, the common shape, and no mmap call."""
    runs = strace_runs(chk)
    if len(runs) != 10: chk.fail("%d strace runs, want exactly 10" % len(runs))
    for (p, ls), _ in zip(runs, strace_shape(chk, runs)):
        bad = [l for l in ls if re.match(r"mmap\(", l)]
        if bad: chk.fail("%s: %r" % (p, bad[:3]))
    return runs


def linuxmap_twin(chk, fx):
    """The dumpable-twin record tools/evidence/linuxmap/linuxmap-*.txt (the file D-LINUXMAP (2) checks), required to be of
    the pinned image (its header names twin*.gdb on pinned signer <sha8> = @facts:Signer.sha8). Its snapshot point is
    the post-seal card entry (reviewer-2 LOW-1): the record must have exactly one 'TWIN post-seal card entry:' line, and
    its pc must be base + @facts:Signer.lessThanBitOff, so a twin re-taken at another point FAILs. Returns
    (vmas, base, entry): vmas [(lo, hi, perms, path, flags)] from its VMA lines, base = the start of the image's
    offset-0 VMA (an image vaddr v is at base + v: PIE, segments at their vaddrs), entry = {pc, x0, x1, x30}."""
    fs = sorted(glob.glob(os.path.join(EV, "linuxmap", "linuxmap-*.txt")))
    if len(fs) != 1: chk.fail("%d twin records" % len(fs))
    t = open(fs[0], encoding="utf-8").read()
    m = re.search(r"twin\d?\.gdb on pinned signer (\w+)", t)
    if not m or m.group(1) != fx.raw("sha8").removeprefix("0x"): chk.fail("twin record is not of the pinned image (%s)" % (m and m.group(1)))
    vm = []
    for l in t.splitlines():
        if not l.startswith("VMA "): continue
        head, fl = l[4:].split("||")
        f = head.split()
        lo, hi = (int(x, 16) for x in f[0].split("-"))
        vm.append((lo, hi, f[1], f[5] if len(f) > 5 else "", fl.split()))
    w = re.search(r"(?m)^WHOLE-PROCESS: (\d+) VMAs", t)
    if not w or int(w.group(1)) != len(vm): chk.fail("twin VMA count")
    zero = [v for v in vm if v[3].endswith(".elf") and int([l for l in t.splitlines() if l.startswith("VMA %x-" % v[0])][0].split()[3], 16) == 0]
    if len(zero) != 1: chk.fail("twin: %d offset-0 image VMAs" % len(zero))
    base = zero[0][0]
    ent = re.findall(r"(?m)^TWIN post-seal card entry: (.*)$", t)
    if len(ent) != 1: chk.fail("twin: %d 'TWIN post-seal card entry' lines, want 1" % len(ent))
    regs = dict((k, int(v, 16)) for k, v in re.findall(r"(\w+)=(0x[0-9a-f]+)", ent[0]))
    if not {"pc", "x0", "x1"} <= set(regs) or regs["pc"] != base + int(fx.raw("lessThanBitOff"), 16):
        chk.fail("twin snapshot is not at card entry: %r (want pc = base + lessThanBitOff)" % ent[0])
    return vm, base, regs


def vma_of(vm, lo, hi):
    """The single VMA that contains [lo, hi), or None."""
    hit = [v for v in vm if v[0] <= lo and hi <= v[1]]
    return hit[0] if len(hit) == 1 else None



def vdso_dump(c):
    """D-VDSO (0): the committed vDSO dump tools/evidence/vdso/vdso-*.so, hashed to the sha256 its scan log records.
    Returns (so, sha256, objdump -d text, [(fn, addr, op, args)])."""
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
    return so, h, dis, ins


def vdso_svc(c, dis, allow):
    """D-VDSO (3): every svc of the dump has x8 resolved, and none is in the post-seal allow-set. Returns the numbers."""
    sv = svc_numbers(dis.splitlines())
    if [s for s in sv if s[2] is None]: c.fail("svc with unresolved x8: %r" % [s[:2] for s in sv if s[2] is None])
    svcs = [n for _, _, n in sv]
    if not svcs or set(svcs) & allow: c.fail("svc numbers %r meet the allowlist %r" % (sorted(set(svcs)), sorted(allow)))
    return svcs


def vdso_reach(c, fx):
    """D-VDSO (4) (Doug D2396): the post-seal closure of the pinned image reaches the vDSO only through the named glibc
    functions. Returns (roots, closure, reach, readers)."""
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
    return roots, cl, reach, readers
