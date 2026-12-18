"""S3.4 closure scan (runtime-premise plan). Usage: closure.py ELF ROOT [ROOT...]
Per root: the static call tree (direct bl/b/b.cond/cbz/tbz edges + adr/adrp+add address-taking of a
function start), every indirect branch site (blr/br) listed, and per function: address, size,
sha256 of its bytes. Then two mechanical checks per function:
  (A) no msr (system-register write) anywhere; every msr is listed.
  (B) AAPCS64 callee-saved restore: abstract interpretation over the function's CFG tracking the
      SP offset from entry, an x29 frame offset, which callee-saved registers (x19..x29, d8..d15)
      still hold their entry value, and which stack slots hold an entry value. At every ret and
      every tail branch out of the function: SP offset 0 and every callee-saved register holds its
      entry value. A callee (bl) is assumed to preserve them; that assumption is discharged by the
      same check on the callee, when it is in the tree (it is, for direct calls).
"""
import re, subprocess, sys, hashlib, bisect, collections, struct

elf = sys.argv[1]; roots = sys.argv[2:]
data = open(elf, "rb").read()
# ELF64 LE program headers: map vaddr -> file offset for PT_LOAD
e_phoff, = struct.unpack_from("<Q", data, 0x20); e_phentsize, e_phnum = struct.unpack_from("<HH", data, 0x36)
loads = []
for i in range(e_phnum):
    o = e_phoff + i * e_phentsize
    p_type, p_flags, p_offset, p_vaddr, _, p_filesz = struct.unpack_from("<IIQQQQ", data, o)
    if p_type == 1: loads.append((p_vaddr, p_offset, p_filesz))
def fbytes(a, n):
    for va, off, sz in loads:
        if va <= a and a + n <= va + sz: return data[off + a - va: off + a - va + n]
    raise ValueError(hex(a))

syms, size = {}, {}
for l in subprocess.run(["nm", "-n", "-S", elf], capture_output=True, text=True).stdout.splitlines():
    p = l.split()
    if len(p) == 4 and p[2] in "tTwW":
        a = int(p[0], 16); syms.setdefault(a, p[3]); size.setdefault(p[3], int(p[1], 16))
addr = {v: k for k, v in syms.items()}
dis = subprocess.run(["objdump", "-d", "--no-show-raw-insn", elf], capture_output=True, text=True).stdout
HDR = re.compile(r"^([0-9a-f]+) <(.+)>:$"); INS = re.compile(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$")
code = collections.defaultdict(list); cur = None
for line in dis.splitlines():
    m = HDR.match(line)
    if m: cur = syms.get(int(m.group(1), 16), m.group(2)); continue
    m = INS.match(line)
    if m and cur: code[cur].append((int(m.group(1), 16), m.group(2), m.group(3).split("//")[0].strip()))

# functions objdump shows as data (.word: mapping symbol $d, e.g. hand-encoded certified strings) are re-decoded raw
import tempfile, os
REDECODED = []
for f in list(code):
    if any(op.startswith(".") for _, op, _ in code[f]) and f in addr and f in size:
        b = fbytes(addr[f], size[f])
        with tempfile.NamedTemporaryFile(delete=False) as tf: tf.write(b)
        out = subprocess.run(["objdump", "-D", "-b", "binary", "-m", "aarch64", "--no-show-raw-insn",
                              f"--adjust-vma={addr[f]:#x}", tf.name], capture_output=True, text=True).stdout
        os.unlink(tf.name)
        new = []
        for line in out.splitlines():
            m = INS.match(line)
            if m: new.append((int(m.group(1), 16), m.group(2), re.sub(r"0x([0-9a-f]+)$", r"\1 <" + f + ">", m.group(3).split("//")[0].strip()) if m.group(2) in ("b", "bl") or m.group(2).startswith(("b.", "cb", "tb")) else m.group(3).split("//")[0].strip()))
        code[f] = new; REDECODED.append(f)

_TGT_RE = re.compile(r"\b([0-9a-f]+) <([^>]+)>"); _TGT = {}
def target(args):   # memoised: a pure function of the operand text
    r = _TGT.get(args, 0)
    if r == 0:
        m = _TGT_RE.search(args)
        r = _TGT[args] = (int(m.group(1), 16), m.group(2)) if m else None
    return r

_EDGES = {}
def edges(f):   # memoised: a pure function of code[f] and syms (neither changes after decoding)
    if f not in _EDGES: _EDGES[f] = _edges(f)
    return _EDGES[f]

def _edges(f):
    out, ind, adrp = set(), [], {}
    for n_, (a, op, args) in enumerate(code[f]):
        t = target(args)
        if op == "br":
            jt = jumptable(code[f], n_)
            if jt is not None and all(code[f][0][0] <= x <= code[f][-1][0] for x in jt): continue
        if op in ("bl", "b") or op.startswith(("b.", "cbz", "cbnz", "tbz", "tbnz")):
            if t and t[0] in syms and syms[t[0]] != f: out.add(syms[t[0]])
            elif t and not (code[f][0][0] <= t[0] <= code[f][-1][0]): out.add(t[1].split("+")[0])
        elif op in ("blr", "br", "blraa", "blrab", "braa", "brab"):
            ind.append((a, op, args))
        elif op == "adr" and t and t[0] in syms: out.add(syms[t[0]])
        elif op == "adrp":
            r, v = [x.strip() for x in args.split(",")[:2]]; adrp[r] = int(v.split()[0], 16)
        elif op == "add" and "#" in args:
            p = [x.strip() for x in args.split(",")]
            if len(p) >= 3 and p[1] in adrp:
                try: x = adrp[p[1]] + int(p[2].lstrip("#").split()[0], 0)
                except ValueError: continue
                if x in syms: out.add(syms[x])
    return out, ind

CS = [f"x{i}" for i in range(19, 30)] + [f"d{i}" for i in range(8, 16)]
def canon(r):
    r = r.strip().lstrip("{").rstrip("}").strip()
    m = re.fullmatch(r"[xw](\d+)", r)
    if m: return f"x{m.group(1)}"
    m = re.fullmatch(r"[bhsdqv](\d+)(\.\w+)?(\[\d+\])?", r)
    if m: return f"d{m.group(1)}"
    return r
NOWRITE = ("str", "stp", "stur", "stnp", "stlr", "stlur", "stllr", "cmp", "cmn", "tst", "ccmp", "ccmn",
           "fcmp", "fcmpe", "fccmp", "fccmpe", "b", "bl", "br", "blr", "ret", "cbz", "cbnz", "tbz", "tbnz",
           "nop", "hint", "dmb", "dsb", "isb", "msr", "prfm", "prfum", "svc", "brk", "udf", "hlt",
           "at", "dc", "ic", "tlbi", "yield", "wfe", "wfi", "sev", "sevl", "bti", "paciasp", "autiasp",
           "pacibsp", "autibsp", "clrex", "csdb", "esb", "sb", "st1", "st2", "st3", "st4", "stadd",
           "staddl", "stset", "stclr", "stsetl", "stclrl", "steor", "steorl", "stsmax", "stumax")
def regs_written(op, args):
    if op in NOWRITE or op.startswith(("b.", "strb", "strh", "sturb", "sturh", "stlrb", "stlrh")): return []
    ops = [x.strip() for x in re.split(r",(?![^\[]*\])(?![^{]*})", args)]
    if not ops or not ops[0]: return []
    if op.startswith(("ldp", "ldnp", "ldxp", "ldaxp", "ldpsw", "casp", "caspa", "caspl", "caspal")):
        return [canon(ops[0]), canon(ops[1])] + (["x?"] if False else [])
    if op.startswith(("ld1", "ld2", "ld3", "ld4")):
        m = re.match(r"\{(.*?)\}", args); return [canon(r) for r in m.group(1).split(",")] if m else []
    return [canon(ops[0])]

MEM = re.compile(r"\[(\w+)(?:,\s*#(-?(?:0x)?[0-9a-f]+))?\](!?)(?:,\s*#(-?(?:0x)?[0-9a-f]+))?")
def imm(s): return int(s, 0) if s else 0

def regdef(ins, i, reg, limit=600):
    """last linear definition of reg before index i: returns (index, op, ops)"""
    for k in range(i - 1, max(-1, i - limit), -1):
        a, op, args = ins[k]
        ops = [x.strip() for x in re.split(r",(?![^\[]*\])", args)]
        if ops and ops[0] in (reg, "w" + reg[1:]) and op not in NOWRITE and not op.startswith(("st", "b.")):
            return k, op, ops
    return None
def jumptable(ins, i):
    """resolve a GCC/clang relative jump table ending at br ins[i]; returns list of target addrs or None"""
    a, op, args = ins[i]; xc = args.strip()
    d = regdef(ins, i, xc, 6)
    if not d or d[1] != "add" or len(d[2]) < 3: return None
    m = re.fullmatch(r"(w\d+),\s*([su])xt([bhw])(?:\s*#(\d+))?", ",".join(d[2][2:]).replace(" ", " "))
    if not m: return None
    wa, sgn, ext, sh = m.group(1), m.group(2), m.group(3), int(m.group(4) or 0)
    db = regdef(ins, d[0], d[2][1], 6)
    if not db or db[1] != "adr": return None
    L = int(db[2][1].split()[0], 16)
    dl = regdef(ins, d[0], "x" + wa[1:], 8)
    if not dl or not dl[1].startswith("ldr"): return None
    mm = re.search(r"\[(x\d+),\s*(w\d+|x\d+)", ",".join(dl[2][1:]))
    if not mm: return None
    xt, wi = mm.group(1), mm.group(2)
    width = {"ldrb": 1, "ldrsb": 1, "ldrh": 2, "ldrsh": 2, "ldr": 4, "ldrsw": 4}.get(dl[1])
    if width is None: return None
    dt = regdef(ins, dl[0], xt)
    if not dt or dt[1] != "add" or not dt[2][2].startswith("#"): return None
    dp = regdef(ins, dt[0], dt[2][1])
    if not dp or dp[1] != "adrp": return None
    base = int(dp[2][1].split()[0], 16) + int(dt[2][2][1:].split()[0], 0)
    cnt = None
    for k in range(dl[0] - 1, max(-1, dl[0] - 200), -1):
        o = [x.strip() for x in ins[k][2].split(",")]
        if ins[k][1] == "cmp" and o[0] in (wi, "w" + wi[1:], "x" + wi[1:]) and o[1].startswith("#"):
            cnt = int(o[1][1:].split()[0], 0) + 1; break
    if cnt is None or cnt > 4096: return None
    raw = fbytes(base, cnt * width); out = []
    for k in range(cnt):
        e = int.from_bytes(raw[k * width:(k + 1) * width], "little", signed=(sgn == "s"))
        out.append(L + (e << sh))
    return out

def check(f):
    JT.pop(f, None)   # jt = this function's resolved jump tables (not accumulated across re-checks)
    ins = code[f]; idx = {a: i for i, (a, _, _) in enumerate(ins)}
    lo, hi = ins[0][0], ins[-1][0]
    init = (0, None, tuple((r, r) for r in CS), ())  # sp_off, x29_off, holds, slots
    states = {0: init}; work = [0]; problems = []; exits = 0
    def join(s, t):
        if s == t: return s
        sp = s[0] if s[0] == t[0] else "TOP"; fp = s[1] if s[1] == t[1] else "TOP"
        hs, ht = dict(s[2]), dict(t[2]); sl, tl = dict(s[3]), dict(t[3])
        return (sp, fp, tuple((r, hs[r] if hs[r] == ht[r] else None) for r in CS),
                tuple(sorted((k, v) for k, v in sl.items() if tl.get(k) == v)))
    seen = 0
    while work:
        i = work.pop(); seen += 1
        if seen > 200000: problems.append("fixpoint did not converge"); break
        sp, fp, holds, slots = states[i]; holds = dict(holds); slots = dict(slots)
        a, op, args = ins[i]; succ = [i + 1] if i + 1 < len(ins) else []
        t = target(args)
        m = MEM.search(args)
        base = m.group(1) if m else None
        if m and base in ("sp", "x29") and (base == "sp" and sp != "TOP" or base == "x29" and isinstance(fp, int)):
            b0 = sp if base == "sp" else fp
            off = b0 + (imm(m.group(2)) if m.group(3) or not m.group(4) else 0)
            rs = [canon(x) for x in re.split(r",", args.split("[")[0]) if x.strip()]
            width = 16 if any(re.fullmatch(r"q\d+", x.strip().lstrip("{").rstrip("}")) for x in args.split("[")[0].split(",")) else (4 if all(re.fullmatch(r"\s*[ws]\d+\s*", x) for x in args.split("[")[0].split(",") if x.strip()) else 8)
            if op.startswith(("st",)) and not op.startswith(("stxr", "stlxr", "stxp", "stlxp")):
                for k, r in enumerate(rs): slots[off + k * width] = holds.get(r) if width == 8 else None
            elif op.startswith(("ld",)):
                for k, r in enumerate(rs):
                    if r in holds: holds[r] = slots.get(off + k * width) if width == 8 else None
            if base == "sp" and (m.group(3) or m.group(4)): sp = sp + imm(m.group(2) if m.group(3) else m.group(4))
            if base == "x29" and (m.group(3) or m.group(4)): problems.append(f"{a:x}: x29 writeback")
        else:
            if m and base == "sp" and (m.group(3) or m.group(4)): sp = "TOP"
            if not op.startswith(("st", "ld")) or op.startswith(("stxr", "stlxr", "stxp", "stlxp")):
                pass
            for r in regs_written(op, args):
                if r in holds: holds[r] = None
            if op.startswith("ld"):
                for r in regs_written(op, args):
                    if r in holds: holds[r] = None
        p = [x.strip() for x in args.split(",")]
        cval = None
        if op in ("sub", "add") and len(p) == 3 and p[0] == "sp" and p[1] == "sp" and re.fullmatch(r"x\d+", p[2]):
            for k in range(i - 1, max(-1, i - 6), -1):  # constant materialised just before (mov xN, #imm)
                q = [x.strip() for x in ins[k][2].split(",")]
                if q[0] == p[2]:
                    if ins[k][1] == "mov" and len(q) == 2 and q[1].startswith("#"): cval = int(q[1][1:].split()[0], 0)
                    break
        if op in ("sub", "add") and len(p) >= 3 and p[0] == "sp" and p[1] == "sp" and (p[2].startswith("#") or cval is not None):
            v = cval if cval is not None else int(p[2][1:].split()[0], 0)
            if len(p) == 4 and p[3].replace(" ", "") == "lsl#12": v <<= 12
            elif len(p) > 3: sp = "TOP"
            sp = sp + (-1 if op == "sub" else 1) * v if sp != "TOP" else "TOP"
        elif p and p[0] == "sp" and op not in ("str", "stp") and not op.startswith(("st", "ld", "cmp", "cmn", "tst")):
            sp = fp if op == "mov" and len(p) == 2 and p[1] == "x29" and isinstance(fp, int) else (
                 fp + (-1 if op == "sub" else 1) * int(p[2][1:].split()[0], 0)
                 if op in ("add", "sub") and len(p) == 3 and p[1] == "x29" and isinstance(fp, int) and p[2].startswith("#") else "TOP")
        if op == "mov" and len(p) == 2 and p[0] == "x29" and p[1] == "sp": fp = sp
        elif op == "add" and len(p) == 3 and p[0] == "x29" and p[1] == "sp" and p[2].startswith("#") and sp != "TOP":
            fp = sp + int(p[2][1:].split()[0], 0)
        elif p and p[0] in ("x29", "w29") and not op.startswith(("st", "cmp", "cmn", "tst")):
            fp = None
        if p and p[0] in ("x29",) and op == "mov" and p[1] == "sp": holds["x29"] = None
        # control flow
        exitpoint = False
        if op == "ret": succ = []; exitpoint = True
        elif op in ("br", "braa", "brab"):
            jt = jumptable(ins, i)
            if jt is not None and all(lo <= x <= hi and x in idx for x in jt):
                succ = sorted({idx[x] for x in jt}); JT[f] = JT.get(f, 0) + 1
            else: succ = []; exitpoint = True
        elif op == "b" and t:
            if lo <= t[0] <= hi and t[0] in idx: succ = [idx[t[0]]]
            else: succ = []; exitpoint = True
        elif (op.startswith("b.") or op.startswith(("cbz", "cbnz", "tbz", "tbnz"))) and t:
            if lo <= t[0] <= hi and t[0] in idx: succ = succ + [idx[t[0]]]
            else: exitpoint = True
        elif op in ("brk", "udf", "hlt"): succ = []
        # check()'s ONLY read of NORETURN: the incremental invalidation in the --prune-noreturn loop re-checks exactly
        # the functions this predicate can change for. A new NORETURN read here must be mirrored there (or use --full-recheck).
        elif op == "bl" and t and t[1].split("+")[0] in NORETURN: succ = []
        if exitpoint:
            exits += 1
            if sp != 0: problems.append(f"{a:x} {op}: sp offset at exit {sp}")
            bad = [r for r in CS if holds.get(r) != r]
            if bad: problems.append(f"{a:x} {op}: not restored {','.join(bad)}")
        st = (sp, fp, tuple((r, holds.get(r)) for r in CS), tuple(sorted(slots.items())))
        for j in succ:
            if j >= len(ins): continue
            n = join(states[j], st) if j in states else st
            if states.get(j) != n: states[j] = n; work.append(j)
    return problems, exits, len(states), len(ins)

JT = {}; DERIVED = set()
NORETURN = {"abort", "lean_internal_panic_out_of_memory", "lean_internal_panic", "_exit", "exit",
            "__stack_chk_fail", "_Exit", "__assert_fail", "_mi_error_message_abort"}

PRUNE = "--prune-noreturn" in roots
FULL = "--full-recheck" in roots   # re-check every function each round (the pre-dc6ee064 behaviour; for equivalence checks)
RESOLVE = "--resolve-indirect" in roots
# address-taken set, part 1: functions whose start is the addend of an R_AARCH64_RELATIVE relocation (whole image)
_rel = subprocess.run(["readelf", "-rW", elf], capture_output=True, text=True).stdout
AT_REL = set()
for l in _rel.splitlines():
    if "R_AARCH64_RELATIVE" in l:
        try: a = int(l.split()[-1], 16)
        except ValueError: continue
        if a in syms: AT_REL.add(syms[a])
N_IREL = sum(1 for l in _rel.splitlines() if "IRELATIVE" in l)
AT_CODE, AT_LIT = set(), set()
for _f, _ins in code.items():
    _pg = {}
    for (_a, _op, _args) in _ins:
        _o = [x.strip() for x in _args.split(",")]
        if _op == "adrp": _pg[_o[0]] = int(_o[1].split()[0], 16)
        elif _op == "adr":
            try: _v = int(_o[1].split()[0], 16)
            except (ValueError, IndexError): continue
            if _v in syms: AT_CODE.add(syms[_v])
        elif _op == "add" and len(_o) == 3 and _o[1] in _pg and _o[2].startswith("#"):
            try: _v = _pg[_o[1]] + int(_o[2][1:].split()[0], 0)
            except ValueError: continue
            if _v in syms: AT_CODE.add(syms[_v])
        elif _op in ("ldr", "ldrsw") and len(_o) == 2 and re.match(r"[0-9a-f]+ <", _o[1]):
            # pc-relative literal load: the 8-byte literal's value (after relocation) may be a code address
            _la = int(_o[1].split()[0], 16)
            _rv = None
            for _l in ():
                pass
            try: _w = int.from_bytes(fbytes(_la, 8), "little")
            except ValueError: continue
            if _w in syms: AT_LIT.add(syms[_w])
_LITREL = {}
for l in _rel.splitlines():
    if "R_AARCH64_RELATIVE" in l:
        try: _LITREL[int(l.split()[0], 16)] = int(l.split()[-1], 16)
        except ValueError: pass
AT_REL |= AT_CODE | AT_LIT
roots = [r for r in roots if not r.startswith("--")]
def closure(root, prune):
    tree, frontier, ind, cut = set(), [root], {}, set()
    at_tree = set()   # address-taken set, part 2: adr/adrp+add targets inside the tree (already direct edges)
    while frontier:
        f = frontier.pop()
        if f in tree: continue
        if prune and f in NORETURN and f != root: cut.add(f); continue
        tree.add(f)
        if f not in code: continue
        out, i = edges(f)
        if i:
            ind[f] = i
            if RESOLVE: out = out | AT_REL   # every indirect site may reach any address-taken function
        frontier += sorted(out - tree)
    return tree, ind, cut
CHK = {}
def chk(f):
    if f not in CHK: CHK[f] = check(f)
    return CHK[f]
NR_ROUNDS = 0
if PRUNE:  # derive noreturn mechanically: a function with no exit point (ret / tail branch / unresolved br) cannot return
    for NR_ROUNDS in range(1, 7):
        before = len(NORETURN); _nr_before = set(NORETURN)
        for root in roots:
            tree, _, _ = closure(root, True)
            for f in sorted(tree):   # deterministic order (str set order is hash-randomised per process)
                if code[f] and f not in NORETURN and chk(f)[1] == 0 and not any(op.startswith(".") for _, op, _ in code[f]):
                    NORETURN.add(f); DERIVED.add(f)
        if FULL: CHK.clear()
        if len(NORETURN) == before: break
        # check(f) reads NORETURN only at `bl` to a noreturn callee: re-check exactly the callers of the newly derived
        # ones (same results as clearing CHK, without re-running every function; boss 22:55Z C-evidence time)
        new = NORETURN - _nr_before
        for f in [f for f in CHK if any(op == "bl" and (t := target(args)) and t[1].split("+")[0] in new for _, op, args in code[f])]:
            del CHK[f]
    else:   # reviewer-2 LOW-1 (857a03fe): a capped-out loop is a truncated noreturn set, not the fixpoint
        sys.exit(f"closure_b: FAIL noreturn derivation did not reach a fixpoint in {NR_ROUNDS} rounds")
print(f"# address-taken set = RELATIVE addends at a function start | adr/adrp+add-formed in code ({len(AT_CODE)}) | pc-relative literal words ({len(AT_LIT)}); R_AARCH64_IRELATIVE relocations: {N_IREL}")
print(f"# address-taken functions total: {len(AT_REL)}; functions in image: {len(code)}; resolve-indirect={RESOLVE}")
print("# re-decoded from raw bytes (objdump showed .word):", REDECODED)
if PRUNE and NR_ROUNDS:
    print(f"# noreturn derivation: fixpoint after {NR_ROUNDS} rounds; derived: {len(DERIVED)}")
for root in roots:
    tree, ind, cut = closure(root, PRUNE)
    print(f"## root {root}: {len(tree)} functions" + (f"; pruned at noreturn: {sorted(cut)} (mechanically derived, no exit point: {sorted(cut & DERIVED)})" if PRUNE else ""))
    allb = b""
    for f in sorted(tree, key=lambda x: addr.get(x, 0)):
        if f not in addr or not code[f]: print(f"  {f}: NO CODE (symbol {addr.get(f)})"); continue
        b = fbytes(addr[f], size[f]); allb += b
        msr = [f"{a:x}: {op} {args}" for a, op, args in code[f] if op == "msr"]
        svc = sum(1 for _, op, _ in code[f] if op == "svc")
        pr, ex, reach, n = chk(f)
        print(f"  {addr[f]:#08x} {size[f]:#6x} {hashlib.sha256(b).hexdigest()} {f}"
              f" | msr={len(msr)} svc={svc} indirect={len(ind.get(f, []))} exits={ex} reach={reach}/{n}"
              f" jt={JT.get(f, 0)} | callee-saved {'OK' if not pr else 'FAIL'}")
        for x in msr: print(f"      MSR {x}")
        for x in pr[:6]: print(f"      CS {x}")
        for x in ind.get(f, [])[:8]: print(f"      IND {x[0]:x}: {x[1]} {x[2]}")
    print(f"  tree-sha256 (concatenated function bytes in address order): {hashlib.sha256(allb).hexdigest()}")
