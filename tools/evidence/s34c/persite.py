"""S3.4c: per-site resolution of indirect branches (blr/br) found by closure.py. Usage:
  persite.py ELF ROOT [ROOT...]
For each indirect site in the (pruned, direct) closure of each root, the operand register is traced
backwards (linear order inside the function, nearest previous definition; the chain is printed so a
reviewer can check the path) through:
  adrp+add / adr (static function)  -> resolved
  mov / csel / csinv                -> union of operands
  load from a global (adrp page + off, or adrp+add base): every store to that address in the image
                                    (adrp/adrp+add forms) plus its initial value (RELATIVE addend, or 0
                                    for no relocation = NULL), each stored register traced in its storer
  load from the frame ([x29|sp, #o]): the nearest earlier store to the same slot in the function
  an argument register x0-x7 with no definition: every direct caller's value at its bl site
Anything else FAILS CLOSED with the reason. A NULL target means the site is reached only if the
pointer is non-null (the guard is shown in the chain); NULL contributes no callee.
"""
import re, subprocess, sys, importlib.util, collections
spec = importlib.util.spec_from_file_location("cl", sys.argv[0].replace("persite.py", "closure.py"))
sys.argv = [sys.argv[0]] + sys.argv[1:] + ["--prune-noreturn"]
roots = [r for r in sys.argv[2:] if not r.startswith("--")]
import io, contextlib
buf = io.StringIO()
cl = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(buf):
    spec.loader.exec_module(cl)          # runs closure.py (S3.4) silently; reuse its parsed image
code, syms, addr, fbytes = cl.code, cl.syms, cl.addr, cl.fbytes
rel = subprocess.run(["readelf", "-rW", cl.elf], capture_output=True, text=True).stdout
RELOC = {}
for l in rel.splitlines():
    if "R_AARCH64_RELATIVE" in l:
        p = l.split(); RELOC[int(p[0], 16)] = int(p[-1], 16)
def ops_of(args): return [x.strip() for x in re.split(r",(?![^\[]*\])", args)]
def X(r): return "x" + r[1:] if re.fullmatch(r"[wx]\d+", r) else r
# callers: function -> list of (caller, index of bl)
CALLERS = collections.defaultdict(list)
for f, ins in code.items():
    for i, (a, op, args) in enumerate(ins):
        if op in ("bl", "b"):
            t = cl.target(args)
            if t and t[0] in syms and syms[t[0]] != f: CALLERS[syms[t[0]]].append((f, i))
# functions whose address is taken anywhere: RELATIVE addend, or adr / adrp+add in any function
TAKEN = {syms[v] for v in RELOC.values() if v in syms}
for f, ins in code.items():
    pg = {}
    for (a, op, args) in ins:
        o = ops_of(args)
        if op == "adrp": pg[o[0]] = int(o[1].split()[0], 16)
        elif op == "adr":
            try: v = int(o[1].split()[0], 16)
            except ValueError: continue
            if v in syms: TAKEN.add(syms[v])
        elif op == "add" and len(o) == 3 and o[1] in pg and o[2].startswith("#"):
            try: v = pg[o[1]] + int(o[2][1:].split()[0], 0)
            except ValueError: continue
            if v in syms: TAKEN.add(syms[v])
def dead(f): return not CALLERS.get(f) and f not in TAKEN
# store census per absolute address (adrp page + off / adrp+add base + off)
STORES = collections.defaultdict(list)
for f, ins in code.items():
    pg = {}
    for i, (a, op, args) in enumerate(ins):
        o = ops_of(args)
        if op == "adrp": pg[o[0]] = int(o[1].split()[0], 16); continue
        if op == "add" and len(o) == 3 and o[1] in pg and o[2].startswith("#"):
            try: pg[o[0]] = pg[o[1]] + int(o[2][1:].split()[0], 0)
            except ValueError: pg.pop(o[0], None)
            continue
        m = re.search(r"\[(x\d+)(?:,\s*#(-?(?:0x)?[0-9a-f]+))?\]", args)
        if m and op.startswith("st") and m.group(1) in pg:
            A = pg[m.group(1)] + (int(m.group(2), 0) if m.group(2) else 0)
            regs = [X(r) for r in o[:2 if op.startswith("stp") else 1]]
            for k, r in enumerate(regs): STORES[A + 8 * k].append((f, i, r))
        if o and o[0] and not op.startswith(("st", "cmp", "cmn", "tst", "b", "cb", "tb", "ret")):
            pg.pop(X(o[0]), None); pg.pop(o[0], None)

PREDS = {}
def preds(f):
    if f in PREDS: return PREDS[f]
    ins = code[f]; idx = {a: n for n, (a, _, _) in enumerate(ins)}; lo, hi = ins[0][0], ins[-1][0]
    P = collections.defaultdict(set)
    for n, (a, op, args) in enumerate(ins):
        t = cl.target(args); succ = []
        if op == "ret" or op in ("br", "braa", "brab"):
            jt = cl.jumptable(ins, n) if op == "br" else None
            if jt and all(x in idx for x in jt): succ = [idx[x] for x in jt]
        elif op == "b":
            if t and t[0] in idx: succ = [idx[t[0]]]
        elif op.startswith("b.") or op.startswith(("cbz", "cbnz", "tbz", "tbnz")):
            succ = [n + 1] + ([idx[t[0]]] if t and t[0] in idx else [])
        elif op in ("brk", "udf", "hlt"): succ = []
        elif op == "bl" and t and t[1].split("+")[0] in cl.NORETURN: succ = []
        else: succ = [n + 1]
        for j in succ:
            if j < len(ins): P[j].add(n)
    PREDS[f] = P; return P

def isdef(ins, k, reg):
    a, op, args = ins[k]; o = ops_of(args)
    if op in ("bl", "blr"):
        return ("CALL-CLOBBER", o) if reg in [f"x{j}" for j in range(19)] + ["x30"] else None
    if not o or op.startswith(("st", "cmp", "cmn", "tst", "b.", "cb", "tb", "prfm")) or op in ("b", "br", "ret", "nop"): return None
    dsts = [X(o[0])] + ([X(o[1])] if op.startswith("ldp") else [])
    return (op, o) if reg in dsts else None

def prevdefs(f, i, reg):
    """reaching definitions of reg at instruction i over the CFG: list of (k, op, ops); ENTRY if a path reaches entry"""
    ins = code[f]; P = preds(f); out = []; seen = set(); work = list(P.get(i, ()))
    if i == 0: return [("ENTRY",)]
    while work:
        k = work.pop()
        if k in seen: continue
        seen.add(k)
        d = isdef(ins, k, reg)
        if d: out.append((k, d[0], d[1])); continue
        if k == 0: out.append(("ENTRY",)); continue
        work.extend(P.get(k, ()))
    return out

def prevdef(ins, i, reg):
    """single reaching definition (used for short local chains: adrp/add pairs); None if not unique"""
    f = INS2F[id(ins)]
    ds = prevdefs(f, i, reg)
    if len(ds) == 1 and ds[0][0] != "ENTRY": return ds[0]
    return None
INS2F = {id(v): k for k, v in code.items()}

def resolve(f, i, reg, depth, chain, seen):
    """returns (set of targets as names or 'NULL', list of failure reasons)"""
    key = (f, i, reg)
    if key in seen or depth > 6: return set(), [f"depth/cycle at {f}:{reg}"]
    seen = seen | {key}
    ins = code[f]
    if reg == "xzr": return {"NULL"}, []
    ds = prevdefs(f, i, reg)
    if len(ds) > 1:
        T, F = set(), []
        for d in ds:
            t, fl = resolve_def(f, i, reg, d, depth, chain, seen); T |= t; F += fl
        return T, F
    return resolve_def(f, i, reg, ds[0] if ds else ("ENTRY",), depth, chain, seen)

def resolve_def(f, i, reg, d, depth, chain, seen):
    ins = code[f]
    if d[0] == "ENTRY": d = None
    if d is None:
        if re.fullmatch(r"x[0-7]", reg):
            cs = CALLERS.get(f, [])
            if not cs and f not in TAKEN:
                chain.append(f"  {f}: never called directly and its address is never taken -> unreachable, contributes nothing")
                return set(), []
            if not cs: return set(), [f"{f}: {reg} is an argument and {f} is only reached through its address (address-taken)"]
            T, F = set(), []
            for (c, k) in cs:
                chain.append(f"  arg {reg} of {f} <- caller {c} @ {code[c][k][0]:#x}")
                t, fl = resolve(c, k, reg, depth + 1, chain, seen); T |= t; F += fl
            return T, F
        return set(), [f"{f}: no definition of {reg} found"]
    k, op, o = d
    a = ins[k][0]
    chain.append(f"  {f} {a:#x}: {op} {', '.join(o)}")
    if op == "CALL-CLOBBER": return set(), [f"{f} {a:#x}: {reg} is a call's return value / clobbered"]
    if op == "adr":
        v = int(o[1].split()[0], 16); return ({syms[v]} if v in syms else set()), ([] if v in syms else [f"adr to non-function {v:#x}"])
    if op == "add" and len(o) == 3 and o[2].startswith("#"):
        dd = prevdef(ins, k, X(o[1]))
        if dd and dd[1] == "adrp":
            v = int(dd[2][1].split()[0], 16) + int(o[2][1:].split()[0], 0)
            chain.append(f"  {f} {ins[dd[0]][0]:#x}: adrp {', '.join(dd[2])}")
            if v in syms: return {syms[v]}, []
            return set(), [f"{f} {a:#x}: address {v:#x} is not a function start"]
        return set(), [f"{f} {a:#x}: add of non-static base"]
    if op in ("mov",) and len(o) == 2 and re.fullmatch(r"[xw]\d+|xzr", o[1]):
        return resolve(f, k, X(o[1]), depth, chain, seen)
    if op in ("csel", "csinv", "csinc") and len(o) >= 3:
        T, F = set(), []
        for r in (o[1], o[2]):
            if op != "csel" and r == o[2]: F.append(f"{f} {a:#x}: {op} second operand is computed"); continue
            t, fl = resolve(f, k, X(r), depth, chain, seen); T |= t; F += fl
        return T, F
    if op.startswith(("ldr", "ldar", "ldur", "ldp")):
        m = re.search(r"\[(x\d+|sp)(?:,\s*#(-?(?:0x)?[0-9a-f]+))?\](!?)", ",".join(o[1:]))
        if not m: return set(), [f"{f} {a:#x}: load with register offset"]
        base, off = m.group(1), int(m.group(2), 0) if m.group(2) else 0
        if op.startswith("ldp") and X(o[1]) == reg: off += 8
        if base in ("x29", "sp"):
            # nearest earlier store to the same frame slot (same base register)
            for j in range(k - 1, max(-1, k - 300), -1):
                aj, opj, argsj = ins[j]
                mj = re.search(r"\[(x29|sp)(?:,\s*#(-?(?:0x)?[0-9a-f]+))?\]", argsj)
                if opj.startswith("st") and mj and mj.group(1) == base:
                    oj = ops_of(argsj); offj = int(mj.group(2), 0) if mj.group(2) else 0
                    regs = [X(r) for r in oj[:2 if opj.startswith("stp") else 1]]
                    for q, r in enumerate(regs):
                        if offj + 8 * q == off:
                            chain.append(f"  {f} {aj:#x}: {opj} {argsj}  (frame slot)")
                            return resolve(f, j, r, depth, chain, seen)
            return set(), [f"{f} {a:#x}: frame slot [{base},#{off}] has no earlier store in linear order"]
        dd = prevdef(ins, k, base)
        G = None
        if dd and dd[1] == "adrp": G = int(dd[2][1].split()[0], 16) + off
        elif dd and dd[1] == "add" and len(dd[2]) == 3 and dd[2][2].startswith("#"):
            d2 = prevdef(ins, dd[0], X(dd[2][1]))
            if d2 and d2[1] == "adrp": G = int(d2[2][1].split()[0], 16) + int(dd[2][2][1:].split()[0], 0) + off
        elif dd and dd[1].startswith("ldr") and dd[1] != "ldp":
            m2 = re.search(r"\[(x\d+)(?:,\s*#(-?(?:0x)?[0-9a-f]+))?\]", ",".join(dd[2][1:]))
            if m2:
                d3 = prevdef(ins, dd[0], m2.group(1))
                if d3 and d3[1] == "adrp":
                    W = int(d3[2][1].split()[0], 16) + (int(m2.group(2), 0) if m2.group(2) else 0)
                    if W in RELOC:
                        chain.append(f"  GOT word {W:#x} -> global {RELOC[W]:#x}")
                        G = RELOC[W] + off
        if G is None:
            return set(), [f"{f} {a:#x}: pointer loaded from [{base},#{off}] (struct field / non-static base)"]
        nm = syms.get(G) or ""
        init = RELOC.get(G)
        chain.append(f"  global {G:#x}: initial {'RELATIVE ' + hex(init) if init is not None else '0 (no relocation)'}; {len(STORES[G])} store site(s)")
        T, F = set(), []
        if init is None: T.add("NULL")
        elif init in syms: T.add(syms[init])
        else:
            # a GOT-style word: the load yields an ADDRESS (of a data object), whose content is then loaded
            F.append(f"global {G:#x} holds data address {init:#x} (indirection; not followed)")
        for (sf, si, sr) in STORES[G]:
            chain.append(f"  store to {G:#x} in {sf} @ {code[sf][si][0]:#x} from {sr}")
            if sr == "xzr": T.add("NULL"); continue
            t, fl = resolve(sf, si, sr, depth + 1, chain, seen); T |= t; F += fl
        return T, F
    return set(), [f"{f} {a:#x}: {op} computes the target"]

for root in roots:
    tree, ind, cut = cl.closure(root, True)
    print(f"## root {root}: {sum(len(v) for v in ind.values())} indirect sites in {len(ind)} functions")
    allT = set(); nfail = 0
    for f in sorted(ind, key=lambda x: addr.get(x, 0)):
        idx = {a: n for n, (a, _, _) in enumerate(code[f])}
        for (a, op, args) in ind[f]:
            chain = []
            T, F = resolve(f, idx[a], args.strip().split()[0], 0, chain, frozenset())
            status = "RESOLVED" if not F else "FAIL-CLOSED"
            nfail += bool(F); allT |= T
            print(f"- {a:#x} {op} {args} in {f}: {status}; targets {sorted(T)}")
            for c in chain[:14]: print("   " + c)
            for x in F[:4]: print("   WHY: " + x)
    print(f"# {root}: {nfail} sites fail closed; union of resolved targets: {sorted(allT)}")
