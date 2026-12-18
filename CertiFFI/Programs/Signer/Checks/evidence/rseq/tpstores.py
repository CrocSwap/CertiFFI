#!/usr/bin/env python3
# tpstores.py (runtime-arch-790c): census of stores into the rseq area [tp-32, tp) of the pinned signer
# (__rseq_offset = -32, __rseq_size = 32, measured). For every 'mrs xN, tpidr_el0', follow xN (and plain register copies)
# for up to 40 instructions within the function (stopping at a call/return/redefinition) and report any store whose
# address range intersects [xN-32, xN), including via 'sub/add xM, xN, #k' derived pointers.
import re, sys, subprocess, collections
dis = subprocess.run(["objdump", "-d", "--no-show-raw-insn", sys.argv[1]], capture_output=True, text=True).stdout
HDR = re.compile(r"^([0-9a-f]+) <(.+)>:$"); INS = re.compile(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$")
funcs = collections.defaultdict(list); fn = None
for l in dis.splitlines():
    m = HDR.match(l)
    if m: fn = m.group(2); continue
    m = INS.match(l)
    if m and fn: funcs[fn].append((m.group(1), m.group(2), m.group(3).split("//")[0].strip()))
SZ = {"str": None, "strb": 1, "strh": 2, "stur": None, "sturb": 1, "sturh": 2, "stp": None, "stlr": None, "stlrb": 1, "stlrh": 2, "stxr": None, "stlxr": None, "stnp": None}
def width(op, args):
    if SZ.get(op): return SZ[op]
    r = args.split(",")[0].strip() if not op.startswith(("stxr", "stlxr")) else args.split(",")[1].strip()
    w = 8 if r.startswith(("x", "d")) else 16 if r.startswith("q") else 4
    return 2 * w if op in ("stp", "stnp") else w
sites = 0; hits = []
for f, ins in funcs.items():
    for i, (a, op, args) in enumerate(ins):
        m = re.match(r"(x\d+), tpidr_el0$", args)
        if op != "mrs" or not m: continue
        sites += 1; regs = {m.group(1): 0}
        for b, op2, args2 in ins[i + 1:i + 41]:
            if op2 in ("bl", "blr", "ret", "br") or (op2 == "b" and "<" in args2): break
            ops = [x.strip() for x in re.split(r",(?![^\[]*\])", args2)] if args2 else []
            if op2 in SZ or op2.startswith(("st",)) and op2 in SZ:
                mem = [o for o in ops if o.startswith("[")]
                if mem:
                    mm = re.match(r"\[(x\d+|sp)(?:, #(-?(?:0x)?[0-9a-f]+))?\]", mem[0])
                    if mm and mm.group(1) in regs:
                        off = regs[mm.group(1)] + (int(mm.group(2), 0) if mm.group(2) else 0); w = width(op2, args2)
                        if off < 0 and off + w > -32: hits.append((f, b, op2, args2, off, w))
            if ops and re.match(r"[xw]\d+$", ops[0]):
                d = "x" + ops[0][1:]
                if op2 == "mov" and len(ops) == 2 and ops[1] in regs: regs[d] = regs[ops[1]]; continue
                mm = re.match(r"#((?:0x)?[0-9a-f]+)$", ops[2]) if len(ops) == 3 else None
                if op2 in ("add", "sub") and len(ops) == 3 and ops[1] in regs and mm:
                    regs[d] = regs[ops[1]] + (int(mm.group(1), 0) * (1 if op2 == "add" else -1)); continue
                if d in regs and not op2.startswith(("st", "cmp", "cmn", "tst", "cb", "tb", "prfm")): del regs[d]
print("TP mrs tpidr_el0 sites followed: %d; stores into [tp-32, tp): %d" % (sites, len(hits)))
for h in hits: print("TP-STORE %-50s %s %s %s  (tp%+d, %d B)" % (h[0][:50], h[1], h[2], h[3], h[4], h[5]))
