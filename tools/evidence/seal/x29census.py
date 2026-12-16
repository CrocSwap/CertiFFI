#!/usr/bin/env python3
# x29census.py (runtime-arch-790c): every instruction in the pinned ELF whose destination includes x29/w29, classified.
import re, sys, subprocess, collections
dis = subprocess.run(["objdump", "-d", "--no-show-raw-insn", sys.argv[1]], capture_output=True, text=True).stdout
HDR = re.compile(r"^([0-9a-f]+) <(.+)>:$"); INS = re.compile(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$")
fn = None; cls = collections.Counter(); other = []; fnset = collections.defaultdict(set)
for l in dis.splitlines():
    m = HDR.match(l)
    if m: fn = m.group(2); continue
    m = INS.match(l)
    if not m: continue
    a, op, args = m.group(1), m.group(2), m.group(3).split("//")[0].strip()
    ops = [x.strip() for x in re.split(r",(?![^\[]*\])", args)] if args else []
    if not ops: continue
    dests = ops[:2] if op in ("ldp", "ldpsw", "ldnp") else ops[:1]
    if op.startswith(("st", "cmp", "cmn", "tst", "b", "cb", "tb", "prfm", "ret", "br", "blr")): dests = []
    if op.startswith(("stp", "str")) and "!" in args and re.search(r"\[x29", args): dests = ["x29(wb)"]
    if not any(d in ("x29", "w29", "x29(wb)") for d in dests): continue
    if op == "mov" and ops[1] == "sp": k = "mov x29, sp (frame setup)"
    elif op == "add" and ops[1] == "sp": k = "add x29, sp, #imm (frame setup)"
    elif op in ("ldp", "ldr") and re.match(r"\[sp", ops[-1] if op == "ldr" else ops[2]): k = "%s x29 from [sp..] (epilogue restore)" % op
    else: k = "OTHER"; other.append((a, fn, op, args))
    cls[k] += 1; fnset[k].add(fn)
for k, v in sorted(cls.items()): print("X29 %-40s %6d sites in %5d functions" % (k, v, len(fnset[k])))
for a, f, op, args in other: print("X29-OTHER %s %-55s %s %s" % (a, f[:55], op, args))
# appended to x29census.py: frame-record pairing check
funcs = collections.defaultdict(list); fn = None
for l in dis.splitlines():
    m = HDR.match(l)
    if m: fn = m.group(2); continue
    m = INS.match(l)
    if m and fn: funcs[fn].append((m.group(1), m.group(2), m.group(3).split("//")[0].strip()))
def imm(s): return int(s.lstrip("#"), 0)
pair = collections.Counter(); unpaired = []
for f, ins in funcs.items():
    for i, (a, op, args) in enumerate(ins):
        ops = [x.strip() for x in re.split(r",(?![^\[]*\])", args)] if args else []
        if not (len(ops) >= 2 and ops[0] == "x29" and ops[1] == "sp" and op in ("mov", "add")): continue
        target = 0 if op == "mov" else imm(ops[2])
        ok = False; spdelta = 0
        for b, op2, args2 in reversed(ins[max(0, i - 16):i]):
            m2 = re.match(r"x29, x30, \[sp(?:, (#-?(?:0x)?[0-9a-f]+))?\](!?)$", args2)
            if op2 == "stp" and m2:
                off = imm(m2.group(1)) if m2.group(1) else 0
                loc = (0 if m2.group(2) == "!" else off) + spdelta
                ok = (loc == target)
                break
            m3 = re.match(r"sp, sp, (#(?:0x)?[0-9a-f]+)(, lsl #12)?$", args2)
            if op2 in ("sub", "add") and m3:
                v = imm(m3.group(1)) << (12 if m3.group(2) else 0)
                spdelta += v if op2 == "sub" else -v
            m4 = re.search(r"\[sp, (#-?(?:0x)?[0-9a-f]+)\]!", args2)
            if m4: spdelta += -imm(m4.group(1))
        pair[ok] += 1
        if not ok: unpaired.append((a, f, op, args))
print("X29-PAIR frame setups preceded by stp x29,x30 at the address x29 receives: %d paired, %d unpaired" % (pair[True], pair[False]))
for u in unpaired: print("X29-UNPAIRED %s %-55s %s %s" % (u[0], u[1][:55], u[2], u[3]))
