#!/usr/bin/env python3
# hdrcheck.py (runtime-arch-790c): every lean_alloc_small_object_core site of size 40 (Scalar/Words) or 88 (FE) in the
# signer Lean code writes the object header word at +4 from a 16-bit ldrh of [obj+4] (m_cs_sz, set by the allocator),
# i.e. with m_other = 0 (num_objs) and m_tag = 0, before the next call/return. Prints per-size counts and any exception.
import re, sys, collections, subprocess
dis = subprocess.run(["objdump", "-d", "--no-show-raw-insn", sys.argv[1]], capture_output=True, text=True).stdout
HDR = re.compile(r"^([0-9a-f]+) <(.+)>:$"); INS = re.compile(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$")
funcs = {}; cur = None
for l in dis.splitlines():
    m = HDR.match(l)
    if m: cur = m.group(2); funcs[cur] = []; continue
    m = INS.match(l)
    if m and cur: funcs[cur].append((int(m.group(1), 16), m.group(2), m.group(3).split("//")[0].strip()))
res = collections.Counter(); odd = []
for f, ins in funcs.items():
    if not f.startswith(("lp_secp256k1", "secp_lean", "_init_lp_secp256k1")): continue
    for i, (a, op, args) in enumerate(ins):
        if not (op == "bl" and "<lean_alloc_small_object_core>" in args): continue
        size = None
        for j in range(i - 1, max(i - 16, -1), -1):
            if ins[j][1] == "mov" and re.match(r"w0, #(0x[0-9a-f]+|\d+)$", ins[j][2]): size = int(ins[j][2].split("#")[1], 0); break
            if ins[j][1] == "bl": break
        if size not in (40, 88): continue
        objregs = {"x0"}; ldrh_regs = set(); ok = False
        for b, op2, args2 in ins[i + 1:i + 120]:
            if op2 in ("bl", "blr", "ret", "br") or (op2 == "b" and "<" in args2): break
            m = re.match(r"(x\d+), (x\d+)$", args2)
            if op2 == "mov" and m and m.group(2) in objregs: objregs.add(m.group(1))
            m = re.match(r"(w\d+), \[(x\d+), #4\]$", args2)
            if op2 == "ldrh" and m and m.group(2) in objregs: ldrh_regs.add(m.group(1))
            m = re.match(r"(w\d+), (w\d+), \[(x\d+)\]$", args2)
            if op2 == "stp" and m and m.group(3) in objregs and m.group(2) in ldrh_regs: ok = True; break
        res[(size, ok)] += 1
        if not ok: odd.append((f, hex(a), size))
for (s, ok), v in sorted((k, v) for k, v in res.items() if k[0] != "size"): print("ALLOC size=%d header(other=0,tag=0)-written=%s count=%d" % (s, ok, v))
for o in odd: print("EXCEPTION", o)
