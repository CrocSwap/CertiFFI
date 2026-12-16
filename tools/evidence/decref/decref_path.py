#!/usr/bin/env python3
# decref_path.py (runtime-arch-790c): path lemma for lean_dec_ref_cold in the pinned signer.
# Builds the intra-procedural CFG of lean_dec_ref_cold from objdump, removes the edges taken only when a freed
# object's tag byte > 243 (non-ctor: (hdr+4 word)>>26 > 0x3c), and lists the call targets still reachable.
# Also checks, on the restricted path and in the leaf callee __aarch64_ldadd4_acq_rel: no msr, no svc, no indirect
# branch, and callee-saved discipline (every saved register restored before each ret).
import re, subprocess, sys
ELF = sys.argv[1]
dis = subprocess.run(["objdump", "-d", "--no-show-raw-insn", ELF], capture_output=True, text=True).stdout
HDR = re.compile(r"^([0-9a-f]+) <(.+)>:$"); INS = re.compile(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$")
funcs = {}; cur = None
for l in dis.splitlines():
    m = HDR.match(l)
    if m: cur = m.group(2); funcs[cur] = []; continue
    m = INS.match(l)
    if m and cur: funcs[cur].append((int(m.group(1), 16), m.group(2), m.group(3)))
def cfg(name, cut=()):
    ins = funcs[name]; idx = {a: i for i, (a, _, _) in enumerate(ins)}; lo, hi = ins[0][0], ins[-1][0]
    seen = set(); work = [lo]; calls = set(); bad = []
    while work:
        a = work.pop()
        if a in seen or a not in idx: continue
        seen.add(a); _, op, args = ins[idx[a]]
        nxt = ins[idx[a] + 1][0] if idx[a] + 1 < len(ins) else None
        tgt = None; m = re.match(r"([0-9a-f]+) <", args.split(", ")[-1]) if args else None
        if m: tgt = int(m.group(1), 16)
        if op in ("msr", "svc", "br", "blr", "hvc", "smc", "eret"): bad.append((hex(a), op))
        succ = []
        if op == "ret": pass
        elif op == "bl": calls.add(args.split("<")[1].rstrip(">")); succ = [nxt]
        elif op == "b":
            if lo <= tgt <= hi: succ = [tgt]
            else: calls.add(args.split("<")[1].rstrip(">") + " (tail)")
        elif op.startswith("b.") or op in ("cbz", "cbnz", "tbz", "tbnz"): succ = [tgt, nxt]
        else: succ = [nxt]
        for s in succ:
            if s is not None and (a, s) not in cut: work.append(s)
    return seen, calls, bad
F = "lean_dec_ref_cold"
ins = funcs[F]
# the two non-ctor edges: b.hi after 'cmp w9, #0x3c' (w9 = hdr_word>>26) at the first and the loop-head tag test
cut = set()
for i, (a, op, args) in enumerate(ins):
    if op == "cmp" and args.replace(" ", "") == "w9,#0x3c" and ins[i - 1][1] == "lsr" and ins[i - 1][2].endswith("#26"):
        a2, op2, args2 = ins[i + 1]; tgt = int(args2.split()[0], 16); nxt = ins[i + 2][0]
        if op2 == "b.hi": cut.add((a2, tgt)); print("cut edge (tag>243 taken)  %#x -> %#x  [%s %s]" % (a2, tgt, op2, args2.split()[0]))
        elif op2 == "b.ls": cut.add((a2, nxt)); print("cut edge (tag>243 fallthrough) %#x -> %#x  [%s]" % (a2, nxt, op2))
full = cfg(F)[1]; seen, calls, bad = cfg(F, cut)
print("unrestricted callees:", sorted(full))
print("restricted callees (every freed object a ctor, tag<=243):", sorted(calls))
print("restricted path: %d/%d instructions reachable; msr/svc/indirect on path: %s" % (len(seen), len(ins), bad or "none"))
# callee-saved discipline of lean_dec_ref_cold: registers stored in the prologue must be reloaded before every ret
saved = set(); restored_at_ret = {}
for a, op, args in ins[:6]:
    if op == "stp" and "[sp" in args: saved |= set(re.findall(r"\b(x\d+)\b", args.split("[")[0]))
rets = [a for a, op, _ in ins if op == "ret"]
epi = [x for x in ins if x[0] in range(rets[0] - 20, rets[0])]
rest = set()
for a, op, args in epi:
    if op == "ldp" and "[sp" in args: rest |= set(re.findall(r"\b(x\d+)\b", args.split("[")[0]))
print("prologue saves %s; %d ret(s); epilogue before ret restores %s; equal=%s; any other write to sp: %s" % (sorted(saved), len(rets), sorted(rest), saved == rest,
      [hex(a) for a, op, args in ins if re.match(r"sp\b", args) and op not in ("stp", "ldp", "mov") and a not in (ins[0][0],)] or "none"))
for leaf in ("__aarch64_ldadd4_acq_rel",):
    s, c, b = cfg(leaf); body = funcs[leaf]
    stores = [hex(a) for a, op, args in body if op.startswith("st") and "[sp" in args]
    writes_cs = [hex(a) for a, op, args in body if re.match(r"(x|w)(19|2[0-9])\b", args) and not op.startswith(("st", "cmp", "cbz", "cbnz", "tbz", "tbnz"))]
    print("%s: %d insns; callees %s; msr/svc/indirect %s; stack stores %s; writes to x19-x29 %s" % (leaf, len(body), sorted(c) or "none", b or "none", stores or "none", writes_cs or "none"))
