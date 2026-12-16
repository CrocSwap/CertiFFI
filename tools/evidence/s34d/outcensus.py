"""S3.4d: census of stores that may hit mimalloc's output-gating state, over a set of functions.
Usage: outcensus.py ELF FUNC... . A register is tainted if it is formed from adrp of the
mi_options page (0x473000) or the handler page (0x498000), or derived from a tainted register by
add/sub/mov/orr (index arithmetic included). Every store through a tainted base is listed with its
address when static, else 'COMPUTED' (fails closed). Targets checked: mi_options entries
show_errors (0x473ef8, +8 init) and verbose (0x473f38, +8 init), mi_out_default 0x498400,
mi_error_handler 0x4983d0, deferred_free 0x498448."""
import re, subprocess, sys
elf, funcs = sys.argv[1], set(sys.argv[2:])
PAGES = {0x473000, 0x498000}
TGT = {0x473ef8: "show_errors.value", 0x473f00: "show_errors.init", 0x473f38: "verbose.value",
       0x473f40: "verbose.init", 0x498400: "mi_out_default", 0x4983d0: "mi_error_handler", 0x498448: "deferred_free"}
OPT_LO, OPT_HI = 0x473ef8, 0x473ef8 + 0x5e0
dis = subprocess.run(["objdump", "-d", "--no-show-raw-insn", elf], capture_output=True, text=True).stdout
HDR = re.compile(r"^([0-9a-f]+) <(.+)>:$"); INS = re.compile(r"^\s*([0-9a-f]+):\s+(\S+)\s*(.*)$")
cur = None; val = {}; taint = set(); hits = []
def X(r): return "x" + r[1:] if re.fullmatch(r"[wx]\d+", r) else r
for line in dis.splitlines():
    m = HDR.match(line)
    if m: cur = m.group(2); val = {}; taint = set(); continue
    m = INS.match(line)
    if not m or cur not in funcs: continue
    a, op, args = int(m.group(1), 16), m.group(2), m.group(3).split("//")[0].strip()
    o = [x.strip() for x in re.split(r",(?![^\[]*\])", args)]
    mm = re.search(r"\[(x\d+)(?:,\s*([^\]]+))?\]", args)
    if op.startswith("st") and mm and X(mm.group(1)) in taint:
        b = X(mm.group(1)); rest = mm.group(2) or ""
        A = None
        if b in val and (rest == "" or rest.startswith("#")):
            A = val[b] + (int(rest[1:], 0) if rest.startswith("#") else 0)
        width = 16 if op.startswith("stp") else 8
        hit = "COMPUTED (fails closed)" if A is None else ", ".join(v for k, v in TGT.items() if A <= k < A + width) or ("in mi_options, other entry" if OPT_LO <= A < OPT_HI else "other")
        hits.append((cur, a, op, args, hit))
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
gate = [h for h in hits if h[4] not in ("other", "in mi_options, other entry")]
for h in hits: print(f"{h[1]:#x} {h[2]} {h[3]}  [{h[4]}]  in {h[0]}")
print(f"# {len(funcs)} functions scanned; {len(hits)} stores through a tainted base; {len(gate)} hit a gating slot or are COMPUTED")
