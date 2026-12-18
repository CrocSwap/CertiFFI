"""S3.4d: census of stores that may hit mimalloc's output-gating state, over a set of functions.
Usage: outcensus.py ELF FUNC... . A register is tainted if it is formed from adrp of the
mi_options page or the handler page (the pages of _ZL14mi_out_default.0, _ZL16mi_error_handler and
_ZL13deferred_free.0), or derived from a tainted register by add/sub/mov/orr (index arithmetic
included). Every store through a tainted base is listed with its address when static, else 'COMPUTED'
(fails closed). Targets checked: mi_options entries show_errors (+0, +8 init) and verbose (+0x40, +8
init), mi_out_default, mi_error_handler, deferred_free. Every address is resolved from the ELF's own
.symtab by name (runtime-arch, K4 cleanup), so one script serves every image; it prints the ELF sha256
and the resolved pages and targets. On v1 it gives the count of outcut-2026-12-16.txt (282/34/2)
and the D2174 v1 re-run line for line; on the pinned image see outcensus-2026-12-18-d69f2a75.txt."""
import hashlib, re, subprocess, sys
elf, funcs = sys.argv[1], set(sys.argv[2:])
SYM = {}
for l in subprocess.run(["nm", "-S", elf], capture_output=True, text=True, check=True).stdout.splitlines():
    f = l.split()
    if len(f) == 4: SYM[f[3]] = (int(f[0], 16), int(f[1], 16))
def sym(n):
    if n not in SYM: sys.exit(f"outcensus: symbol {n} not in {elf} (fails closed)")
    return SYM[n]
OPT_LO, OPT_SZ = sym("_ZL10mi_options")
OUTD, ERRH, DEFF = sym("_ZL14mi_out_default.0")[0], sym("_ZL16mi_error_handler")[0], sym("_ZL13deferred_free.0")[0]
OPT_HI = OPT_LO + OPT_SZ
PAGES = {OPT_LO & ~0xfff, OUTD & ~0xfff, ERRH & ~0xfff, DEFF & ~0xfff}
TGT = {OPT_LO: "show_errors.value", OPT_LO + 8: "show_errors.init", OPT_LO + 0x40: "verbose.value",
       OPT_LO + 0x48: "verbose.init", OUTD: "mi_out_default", ERRH: "mi_error_handler", DEFF: "deferred_free"}
print("# elf sha256", hashlib.sha256(open(elf, "rb").read()).hexdigest(), "pages", " ".join(hex(x) for x in sorted(PAGES)),
      "targets", " ".join(f"{v}={k:#x}" for k, v in TGT.items()))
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
