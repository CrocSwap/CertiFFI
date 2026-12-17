"""Shared helpers for the R3 evidence checks (tools/evidence/check/*.py).

Every image constant comes from the generated facts table (tools/facts/signer.tsv, D2177); the image is
found through tools/images.tsv by the facts sha and its sha256 is re-checked. A check prints result rows
`RESULT<TAB>row<TAB>key<TAB>value` (collected into tools/evidence/results/<program>.tsv by run.py) and a
final `<row>: OK ...` line, or exits nonzero with `<row>: FAIL: ...`."""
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
