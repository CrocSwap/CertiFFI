"""Shared helpers for the R3 evidence checks (tools/evidence/check/*.py).

Every image constant comes from the generated facts table (tools/facts/signer.tsv, D2177); the image is
found through tools/images.tsv by the facts sha and its sha256 is re-checked. A check prints result rows
`RESULT<TAB>row<TAB>key<TAB>value` (collected into tools/evidence/results/<program>.tsv by run.py) and a
final `<row>: OK ...` line, or exits nonzero with `<row>: FAIL: ...`."""
import hashlib, os, subprocess, sys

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
    return subprocess.run(list(a), capture_output=True, text=True, check=True).stdout
