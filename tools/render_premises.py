"""D2177: render premise rows (which cite image constants as @facts:<Program>.<name>) with a program's
generated facts table (tools/facts/<program>.tsv: name, value, kind, derivation).

usage: python3 -I tools/render_premises.py tools/premises.tsv tools/facts/signer.tsv [> rendered.tsv]
       python3 -I tools/render_premises.py --check tools/premises.tsv tools/facts/signer.tsv EXPECTED.tsv

@facts:P.name (dotted names allowed) renders as the value's 0x-hex; kind SHA renders as its bare (zero-padded) hex digits.
It fails closed on an unknown or duplicated name."""
import re, sys

REF = re.compile(r"@facts:([A-Z][A-Za-z0-9]*)\.([A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*)")

def facts(path):
    d = {}
    for l in open(path).read().splitlines():
        f = l.split("\t")
        if f[0] in d: sys.exit("render: duplicate fact %s" % f[0])
        d[f[0]] = (f[1], f[2] if len(f) > 2 else "")
    return d

def render(text, F):
    def sub(m):
        n = m.group(2)
        if n not in F: sys.exit("render: unknown fact %s.%s" % (m.group(1), n))
        v, kind = F[n]
        if kind == "SHA": return v[2:] if v.startswith("0x") else v   # zero-padded hex digits
        return hex(int(v, 16))
    return REF.sub(sub, text)

def main():
    a = sys.argv[1:]
    check = a[:1] == ["--check"]
    if check: a = a[1:]
    out = render(open(a[0]).read(), facts(a[1]))
    if not check:
        sys.stdout.write(out); return
    ok = out == open(a[2]).read()
    print("PASS" if ok else "FAIL rendered %s != %s" % (a[0], a[2]))
    sys.exit(0 if ok else 1)

if __name__ == "__main__":
    main()
