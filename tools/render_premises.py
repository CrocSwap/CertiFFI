"""D2177: render premise rows (which cite image constants as @facts:<Program>.<name>) with a program's
generated facts table (tools/facts/<program>.tsv: name, value, kind, derivation).

usage: python3 -I tools/render_premises.py tools/premises.tsv FACTS.tsv[,FACTS2.tsv...] [> rendered.tsv]
       python3 -I tools/render_premises.py --check tools/premises.tsv FACTS.tsv[,...] EXPECTED.tsv
(the facts tables of one image, e.g. tools/facts/example.tsv,tools/facts/example-filter.tsv)

@facts:P.name (dotted names allowed) renders as the value's 0x-hex; kind SHA renders as its bare (zero-padded) hex digits;
STR raw; COUNT decimal; SET (comma list) as {a, b, c}.
It fails closed on an unknown or duplicated name, or on a reference to another program than the tables'
(tools/facts/<program>[-part].tsv)."""
import os, re, sys

REF = re.compile(r"@facts:([A-Z][A-Za-z0-9]*)\.([A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*)")

def facts(paths):
    d = {}
    for l in [l for p in paths.split(",") for l in open(p).read().splitlines()]:
        f = l.split("\t")
        if f[:2] == ["name", "value"]: continue  # header row
        if f[0] in d: sys.exit("render: duplicate fact %s" % f[0])
        d[f[0]] = (f[1], f[2] if len(f) > 2 else "")
    return d

def render(text, F):
    def sub(m):
        n = m.group(2)
        if n not in F: sys.exit("render: unknown fact %s.%s" % (m.group(1), n))
        v, kind = F[n]
        if kind == "SHA": return v[2:] if v.startswith("0x") else v   # zero-padded hex digits
        if kind == "STR": return v
        if kind == "COUNT": return str(int(v))
        if kind == "SET": return "{" + ", ".join(v.split(",")) + "}"
        return hex(int(v, 16))
    return REF.sub(sub, text)

def program(paths):
    # tools/facts/<program>[-part].tsv -> 'Program' (all tables must name the same program)
    ps = {os.path.basename(p).split(".")[0].split("-")[0] for p in paths.split(",")}
    if len(ps) != 1: sys.exit("render: facts tables of different programs %s" % sorted(ps))
    return ps.pop().capitalize()

def main():
    a = sys.argv[1:]
    check = a[:1] == ["--check"]
    if check: a = a[1:]
    prog = program(a[1])
    for m in REF.finditer(open(a[0]).read()):
        if m.group(1) != prog: sys.exit("render: @facts:%s.%s cites another program than %s" % (m.group(1), m.group(2), prog))
    out = render(open(a[0]).read(), facts(a[1]))
    if not check:
        sys.stdout.write(out); return
    ok = out == open(a[2]).read()
    print("PASS" if ok else "FAIL rendered %s != %s" % (a[0], a[2]))
    sys.exit(0 if ok else 1)

if __name__ == "__main__":
    main()
