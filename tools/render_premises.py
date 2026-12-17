"""D2177: render premise rows (which cite image constants as @facts:<Program>.<name>) with a program's
generated facts table (tools/facts/<program>.tsv: name, value, locator, image_sha256).

usage: python3 -I tools/render_premises.py tools/premises.tsv tools/facts/signer.tsv [> rendered.tsv]
       python3 -I tools/render_premises.py --check tools/premises.tsv tools/facts/signer.tsv EXPECTED.tsv

@facts:P.name renders as the value's 0x-hex; imageSha256 / imageSha8 render as bare 64 / 8 hex digits.
It fails closed on an unknown name, or a facts table whose rows disagree on the image sha."""
import re, sys

REF = re.compile(r"@facts:([A-Z][A-Za-z0-9]*)\.([A-Za-z][A-Za-z0-9_]*)")

def facts(path):
    d, shas = {}, set()
    lines = open(path).read().splitlines()
    assert lines[0].split("\t")[:2] == ["name", "value"], "render: bad facts header"
    for l in lines[1:]:
        f = l.split("\t")
        d[f[0]] = f[1]
        if len(f) > 3: shas.add(f[3])
    if len(shas) > 1: sys.exit("render: facts table mixes images %s" % sorted(shas))
    return d

def render(text, F):
    def sub(m):
        n = m.group(2)
        if n not in F: sys.exit("render: unknown fact %s.%s" % (m.group(1), n))
        v = int(F[n], 16)
        if n == "imageSha256": return "%064x" % v
        if n == "imageSha8": return "%08x" % v
        return hex(v)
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
