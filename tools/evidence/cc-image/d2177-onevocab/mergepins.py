"""One vocabulary (boss D2177): runtime-arch's pin derivations -> factsloc locators, checked against
genpins at both images; derived names kept only where no pin/builtin has the same values."""
import os, subprocess, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import factsloc as F
E1 = os.path.expanduser("~/fleet/sprint/rta-libuv/signer-1657-p2.elf")
E2 = os.path.expanduser("~/fleet/rw/rta-trustv/d2170-v2-nomap-epollnull-2026-12-17/signer-v2.elf")
v1, v2 = F.Img(E1), F.Img(E2)
R = os.path.expanduser("~/fleet/rw/rta-trustv/d2177-pin-vocab-2026-12-17")
spec_named, out_path = sys.argv[1], sys.argv[2]
def gp(elf):
    r = subprocess.run([sys.executable, "-I", R + "/genpins-v2kinds.py", R + "/signer_pins_spec-v2kinds.py", elf],
                       capture_output=True, text=True, check=True)
    return {l.split("\t")[0]: l.split("\t")[1] for l in r.stdout.splitlines()}
g1, g2 = gp(E1), gp(E2)
ns = {}; exec(open(R + "/signer_pins_spec-v2kinds.py").read(), ns)
def occ_at(img, fn, a):
    v, ws = img.words(fn); nw = F.norm(ws); i = (a - v) // 4
    return ("occ", fn, nw[i], nw[:i].count(nw[i]))
SEG = {"rload0.filesz": ("load", 0, "filesz"), "rwload1.vaddr": ("load", 3, "vaddr"),
       "rwload1.memtail": ("sub", ("load", 3, "memsz"), ("load", 3, "filesz")),
       "relro.vaddr": ("relro", "vaddr"), "relro.page": ("pagefloor", ("relro", "vaddr")),
       "relro.endpage": ("pageceil", ("add", ("relro", "vaddr"), ("relro", "memsz"))),
       "relro.pagespan": ("sub", ("pageceil", ("add", ("relro", "vaddr"), ("relro", "memsz"))),
                          ("pagefloor", ("relro", "vaddr"))),
       "rodata.start": ("secstart", ".rodata"), "rodata.end": ("secend", ".rodata")}
loc, pins = {}, []
for name, kind, *a in ns["PINS"]:
    if kind in ("SHA", "SHA8"): L = ("sha",) if kind == "SHA" else ("sha", 8)
    elif kind == "SYM":
        val, z, t = v1.sym(a[0])
        L = ("sym", a[0]) if a[1] == 0 else (occ_at(v1, a[0], val + a[1]) if t == 2 else ("symoff", a[0], a[1]))
    elif kind == "SYMI": L = occ_at(v1, a[0], v1.sym(a[0])[0] + a[1])
    elif kind == "SYMN":
        assert a[2] == 0; L = ("dup", a[0], a[1], len(v1.syms[a[0]]))
    elif kind == "INSN": L = occ_at(v1, a[0], int(g1[name], 16))
    elif kind == "AFTER": L = ("after", ("bl", a[0], a[1], a[2]))
    elif kind == "FILEOFF": L = ("fileoff", loc[a[0]])
    elif kind == "PAGE": L = ("pagefloor", loc[a[0]])
    elif kind == "GOTREL": L = ("gotrel", a[0])
    elif kind == "SEG": L = SEG[a[0]]
    else: sys.exit("kind " + kind)
    loc[name] = L
    pins.append((name, L))
bad = 0
for name, L in pins:
    r1, r2 = F.resolve(v1, L), F.resolve(v2, L)
    w1, w2 = int(g1[name], 16), int(g2[name], 16)
    if (r1, r2) != (w1, w2): print("PIN MISMATCH", name, L, hex(r1), hex(r2), g1[name], g2[name]); bad += 1
print("pins", len(pins), "mismatches", bad)
# derived names: drop those equal (both images) to a pin
pv = {(F.resolve(v1, L), F.resolve(v2, L)): n for n, L in pins}
ns2 = {}; exec(open(spec_named).read(), ns2)
keep, dropped = [], []
for n, L in ns2["named"]:
    k = (F.resolve(v1, L), F.resolve(v2, L))
    (dropped if k in pv and L[0] != "sha" else keep).append((n, L, pv.get(k)))
dropped += [(n, L, pv[(F.resolve(v1, L), F.resolve(v2, L))]) for n, L in ns2["named"] if L[0] == "sha"]
keep = [x for x in keep if x[1][0] != "sha"]
print("derived kept", len(keep), "dropped (same values as a pin)", len(dropped))
for n, L, p in dropped: print("  ", n, "->", p)
exp = ns2["expect"]
ren = {n: p for n, L, p in dropped}
exp = {ren.get(n, n): v for n, v in exp.items()}
exec(open(os.path.dirname(os.path.abspath(__file__)) + "/respec.py").read().split("def fmt")[1].join(["def fmt", ""]) if False else "")
def fmt(x, ind):
    r = repr(x)
    if ind + len(r) <= 98 or not isinstance(x, tuple): return [" " * ind + r]
    out = []
    parts = [fmt(e, ind + 1) for e in x]
    for j, p in enumerate(parts):
        p = p[:]
        if j == 0: p[0] = " " * ind + "(" + p[0].lstrip()
        p[-1] += "," if j < len(parts) - 1 else ")"
        out += p
    return out
def emit(L, n, loc):
    one = f"    ({n!r}, {loc!r}),"
    if len(one) <= 100: L.append(one); return
    L.append(f"    ({n!r},"); b = fmt(loc, 5); b[-1] += "),"; L.extend(b)
L = ["# SPDX-License-Identifier: Apache-2.0",
     "# Signer named image constants (Doug D2177): THE vocabulary, maintained here (one source, boss).",
     "# Part 1: the premise-row pins (runtime-arch's R1 vocabulary, its genpins derivations translated",
     "# to factsloc locators; values checked equal to genpins at 07fea54d and d69f2a75). Part 2: names",
     "# for the remaining Lean literals (seeded by tools/card-gen/factsderive.py; a name whose values",
     "# equal a pin's at both images was dropped in favour of the pin).",
     "named = ["]
for n, l in pins: emit(L, n, l)
L.append("    # part 2")
for n, l, _ in keep: emit(L, n, l)
L += ["]",
      "# regression: independent values at known images (sha8 -> value); programfacts refuses a",
      "# mismatch. Sources: runtime-arch genpins (rta-d2177rows 2bd88b3), R1 evidence, slotstores and",
      "# x29census on d69f2a75; the 3 .got words are where the section-offset rule was wrong.",
      "expect = {"]
for n, v in exp.items():
    L.append(f"    {n!r}: {{" + ", ".join(f"{k!r}: {x:#x}" for k, x in v.items()) + "},")
L.append("}")
open(out_path, "w").write("\n".join(L) + "\n")
print("wrote", out_path, len(pins) + len(keep), "names")
