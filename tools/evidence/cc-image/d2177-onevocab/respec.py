import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import factsloc as F
v1 = F.Img(os.path.expanduser("~/fleet/sprint/rta-libuv/signer-1657-p2.elf"))
v2 = F.Img(os.path.expanduser("~/fleet/rw/rta-trustv/d2170-v2-nomap-epollnull-2026-12-17/signer-v2.elf"))
ns = {}; exec(open(sys.argv[1]).read(), ns)
drop = {"relaDynPlus1bcd8Off", "rodataPlus7af4Off", "gccExceptTablePlus0Off",
        "initializeSecp256k1Secp256k1PublicVerificationBlInitializeInit0Off",
        "fnInitLpSecp256k1Secp256k1WordsToBEClosed0OffPageFloor",
        "gotPlus30OffPageFloor", "gotPlus30Off", "gotPlus1ce0Off", "gotPlus1ce8Off"}
out = []
for n, loc in ns["named"]:
    if n in drop: continue
    if loc[0] == "insn":
        f, i, w = loc[1:]
        _, ws = v1.words(f); nw = F.norm(ws)
        loc = ("occ", f, nw[i], nw[:i].count(nw[i]))
    out.append((n, loc))
ltb = ("sym", "lp_secp256k1_Secp256k1_Words_lessThanBit")
add = [
 ("gotRseqOffsetWord", ("gotrel", "__rseq_offset")),
 ("gotRseqSizeWord", ("gotrel", "__rseq_size")),
 ("gotScalarModulusWord", ("gotrel", "lp_secp256k1_Secp256k1_Words_scalarModulus")),
 ("gotScalarModulusWordPageFloor", ("pagefloor", ("gotrel", "lp_secp256k1_Secp256k1_Words_scalarModulus"))),
 ("load3MemTail", ("sub", ("load", 3, "memsz"), ("load", 3, "filesz"))),
 ("relroPageSpan", ("sub", ("pageceil", ("loadend", 2, "memsz")), ("pagefloor", ("load", 2, "vaddr")))),
 ("isCanonicalFileOff", ("fileoff", ("sym", "lp_secp256k1_Secp256k1_Scalar_isCanonical"))),
 ("lessThanBitPageFloor", ("pagefloor", ltb)),
 ("rodataEnd", ("secend", ".rodata")),
 ("imageSha256", ("sha",)),
 ("imageSha8", ("sha", 8)),
]
# independent values (runtime-arch genpins derivations, rta-d2177rows 2bd88b3 + R1 evidence; slotstores,
# x29census on v2): the regression the generator enforces at those images
expect = {
 "gotRseqOffsetWord": (0x45ca48, 0x45cb18), "gotRseqSizeWord": (0x45ca50, 0x45cb20),
 "gotScalarModulusWord": (0x45ad98, 0x45ae90), "load3MemTail": (0x3b2b4, 0x14065bc4),
 "relroPageSpan": (0x1c000, 0x1c000), "isCanonicalFileOff": (0x1a8e38, 0x1ce470),
 "lessThanBitPageFloor": (0x1a5000, 0x1ca000), "rodataEnd": (0x7d620, 0x7d500),
 "fnThreadStartCopy1Off": (0x4048c0, 0x404980), "sealOff": (0x12e91c, 0x12e8a0),
}
ok = True
for n, loc in out + add:
    try: a, b = F.resolve(v1, loc), F.resolve(v2, loc)
    except F.Refuse as e: print("REFUSE", n, e); ok = False; continue
    if n in expect and expect[n] != (a, b): print("MISMATCH", n, hex(a), hex(b)); ok = False
print("names", len(out) + len(add), "ok" if ok else "FAIL")
L = ["# SPDX-License-Identifier: Apache-2.0",
     "# Signer named image constants (Doug D2177): the spec, maintained here. Seeded by",
     "# tools/card-gen/factsderive.py from the v1 07fea54d pin list (premises.tsv + Lean literals);",
     "# runtime-arch's genpins derivations (GOTREL/SEG/FILEOFF/PAGE) moved in as factsloc kinds.",
     "# Each (name, locator) resolves on every image; programfacts emits Facts.<name> + the TSV row.",
     "named = ["]
def fmt(x, ind):
    r = repr(x)
    if ind + len(r) <= 98 or not isinstance(x, tuple):
        return [" " * ind + r]
    parts = [fmt(e, ind + 1) for e in x]
    out = []
    for j, p in enumerate(parts):
        p = p[:]
        if j == 0: p[0] = " " * ind + "(" + p[0].lstrip()
        p[-1] += "," if j < len(parts) - 1 else ")"
        out += p
    return out
for n, loc in out + add:
    one = f"    ({n!r}, {loc!r}),"
    if len(one) <= 100:
        L.append(one)
    else:
        L.append(f"    ({n!r},")
        body = fmt(loc, 5)
        body[-1] += "),"
        L += body
L += ["]",
      "# regression: independent values at known images (sha8 -> value); programfacts refuses a",
      "# mismatch. Sources: runtime-arch genpins (rta-d2177rows 2bd88b3), R1 evidence, slotstores and",
      "# x29census on d69f2a75; the 3 .got words are where the section-offset rule was wrong.",
      "expect = {"]
for n, (a, b) in expect.items():
    L.append(f"    {n!r}: {{'07fea54d': {a:#x}, 'd69f2a75': {b:#x}}},")
L.append("}")
open(sys.argv[2], "w").write("\n".join(L) + "\n")
