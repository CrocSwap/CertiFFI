#!/usr/bin/env python3
"""D2177 (surge): the A2 witness state per image, generated, never hand-edited.

The IsaWitness witness state LtbSealWitnessR<tag>{,Sys,Start,Chip} (Release/Export) is the v1
template LtbSealWitnessR* with exactly four substitutions taken from the program-facts module:
the card offset (Facts.lessThanBitOff), the seal offset (Facts.sealOff), and the two derived
words lbR = 0x80 - cardOff and sealLR = lbR + sealOff (mod 2^64). The image -> tag map is
tools/facts/witness-states.tsv (image sha256, tag). Generic WitnessR names that module.

  gen_witness_state.py [--root R] --check     verify .lake/packages/IsaWitness and WitnessR
  gen_witness_state.py --emit ISAW_ROOT       write the four files into an IsaWitness tree
"""
import os, re, sys
M = 2 ** 64
V1 = (0x1a5240, 0x12e91c)
SUFS = ["", "Sys", "Start", "Chip"]
EXP = "IsaWitness/Release/Export/"
WR = "CertiFFI/Generic/Card/LessThanBit/WitnessR.lean"

def facts(root):
    s = open(os.path.join(root, "CertiFFI/Programs/Signer/Interface/Facts.lean")).read()
    sha = re.search(r"image sha256: ([0-9a-f]{64})", s).group(1)
    get = lambda n: int(re.search(r"def %s : Nat := (0x[0-9a-f]+)" % n, s).group(1), 16)
    return sha, get("lessThanBitOff"), get("sealOff")

def tag_of(root, sha):
    for line in open(os.path.join(root, "tools/facts/witness-states.tsv")):
        f = line.rstrip("\n").split("\t")
        if f and not line.startswith("#") and f[0] == sha:
            return f[1]
    sys.exit("gen_witness_state: no witness-state tag for image %s" % sha)

def lit(n): return "0x%016x#64" % n

def gen(src, tag, card, seal):
    lb1 = (0x80 - V1[0]) % M
    lb = (0x80 - card) % M
    s = re.sub(r"LtbSealWitnessR(?=[A-Z.\s]|$)", "LtbSealWitnessR" + tag, src)
    for a, b in [(lit(lb1), lit(lb)), (lit((lb1 + V1[1]) % M), lit((lb + seal) % M)),
                 (hex(V1[0]), hex(card)), (hex(V1[1]), hex(seal))]:
        s = s.replace(a, b)
    return s

def main():
    a = sys.argv[1:]
    root = a[a.index("--root") + 1] if "--root" in a else "."
    sha, card, seal = facts(root)
    tag = tag_of(root, sha)
    if "--emit" in a:
        isaw = a[a.index("--emit") + 1]
        for suf in SUFS:
            out = gen(open(isaw + "/" + EXP + "LtbSealWitnessR%s.lean" % suf).read(), tag, card, seal)
            open(isaw + "/" + EXP + "LtbSealWitnessR%s%s.lean" % (tag, suf), "w").write(out)
        return
    isaw = os.path.join(root, ".lake/packages/IsaWitness")
    bad = []
    for suf in SUFS:
        want = gen(open(isaw + "/" + EXP + "LtbSealWitnessR%s.lean" % suf).read(), tag, card, seal)
        p = isaw + "/" + EXP + "LtbSealWitnessR%s%s.lean" % (tag, suf)
        if not os.path.exists(p) or open(p).read() != want:
            bad.append("IsaWitness %s differs from its generated text" % p)
    wr = open(os.path.join(root, WR)).read()
    used = set(re.findall(r"LtbSealWitnessR(\d*)(?=[A-Z.\s]|$)", wr))
    if used != {tag}:
        bad.append("%s names LtbSealWitnessR%s, image %s needs tag '%s'"
                   % (WR, sorted(used), sha[:8], tag))
    print("\n".join(bad) if bad else "OK: witness state LtbSealWitnessR%s = generated (image %s)"
          % (tag, sha[:8]))
    sys.exit(1 if bad else 0)

main()
