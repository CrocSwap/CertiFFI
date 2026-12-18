#!/usr/bin/env python3
"""tools/mkconjuncts.py: write tools/conjuncts.tsv (K6 C-cover, Doug D2464 / provisional D2466) from
_common.trust_cover (runtime-arch Q6). One row per (claim, premise, conjunct) of gates.bridge_expected; the
source by trust_cover class:
  C-evidence, deploy-gate        -> the conjunct id itself (CHK / LIVE)
  model-premise                  -> lemma:<its premises.tsv constant> when that is a tools/card-vocab-names.tsv
                                    name, else OPEN:<id> (a model premise with no Lean statement)
  firmware-premise, ATTESTED     -> ATTESTED:<id>
  OPEN                           -> OPEN:<id>
  no class (trust_cover BAD)     -> UNCLASSIFIED, which C-cover rejects
Usage: python3 tools/mkconjuncts.py [--check]   (--check: exit 1 if the file differs; writes nothing)
The table is reviewed row by row (runtime-arch) and lock-listed; C-cover checks it, not this script."""
import importlib.util
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def main():
    sp = importlib.util.spec_from_file_location("phasec_gates_mk", os.path.join(ROOT, "tools", "gates.py"))
    g = importlib.util.module_from_spec(sp)
    argv, sys.argv = sys.argv, ["gates.py"]
    try:
        sp.loader.exec_module(g)
    finally:
        sys.argv = argv
    exp, (P, _, _, _, _, _) = g.bridge_expected(ROOT)
    vocab = {l.split("\t")[1] for l in open(os.path.join(ROOT, g.VOCAB_NAMES), encoding="utf-8").read().splitlines()
             if "\t" in l}
    rows = ["\t".join(g.CONJ_COLS)]
    for claim, pr, i, cls in exp:
        k = (cls or "").split(":")[0].split(" ")[0]
        if k in ("C-evidence", "deploy-gate"):
            src = i
        elif k == "model-premise":
            src = f"lemma:{P[i][2]}" if P[i][2] in vocab else f"OPEN:{i}"
        elif k in ("firmware-premise", "ATTESTED"):
            src = f"ATTESTED:{i}"
        elif k == "OPEN":
            src = f"OPEN:{i}"
        else:                    # trust_cover could not class it: a source C-cover rejects, never a silent OPEN
            src = "UNCLASSIFIED"
        rows.append(f"{claim}\t{pr}\t{i}\t{src}")
    text = "\n".join(rows) + "\n"
    path = os.path.join(ROOT, "tools", "conjuncts.tsv")
    if "--check" in sys.argv[1:]:
        cur = open(path, encoding="utf-8").read() if os.path.exists(path) else ""
        print("tools/conjuncts.tsv", "matches" if cur == text else "DIFFERS from", "trust_cover")
        sys.exit(0 if cur == text else 1)
    open(path, "w", encoding="utf-8").write(text)
    print(f"wrote tools/conjuncts.tsv: {len(rows) - 1} rows")


if __name__ == "__main__":
    main()
