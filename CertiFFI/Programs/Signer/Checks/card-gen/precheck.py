#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""tools/card-gen/precheck.py: per-program P obligations G3 and G4 (D2087 pipeline P-c).

G3 (ELF shape, ProgBehaviour b2): ET_DYN with PT_DYNAMIC and no PT_INTERP (static-pie, no loader),
   no DT_NEEDED (no shared library), so the only file-backed mappings execve makes are the
   image's own PT_LOADs.
G4 (window words, evidence for non-raisers): every word of each card symbol is classified, and
   the tool refuses exception generation (SVC/HVC/SMC/BRK/HLT/DCPS), ERET/DRPS, SYS/SYSL
   (DC/IC/AT/TLBI), MSR (register and PSTATE-immediate) and MRS (unless --allow-mrs: harmless
   once the "EL0 cycle keeps SysCfg" lemma exists, reviewer-2 MED-2), and every pointer-
   authentication form that RAISES on failure under FEAT_FPAC (AUT* hints and data-processing,
   RETAA/RETAB, BRA*/BLRA*, LDRAA/LDRAB). Other hints (NOP, BTI, YIELD, PAC*, XPAC*) and barriers
   are allowed. G4 scans the card's OWN words: callees are G5. It is tool evidence; the Lean decode
   (`nonRaiser_words`) is the cross-check. It does not discharge a run-level premise.

  python3 -I CertiFFI/Programs/Signer/Checks/card-gen/precheck.py ELF SHA256 [--allow-mrs] SYMBOL...
  python3 -I CertiFFI/Programs/Signer/Checks/card-gen/precheck.py --classify HEXWORD...   (controls: classify raw words)
Prints a report and exits non-zero on any refusal.
"""
import hashlib, os, struct, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cardgen import elf_words, Refuse  # noqa: E402


def g3(d):
    e_type, = struct.unpack_from("<H", d, 0x10)
    phoff, = struct.unpack_from("<Q", d, 0x20)
    phentsize, phnum = struct.unpack_from("<HH", d, 0x36)
    ph = [struct.unpack_from("<IIQQQQQQ", d, phoff + k * phentsize) for k in range(phnum)]
    types = [p[0] for p in ph]
    out = [f"e_type {e_type} (3 = ET_DYN)", f"PT_INTERP {types.count(3)}",
           f"PT_DYNAMIC {types.count(2)}", f"PT_LOAD {types.count(1)}"]
    bad = []
    if e_type != 3:
        bad.append("not ET_DYN")
    if 3 in types:
        bad.append("has PT_INTERP")
    if types.count(2) != 1:
        bad.append("no single PT_DYNAMIC")
    else:
        dyn = ph[types.index(2)]
        needed = 0
        for q in range(dyn[5] // 16):
            tag, _ = struct.unpack_from("<qQ", d, dyn[2] + 16 * q)
            if tag == 0:
                break
            needed += tag == 1
        out.append(f"DT_NEEDED {needed}")
        if needed:
            bad.append("has DT_NEEDED")
    return out, bad


AUT_HINTS = {12, 14, 28, 29, 30, 31}  # AUTIA1716, AUTIB1716, AUTIAZ, AUTIASP, AUTIBZ, AUTIBSP


def classify(w):
    """(class, allowed). Pointer-authentication AUTHENTICATING forms RAISE on failure under
    FEAT_FPAC (mandatory from Armv8.6; GB10 is Armv9.2), so they are refused (reviewer-2 MED):
    AUT* hints, AUT* data-processing, RETAA/RETAB and BRA*/BLRA*, LDRAA/LDRAB. PAC* (sign) and XPAC*
    (strip) never raise; PACIASP/PACIBSP write x30."""
    if w & 0xff000000 == 0xd4000000:
        return "exception-generation", False
    if w & 0xfffff01f == 0xd503201f and ((w >> 5) & 0x7f) in AUT_HINTS:
        return "aut-hint", False
    if w & 0xffffc000 == 0xdac10000 and ((w >> 10) & 0x3f) in (4, 5, 6, 7, 12, 13, 14, 15):
        return "aut", False
    if w & 0xfe000000 == 0xd6000000 and (w >> 10) & 0x3e == 0x2:
        return "pac-branch", False
    if w & 0xff200400 == 0xf8200400:
        return "ldraa/ldrab", False
    if w & 0xfffffc1f in (0xd69f03e0, 0xd6bf03e0):  # ERET, DRPS
        return "eret/drps", False
    if w & 0xffc00000 == 0xd5000000:  # system class
        L, op0 = (w >> 21) & 1, (w >> 19) & 3
        crn = (w >> 12) & 0xf
        if op0 == 0 and L == 0 and crn == 2:
            return "hint", True
        if op0 == 0 and L == 0 and crn == 3:
            return "barrier", True
        if op0 == 0 and L == 0 and crn == 4:
            return "msr-imm", False
        if op0 == 1:
            return "sys", False
        if op0 >= 2:
            return ("mrs", None) if L else ("msr", False)
        return "system-other", False
    return "plain", True


def main(argv):
    if argv[0] == "--classify":
        for h in argv[1:]:
            c, ok = classify(int(h, 16))
            print(f"{h}: {c} -> {'allowed' if ok else ('MRS (refused unless --allow-mrs)' if ok is None else 'REFUSED')}")
        return
    allow_mrs = "--allow-mrs" in argv
    argv = [a for a in argv if a != "--allow-mrs"]
    elf, sha, syms = argv[0], argv[1], argv[2:]
    d = open(elf, "rb").read()
    if hashlib.sha256(d).hexdigest() != sha:
        raise Refuse("not the pinned ELF")
    print(f"# precheck G3/G4, ELF {sha}")
    rep, bad = g3(d)
    print("G3", "; ".join(rep), "->", "OK" if not bad else "REFUSE " + ", ".join(bad))
    fail = bool(bad)
    for sym in syms:
        words, va, _, size = elf_words(elf, sha, sym)
        counts, refused = {}, []
        for k, w in enumerate(words):
            c, ok = classify(w)
            if ok is None:
                ok = allow_mrs
            counts[c] = counts.get(c, 0) + 1
            if not ok:
                refused.append(f"{va + 4 * k:#x}:{w:08x}:{c}")
        summary = ", ".join(f"{c} {n}" for c, n in sorted(counts.items()))
        print(f"G4 {sym} ({len(words)} words at {va:#x}): {summary} ->",
              "OK" if not refused else "REFUSE " + " ".join(refused))
        fail |= bool(refused)
    print("RESULT:", "REFUSE" if fail else "OK")
    sys.exit(1 if fail else 0)


if __name__ == "__main__":
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    main(sys.argv[1:])
