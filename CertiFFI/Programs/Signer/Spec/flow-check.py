#!/usr/bin/env python3
"""Phase C lane 2: the instruction comments of each flow def in Spec/Interface.lean equal objdump.

usage: flow-check.py [REPO_ROOT]   (default: the repository this file is in; C-flow runs it with none)

The image is the PINNED one: tools/facts/signer.tsv's sha, its path from tools/images.tsv, its sha256 re-checked
(no default path, no image literal: ct-m3, runtime-arch K4 (c), 2026-12-18). The ranges come from the facts
table too (lessThanBitOff/Size, isCanonicalOff/Size); the isCanonical segment boundaries are offsets inside
the function, and they must tile [isCanonicalOff, isCanonicalOff + isCanonicalSize) exactly.

For each (def, start, end), the `-- <insn>` comments in the def's body (split on `;`, lines
that are only `(not taken) ...` or `(... )` notes dropped) must equal objdump's instructions in
[start, end), after normalizing whitespace and dropping `<sym>` and `//` annotations (a `bl` is
compared by its callee's symbol name). Branch targets and literal offsets in the comments are therefore
the pinned image's, so a repin fails here until the comments are re-pointed.
"""
import hashlib, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(sys.argv[1]) if len(sys.argv) > 1 else os.path.normpath(os.path.join(HERE, "..", "..", "..", ".."))
# isCanonical's segments as offsets inside the function: (def name, first offset, end offset (exclusive))
IC_SEGMENTS = [("isCanonicalSeg0", 0x0, 0x3c), ("isCanonicalSeg1", 0x3c, 0x68), ("isCanonicalSeg2", 0x68, 0x90),
               ("isCanonicalSeg3", 0x90, 0xb8), ("isCanonicalSeg3Cold", 0xd4, 0xe4), ("isCanonicalSeg4", 0xb8, 0xd4)]


def fail(msg):
    sys.exit(f"flow-check: FAIL {msg}")


def facts():
    F = {}
    for l in open(os.path.join(ROOT, "tools", "facts", "signer.tsv")).read().splitlines()[1:]:
        f = l.split("\t")
        if len(f) >= 2: F[f[0]] = f[1]
    for k in ("sha", "lessThanBitOff", "lessThanBitSize", "isCanonicalOff", "isCanonicalSize"):
        if k not in F: fail(f"fact {k} missing from tools/facts/signer.tsv")
    return F


def pinned_image(sha):
    for l in open(os.path.join(ROOT, "tools", "images.tsv")).read().splitlines()[1:]:
        f = l.split("\t")
        if len(f) >= 2 and f[0] == sha:
            p = os.path.expanduser(f[1])
            if hashlib.sha256(open(p, "rb").read()).hexdigest() != sha:
                fail(f"{p} sha256 differs from the pinned {sha[:8]}")
            return p
    fail(f"pinned image {sha[:8]} not in tools/images.tsv")


def segments(F):
    L, LS = int(F["lessThanBitOff"], 16), int(F["lessThanBitSize"], 16)
    I, IS = int(F["isCanonicalOff"], 16), int(F["isCanonicalSize"], 16)
    cover = sorted((a, b) for _, a, b in IC_SEGMENTS)
    if cover[0][0] != 0 or cover[-1][1] != IS or any(x[1] != y[0] for x, y in zip(cover, cover[1:])):
        fail(f"isCanonical segments do not tile [0, {IS:#x}) (isCanonicalSize)")
    return [("lessThanBitFlow", L, L + LS)] + [(n, I + a, I + b) for n, a, b in IC_SEGMENTS]


def norm(t):
    t = re.sub(r"^(\s*bl)\s+[0-9a-f]+\s+<([^>+]+)>", r"\1 \2", t)  # bl: callee symbol, not address
    t = re.sub(r"<[^>]*>", "", t)
    t = t.split("//")[0]
    t = re.sub(r"\s+", " ", t).strip()
    return t


def objdump(elf, a, b):
    out = subprocess.run(["objdump", "-d", "--no-show-raw-insn", elf, f"--start-address={a:#x}",
                          f"--stop-address={b:#x}"], capture_output=True, text=True, check=True).stdout
    return [norm(m.group(1)) for m in re.finditer(r"^\s+[0-9a-f]+:\s+(.*)$", out, re.M)]


def comments(src, name):
    m = re.search(r"^def [\w.]*\b" + name + r"\b.*?(?=^(?:/--|def |end |theorem |abbrev ))", src,
                  re.M | re.S)
    if not m:
        fail(f"def {name} not found")
    out = []
    for line in m.group(0).splitlines():
        if "--" not in line or line.lstrip().startswith("/--"):
            continue
        for part in line.split("--", 1)[1].split(";"):
            p = norm(part)
            if p and not p.startswith("("):
                out.append(p)
            elif p.startswith("(not taken)"):
                out.extend(norm(q) for q in p[len("(not taken)"):].split(";") if norm(q))
    return out


def main():
    F = facts()
    sha = F["sha"].removeprefix("0x")
    elf = pinned_image(sha)
    src = open(os.path.join(HERE, "Interface.lean")).read()
    total = 0
    segs = segments(F)
    for name, a, b in segs:
        want, got = objdump(elf, a, b), comments(src, name)
        if want != got:
            for i, (w, g) in enumerate(zip(want + [""] * len(got), got + [""] * len(want))):
                if w != g:
                    fail(f"{name} insn {i}: objdump '{w}' vs comment '{g}' (image {sha[:8]})")
        total += len(want)
    print(f"flow-check: OK ({len(segs)} defs, {total} instructions, image {sha[:8]})")


if __name__ == "__main__":
    main()
