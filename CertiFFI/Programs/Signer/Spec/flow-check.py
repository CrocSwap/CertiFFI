#!/usr/bin/env python3
"""Phase C lane 2: the instruction comments of each flow def in Spec/Interface.lean equal objdump.

usage: flow-check.py [ELF]   (default ~/fleet/sprint/rta-libuv/signer-1657-p2.elf)

For each (def, start, end) below, the `-- <insn>` comments in the def's body (split on `;`, lines
that are only `(not taken) ...` or `(... )` notes dropped) must equal objdump's instructions in
[start, end), after normalizing whitespace and dropping `<sym>` and `//` annotations (a `bl` is
compared by its callee's symbol name).
"""
import os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ELF_SHA = "07fea54d0a1d74009ad284990221ff3095157781a0a836fbd4c360f24d9bbadf"
SEGMENTS = [  # (def name, first address, end address (exclusive))
    ("lessThanBitFlow", 0x1a5240, 0x1a52cc),
    ("isCanonicalSeg0", 0x1b8e38, 0x1b8e74),
    ("isCanonicalSeg1", 0x1b8e74, 0x1b8ea0),
    ("isCanonicalSeg2", 0x1b8ea0, 0x1b8ec8),
    ("isCanonicalSeg3", 0x1b8ec8, 0x1b8ef0),
    ("isCanonicalSeg3Cold", 0x1b8f0c, 0x1b8f1c),
    ("isCanonicalSeg4", 0x1b8ef0, 0x1b8f0c),
]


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
        sys.exit(f"flow-check: FAIL def {name} not found")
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
    elf = os.path.expanduser(sys.argv[1] if len(sys.argv) > 1 else
                             "~/fleet/sprint/rta-libuv/signer-1657-p2.elf")
    sha = subprocess.run(["sha256sum", elf], capture_output=True, text=True, check=True).stdout.split()[0]
    if sha != ELF_SHA:
        sys.exit(f"flow-check: FAIL {elf} sha256 {sha} != {ELF_SHA}")
    src = open(os.path.join(HERE, "Interface.lean")).read()
    total = 0
    for name, a, b in SEGMENTS:
        want, got = objdump(elf, a, b), comments(src, name)
        if want != got:
            for i, (w, g) in enumerate(zip(want + [""] * len(got), got + [""] * len(want))):
                if w != g:
                    sys.exit(f"flow-check: FAIL {name} insn {i}: objdump '{w}' vs comment '{g}'")
        total += len(want)
    print(f"flow-check: OK ({len(SEGMENTS)} defs, {total} instructions)")


if __name__ == "__main__":
    main()
