#!/usr/bin/env python3
"""Phase C lane 2: the instruction comments of each flow def in Spec/Interface.lean equal objdump.

usage: flow-check.py [REPO_ROOT]   (default: the repository this file is in; C-flow runs it with none)

The image is the PINNED one: Inputs/facts/signer.tsv's sha, its verified owner record, its sha256 re-checked
(no default path, no image literal: ct-m3, runtime-arch K4 (c), 2026-12-18). The range comes from the facts
table too (lessThanBitOff/Size). IsCanonical was retired in signer-v3 (D2975).
"""
import hashlib, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(sys.argv[1]) if len(sys.argv) > 1 else os.path.normpath(os.path.join(HERE, "..", "..", "..", ".."))


def fail(msg):
    sys.exit(f"flow-check: FAIL {msg}")


def facts():
    F = {}
    for l in open(os.path.join(HERE, "..", "Inputs", "facts", "signer.tsv")).read().splitlines()[1:]:
        f = l.split("\t")
        if len(f) >= 2: F[f[0]] = f[1]
    for k in ("sha", "lessThanBitOff", "lessThanBitSize"):
        if k not in F: fail(f"fact {k} missing from Inputs/facts/signer.tsv")
    return F


def pinned_image(sha):
    sys.path.insert(0, os.path.join(ROOT, "tools"))
    from owner_records import table
    for l in open(table(ROOT, "images")).read().splitlines()[1:]:
        f = l.split("\t")
        if len(f) >= 2 and f[0] == sha:
            raw = f[1]
            if raw.startswith("@inputs/"):
                p = os.path.join(os.environ.get("CF_INPUTS_DIR", os.path.expanduser("~/.cache/certiffi-inputs")), raw[len("@inputs/"):])
            elif not os.path.isabs(raw) and not raw.startswith("~"):
                p = os.path.join(ROOT, raw)
            else:
                p = os.path.expanduser(raw)
            if hashlib.sha256(open(p, "rb").read()).hexdigest() != sha:
                fail(f"{p} sha256 differs from the pinned {sha[:8]}")
            return p
    fail(f"pinned image {sha[:8]} not in the owner image table")


def segments(F):
    L, LS = int(F["lessThanBitOff"], 16), int(F["lessThanBitSize"], 16)
    return [("lessThanBitFlow", L, L + LS)]


def norm(t):
    t = re.sub(r"^(\s*bl)\s+[0-9a-f]+\s+<([^>+]+)>", r"\1 \2", t)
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
    bodies = {name: comments(src, name) for name, _, _ in segs}
    for name, a, b in segs:
        want = objdump(elf, a, b)
        got = bodies[name]
        if len(want) * 4 != b - a:
            fail(f"{name} incomplete disassembly")
        if want != got:
            for i, (w, g) in enumerate(zip(want + [""] * len(got), got + [""] * len(want))):
                if w != g:
                    fail(f"{name} insn {i}: objdump '{w}' vs comment '{g}' (image {sha[:8]})")
        total += len(want)
    print(f"flow-check: OK ({len(segs)} defs, {total} instructions, image {sha[:8]})")


if __name__ == "__main__":
    main()
