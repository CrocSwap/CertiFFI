#!/usr/bin/env python3
"""Phase C lane 2 source pin (D1715): Spec/Source.lean's BEGIN-PIN blocks are byte-identical to the
pinned signer source.

usage: source-pin.py [SOURCE_ROOT]   (default vendored base-src/src)

Checks, failing (exit 1) on any mismatch:
  1. each pinned source file's SHA-256 equals the hash recorded below AND its SOURCE-SHA256SUMS line;
  2. every `-- BEGIN-PIN <file> <a>-<b>` ... `-- END-PIN` block in Source.lean equals lines a..b of
     <file>, byte for byte;
  3. every file below is pinned by at least one block, and no block names another file.
"""
import hashlib, os, re, sys

PINNED = {  # base-src SOURCE-SHA256SUMS (historical: first built as v1 signer-1657-p2)
    "Secp256k1/Field.lean": "62d4c9f0e67f7809233b9806a19bcdf6cbb8243a49d3527b9ad21cefd1a80fe4",
    "Secp256k1/Bytes.lean": "50246ed606ad3e7505763cf51306cb3f2dfe894663c7fa8d49f83b77062870cf",
    "Secp256k1/Scalar.lean": "1b5cb044131be7dc5f8995d2ad86b6635a071b6a77479ec7fe4fed7d41aa89c1",
    "Secp256k1/CanonicalBits.lean": "ff0b3c8e9c057840a652803fcedb1a387ff35044876e6cd8bc057e1caa59e092",
}
HERE = os.path.dirname(os.path.abspath(__file__))
SPEC = os.path.join(HERE, "Source.lean")
BEGIN = re.compile(r"^-- BEGIN-PIN (\S+) (\d+)-(\d+)$")


def fail(msg):
    print(f"source-pin: FAIL {msg}")
    sys.exit(1)


def main():
    root = os.path.expanduser(sys.argv[1] if len(sys.argv) > 1 else
                              os.path.join(HERE, "..", "..", "..", "..", "inputs", "vendored", "base-src", "src"))
    sums = {}
    with open(os.path.join(root, "..", "SOURCE-SHA256SUMS")) as f:
        for line in f:
            h, p = line.split()
            sums[os.path.normpath(p)] = h
    src = {}
    for rel, want in PINNED.items():
        data = open(os.path.join(root, rel), "rb").read()
        got = hashlib.sha256(data).hexdigest()
        if got != want:
            fail(f"{rel}: sha256 {got} != pinned {want}")
        if sums.get(rel) != want:
            fail(f"{rel}: SOURCE-SHA256SUMS has {sums.get(rel)}, pinned {want}")
        src[rel] = data.split(b"\n")
    lines = open(SPEC, "rb").read().split(b"\n")
    used, blocks, i = set(), 0, 0
    while i < len(lines):
        m = BEGIN.match(lines[i].decode())
        if not m:
            if lines[i].startswith(b"-- BEGIN-PIN") or lines[i] == b"-- END-PIN":
                fail(f"Source.lean:{i+1}: malformed or unmatched pin marker")
            i += 1
            continue
        rel, a, b = m.group(1), int(m.group(2)), int(m.group(3))
        if rel not in src:
            fail(f"Source.lean:{i+1}: {rel} is not a pinned file")
        try:
            end = lines.index(b"-- END-PIN", i + 1)
        except ValueError:
            fail(f"Source.lean:{i+1}: no END-PIN")
        body, want = lines[i + 1:end], src[rel][a - 1:b]
        if a < 1 or b < a or b > len(src[rel]) or body != want:
            fail(f"Source.lean:{i+1}: block differs from {rel}:{a}-{b}")
        used.add(rel); blocks += 1; i = end + 1
    if used != set(PINNED):
        fail(f"files never pinned: {sorted(set(PINNED) - used)}")
    print(f"source-pin: OK ({blocks} blocks, {len(PINNED)} files)")


if __name__ == "__main__":
    main()
