#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""tools/card-gen/check_image_repr.py: the hex and chunk image representations hold the same bytes
(reviewer-2 MED on D2087 P-a). Lean cannot decide this: a 4 KB hex string OOMs `decide`.

Decodes, independently of the generators:
  HEX     the string literals of SignerImage.lean (`segments` = (vaddr, filesz, memsz, hex))
  CHUNKS  the Nat pieces of SignerFacts/Data*.lean (4096-byte chunks of LE 32-byte pieces)
  ELF     the PT_LOAD file bytes of the pinned ELF
and prints, per segment, the sha256 of each decoding. It exits non-zero unless all three agree.

  python3 -I tools/card-gen/check_image_repr.py ELF SHA256 SIGNER_IMAGE.lean SIGNERFACTS_DEFS.lean
"""
import glob, hashlib, os, re, struct, sys


def elf_segs(path, sha):
    d = open(path, "rb").read()
    assert hashlib.sha256(d).hexdigest() == sha, "not the pinned ELF"
    phoff, = struct.unpack_from("<Q", d, 0x20)
    phentsize, phnum = struct.unpack_from("<HH", d, 0x36)
    out = []
    for k in range(phnum):
        t, _, off, va, _, fsz, msz, _ = struct.unpack_from("<IIQQQQQQ", d, phoff + k * phentsize)
        if t == 1:
            out.append((va, fsz, msz, d[off:off + fsz]))
    return out


def lean_strings(src):
    """name -> concatenated string value, for `def NAME : String :=` blocks of "..." ++ lines."""
    defs, cur = {}, None
    for line in src.split("\n"):
        m = re.match(r"def (\w+) : String :=", line)
        if m:
            cur = m.group(1); defs[cur] = []; continue
        if cur is not None:
            ss = re.findall(r'"([0-9a-f]*)"', line)
            if ss:
                defs[cur] += ss
            if not line.rstrip().endswith("++"):
                cur = None
    return {k: "".join(v) for k, v in defs.items()}


def hex_segs(path):
    src = open(path).read()
    strs = lean_strings(src)
    joins = dict(re.findall(r"def (seg\d+) : String := String\.join \[([^\]]*)\]", src, re.S))
    segs = re.search(r"def segments[^\[]*\[(.*?)\]\n", src, re.S).group(1)
    out = []
    for va, fsz, msz, name in re.findall(r"\((0x[0-9a-f]+), (0x[0-9a-f]+), (0x[0-9a-f]+), (\w+)\)", segs):
        parts = [p.strip() for p in joins[name].replace("\n", " ").split(",")] if name in joins else [name]
        h = "".join(strs[p] for p in parts if p)
        out.append((int(va, 16), int(fsz, 16), int(msz, 16), bytes.fromhex(h)))
    return out


def chunk_segs(defs_path):
    src = open(defs_path).read()
    data = ""
    for p in sorted(glob.glob(defs_path[:-len(".lean")] + "/Data*.lean")):
        data += open(p).read()
    chunks = {}
    for name, body in re.findall(r"def (s\d+c\d+) : List Nat := \[(.*?)\]", data, re.S):
        ps = re.findall(r"0x([0-9a-f]+)", body)
        chunks[name] = b"".join(bytes.fromhex(p.zfill(64))[::-1] for p in ps)
    segl = dict(re.findall(r"def (seg\d+) : List \(List Nat\) := \[(.*?)\]", src, re.S))
    out = []
    for va, fsz, msz, name, _ in re.findall(r"\(\((0x[0-9a-f]+), (0x[0-9a-f]+), (0x[0-9a-f]+), (seg\d+)\), (\d+)\)", src):
        names = [n.strip() for n in segl[name].replace("\n", " ").split(",") if n.strip()]
        b = b"".join(chunks[n] for n in names)[: int(fsz, 16)]  # last piece is zero-padded to 32 B
        out.append((int(va, 16), int(fsz, 16), int(msz, 16), b))
    return out


def main(elf, sha, img, facts):
    E, H, C = elf_segs(elf, sha), hex_segs(img), chunk_segs(facts)
    ok = len(E) == len(H) == len(C)
    print(f"# image representations of ELF {sha}")
    print("# seg vaddr filesz memsz sha256(ELF) sha256(HEX) sha256(CHUNKS)")
    for i, (e, h, c) in enumerate(zip(E, H, C)):
        he, hh, hc = (hashlib.sha256(x[3]).hexdigest() for x in (e, h, c))
        same = e[:3] == h[:3] == c[:3] and he == hh == hc
        ok &= same
        print(f"{i} {e[0]:#x} {e[1]:#x} {e[2]:#x} {he} {hh} {hc} {'EQUAL' if same else 'DIFFER'}")
    print("RESULT:", "EQUAL" if ok else "DIFFER")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    if len(sys.argv) != 5:
        sys.exit(__doc__)
    main(*sys.argv[1:])
