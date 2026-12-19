#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Independent diagnostic of generated syntax, not a Lean parser or an admission hook.
Run with ELF SHA256 SIGNER_IMAGE.lean SIGNERFACTS_DEFS.lean in a freshly generated tree.
"""
import hashlib
from pathlib import Path
import re
import struct
import sys


def need(ok, label):
    if not ok:
        raise ValueError("image representation: " + label)


def index(pat, text):
    rows = re.findall(pat, text, re.S)
    need(rows and len(rows) == len(dict(rows)), "missing or duplicate definitions")
    return dict(rows)


def number(name, text):
    hits = re.findall(r"^def " + re.escape(name) + r" : Nat := (0x[0-9a-f]+)$", text, re.M)
    need(len(hits) == 1, "not one " + name)
    return int(hits[0], 16)


def refs(body, group):
    keys = [k.strip() for k in body.strip().rstrip(",").split(",")]
    need(keys == [f"s{group}c{i}" for i in range(len(keys))], "chunk references")
    return keys


def check(raw, image, facts):
    path = Path(facts)
    root = path.parents[6]
    iface = (path.parents[3] / "Interface/Facts.lean").read_text()
    tsv = (root / "CertiFFI/Programs/Signer/Inputs/facts/signer.tsv").read_text().splitlines()
    rows = [r.split("\t")[:2] for r in tsv[1:]]
    need(rows and all(len(row) == 2 for row in rows) and len(dict(rows)) == len(rows),
         "incomplete or duplicate TSV")
    table = dict(rows)
    h, c = Path(image).read_text(), path.read_text()
    data = "\n".join(f.read_text() for f in sorted(path.with_suffix("").glob("Data*.lean")))
    chunks = index(r"def (s\d+c\d+) : List Nat := \[(.*?)\]", data)
    groups = index(r"def (seg\d+) : List \(List Nat\) := \[(.*?)\]", c)
    strings = index(r'def (s\d+c\d+) : String :=\s*((?:"[a-f0-9]+"\s*(?:\+\+\s*)?)+)', h)
    joins = index(r"def (seg\d+) : String := String.join \[(.*?)\]", h)
    tuples = re.findall(r"\(\(Facts\.(load\d+Vaddr), Facts\.(load\d+Filesz), "
                        r"Facts\.(load\d+Memsz), (seg\d+)\), Facts\.(load\d+Flags)\)", c)
    hex_rows = re.findall(r"\((0x[0-9a-f]+), (0x[0-9a-f]+), (0x[0-9a-f]+), (seg\d+)\)", h)
    entry, start = struct.unpack_from("<QQ", raw, 24)
    size, n = struct.unpack_from("<HH", raw, 54)
    loads = [struct.unpack_from("<IIQQQQQQ", raw, start + i*size) for i in range(n)]
    loads = [row for row in loads if row[0] == 1]
    need(0 < len(loads) == len(groups) == len(joins) == len(tuples) == len(hex_rows), "loads")
    need(number("entryOff", h) == entry, "entry")
    cards = re.findall(r"^def (\w+) : ProgramFacts where$", c, re.M)
    bound = re.findall(r"^def (\w+) : ProgramFacts where\n  loads := loads\n"
                       r"  entryOff := Facts.entryOff$", c, re.M)
    need(cards and len(cards) == len(set(cards)) and cards == bound, "card entry bindings")
    meta = {"entryOff": entry, "span": max(x[3]+x[6] for x in loads),
            "loadCount": len(loads), "sha": int(hashlib.sha256(raw).hexdigest(), 16)}
    for i, (_, flags, off, va, _, fs, ms, _) in enumerate(loads):
        key = f"seg{i}"
        fields = [f"load{i}{field}" for field in ("Vaddr", "Filesz", "Memsz", "Flags")]
        meta.update(zip(fields, (va, fs, ms, flags)))
        need(tuples[i] == (*fields[:3], key, fields[3]), "segment binding")
        need(hex_rows[i][-1] == key and [int(x, 16) for x in hex_rows[i][:3]] == [va, fs, ms],
             "hex segment metadata")
        source = raw[off:off+fs]
        need(0 < fs <= ms and len(source) == fs, "load extent")
        hx = "".join("".join(re.findall('"([0-9a-f]+)"', strings.pop(k)))
                     for k in refs(joins[key], i))
        need(hx == source.hex(), "hex file content")
        keys = refs(groups[key], i)
        need(len(keys) == (fs+4095)//4096, "chunk count")
        for j, k in enumerate(keys):
            words = chunks.pop(k).strip().rstrip(",").split(",")
            part = b"".join(int(w, 16).to_bytes(32, "little") for w in words)
            want = source[j*4096:(j+1)*4096]
            need(part == want + bytes(-len(want) % 32), "chunk content or padding")
    need(not strings and not chunks, "orphan data")
    for k, v in meta.items():
        need(number(k, iface) == v == int(table[k], 16), "metadata " + k)
    return len(loads), sum(x[5] for x in loads)


if __name__ == "__main__":
    elf, digest, image, facts = sys.argv[1:]
    raw = Path(elf).read_bytes()
    need(hashlib.sha256(raw).hexdigest() == digest, "input digest")
    print("EQUAL", *check(raw, image, facts))
