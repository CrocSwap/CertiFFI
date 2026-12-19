#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Run under lake env after generation and build, with --elf PATH --elf-v1 PATH."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from generate import read_verified, require, unique
from factsloc import Img


def compare(raw, historical, source):
    img, v1 = Img(raw), Img(historical)
    need = require
    def line():
        row = source.readline()
        need(row.endswith("\n"), "missing row")
        return row[:-1]
    def words(width):
        return b"".join(int(n).to_bytes(width, "little") for n in line().split())
    need(img.loads and list(map(int, line().split())) ==
         [img.entry, img.entry, img.span, len(img.loads)], "header mismatch")
    need(int(line()) == int(hashlib.sha256(raw).hexdigest(), 16), "wrong elaborated pin")
    for mode in ("hex", "chunks"):
        for load in img.loads:
            va, fs, ms = [load[k] for k in ("vaddr", "filesz", "memsz")]
            expected = [mode, str(va), str(fs), str(ms)]
            blob = raw[load["off"]:load["off"] + fs]
            need(len(blob) == fs and 0 < fs <= ms, "bad segment")
            if mode == "hex":
                need(line().split() == expected and line() == blob.hex(), "hex mismatch")
            else:
                expected.extend([str(load["flags"]), str((fs+4095)//4096)])
                need(line().split() == expected, "load metadata mismatch")
                for start in range(0, fs, 4096):
                    piece = blob[start:start+4096]
                    need(words(32) == piece + bytes(-len(piece) % 32), "chunk mismatch")
    for image, name in ((v1, "v1_filter"), (img, "v2_filter"), (img, "v2_filter")):
        addr, count, _ = image.sym(name)
        need(count and words(8) == image.read(addr, count), "filter mismatch")
    need(not source.read(1), "extra rows")
    print("Verified both elaborated tables and three filter references")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--elf", type=Path, required=True)
    cli.add_argument("--elf-v1", type=Path, required=True)
    args = cli.parse_args()
    recipe = json.loads((HERE.parent / "Inputs" / "recipe.json").read_text(), object_pairs_hook=unique)
    raw = read_verified(args.elf, recipe["sha256"])
    historical = read_verified(args.elf_v1, recipe["sha256_v1"])
    with tempfile.TemporaryDirectory() as tmp:
        dst = Path(tmp) / "tables"
        subprocess.run(["lean", "--run", HERE / "ReadTables.lean.in", dst], check=True, timeout=120)
        with dst.open() as stream:
            compare(raw, historical, stream)
