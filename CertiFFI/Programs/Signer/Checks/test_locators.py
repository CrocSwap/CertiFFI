# SPDX-License-Identifier: Apache-2.0
"""Check both reference positions and live occurrences with two pinned local files."""
import argparse
import json
import os
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from generate import INPUTS, read_verified, require
import factsloc as fl


def refused(fn, *args):
    try:
        fn(*args)
    except fl.Refuse:
        return
    raise ValueError("accepted invalid locator")


def check(reference, live):
    pins = json.loads((INPUTS / "recipe.json").read_bytes())
    sha = pins["sha256_v1"]
    old = fl.Img(read_verified(reference, sha))
    new = fl.Img(read_verified(live, pins["sha256"]))
    rows = runpy.run_path(str(INPUTS / "golden/signer_named.py"))["named"]
    derived = fl.bind_named(rows, {sha: str(reference.resolve())})
    # images.tsv may name a file relative to the repository; from any working directory it is the same file.
    relative = os.path.relpath(reference.resolve(), HERE.parents[3])
    require(fl.bind_named(rows, {sha: relative}) == derived, "relative path of the reference")
    refused(fl.bind_named, rows, {})
    refused(fl.bind_named, rows, {sha: str(live.resolve())})
    moved = []
    total = 0
    for (key, recipe), (name, locator) in zip(rows, derived, strict=True):
        require(key == name and recipe[0] not in ("occ", "insn"), "literal instruction recipe")
        if recipe[0] != "refword":
            require(recipe == locator, "changed non-instruction recipe")
            continue
        _, fn, index = recipe
        require(locator == fl.bind_reference(old, recipe), "binding discrepancy")
        for image in (old, new):
            base, words = image.words(fn)
            site = fl.resolve(image, locator)
            require(base <= site < base + len(words) * 4 and site % 4 == 0, "outside function")
            pos = (site - base) // 4
            normalized = fl.norm(words)
            require(normalized[pos] == locator[2] and normalized[:pos].count(locator[2]) == locator[3],
                    "wrong instruction or occurrence")
            if image is old:
                require(pos == index, "reference position changed")
            elif pos != index:
                moved.append(key)
            refused(fl.resolve, image, ("occ", fn, locator[2], normalized.count(locator[2])))
        refused(fl.bind_reference, None, recipe)
        refused(fl.bind_reference, old, ("refword", fn + ".missing", index))
        for bad in (-1, True, len(old.words(fn)[1])):
            refused(fl.bind_reference, old, ("refword", fn, bad))
        total += 1
    require(total == 13 and not moved, "unexpected locator coverage")
    print(f"PASS {total} locator pairs, no moved site, bounds and ordinal controls")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--elf-v1", type=Path, required=True)
    parser.add_argument("--elf", type=Path, required=True)
    args = parser.parse_args()
    check(args.elf_v1, args.elf)
