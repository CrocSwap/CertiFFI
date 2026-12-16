#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Rewrite the sha256 of every `file` row of tools/lock.tsv from the working tree; with
`--add PATH...`, add file rows. A relock is a reviewed change (boss decides); this only avoids
hand-editing hashes. Usage: python3 tools/relock.py [--root DIR] [--add PATH ...]"""
import argparse, hashlib, os

ap = argparse.ArgumentParser()
ap.add_argument("--root", default=".")
ap.add_argument("--add", nargs="*", default=[])
a = ap.parse_args()
p = os.path.join(a.root, "tools", "lock.tsv")
with open(p, encoding="utf-8") as f:
    lines = [l.rstrip("\n").split("\t") for l in f if l.strip()]
head, rows = lines[0], lines[1:]
have = {r[1] for r in rows if r[0] == "file"}
rows += [["file", x, ""] for x in a.add if x not in have]
for r in rows:
    if r[0] == "file":
        with open(os.path.join(a.root, r[1]), "rb") as f:
            r[2] = hashlib.sha256(f.read()).hexdigest()
with open(p, "w", encoding="utf-8") as f:
    f.write("".join("\t".join(r) + "\n" for r in [head] + rows))
