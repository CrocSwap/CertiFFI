#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Refresh file hashes and mandatory coverage. The external approval pin is never modified."""
import argparse
import hashlib
from pathlib import Path
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
from regen import inventory, lock_rows, require, safe


def relock(root, additions):
    generated, required = inventory(root)
    rows = lock_rows(root, canonical=False)
    files = {n for kind, n, _ in rows if kind == "file"} | required | set(additions)
    require(not generated.intersection(files), "generated outputs cannot be locked as source files")
    require("tools/lock.tsv" not in files, "cannot pin lock.tsv in itself")
    result = [row for row in rows if row[0] == "frozen"]
    require(not files.intersection(row[1] for row in result), "file and frozen prefix collide")
    for name in sorted(files):
        p = safe(root, name)
        require(p.is_file(), f"missing lock input {name}")
        result.append(["file", name, hashlib.sha256(p.read_bytes()).hexdigest()])
    target = root / "tools/lock.tsv"
    content = "kind\tpath\tsha256\n" + "".join("\t".join(row) + "\n" for row in sorted(result))
    with tempfile.NamedTemporaryFile(dir=target.parent, delete=False) as f:
        f.write(content.encode())
    tmp = Path(f.name)
    tmp.chmod(target.stat().st_mode & 0o777)
    tmp.replace(target)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--root", type=Path, default=Path("."))
    cli.add_argument("--add", nargs="*", default=[])
    args = cli.parse_args()
    try:
        relock(args.root.resolve(), args.add)
    except (OSError, ValueError, KeyError) as exc:
        sys.exit(f"relock: {exc}")
