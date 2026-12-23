# SPDX-License-Identifier: Apache-2.0
"""Report one independently validated v1 image, without lookup by name."""
import argparse
from dataclasses import asdict
import json
from pathlib import Path
import struct

from ..encodings import decode
from ..kernel_encodings import ALL_ENCODINGS
from .loop_skeleton import discover
from .wire import _unique, validate


def inspect(manifest, root, tool):
    _, data = validate(manifest, root, tool)
    blocks = sorted(manifest["extents"], key=lambda e: e["va"])
    start = blocks[0]["va"]
    rows, missing = [], []
    entry = None
    for block in blocks:
        if block["va"] != start + 4*len(rows):
            return {"gap": "noncontiguous extents require an explicit PC map"}
        if block["i"] == manifest["entry"][0]:
            entry = len(rows) + manifest["entry"][1] // 4
        for offset in range(0, block["size"], 4):
            word, = struct.unpack_from("<I", data, block["file"]+offset)
            try:
                rows.append(decode("input", len(rows), word, ALL_ENCODINGS))
            except ValueError as exc:
                missing.append({"word": len(rows), "reason": str(exc)})
                rows.append(None)
    if missing:
        return {"gap": "incomplete decode", "missing": missing}
    try:
        candidate = discover(rows, entry)
    except ValueError as exc:
        return {"gap": str(exc)}
    return {"candidate": asdict(candidate), "start": start, "entry": entry}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", required=True, type=Path)
    parser.add_argument("--tool", required=True)
    args = parser.parse_args()
    src = args.manifest.resolve()
    for line in src.read_text().splitlines():
        m = json.loads(line, object_pairs_hook=_unique)
        result = inspect(m, src.parent, args.tool)
        print(json.dumps(dict(id=m["id"], sha256=m["sha256"], tool=args.tool, **result),
                         sort_keys=True))


if __name__ == "__main__":
    main()
