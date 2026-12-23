# SPDX-License-Identifier: Apache-2.0
"""Build one static listing in a keeper's private checkout.

Use a fresh writable copy of the input directory per variant. On success
stdout contains the path to pass to rows.py --receipts. If Lake fails, keep
the log, report the failed attempt and run rows.py without --receipts.
"""
import argparse
import json
from pathlib import Path
import sys


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--tool", required=True)
    args = parser.parse_args()
    checkout = Path(__file__).resolve().parents[3]
    if Path.cwd() != checkout or not (checkout / "lakefile.toml").is_file():
        parser.error("run from the root of the pinned checkout")
    sys.path.insert(0, str(checkout / "tools"))
    from walk_gen.safety import receipts, wire

    path = args.manifest.resolve(strict=True)
    manifest = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=wire._unique)
    wire.validate(manifest, path.parent, args.tool)
    print(receipts.build(manifest, args.tool, path.parent, checkout))


if __name__ == "__main__":
    main()
