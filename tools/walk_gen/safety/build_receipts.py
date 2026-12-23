# SPDX-License-Identifier: Apache-2.0
"""Build one or more static listings in a keeper's private checkout.

Repeat --manifest for a single Lake build with multiple targets. Use a
fresh writable input directory per variant. On success stdout lists paths
for rows.py --receipts in input order. If Lake fails, keep the logs, report
the failed batch and run rows.py without --receipts.
"""
import argparse
import json
from pathlib import Path
import sys


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--manifest", type=Path, action="append", required=True)
    parser.add_argument("--tool", required=True)
    args = parser.parse_args()
    checkout = Path(__file__).resolve().parents[3]
    if Path.cwd() != checkout or not (checkout / "lakefile.toml").is_file():
        parser.error("run from the root of the pinned checkout")
    sys.path.insert(0, str(checkout / "tools"))
    from walk_gen.safety import receipts, wire

    inputs = []
    for item in args.manifest:
        path = item.resolve(strict=True)
        manifest = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=wire._unique)
        wire.validate(manifest, path.parent, args.tool)
        inputs.append((manifest, path.parent))
    for receipt in receipts.build_many(inputs, args.tool, checkout):
        print(receipt)


if __name__ == "__main__":
    main()
