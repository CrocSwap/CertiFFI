#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""D2570. Keep the approval and exact deployment file identities separate."""
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parent.parent
API = runpy.run_path(str(ROOT / "tools/deploy_library.py"))


def reject(data):
    try:
        API["verify_ruling"](data)
    except ValueError as error:
        if str(error) != "deployment STALE: D2522 digest":
            raise
        return
    raise SystemExit("changed deployment ruling accepted")


if __name__ == "__main__":
    original = "db32c0b228cae427cc84e7f803f5c16299ec95c84ada0159299fbd9af266883c"
    if API["DIGEST"] != original or original not in API["ruling"]({"example": ""})[4]:
        raise SystemExit("original approval changed")
    data = (ROOT / ".lake/packages/OSWitness/deploy/ruling.tsv").read_bytes()
    API["verify_ruling"](data)
    reject(data + b"\n")
    reject(data[:-1])
    for i, byte in enumerate(data):
        reject(data[:i] + bytes([byte ^ 1]) + data[i + 1:])
    print(f"Original D2522 approval retained, {len(data) + 2} mutations rejected")
