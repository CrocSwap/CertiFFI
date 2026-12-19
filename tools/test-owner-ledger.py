#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Validate ledger ownership separately from deployment verdicts."""
from pathlib import Path
import runpy

TOOLS = Path(__file__).resolve().parent
ledger = runpy.run_path(str(TOOLS / "owner_records.py"))["ledger_rows"]
findings = runpy.run_path(str(TOOLS / "gates.py"))["ledger_findings"]
header = b"clause\tkernel\tmechanism\tevidence\tverdict\tjustification\n"
a, b = ("CertiFFI.Programs." + owner + ".Deploy.rule" for owner in ("Alpha", "Beta"))


def row(name):
    return (name + "\tk\tm\te\tOPEN\tj\n").encode()


def reject(blob, path="ledgers/Alpha.tsv", kind="data"):
    try:
        ledger("Alpha", kind, path, blob)
    except ValueError:
        return
    raise SystemExit("accepted an invalid owner ledger")


rows = [ledger(owner, "data", f"ledgers/{owner}.tsv", header + row(name))[0][0]
        for owner, name in [("Alpha", a), ("Beta", b)]]
if findings({a, b}, rows):
    raise SystemExit("rejected two disjoint owners")
for have, clauses in [({a, b}, [a]), ({a}, rows), ({a}, [a, a])]:
    if not findings(have, clauses):
        raise SystemExit("missing, stale or duplicate clause accepted")
reject(header)
reject(header + row(b))
reject(header + row(a) * 2)
reject(header + row(a), "ledgers/Beta.tsv")
reject(header + row(a), "ledgers/Alpha.tsv", "artifact")
reject(header + row(a.replace("Alpha.", "AlphaX.")))
reject(header + row(a).replace(b"\tk\t", b"\t\t"))
reject(header.replace(b"kernel", b"forged") + row(a))
print("Owner ledger controls passed")
