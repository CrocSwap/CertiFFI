#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check release reviewer names with a matching synthetic stamp and verdict."""
from hashlib import sha256
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parents[1]


def check(signer, accepted, author=None):
    author = author or signer
    # A fresh checker owns a disposable copy of the validated records and fresh caches.
    gates = runpy.run_path(str(ROOT / "tools/gates.py"))
    view = gates["owner_view"](ROOT)
    assert not view.is_relative_to(ROOT)
    ladder = view / "tools/ladder.tsv"
    rows = ladder.read_text().splitlines()
    claim, image, model, chip, _, audit, note = rows[1].split("\t")
    stamp = "S-TEST"
    rows[1] = "\t".join([claim, image, model, chip, stamp, audit, note])
    ladder.write_text("\n".join(rows) + "\n")

    # Keep the author, digest and all evidence consistent even for the rejected name.
    fidelity = view / "tools/fidelity"
    verdict = "20000101T000000.000000Z-abcd"
    replay = gates["model_keys"](ROOT)[1]
    slices = "f" * 64
    audit_hash = sha256((view / audit).read_bytes()).hexdigest()
    text = (f"id: {verdict}\nfrom: {author}\n\n"
            f"PASS {stamp} {model} {chip} {image} {replay} {slices} {audit_hash}\n")
    with (fidelity / "verdicts" / f"{verdict}.md").open("x") as out:
        out.write(text)
    with (fidelity / "verdicts.tsv").open("a") as out:
        out.write(f"{verdict}\t{sha256(text.encode()).hexdigest()}\t{author}\ttest-abcd\t2000-01-01\n")
    with (fidelity / "stamps.tsv").open("a") as out:
        out.write(f"{stamp}\t{model}\t{chip}\t{image}\t{replay}\t{slices}\tcoverage\tPASS\t"
                  f"{signer}\t2000-01-01\t{verdict}\n")

    findings, current = gates["ladder_records"](ROOT)
    errors = [f for f in findings if f.startswith(claim + ":")]
    assert current[claim] is accepted, (signer, findings)
    if accepted:
        assert not errors, errors
    elif author != signer:
        assert len(errors) == 1 and f"is from {author!r}, not the reviewer {signer!r}" in errors[0], errors
    else:
        assert len(errors) == 1 and errors[0].startswith(
            f"{claim}: stamp {stamp} is signed {signer!r},"), errors


for name in ("reviewer-2", "reviewer-2-b0ef", "review-r2b", "review-r2b-4c68"):
    check(name, True)
for name in ("review-r2", "review-r2b-4c68-extra", "review-r2b-4c6", "review-r2b-4C68"):
    check(name, False)
# Two allowed names cannot stand in for one another on the same verdict.
check("review-r2b-4c68", False, author="reviewer-2-b0ef")
print("PASS fidelity reviewer names, four accepted, four malformed and one author mismatch rejected")
