# SPDX-License-Identifier: Apache-2.0
"""Check the live witness, its generated page and the two retained source substitutions."""
import hashlib
from pathlib import Path
import re

OWNER = Path(__file__).resolve().parent.parent
EXPORT = Path("Function/Evidence/Release/Export")
NAME = "LtbSealWitnessR"


def check(stage, historical, live):
    def require(ok, what):
        if not ok:
            raise ValueError("witness-state: " + what)

    rows = (OWNER / "Inputs/witness-states.tsv").read_text().splitlines()
    require(rows[1:] == [hashlib.sha256(historical).hexdigest() + "\t",
                         hashlib.sha256(live).hexdigest() + "\t2"], "wrong tag mapping")
    root = stage / "CertiFFI/Programs/Signer"
    facts = (root / "Interface/Facts.lean").read_text()
    require("image sha256: " + hashlib.sha256(live).hexdigest() in facts, "wrong image")

    def value(name):
        matches = re.findall(r"^def " + name + r" : Nat := (0x[0-9a-f]+)$", facts, re.M)
        require(len(matches) == 1, name)
        return int(matches[0], 16)

    base = (128 - value("lessThanBitOff")) % (1 << 64)
    saved = (base + value("sealOff")) % (1 << 64)
    page = (root / EXPORT / (NAME + "2Page.lean")).read_text().splitlines()
    for name, val in (("lbR", base), ("sealLR", saved)):
        require(page.count(f"def {name} : BitVec 64 := 0x{val:016x}#64") == 1, name)
    # Only State and Check still have corresponding historical sources.
    for suffix in ("State", "Check"):
        src = OWNER / EXPORT / (NAME + suffix + ".lean")
        dst = OWNER / EXPORT / (NAME + "2" + suffix + ".lean")
        require(src.read_text().replace(NAME, NAME + "2") == dst.read_text(), suffix)
    pins = (OWNER / "Inputs/witness-r2.tsv").read_text().splitlines()
    expected = []
    for suffix in ("Sys", "Start", "Chip"):
        dst = OWNER / EXPORT / (NAME + "2" + suffix + ".lean")
        expected.append(dst.name + "\t" + hashlib.sha256(dst.read_bytes()).hexdigest())
    require(pins == expected, "changed live witness components")
    state = (OWNER / "Function/Card/LessThanBit/WitnessRState.lean").read_text()
    require("abbrev stR : State := CertiFFI.Programs.Signer.Function.Evidence.Release.Export."
            "LtbSealWitnessR2.stS" in state.splitlines(), "wrong active witness")
