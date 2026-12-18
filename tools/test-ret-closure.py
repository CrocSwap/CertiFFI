#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Run the actual Card closure check over a private mock of both theorem owners."""
import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
RETIRED = ("RetWord.retWord_spair", "retWord_hdec", "ret_decodeExecute_spair_off",
           "ret_decodeExecute_spair_offR", "ret_decodeExecute_spair_offS",
           "ret_decodeExecute_spair_offSR", "sret_decode_pair_off",
           "pmuInstSpec_quietChoicePair_discharged",
           "spePre_quietChoicePair_discharged",
           "pmuInstRetired_quietChoicePair_discharged",
           "ct0_chain_fetched")
OWNERS = ("IsaWitness.Release.TwoRun", "CertiFFI.Card.Rules.Release.TwoRun")


def run(work, *args):
    result = subprocess.run(["lean", "-j1", *args], env=dict(os.environ, LEAN_PATH=str(work)),
                            cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=55)
    if result.returncode:
        raise SystemExit(result.stdout)
    return result.stdout


def test(work, precise):
    (work / "CertiFFI").mkdir()
    source = []
    expected = set()
    for owner in OWNERS:
        local = ("instructionExecute_spair_step", "instructionExecute_spair_stepFetched",
                 "instructionExecute_spair_fetched") if owner.startswith("CertiFFI.") else ()
        for name in RETIRED + local:
            full = owner + "." + name + ("P" if precise else "")
            source.append(f"theorem {full} : True := True.intro")
            expected.add(full)
    for i, name in enumerate(sorted(expected)):
        source.extend([f"theorem CertiFFI.Card.Test.direct{i} : True := {name}",
                       f"theorem CertiFFI.Card.Test.indirect{i} : True := CertiFFI.Card.Test.direct{i}"])
    (work / "CertiFFI/Mock.lean").write_text("\n".join(source) + "\n")
    run(work, "CertiFFI/Mock.lean", "-o", "CertiFFI/Mock.olean")
    body = (ROOT / "tools/semantic.lean.in").read_text()
    (work / "Check.lean").write_text("import CertiFFI.Mock\nimport Lean\n" + body +
                                    "\n#phasec_card 1 [] [] [] [] [] [] [] [] [] []\n")
    log = run(work, "Check.lean")
    got = {line.split()[3].rstrip(":") for line in log.splitlines()
           if line.startswith("SEM C-card BAD ") and "reachable known-vacuous" in line}
    if got != (set() if precise else expected) or "SEM CARD DONE" not in log:
        raise SystemExit(log)


if __name__ == "__main__":
    for precise in (False, True):
        with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
            test(Path(tmp), precise)
    print("RET closure passed for 25 retired names and 25 distinct controls")
