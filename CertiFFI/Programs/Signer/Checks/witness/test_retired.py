# SPDX-License-Identifier: Apache-2.0
"""Run using lake env python3 -I. Exercise the compiled scan even outside the owner list."""
import os
from pathlib import Path
import subprocess
import tempfile

audit = Path(__file__).resolve().with_name("Owners.lean.in")
names = ("ct0_chain_fetched", "instructionExecute_spair_step", "instructionExecute_spair_stepFetched",
         "instructionExecute_spair_fetched", "instructionExecute_spair_fetchAt",
         "instructionExecute_spairAt", "execHandler_spair", "sFetchPairAt_discharged_ok",
         "pmuInstRetired_quietChoicePair_discharged",
         "pmuInstSpec_quietChoicePair_discharged", "spePre_quietChoicePair_discharged")
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    env = dict(os.environ, LEAN_PATH=tmp)
    (root / "owners").write_text("Good\tAccepted.good\n")
    for module, ns in (("Good", "Accepted"), ("Bad", "IsaWitness.Release.TwoRun"),
                       ("Moved", "CertiFFI.Card.Rules.Release.TwoRun"), ("Hidden", "Private")):
        decls = ["good", *(name + "_nu" for name in names)] if module == "Good" else names
        code = "".join(f"theorem {ns}.{name} : True := trivial\n" for name in decls)
        if module == "Hidden":
            code = "module\n" + code.replace("theorem ", "private theorem ")
        (root / (module + ".lean")).write_text(code)
        subprocess.run(["lean", "-o", module + ".olean", module + ".lean"],
                       env=env, check=True, cwd=root)
        (root / "scan").write_text(module + "\n")
        result = subprocess.run(["lean", "--run", audit, "owners", "scan"], env=env,
                                cwd=root, capture_output=True, text=True)
        if module == "Good":
            result.check_returncode()
        elif not result.returncode or not all(
                any(f"{module} declares " in line and line.endswith(f"{ns}.{n}")
                    for line in result.stderr.splitlines()) for n in names):
            raise ValueError("missing retirement failures: " + result.stderr)
print("C17 retirement: same-prefix positives and old, moved, private negatives verified")
