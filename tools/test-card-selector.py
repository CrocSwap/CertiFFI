#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check declaration identity, selector identity and private reachability in Lean."""
from pathlib import Path
import runpy
import tempfile

ROOT = Path(__file__).resolve().parent.parent
run = runpy.run_path(str(ROOT / "tools/test-ret-closure.py"))["run"]


def compile_module(work, mod, source):
    path = Path(*mod.split("."))
    (work / path.parent).mkdir(parents=True, exist_ok=True)
    (work / path.with_suffix(".lean")).write_text(source)
    run(work, str(path.with_suffix(".lean")), "-o", str(path.with_suffix(".olean")))


def test(work):
    owner = "IsaWitness.Sample.Proof"
    good = "IsaWitness.Sample.Export.Good"
    bad = "IsaWitness.Sample.Export.Bad"
    fact = "IsaWitness.Sample.fact"
    retired = "IsaWitness.Release.TwoRun.spePre_quietChoicePair_discharged"
    compile_module(work, owner, f"""module
public theorem {fact} : True := True.intro
public theorem IsaWitness.Sample.other : True := True.intro
public theorem {retired} : True := True.intro
""")
    for sel, name in [(good, "fact"), (bad, "other")]:
        compile_module(work, sel, f"""module
public import {owner}
public section
namespace {sel}
export _root_.IsaWitness.Sample ({name})
end {sel}
""")
    compile_module(work, "CertiFFI.Mock", f"""module
public import {good}
public import {bad}
private theorem spePre_quietChoicePair_discharged : True := True.intro
private theorem hidden : True := {retired}
public theorem CertiFFI.Card.client : True := {fact}
""")
    body = (ROOT / "tools/semantic.lean.in").read_text()
    checks = "".join(f'\n#phasec_card 1 [] [] [] [] [] [{fact}] [{owner}] [] [] ["{s}"]\n'
                     for s in [good, bad, bad + "Missing"])
    (work / "Check.lean").write_text("import Lean\nimport CertiFFI.Mock\n" + body + checks)
    log = run(work, "Check.lean")
    if (log.count("SEM CARD DONE") != 3 or log.count("no exact export from " + bad) != 1
            or log.count("missing selector " + bad + "Missing") != 1
            or log.count(retired + ": reachable known-vacuous declaration") != 3
            or log.count("reachable known-vacuous declaration") != 3
            or any(line.startswith("SEM C-card BAD ") and retired not in line
                   for line in log.split("SEM CARD DONE")[0].splitlines())):
        raise SystemExit(log)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        test(Path(tmp))
    print("Public selector and private reachability controls passed")
